import Ml87.Glaze.Common.Ladder.Proof.Convolve
import Ml87.Glaze.Joined.Proof.Engine.Run
import Ml87.Glaze.Joined.Proof.Engine.Valued
import Ml87.Glaze.Joined.Proof.Engine.Fits
import Ml87.Glaze.Game.Proof.Engine.Solve
-- A copy of `Glaze.Joined.Proof.Engine.Values` at the constants of ML-DSA-87.
/-! # The redraw gives independent coins, and each link gives its mask -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical Sign Fresh
open Moulin (Fp)
open Moulin.Engine (Cell Results Setup Heard Var Task Account prior)
open MoulinUnaided.Engine (Consistent)
open Glaze.Game.OnEngine (solve_once given_map push_unif)

theorem root_sq {c : Fp} (h : root c ≠ 0) : root c ^ 2 = c := by
  unfold root anyOf at h ⊢
  split_ifs at h ⊢ with q
  exacts [q.choose_spec.1, absurd rfl h]
theorem mem_signs {n : ℕ} {w : Bool} {a : Sign} : a ∈ signs n w ↔ (∃ i : Fin n, a = bit i) ∨ ∃ i : Fin (6 + w.toNat), a = index i := by
  simp only [signs, List.mem_append, List.mem_map, List.mem_range]
  exact or_congr ⟨fun ⟨i, h, e⟩ => ⟨⟨i, h⟩, e.symm⟩, fun ⟨i, e⟩ => ⟨i, i.2, e.symm⟩⟩
    ⟨fun ⟨i, h, e⟩ => ⟨⟨i, h⟩, e.symm⟩, fun ⟨i, e⟩ => ⟨i, i.2, e.symm⟩⟩
variable (r : Request) (cells : Fin 192 → Cell → Fp)
abbrev Request.rt (k : ℕ) (a : Sign) : Fp := root (uncurry cells (r.square k a))
def Request.free (x : Spot → Fp) (k : ℕ) : Free r.n r.w :=
  (fun i => x (r.spot k (source (bit i))) = r.rt cells k (bit i), fun i => x (r.spot k (source (index i))) = r.rt cells k (index i))
def Request.target (z : Free r.n r.w) (k : ℕ) : Fresh → Fp
  | source (bit i) => if ∃ h : i < r.n, z.1 ⟨i, h⟩ then r.rt cells k (bit i) else -r.rt cells k (bit i)
  | source (index i) => if ∃ h : i < 6 + r.w.toNat, z.2 ⟨i, h⟩ then r.rt cells k (index i) else -r.rt cells k (index i)
  | _ => 0
/-- The part of the link at place `k` that its mask hides. -/
def Request.linked (t : Fresh × ℕ → Fp) (lam : List Fp) (k : ℕ) : Form :=
  ∑ p ∈ Finset.range 4, lam.getD (4 * p + k % 4) 0 • (r.wires cells t (k / 4 * 4 + p)).E r.n r.far r.w
theorem Request.links_eq (t lam) : r.links cells t lam = (List.range r.A).map fun k => r.linked cells t lam k - (r.wires cells t k).x mask := rfl
theorem sign_iff {a c : Fp} (hc : c ≠ 0) (b : Bool) : a = (if b then c else -c) ↔ a * a = c ^ 2 ∧ decide (a = c) = b := by
  have ne : c ≠ -c := fun e => hc (by
    have : (2 : Fp) * c = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left (by decide))
  rw [← sq, sq_eq_sq_iff_eq_or_eq_neg]
  cases b
  · simp only [Bool.false_eq_true, if_false, decide_eq_false_iff_not]
    exact ⟨fun e => ⟨.inr e, fun q => ne (q.symm.trans e)⟩, fun e => e.1.resolve_left e.2⟩
  · simp only [if_true, decide_eq_true_eq]
    exact ⟨fun e => ⟨.inl e, e⟩, (·.2)⟩
variable {r cells}
/-- The sources of a coin meet their targets just if the squares are true and the bits are `z`. -/
theorem target_iff {k : ℕ} (h : ∀ a ∈ signs r.n r.w, r.rt cells k a ≠ 0) (x : Spot → Fp) (z : Free r.n r.w) :
    (∀ a ∈ signs r.n r.w, x (r.spot k (source a)) = r.target cells z k (source a)) ↔
      (∀ a ∈ signs r.n r.w, x (r.spot k (source a)) * x (r.spot k (source a)) = r.rt cells k a ^ 2) ∧ r.free cells x k = z := by
  have b1 (i : Fin r.n) : r.target cells z k (source (bit i)) = if z.1 i then r.rt cells k (bit i) else -r.rt cells k (bit i) := by
    simp [Request.target]
  have b2 (i : Fin (6 + r.w.toNat)) : r.target cells z k (source (index i)) = if z.2 i then r.rt cells k (index i) else -r.rt cells k (index i) := by
    simp [Request.target]
  have s1 (i : Fin r.n) : bit i ∈ signs r.n r.w := mem_signs.2 (.inl ⟨i, rfl⟩)
  have s2 (i : Fin (6 + r.w.toNat)) : index i ∈ signs r.n r.w := mem_signs.2 (.inr ⟨i, rfl⟩)
  constructor
  · intro q
    have q1 (i) := (sign_iff (h _ (s1 i)) _).1 ((q _ (s1 i)).trans (b1 i))
    have q2 (i) := (sign_iff (h _ (s2 i)) _).1 ((q _ (s2 i)).trans (b2 i))
    refine ⟨fun a ha => ?_, Prod.ext (funext fun i => (q1 i).2) (funext fun i => (q2 i).2)⟩
    rcases mem_signs.1 ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [(q1 i).1, (q2 i).1]
  · rintro ⟨q, rfl⟩ a ha
    rcases mem_signs.1 ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [((sign_iff (h _ ha) _).2 ⟨q _ ha, rfl⟩).trans (b1 i).symm, ((sign_iff (h _ ha) _).2 ⟨q _ ha, rfl⟩).trans (b2 i).symm]
/-- The squares, the openings and the links are true on `x`. -/
def Request.True (r : Request) (G : Setup) (cells : Fin 192 → Cell → Fp) (t : Fresh × ℕ → Fp) (lam vals : List Fp) (x : Spot → Fp) : Prop :=
  (∀ k < r.A, ∀ a ∈ signs r.n r.w, x (r.spot k (source a)) * x (r.spot k (source a)) = r.rt cells k a ^ 2) ∧
  (∀ k < r.A, ∀ s m, Masks r.n r.w s m → t (m, k) = ev ((r.layout _root_.True G).exact x) (r.opened cells t (m, k))) ∧
  ∀ k < r.A, vals.getD k 0 = ev ((r.layout _root_.True G).exact x) (r.linked cells t lam k - (r.wires cells t k).x mask)
/-- **Lemma A5, on the redraw.** The bits of a uniform solution are uniform. -/
theorem free_unif (G : Setup) (ok : r.Accepted) (t : Fresh × ℕ → Fp) (lam vals : List Fp) (h : ∀ k < r.A, ∀ a ∈ signs r.n r.w, r.rt cells k a ≠ 0) :
    (given (Common.unif _) (r.True G cells t lam vals)).map (fun x (k : Fin r.A) => r.free cells x k) = Common.unif _ := by
  obtain ⟨inj, -, prod⟩ := placing G ok
  let ι := {p : Fin r.A × Fresh // (∃ s, Masks r.n r.w s p.2) ∨ (∃ a ∈ signs r.n r.w, p.2 = source a) ∨ p.2 = mask}
  have used (p : ι) : p.1.2.Used r.n r.w := by
    rcases p.2 with ⟨s, q⟩ | ⟨a, q, e⟩ | e
    · exact q.used
    all_goals rw [e]
    exacts [q, trivial]
  let pl (p : ι) := r.spot p.1.1 p.1.2
  let rank (p : ι) : ℕ := if p.1.2 = mask then r.R + 1 else if q : ∃ s, Masks r.n r.w s p.1.2 then q.choose + 1 else 0
  let val (x : Spot → Fp) := ev ((r.layout _root_.True G).exact x)
  refine push_unif (Set.range pl) _ _ fun z x => ?_
  let c (p : ι) (x : Spot → Fp) : Fp := if p.1.2 = mask then val x (r.linked cells t lam p.1.1) - vals.getD p.1.1 0 else if ∃ s, Masks r.n r.w s p.1.2 then
    val x ((r.wires cells t p.1.1).carried r.n r.far r.w p.1.2) - t (p.1.2, p.1.1) else r.target cells (z p.1.1) p.1.1 p.1.2
  have cell (x k y) : val x ((r.wires cells t k).x y) = x (r.spot k y) := ev_one ..
  have low (p : ι) (hp : p.1.2 ≠ mask) : rank p ≤ r.R := by
    simp only [rank, if_neg hp]; split_ifs with q; exacts [q.choose_spec.1, Nat.zero_le _]
  have times {x x' : Spot → Fp} {k} (hk : k < r.A) {y y'} (hp : Paired r.n r.w y y') (a : x (r.spot k y) = x' (r.spot k y)) (b : x (r.spot k y') = x' (r.spot k y')) :
      val x ((r.wires cells t k).xx y y') = val x' ((r.wires cells t k).xx y y') := by
    refine (ev_one ..).trans (((prod _ hk y y' hp).2 x).trans (.trans ?_ ((ev_one ..).trans ((prod _ hk y y' hp).2 x')).symm))
    rw [a, b]
  have key := solve_once pl (fun p p' e => have := inj _ p.1.1.2 _ p'.1.1.2 _ _ (used p) (used p') e
      Subtype.ext (Prod.ext (Fin.ext this.1) this.2)) rank (r.R + 2) (fun p => by
      by_cases hp : p.1.2 = mask
      · simp only [rank, if_pos hp]; omega
      · have := low p hp; omega) c (fun p x x' e => by
      simp only [c]; split_ifs with m q
      · have early {k} (hk : k < r.A) (y) (hy : y.Used r.n r.w) (ne : y ≠ mask) : x (r.spot k y) = x' (r.spot k y) := e _ fun j hj e' => by
          obtain ⟨-, e''⟩ := inj _ hk _ j.1.1.2 _ _ hy (used j) e'
          have := low j (e'' ▸ ne)
          simp only [rank, if_pos m] at hj this
          omega
        refine congrArg (· - _) ((LinearMap.eqLocus (val x) (val x')).sum_mem fun i hi => Submodule.smul_mem _ _ ?_)
        have hk : p.1.1.val / 4 * 4 + i < r.A := by have := Finset.mem_range.1 hi; have := p.1.1.2; unfold Request.A at *; omega
        exact reading_coin _ _ ok.2.1 _ ((ev_const _).trans (ev_const _).symm) (fun y hy ne => (cell ..).trans ((early hk y hy ne).trans (cell ..).symm))
          fun y y' hp a b => times hk hp (early hk y hp.1 a) (early hk y' hp.2.1 b)
      · have early (y) (hy : Prior r.n r.w q.choose y) : x (r.spot p.1.1 y) = x' (r.spot p.1.1 y) := e _ fun j hj e' => by
          obtain ⟨-, e''⟩ := inj _ p.1.1.2 _ j.1.1.2 _ _ hy.1 (used j) e'
          simp only [rank, if_neg m, dif_pos q, if_neg (e'' ▸ hy.2.1 : j.1.2 ≠ mask)] at hj
          split_ifs at hj with q'
          · have := hy.2.2 q'.choose (by rw [e'']; exact q'.choose_spec); omega
          · omega
        exact congrArg (· - _) ((reading r.far _ ok.2.1 q.choose_spec).1 (LinearMap.eqLocus (val x) (val x'))
          ((ev_const _).trans (ev_const _).symm) (fun y hy => (cell ..).trans ((early y hy).trans (cell ..).symm))
          fun y y' hp _ hy hy' => times p.1.1.2 hp (early y hy) (early y' hy'))
      · rfl) x
  refine (existsUnique_congr fun x' => and_congr_right fun _ => ?_).1 key
  have op (k : ℕ) (m) (f : Form) (u : Fp) : u = val x' (f - (r.wires cells t k).x m) ↔ x' (r.spot k m) = val x' f - u := by
    rw [map_sub, cell, eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_comm]
  constructor
  · intro q
    have fix (k : Fin r.A) := (target_iff (h k k.2) x' (z k)).1 fun a ha =>
      (q ⟨(k, source a), .inr (.inl ⟨a, ha, rfl⟩)⟩).trans ((if_neg nofun).trans (if_neg fun ⟨_, a⟩ => masks_source a))
    exact ⟨⟨fun k hk => (fix ⟨k, hk⟩).1, fun k hk s m hm => (op k m _ _).2 ((q ⟨(⟨k, hk⟩, m), .inl ⟨s, hm⟩⟩).trans
      ((if_neg fun e : m = mask => masks_mask (e ▸ hm)).trans (if_pos ⟨s, hm⟩))),
      fun k hk => (op k mask _ _).2 ((q ⟨(⟨k, hk⟩, mask), .inr (.inr rfl)⟩).trans (if_pos rfl))⟩, funext fun k => (fix k).2⟩
  · rintro ⟨⟨a, b, d⟩, e⟩ ⟨⟨k, y⟩, hp⟩
    have hp' : (∃ s, Masks r.n r.w s y) ∨ (∃ a ∈ signs r.n r.w, y = source a) ∨ y = mask := hp
    obtain ⟨s, q⟩ | ⟨s, q, rfl⟩ | rfl := hp'
    · exact ((op k y _ _).1 (b k k.2 _ y q)).trans ((if_neg fun e : y = mask => masks_mask (e ▸ q)).trans (if_pos ⟨s, q⟩)).symm
    · exact ((target_iff (h k k.2) x' (z k)).2 ⟨a k k.2, congrFun e k⟩ s q).trans ((if_neg nofun).trans (if_neg fun ⟨_, a⟩ => masks_source a)).symm
    · exact ((op k mask _ _).1 (d k k.2)).trans (if_pos rfl).symm

theorem sign_val {a c : Fp} (hc : c ≠ 0) (h : a * a = c ^ 2) : c⁻¹ * a = if decide (a = c) then 1 else -1 := by
  have := (sign_iff hc (decide (a = c))).2 ⟨h, rfl⟩
  split_ifs at this ⊢ <;> rw [this] <;> simp [hc]
theorem map_support {α β : Type} {p : PMF α} {f g : α → β} (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases e : a ∈ p.support
  · rw [h a e]
  · simp [(PMF.apply_eq_zero_iff _ _).2 e]
theorem prior_fst : prior.map Prod.fst = Common.unif _ := by
  show PMF.map _ (PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.pure _) = _
  simp only [PMF.map_bind, PMF.pure_map, PMF.bind_const]
  exact PMF.bind_pure _
theorem ev_x (G : Setup) (r : Request) (cells t k y x) : ev ((r.layout True G).exact x) ((r.wires cells t k).x y) = x (r.spot k y) := ev_one ..
theorem ev_xx (σ) (r : Request) (cells t k y y') : ev σ ((r.wires cells t k).xx y y') = σ (.inr (r.product k y y')) := ev_one ..
theorem ev_sign (G : Setup) (r : Request) (cells t k a x) :
    ev ((r.layout True G).exact x) ((r.wires cells t k).sign a) = (r.rt cells k a)⁻¹ * x (r.spot k (source a)) := by
  rw [Wires.sign, map_smul, ev_x]; rfl
/-- On true values coin `k` is the coin of its bits. -/
theorem coin_true {far : ℤ} (hf : r.far = far) (G : Setup) {t lam vals x} (ok : r.Accepted) (roots : ∀ k < r.A, ∀ a ∈ signs r.n r.w, r.rt cells k a ≠ 0)
    (tr : r.True G cells t lam vals x) {k} (hk : k < r.A) :
    toScore (ev ((r.layout True G).exact x) ((r.wires cells t k).E r.n r.far r.w)) = coinOf r.n far r.w (r.free cells x k) := by
  obtain ⟨-, -, prod⟩ := placing G ok
  rw [hf]
  refine valued _ ok.2.1 ⟨ev_const _, fun y y' hp => ?_, hf ▸ tr.2.1 k hk⟩ (fun i => ?_) fun i => ?_
  · rw [ev_xx, ev_x, ev_x, (prod k hk y y' hp).2]
  all_goals rw [ev_sign]
  · exact sign_val (roots k hk _ (mem_signs.2 (.inl ⟨i, rfl⟩))) (tr.1 k hk _ (mem_signs.2 (.inl ⟨i, rfl⟩)))
  · exact sign_val (roots k hk _ (mem_signs.2 (.inr ⟨i, rfl⟩))) (tr.1 k hk _ (mem_signs.2 (.inr ⟨i, rfl⟩)))
theorem agrees_iff {G : Setup} {a : Account G} {r : Request} (ok : r.Accepted) (hL : a.L = r.layout True G)
    (hto : a.t.to = none) (roots : ∀ k < r.A, ∀ s ∈ signs r.n r.w, r.rt a.cells k s ≠ 0) {t lam vals seen₀} (len : r.A ≤ vals.length)
    (split : a.seen = seen₀ ++ (r.links a.cells t lam).zip vals)
    (seen : ∀ e : Form → Fp, (∀ y ∈ seen₀, y.2 = e y.1) ↔ ∀ k < r.A, ∀ s m, Masks r.n r.w s m → t (m, k) = e (r.opened a.cells t (m, k)))
    (u u') : a.Agrees u u' ↔ r.True G a.cells t lam vals u'.1 := by
  obtain ⟨-, -, prod⟩ := placing G ok
  simp only [Account.Agrees, hto, hL, Option.not_mem_none, IsEmpty.forall_iff, forall_const, and_true, split, List.forall_mem_append]
  refine and_congr ⟨fun q k hk s hs => ?_, ?_⟩ (and_congr (seen (ev _)) ?_)
  · rw [root_sq (roots k hk s hs)]
    exact ((prod k hk _ _ (paired_self hs)).2 _).symm.trans (q _ _ ⟨trivial, k, hk, s, hs, rfl⟩).symm
  · rintro q p c ⟨-, k, hk, s, hs, e⟩
    rw [e, show r.square k s = r.product k _ _ from rfl, (prod k hk _ _ (paired_self hs)).2, q k hk s hs, root_sq (roots k hk s hs), ← e]; rfl
  · refine (zip_iff List.nodup_range _ (by simpa using len) (ev _)).trans (forall_congr' fun k => ?_)
    rw [List.mem_range]
    refine forall_congr' fun hk => ?_
    rw [show (List.range r.A).idxOf k = k by
      have := (List.nodup_range (n := r.A)).idxOf_getElem k (by simpa using hk)
      rwa [List.getElem_range] at this]
    rfl
theorem redraw_law {G : Setup} {r : Request} (ok : r.Accepted) {cells t lam vals}
    (roots : ∀ k < r.A, ∀ s ∈ signs r.n r.w, r.rt cells k s ≠ 0) {β : Type} (F : (Spot → Fp) → β) (H : (Fin r.A → Free r.n r.w) → β) {x₀}
    (h₀ : r.True G cells t lam vals x₀) (h : ∀ x, r.True G cells t lam vals x → F x = H fun k => r.free cells x k) :
    (given prior fun u => r.True G cells t lam vals u.1).map (fun u => F u.1) = (Common.unif _).map H := by
  have some : (Common.unif _).toOuterMeasure {x | r.True G cells t lam vals x} ≠ 0 :=
    event_ne_zero_iff.2 ⟨x₀, h₀, PMF.mem_support_uniformOfFintype _⟩
  rw [← free_unif G ok t lam vals roots, PMF.map_comp, show (fun u : Moulin.Engine.Secrets => F u.1) = F ∘ Prod.fst from rfl, ← PMF.map_comp,
    given_map, prior_fst]
  exact map_support fun x hx => h x (given_passes some hx)
variable [Cap]
variable {Γ : Setting} {C : Finset (Party Γ.ρ)}
/-- An account that runs to outputs has a task that is served. -/
theorem account_served {w} {a : Account (setup Γ C)} {u out} (hc : Consistent layout w a u out) :
    Served a.t ∧ a.L = (request (order a.t)).layout True _ := by
  have run := hc.2.1.2.2.2.2.2
  by_cases ok : Served a.t
  · exact ⟨ok, hc.1.trans (congrArg ((request (order a.t)).layout · _) (eq_true ok))⟩
  · rw [hc.1, show (layout a.t).run a.cells a.g₀ = .done none from if_neg ok] at run
    exact nomatch run.2.1

end Glaze.Game.Joined.OnEngine
