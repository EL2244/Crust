import Ml87.Glaze.Centred.Game.Proof.Engine.Run
import Ml87.Glaze.Game.Proof.Engine.Solve
import Ml87.Glaze.Common.Ladder.Proof.Convolve
-- A copy of `Glaze.Centred.Game.Proof.Engine.Values` at the constants of ML-DSA-87.
/-! # The redraw gives independent coins -/
noncomputable section
namespace Glaze.Game.OnEngine
open Common hiding Vec
open Function Classical Sign Fresh
open Moulin (Fp)
open Moulin.Engine (Cell Results Setup Heard Var Task Account prior)
open MoulinUnaided.Engine (Consistent)

theorem root_sq {c : Fp} (h : root c ≠ 0) : root c ^ 2 = c := by
  unfold root anyOf at h ⊢
  split_ifs at h ⊢ with q
  exacts [q.choose_spec.1, absurd rfl h]
theorem coinAt_congr {y y' : List Fp} {k k' : ℕ} (h : ∀ v < 23, y.getD (23 * k + v) 0 = y'.getD (23 * k' + v) 0) :
    coinAt y k = coinAt y' k' := by
  unfold coinAt
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun l => ?_) (Prod.ext (funext fun l => ?_)
    (funext fun j => funext fun l => ?_)))) <;> dsimp only <;> rw [h _ (by omega)]
/-- The bits, masks and key of an attempt. -/
abbrev Free (n : ℕ) := ((Fin n → Bool) × (Fin 7 → Bool)) × (Fin 4 → Fp) × (Fin 3 → Fp)
/-- The values that the bits, masks and key fix, and those that openings fix. -/
def Fixed (n : ℕ) (y : Fresh) : Prop := (∃ a ∈ signs n, y = source a) ∨ (∃ j < 4, y = mask (1 + j)) ∨ ∃ l < 3, y = key false l
theorem mem_signs {n : ℕ} {a : Sign} : a ∈ signs n ↔ (∃ i : Fin n, a = bit i) ∨ ∃ i : Fin 7, a = index i := by
  simp only [signs, List.mem_append, List.mem_map, List.mem_range]
  exact or_congr ⟨fun ⟨i, h, e⟩ => ⟨⟨i, h⟩, e.symm⟩, fun ⟨i, e⟩ => ⟨i, i.2, e.symm⟩⟩
    ⟨fun ⟨i, h, e⟩ => ⟨⟨i, h⟩, e.symm⟩, fun ⟨i, e⟩ => ⟨i, i.2, e.symm⟩⟩
variable (r : Request) (cells : Fin 192 → Cell → Fp)
abbrev Request.rt (k : ℕ) (a : Sign) : Fp := root (uncurry cells (r.square k a))
def Request.free (x : Spot → Fp) (k : ℕ) : Free r.n :=
  ((fun i => x (r.spot k (source (bit i))) = r.rt cells k (bit i), fun i => x (r.spot k (source (index i))) = r.rt cells k (index i)),
    fun j => x (r.spot k (mask (1 + j))), fun l => x (r.spot k (key false l)))
def Request.target (z : Free r.n) (k : ℕ) : Fresh → Fp
  | source (bit i) => if ∃ h : i < r.n, z.1.1 ⟨i, h⟩ then r.rt cells k (bit i) else -r.rt cells k (bit i)
  | source (index i) => if ∃ h : i < 7, z.1.2 ⟨i, h⟩ then r.rt cells k (index i) else -r.rt cells k (index i)
  | mask v => Moulin.Engine.nth z.2.1 (v - 1)
  | key _ l => Moulin.Engine.nth z.2.2 l
  | twin .. => 0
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
/-- The fixed values of an attempt meet their targets just if the squares are true and the free values are `z`. -/
theorem target_iff {k : ℕ} (h : ∀ a ∈ signs r.n, r.rt cells k a ≠ 0) (x : Spot → Fp) (z : Free r.n) :
    (∀ y, Fixed r.n y → x (r.spot k y) = r.target cells z k y) ↔
      (∀ a ∈ signs r.n, x (r.spot k (source a)) * x (r.spot k (source a)) = r.rt cells k a ^ 2) ∧ r.free cells x k = z := by
  have b1 (i : Fin r.n) : r.target cells z k (source (bit i)) = if z.1.1 i then r.rt cells k (bit i) else -r.rt cells k (bit i) := by
    simp [Request.target]
  have b2 (i : Fin 7) : r.target cells z k (source (index i)) = if z.1.2 i then r.rt cells k (index i) else -r.rt cells k (index i) := by
    simp [Request.target]
  have m (j : Fin 4) : r.target cells z k (mask (1 + j)) = z.2.1 j := by simp [Request.target, Moulin.Engine.nth]
  have d (l : Fin 3) : r.target cells z k (key false l) = z.2.2 l := by simp [Request.target, Moulin.Engine.nth]
  have s1 (i : Fin r.n) : bit i ∈ signs r.n := mem_signs.2 (.inl ⟨i, rfl⟩)
  have s2 (i : Fin 7) : index i ∈ signs r.n := mem_signs.2 (.inr ⟨i, rfl⟩)
  constructor
  · intro q
    have q1 (i) := (sign_iff (h _ (s1 i)) _).1 ((q _ (.inl ⟨_, s1 i, rfl⟩)).trans (b1 i))
    have q2 (i) := (sign_iff (h _ (s2 i)) _).1 ((q _ (.inl ⟨_, s2 i, rfl⟩)).trans (b2 i))
    refine ⟨fun a ha => ?_, Prod.ext (Prod.ext (funext fun i => (q1 i).2) (funext fun i => (q2 i).2))
      (Prod.ext (funext fun j => (q _ (.inr (.inl ⟨j, j.2, rfl⟩))).trans (m j)) (funext fun l => (q _ (.inr (.inr ⟨l, l.2, rfl⟩))).trans (d l)))⟩
    rcases mem_signs.1 ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [(q1 i).1, (q2 i).1]
  · rintro ⟨q, rfl⟩ y (⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩)
    · rcases mem_signs.1 ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [((sign_iff (h _ ha) _).2 ⟨q _ ha, rfl⟩).trans (b1 i).symm, ((sign_iff (h _ ha) _).2 ⟨q _ ha, rfl⟩).trans (b2 i).symm]
    exacts [(m ⟨j, hj⟩).symm, (d ⟨l, hl⟩).symm]
/-- The squares and the openings are true on `x`. -/
def Request.True (r : Request) (G : Setup) (cells : Fin 192 → Cell → Fp) (t : Fresh × ℕ → Fp) (x : Spot → Fp) : Prop :=
  (∀ k < r.A, ∀ a ∈ signs r.n, x (r.spot k (source a)) * x (r.spot k (source a)) = r.rt cells k a ^ 2) ∧
  ∀ k < r.A, ∀ s m, Masks r.n s m → t (m, k) = ev ((r.layout _root_.True G).exact x) (r.opened cells t (m, k))
/-- **Lemma U (b).** The free values of a uniform solution are uniform. -/
theorem free_unif (hP : Placing) (hM : Masking) (hR : Reading) (G : Setup) (ok : r.Accepted) (t : Fresh × ℕ → Fp)
    (h : ∀ k < r.A, ∀ a ∈ signs r.n, r.rt cells k a ≠ 0) :
    (given (Common.unif _) (r.True G cells t)).map (fun x (k : Fin r.A) => r.free cells x k) = Common.unif _ := by
  obtain ⟨inj, -, prod⟩ := hP r G ok
  obtain ⟨-, once, kind, -⟩ := hM r.n ok.2.1
  let ι := {p : Fin r.A × Fresh // (∃ s, Masks r.n s p.2) ∨ Fixed r.n p.2}
  have used (p : ι) : p.1.2.Used r.n := by
    rcases p.2 with ⟨s, q⟩ | ⟨a, q, e⟩ | ⟨j, q, e⟩ | ⟨l, q, e⟩
    · exact (kind s _ q).1
    all_goals rw [e]
    exacts [q, show 1 + j < 5 by omega, q]
  have apart {s y} (q : Masks r.n s y) : ¬ Fixed r.n y := by
    obtain ⟨-, a, b, c⟩ := kind s y q
    rintro (⟨_, -, e⟩ | ⟨j, -, e⟩ | ⟨_, -, e⟩)
    exacts [a _ e, by have := c _ e; omega, b _ e]
  let pl (p : ι) := r.spot p.1.1 p.1.2
  let rank (p : ι) : ℕ := if q : ∃ s, Masks r.n s p.1.2 then q.choose + 1 else 0
  let val (x : Spot → Fp) := ev ((r.layout _root_.True G).exact x)
  refine push_unif (Set.range pl) _ _ fun z x => ?_
  let c (p : ι) (x : Spot → Fp) : Fp := if ∃ s, Masks r.n s p.1.2 then
    val x ((r.wires cells t p.1.1).carried r.n r.far p.1.2) - t (p.1.2, p.1.1) else r.target cells (z p.1.1) p.1.1 p.1.2
  have cell (x k y) : val x ((r.wires cells t k).x y) = x (r.spot k y) := ev_one ..
  have key := solve_once pl (fun p p' e => have := inj _ p.1.1.2 _ p'.1.1.2 _ _ (used p) (used p') e
      Subtype.ext (Prod.ext (Fin.ext this.1) this.2)) rank (max (r.n - 1) 6 + 1) (fun p => by
      simp only [rank]; split_ifs with q; exacts [Nat.succ_lt_succ q.choose_spec.1, Nat.succ_pos _]) c (fun p x x' e => by
      simp only [c]; split_ifs with q
      swap; · rfl
      have early (y) (hy : Early r.n q.choose y) : x (r.spot p.1.1 y) = x' (r.spot p.1.1 y) := e _ fun j hj e' => by
        obtain ⟨-, e''⟩ := inj _ p.1.1.2 _ j.1.1.2 _ _ hy.1 (used j) e'
        simp only [rank, dif_pos q] at hj
        split_ifs at hj with q'
        · have := hy.2 q'.choose (by rw [e'']; exact q'.choose_spec); omega
        · omega
      refine congrArg (· - _) ((hR r.n r.far _ _ _ ok.2.1 q.choose_spec).1 (LinearMap.eqLocus (val x) (val x'))
        ((ev_const _).trans (ev_const _).symm) (fun y hy => (cell ..).trans ((early y hy).trans (cell ..).symm)) fun y y' hp _ hy hy' => ?_)
      refine (ev_one ..).trans (((prod _ p.1.1.2 y y' hp).2 x).trans (.trans ?_ ((ev_one ..).trans ((prod _ p.1.1.2 y y' hp).2 x')).symm))
      rw [early y hy, early y' hy']) x
  refine (existsUnique_congr fun x' => and_congr_right fun _ => ?_).1 key
  have op (k : ℕ) (m) : t (m, k) = val x' (r.opened cells t (m, k)) ↔
      x' (r.spot k m) = val x' ((r.wires cells t k).carried r.n r.far m) - t (m, k) := by
    rw [Request.opened, map_sub, cell, eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_comm]
  constructor
  · intro q
    have fix (k : Fin r.A) := (target_iff (h k k.2) x' (z k)).1 fun y hy =>
      (q ⟨(k, y), .inr hy⟩).trans (if_neg fun ⟨_, a⟩ => apart a hy)
    exact ⟨⟨fun k hk => (fix ⟨k, hk⟩).1, fun k hk s m hm => (op k m).2 ((q ⟨(⟨k, hk⟩, m), .inl ⟨s, hm⟩⟩).trans (if_pos ⟨s, hm⟩))⟩,
      funext fun k => (fix k).2⟩
  · rintro ⟨⟨a, b⟩, e⟩ ⟨⟨k, y⟩, p⟩
    by_cases q : ∃ s, Masks r.n s y
    · exact ((op k y).1 (b k k.2 _ y q.choose_spec)).trans (if_pos q).symm
    · exact ((target_iff (h k k.2) x' (z k)).2 ⟨a k k.2, congrFun e k⟩ y (p.resolve_left q)).trans (if_neg q).symm

theorem sign_val {a c : Fp} (hc : c ≠ 0) (h : a * a = c ^ 2) : c⁻¹ * a = if decide (a = c) then 1 else -1 := by
  have := (sign_iff hc (decide (a = c))).2 ⟨h, rfl⟩
  split_ifs at this ⊢ <;> rw [this] <;> simp [hc]
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ}
/-- An account that runs to outputs has an accepted request. -/
theorem account_accepted {w} {a : Account (setup Γ C R)} {u out} (hc : Consistent layout w a u out) :
    let r := Row.request (Γ.row (order a.t).row) (order a.t).size
    a.t.old.card = (Γ.row (order a.t).row).T' ∧ r.Accepted ∧ a.L = r.layout True _ ∧ a.t.to = none := by
  intro r
  have run := hc.2.1.2.2.2.2.2
  by_cases ok : a.t.old.card = (Γ.row (order a.t).row).T' ∧ r.Accepted
  · refine ⟨ok.1, ok.2, hc.1.trans (congrArg (r.layout · _) (eq_true ok)), ?_⟩
    have : 0 < (order a.t).size := ok.2.1
    revert this; generalize a.t = t
    obtain ⟨_ | _ | _⟩ := t <;> first | exact fun _ => rfl | exact fun h => absurd h (show ¬ 0 < 0 * _ by simp)
  · rw [hc.1, show (layout a.t).run a.cells a.g₀ = .done none from if_neg ok] at run
    exact nomatch run.2.1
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
theorem coinAt_outputs (f : ℕ → ℕ → Fp) {A k : ℕ} (hk : k < A) :
    coinAt ((List.range (23 * A)).map fun i => f (i / 23) (i % 23)) k = coinAt ((List.range 23).map (f k)) 0 := by
  refine coinAt_congr fun v hv => ?_
  have : 23 * k + v < 23 * A := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this, List.getElem?_range hv,
    mul_zero, zero_add, Option.map_some, show (23 * k + v) / 23 = k by omega, show (23 * k + v) % 23 = v by omega]
/-- On true values the outputs of attempt `k` are the coin of its free values. -/
theorem outputs_true (hP : Placing) (hV : Valued) {ρ : Row} {A : ℕ} (G : Setup) {cells t x} (ok : (Row.request ρ A).Accepted)
    (roots : ∀ k < A, ∀ a ∈ signs ρ.chain, (Row.request ρ A).rt cells k a ≠ 0) (tr : (Row.request ρ A).True G cells t x) {k} (hk : k < A) :
    let r := Row.request ρ A
    coinAt (((List.range (23 * A)).map fun i => (r.wires cells t (i / 23)).output r.n r.far (i % 23)).map (ev ((r.layout True G).exact x))) k =
      coinOf ρ (r.free cells x k) := by
  intro r
  obtain ⟨-, -, prod⟩ := hP r G ok
  rw [List.map_map]
  refine (coinAt_outputs (fun k v => ev ((r.layout True G).exact x) ((r.wires cells t k).output r.n r.far v)) hk).trans
    (hV ρ (r.wires cells t k) (ev ((r.layout True G).exact x)) (r.free cells x k) ok.2.1 (ev_const _) (fun y y' hp => ?_) (tr.2 k hk)
    (fun i => ?_) (fun i => ?_) (fun _ => ev_x ..) fun _ => ev_x ..)
  · rw [ev_xx, ev_x, ev_x, (prod k hk y y' hp).2]
  all_goals rw [ev_sign]
  · exact sign_val (roots k hk _ (mem_signs.2 (.inl ⟨i, rfl⟩))) (tr.1 k hk _ (mem_signs.2 (.inl ⟨i, rfl⟩)))
  · exact sign_val (roots k hk _ (mem_signs.2 (.inr ⟨i, rfl⟩))) (tr.1 k hk _ (mem_signs.2 (.inr ⟨i, rfl⟩)))
theorem agrees_iff (hP : Placing) (hM : Masking) {G : Setup} {a : Account G} {r : Request} (ok : r.Accepted) (hL : a.L = r.layout True G)
    (hto : a.t.to = none) (roots : ∀ k < r.A, ∀ s ∈ signs r.n, r.rt a.cells k s ≠ 0) {t}
    (seen : ∀ e : Form → Fp, (∀ y ∈ a.seen, y.2 = e y.1) ↔ ∀ k < r.A, ∀ s m, Masks r.n s m → t (m, k) = e (r.opened a.cells t (m, k)))
    (u u') : a.Agrees u u' ↔ r.True G a.cells t u'.1 := by
  obtain ⟨-, -, prod⟩ := hP r G ok
  obtain ⟨-, -, -, sq, -⟩ := hM r.n ok.2.1
  simp only [Account.Agrees, hto, hL, Option.not_mem_none, IsEmpty.forall_iff, forall_const, and_true]
  refine and_congr ⟨fun q k hk s hs => ?_, ?_⟩ (seen (ev _))
  · rw [root_sq (roots k hk s hs)]
    exact ((prod k hk _ _ (sq s hs)).2 _).symm.trans (q _ _ ⟨trivial, k, hk, s, hs, rfl⟩).symm
  · rintro q p c ⟨-, k, hk, s, hs, e⟩
    rw [e, show r.square k s = r.product k _ _ from rfl, (prod k hk _ _ (sq s hs)).2, q k hk s hs, root_sq (roots k hk s hs), ← e]; rfl
theorem redraw_law (hP : Placing) (hM : Masking) (hR : Reading) {G : Setup} {r : Request} (ok : r.Accepted) {cells t}
    (roots : ∀ k < r.A, ∀ s ∈ signs r.n, r.rt cells k s ≠ 0) {β : Type} (F : (Spot → Fp) → β) (H : (Fin r.A → Free r.n) → β) {x₀}
    (h₀ : r.True G cells t x₀) (h : ∀ x, r.True G cells t x → F x = H fun k => r.free cells x k) :
    (given prior fun u => r.True G cells t u.1).map (fun u => F u.1) = (Common.unif _).map H := by
  have some : (Common.unif _).toOuterMeasure {x | r.True G cells t x} ≠ 0 :=
    event_ne_zero_iff.2 ⟨x₀, h₀, PMF.mem_support_uniformOfFintype _⟩
  rw [← free_unif hP hM hR G ok t roots, PMF.map_comp, show (fun u : Moulin.Engine.Secrets => F u.1) = F ∘ Prod.fst from rfl, ← PMF.map_comp,
    given_map, prior_fst]
  exact map_support fun x hx => h x (given_passes some hx)
theorem values (hP : Placing) (hM : Masking) (hR : Reading) (hV : Valued) (hD : Drawn) : Values := fun Γ C R w a u out hc => by
  obtain ⟨-, ok, hL, hto⟩ := account_accepted hc
  have run := hc.2.1.2.2.2.2.2
  rw [hL, show (Request.layout _ True _).run a.cells a.g₀ = Request.program _ a.cells from if_pos trivial] at run
  obtain ⟨roots, t, ho, seen⟩ := running hM hR _ _ _ _ _ _ _ ok.2.1 run
  have agrees := agrees_iff hP hM ok hL hto roots seen u
  rw [funext fun u' => propext (agrees u'), ← hD, Ladder.each_map _ _ fun _ => coinOf (Γ.row (order a.t).row), Ladder.each_unif, ho, hL]
  exact redraw_law hP hM hR ok roots (fun x (k : Fin (order a.t).size) => coinAt (List.map (ev (Moulin.Engine.Layout.exact _ x)) _) k) _
    ((agrees u).1 hc.2.2.2.2.1) fun x hx => funext fun k => outputs_true hP hV _ ok roots hx k.2

end Glaze.Game.OnEngine
