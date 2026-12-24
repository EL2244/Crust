import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.CalmPlan
import Ml87.Glaze.Groups.Proof.Engine.Places
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.HonestValues` for keys on small groups.
/-! # The pool's program on true values -/
noncomputable section
namespace MoulinUnaided.Engine.Witness.Calm
open Moulin.Engine
variable {G : Setup} {β : Type} (val : Var → Fq) (g : Coin) (y : Party G → Fin 6 → Fq)
theorem truly_ran (F : Rounds G β) : ∀ h : Heard G,
    F.Ran h (truly val g y F h).2.2 (truly val g y F h).1 (truly val g y F h).2.1 := by
  induction F with
  | done b => exact fun h => ⟨rfl, rfl, rfl⟩
  | step toss say v k ih =>
    intro h
    have e := truly_step val g y toss say v k h
    refine ⟨g, y, v.map (fun f => f.on val + f.2), (truly val g y (k (next val g y toss say v h)) (next val g y toss say v h)).2.2,
      (List.length_map _).ge, congrArg (·.2.2) e, ?_⟩
    rw [show (truly val g y (.step toss say v k) h).1 = _ from congrArg (·.1) e,
      show (truly val g y (.step toss say v k) h).2.1 = _ from congrArg (·.2.1) e]
    exact ih _ _
end MoulinUnaided.Engine.Witness.Calm
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical Sign Fresh
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Setup Heard Results Task Var Cell)
open MoulinUnaided.Engine.Witness (All truly InRun Halts)
variable {G : Setup} {q : Request} {t : Task G}

theorem root_one : root 1 ≠ 0 := by
  have h : ∃ a : Fp, a ^ 2 = 1 ∧ 2 * a.val < Moulin.P := ⟨1, one_pow _, by rw [ZMod.val_one]; decide⟩
  rw [root, anyOf, dif_pos h]
  intro e
  have := h.choose_spec.1
  rw [show h.choose = 0 from e, zero_pow two_ne_zero] at this
  exact zero_ne_one this
/-- The product of two values lies in no cell of a square. -/
theorem apart (ok : q.Accepted) {k k' y y' a} (hk : k < q.A) (hp : Paired q.n q.w y y') (ne : y ≠ y') (hk' : k' < q.A) (ha : a ∈ signs q.n q.w) : q.square k' a ≠ q.product k y y' := fun e => by
  obtain ⟨inj, -, prod⟩ := placing ⟨0, 0, 0, 0, 0, ∅, 0, 0, 0⟩ ok
  have eq (val : Spot → Fp) : val (q.spot k' (source a)) * val (q.spot k' (source a)) = val (q.spot k y) * val (q.spot k y') := by
    rw [← (prod k hk y y' hp).2, ← e, ← (prod k' hk' _ _ (paired_self ha)).2]; rfl
  have := eq (Pi.single (q.spot k' (source a)) 1)
  simp only [Pi.single_apply, if_true, mul_one] at this
  split_ifs at this with a b
  · exact ne (inj k hk k hk _ _ hp.1 hp.2.1 (a.trans b.symm)).2
  all_goals simp at this
variable (q t) in
/-- The cells that members hold in shares. -/
def Shared (v : Var) : Prop := InRun (q.layout True G) v ∧ ∀ p c, v = .inr (p, c) → ¬ (q.layout True G).Shown t p c
section
variable (ok : q.Accepted) (cells : Fin 192 → Cell → Fp) (u : Fresh × ℕ → Fp) {k : ℕ} (hk : k < q.A)
include ok hk
theorem shared_x {y} (hy : y.Used q.n q.w) : (q.wires cells u k).x y ∈ reads (Shared q t) :=
  one_reads ⟨((placing G ok).2.1 k hk y hy).trans_eq (if_pos trivial).symm, nofun⟩
theorem shared_xx {y y'} (h : Paired q.n q.w y y') (ne : y ≠ y') : (q.wires cells u k).xx y y' ∈ reads (Shared q t) := by
  refine one_reads ⟨?_, fun p c e ⟨_, k', hk', a, ha, e'⟩ => apart ok hk h ne hk' ha (e'.symm.trans (Sum.inr.inj e).symm)⟩
  show _ < (q.layout True G).pairs.length
  rw [show (q.layout True G).pairs = q.pairs.map fun p => (.ofNat _ p.1, .ofNat _ p.2) from if_pos trivial, List.length_map]
  exact ((placing G ok).2.2 k hk y y' h).1
theorem shared_coin : (q.wires cells u k).E q.n q.far q.w ∈ reads (Shared q t) :=
  (Reads.coin (V := reads (Shared q t)) (s := max (q.n - 2) (4 + q.w.toNat)) (t' := (q.wires cells u k).t) ⟨fun _ _ => rfl, fun _ hy => shared_x ok cells u hk hy.1, fun _ _ h ne _ _ => shared_xx ok cells u hk h ne,
    fun _ _ _ _ => rfl⟩ q.far ok.2.1 le_rfl).1
end
theorem rounds_all {P : Form → Prop} (cells) (link : ∀ u lam, ∀ f ∈ q.links cells u lam, P f) : ∀ (ls : List (List (Fresh × ℕ))) u, (∀ l ∈ ls, ∀ y ∈ l, ∀ u, P (q.opened cells u y)) →
    All (G := G) P (q.rounds cells ls u)
  | [], u, _ => ⟨nofun, fun _ => ⟨nofun, fun h => ⟨link u h.v, fun _ => trivial⟩⟩⟩
  | l :: ls, u, h => ⟨fun f hf => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hf; exact h l (.head _) y hy u, fun _ => rounds_all cells link ls _ fun l' hl' => h l' (.tail _ hl')⟩
theorem rounds_runs (cells) : ∀ (ls : List (List (Fresh × ℕ))) u, MoulinUnaided.Engine.Witness.Runs (G := G) (q.rounds cells ls u) (ls.length + 3)
  | [], _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ => rfl⟩⟩⟩
  | _ :: ls, _ => ⟨Nat.succ_pos _, fun _ => rounds_runs cells ls _⟩
theorem rounds_live (cells σ g y) : ∀ (ls : List (List (Fresh × ℕ))) u (h : Heard G), (truly σ g y (q.rounds cells ls u) h).1 ≠ none
  | [], _, _ => nofun
  | _ :: ls, _, _ => rounds_live cells σ g y ls _ _
theorem plain (ok : q.Accepted) (hR : q.R ≤ 18) (ht : t.to = none) : MoulinUnaided.Engine.Witness.Plain t (q.layout True G) (q.R + 3) := by
  have run (cells g) : (q.layout True G).run cells g = q.program cells := if_pos trivial
  have clear {f : Form} (h : f ∈ reads (Shared q t)) (p c) (s : (q.layout True G).Shown t p c) : f.1 (.inr (p, c)) = 0 := h _ fun e => e.2 p c rfl s
  refine ⟨fun cells g => ?_, ⟨by omega, fun cells g => ?_⟩, fun h => absurd (by simp [Task.new, ht]) h⟩ <;> rw [run, Request.program] <;> split_ifs
  · refine rounds_all cells (fun u lam f hf => clear ?_) _ _ fun l hl y hy u => clear ?_
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
      have hk := List.mem_range.1 hk
      refine (reads _).sub_mem ((reads _).sum_mem fun p hp => (reads _).smul_mem _ (shared_coin ok _ _ ?_)) (shared_x ok _ _ hk trivial)
      have := mem_range.1 hp; unfold Request.A at hk ⊢; omega
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
      obtain ⟨m, k⟩ := y
      obtain ⟨hm, hk⟩ := List.mem_product.1 hy
      have hk := List.mem_range.1 hk
      have hm : Masks q.n q.w s m := ⟨List.mem_range.1 hs, hm⟩
      exact (reads _).sub_mem ((reading q.far _ ok.2.1 hm).1 _ (fun _ _ => rfl) (fun y hy => shared_x ok _ _ hk hy.1) fun y y' h ne _ _ => shared_xx ok _ _ hk h ne) (shared_x ok _ _ hk hm.used)
  · trivial
  · exact length_plan q ▸ rounds_runs cells q.plan 0
  · nofun
theorem ev_congr {P : Var → Prop} {f : Form} (h : f ∈ reads P) {σ σ' : Var → Fp} (e : ∀ v, P v → σ v = σ' v) : ev σ f = ev σ' f := by
  refine congrArg (· + f.2) (sum_congr rfl fun v _ => ?_)
  by_cases c : P v
  exacts [by rw [e v c], by rw [h v c, zero_mul, zero_mul]]
theorem sum_portion (hS : t.old.Nonempty) (σ : Moulin.Engine.Party G → Var → Fp) (f : Form) : ∑ j ∈ t.old, portion t j (σ j) f = ev (∑ j ∈ t.old, σ j) f := by
  simp only [portion, sum_add_distrib, ev_apply, Moulin.Engine.Form.on, Finset.sum_apply, mul_sum]
  rw [sum_comm, sum_eq_single_of_mem (t.old.min' hS) (min'_mem ..) fun j hj ne => if_neg fun h => ne (le_antisymm (h _ (min'_mem ..)) (min'_le _ _ hj)),
    if_pos fun i hi => min'_le _ _ hi]
/-- Fresh values with squares 1, and the given bits and masks. -/
theorem exists_fresh (ok : q.Accepted) (f : ℕ → Free q.n q.w) (μ : ℕ → Fp) : ∃ z : Spot → Fp, ∀ k < q.A,
    (∀ a ∈ signs q.n q.w, z (q.spot k (source a)) * z (q.spot k (source a)) = root 1 ^ 2) ∧ q.free 1 z k = f k ∧ z (q.spot k mask) = μ k := by
  let pl (p : {p : Fin q.A × Fresh // p.2.Used q.n q.w}) := q.spot p.1.1 p.1.2
  have inj : Injective pl := fun p p' e => have := (placing ⟨0, 0, 0, 0, 0, ∅, 0, 0, 0⟩ ok).1 _ p.1.1.2 _ p'.1.1.2 _ _ p.2 p'.2 e
    Subtype.ext (Prod.ext (Fin.ext this.1) this.2)
  let g (p : {p : Fin q.A × Fresh // p.2.Used q.n q.w}) : Fp := if p.1.2 = mask then μ p.1.1 else q.target 1 (f p.1.1) p.1.1 p.1.2
  refine ⟨extend pl g 0, fun k hk => ?_⟩
  have := (target_iff (r := q) (cells := 1) (k := k) (fun _ _ => root_one) (extend pl g 0) (f k)).1 fun a ha => (inj.extend_apply g 0 ⟨(⟨k, hk⟩, source a), ha⟩).trans (if_neg nofun)
  exact ⟨this.1, this.2, (inj.extend_apply g 0 ⟨(⟨k, hk⟩, mask), trivial⟩).trans (if_pos rfl)⟩
theorem mem_each {α : Type} : ∀ {n : ℕ} {p : Fin n → PMF α} {x}, x ∈ (each n p).support → ∀ i, x i ∈ (p i).support
  | 0, _, _, _ => fun i => i.elim0
  | n + 1, p, x, h => by
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact Fin.cases ha (mem_each hv)
theorem quartet_bits {L : Line} {x : Quartet} (hx : x ∈ L.quartet.support) (p : Fin 4) : ∃ f, coinOf L.chain L.far (L.comb ≠ 64) f = x.1 p := by
  obtain ⟨E, hE, h⟩ := (PMF.mem_support_bind_iff ..).1 hx
  obtain ⟨m, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  have := mem_each hE p
  rw [← drawn] at this
  obtain ⟨f, -, e⟩ := (PMF.mem_support_map_iff ..).1 this
  exact ⟨f, e.trans (by rw [(PMF.mem_support_pure_iff ..).1 h])⟩
theorem held_values (ok : q.Accepted) (hS : t.old.Nonempty) {far : ℤ} (hf : q.far = far) {cells z u lam vals} (sq : ∀ k < q.A, ∀ a ∈ signs q.n q.w, uncurry cells (q.square k a) = 1)
    (tr : q.True G cells u lam vals z) {σ : Moulin.Engine.Party G → Var → Fp} (sums : ∀ v, Shared q t v → ∑ j ∈ t.old, σ j v = (q.layout True G).exact z v) {g} (hg : g < q.G) :
    ∑ j ∈ t.old, quartetAt ((q.held cells u).map (portion t j (σ j))) g = (fun p : Fin 4 => coinOf q.n far q.w (q.free 1 z (4 * g + p)), fun p : Fin 4 => down (-z (q.spot (4 * g + p) mask))) := by
  refine ((map_sum (quartetOn (q.held cells u) g) (fun j => portion t j (σ j)) t.old).symm.trans ?_)
  have lt (p : Fin 4) : 4 * g + p < q.A := by unfold Request.A; omega
  have value {f : Form} (h : f ∈ reads (Shared q t)) : (∑ j ∈ t.old, portion t j (σ j)) f = ev ((q.layout True G).exact z) f := by
    rw [Finset.sum_apply, sum_portion hS]; exact ev_congr h fun v hv => (Finset.sum_apply ..).trans (sums v hv)
  have rt {k} (hk : k < q.A) {a} (ha : a ∈ signs q.n q.w) : q.rt cells k a = q.rt 1 k a := congrArg root (sq k hk a ha)
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · show down (List.getD _ (2 * (4 * g + p)) 0) = _
    rw [(held_getD q cells u _ (lt p)).1, value (shared_coin ok _ _ (lt p)), down_eq, coin_true hf G ok (fun k hk a ha => rt hk ha ▸ root_one) tr (lt p)]
    refine congrArg _ (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;> simp only [Request.free]
    exacts [by rw [rt (lt p) (mem_signs.2 (.inl ⟨i, rfl⟩))], by rw [rt (lt p) (mem_signs.2 (.inr ⟨i, rfl⟩))]]
  · show down (List.getD _ (2 * (4 * g + p) + 1) 0) = _
    rw [(held_getD q cells u _ (lt p)).2, value ((reads _).neg_mem (shared_x (y := mask) ok _ _ (lt p) trivial)), map_neg, ev_x]
theorem true_run (ok : q.Accepted) {cells z g y out} (sq : ∀ k < q.A, ∀ a ∈ signs q.n q.w, uncurry cells (q.square k a) = 1)
    (hz : ∀ k < q.A, ∀ a ∈ signs q.n q.w, z (q.spot k (source a)) * z (q.spot k (source a)) = root 1 ^ 2)
    (ho : (truly ((q.layout True G).exact z) g y (q.program cells) (⟨0, 0, []⟩ : Heard G)).1 = some out) : ∃ u lam vals, out.held = q.held cells u ∧ q.True G cells u lam vals z := by
  have run := MoulinUnaided.Engine.Witness.Calm.truly_ran ((q.layout True G).exact z) g y (q.program cells) ⟨0, 0, []⟩
  have true := MoulinUnaided.Engine.Witness.Calm.truly_true ((q.layout True G).exact z) g y (q.program cells) ⟨0, 0, []⟩
  rw [ho] at run
  obtain ⟨-, u, lam, vals, seen₀, -, rfl, split, opened⟩ := running q cells ok.2.1 run
  exact ⟨u, [], (List.range q.A).map fun k => ev ((q.layout True G).exact z) (q.linked cells u [] k - (q.wires cells u k).x mask), rfl,
    fun k hk a ha => by rw [Request.rt, sq k hk a ha]; exact hz k hk a ha, (opened (ev _)).1 fun y hy => true y (split ▸ List.mem_append_left _ hy),
    fun k hk => by rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]⟩
/-- **Each list of quartets is reached** by true values on which the program runs. -/
theorem pool_values {Γ : Setting} {B : Order Γ} (ok : (request B).Accepted) (hS : t.old.Nonempty) {x} (hx : x ∈ (each B.quartets fun _ => B.line.quartet).support) :
    ∃ z, ∀ (D : Moulin.Engine.Scene G) y, D.t = t → D.L = (request B).layout True G → MoulinUnaided.Engine.Witness.fresh D y = z → ¬ Halts D 0 y ∧
      ∀ out ∈ (MoulinUnaided.Engine.Witness.ran D 0 y).1, ∀ σ : Moulin.Engine.Party G → Var → Fp, (∀ v, Shared (request B) t v → ∑ j ∈ t.old, σ j v = D.L.exact z v) →
        ∀ g, ∑ j ∈ t.old, quartetAt (out.held.map (portion t j (σ j))) g = padWith 0 x g := by
  choose f hf using fun g => quartet_bits (mem_each hx g)
  obtain ⟨z, hz⟩ := exists_fresh ok (fun k => if h : k / 4 < B.quartets then f ⟨_, h⟩ (.ofNat _ k) else (0, 0)) fun k => -up ((padWith 0 x (k / 4)).2 (.ofNat _ k))
  refine ⟨z, fun D y hD hL hy => ?_⟩
  obtain ⟨s, t', L, V, c1, c2, lane⟩ := D
  obtain rfl : t = t' := hD.symm
  obtain rfl : (request B).layout True G = L := hL.symm
  generalize hc : (fun p c => if ((request B).layout True G).Shown t p c then ((request B).layout True G).exact z (.inr (p, c)) else 0) = cells
  have sq (k) (hk : k < (request B).A) (a) (ha : a ∈ signs (request B).n (request B).w) : uncurry cells ((request B).square k a) = 1 := by
    subst hc
    exact (if_pos ⟨trivial, k, hk, a, ha, rfl⟩).trans (((((placing G ok).2.2 k hk _ _ (paired_self ha)).2 z).trans ((hz k hk).1 a ha)).trans (root_sq root_one))
  obtain ⟨y', ran⟩ : ∃ y', MoulinUnaided.Engine.Witness.ran ⟨s, t, (request B).layout True G, V, c1, c2, lane⟩ 0 y =
      truly (((request B).layout True G).exact z) 0 y' ((request B).program cells) ⟨0, 0, []⟩ := by
    simp only [MoulinUnaided.Engine.Witness.ran, hy, ite_self, Moulin.Engine.program, hc]
    rw [show ((request B).layout True G).run cells 0 = (request B).program cells from if_pos trivial]
    exact ⟨_, rfl⟩
  have live : (truly (((request B).layout True G).exact z) 0 y' ((request B).program cells) (⟨0, 0, []⟩ : Heard G)).1 ≠ none := by
    rw [Request.program, if_pos fun k hk a ha => by rw [sq k hk a ha]; exact root_one]; exact rounds_live _ _ _ _ _ _ _
  refine ⟨fun h => live (by unfold Halts at h; rwa [ran] at h), fun out ho σ sums g => ?_⟩
  obtain ⟨u, lam, vals, e, tr⟩ := true_run ok sq (fun k hk => (hz k hk).1) (by rwa [ran] at ho)
  rw [e]
  by_cases hg : g < B.quartets
  swap
  · rw [padWith, dif_neg hg]
    exact sum_eq_zero fun _ _ => quartetAt_past (by simp only [Request.held, List.length_map, List.length_range, Request.A, request]; omega)
  have lt (p : Fin 4) : 4 * g + p < (request B).A := by simp only [Request.A, request]; omega
  have dv (p : Fin 4) : (4 * g + p.val) / 4 = g := by omega
  have md (p : Fin 4) : Fin.ofNat 4 (4 * g + p.val) = p := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  rw [held_values ok hS (far := B.line.far) rfl sq tr sums hg]
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_) <;> dsimp only
  · rw [(hz _ (lt p)).2.1, padWith, dif_pos hg]
    erw [dif_pos ((dv p).trans_lt hg)]
    exact (congrArg _ (congrArg₂ f (Fin.ext (dv p)) (md p))).trans (hf ⟨g, hg⟩ p)
  · rw [(hz _ (lt p)).2.2, neg_neg, down_up, dv, md]

end Glaze.Game.Joined.OnEngine
