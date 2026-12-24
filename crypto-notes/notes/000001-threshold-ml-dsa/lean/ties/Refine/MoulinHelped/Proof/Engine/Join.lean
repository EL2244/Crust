import Refine.MoulinHelped.Core.Proof.Field.WeighSpec
import Refine.MoulinHelped.Proof.Engine.Relations
import Refine.MoulinHelped.Proof.Fold.Base
open Refine.Moulin Moulin MoulinMajority.Check
/-! # All relations as one claim -/
noncomputable section
namespace Refine.Helped.Eng
open Classical Finset MoulinHelped Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority

/-- The claims l as one, where claim j, from 0, weighs w r^j. -/
def joined (a : MoulinHelped.Affine → Fp) (w r : Kp) (l : List OpenedRelation) : MClaim :=
  let p := l.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·)
  ⟨fun n => p[n]?.elim 0 fun z => a z.2.1 • (w * r ^ z.1), fun n => p[n]?.elim 0 fun z => algebraMap Fp Kp (a z.2.2),
    (l.zipIdx.map fun y => (y.1.2 - a y.1.1.2) • (w * r ^ y.2)).sum⟩
theorem joined_self (a : MoulinHelped.Affine → Fp) (r : Kp) (l : List OpenedRelation) : joined a r r l = combined a r l := by
  simp only [joined, combined, pow_succ']
/-- A first weight w r scales the left entries and the claimed value by w. -/
theorem joined_scaled (a : MoulinHelped.Affine → Fp) (w r : Kp) (l : List OpenedRelation) : joined a (w * r) r l =
    ⟨fun n => w * (combined a r l).x n, (combined a r l).y, w * (combined a r l).z⟩ := by
  simp only [joined, combined, InnerProduct.mk.injEq, true_and]
  refine ⟨funext fun n => ?_, ?_⟩
  · cases (l.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·))[n]? <;> simp [pow_succ', mul_assoc]
  · rw [← List.sum_map_mul_left]; simp [pow_succ', mul_assoc]

theorem relOf_cons (c : ℕ) (ps : List ℕ) (n : ℕ) : relOf (c :: ps) n = if n < c then 0 else 1 + relOf ps (n - c) := by
  simp only [relOf, List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, List.take_succ_cons, List.sum_cons,
    List.take_zero, List.sum_nil, add_zero]
  by_cases h : n < c
  · rw [if_pos h, if_neg (by simpa using h), List.length_map, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro j _ e
    have e' : c + (ps.take (j + 1)).sum ≤ n := of_decide_eq_true e
    omega
  · rw [if_neg h, if_pos (by simpa using h), List.length_cons, List.length_map, add_comm]
    congr 2
    exact List.filter_congr fun j _ =>
      decide_eq_decide.2 (show c + (ps.take (j + 1)).sum ≤ n ↔ _ by omega)
theorem numbered {α β : Type} (g : α → List β) : ∀ (l : List α) (s n : ℕ),
    ((l.zipIdx s).flatMap fun y => (g y.1).map (y.2, ·))[n]? = (l.flatMap g)[n]?.map (s + relOf (l.map fun x => (g x).length) n, ·)
  | [], _, _ => by simp
  | x :: l, s, n => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons, List.map_cons, relOf_cons]
    by_cases h : n < (g x).length
    · rw [List.getElem?_append_left (by simpa using h), List.getElem?_append_left h, if_pos h]; simp
    · rw [List.getElem?_append_right (by simpa using h), List.getElem?_append_right (by omega), if_neg h, List.length_map, numbered g l,
        add_assoc]
theorem sum_numbered (w r : Kp) : ∀ (v : List Fp) (s : ℕ),
    ((v.zipIdx s).map fun y => y.1 • (w * r ^ y.2)).sum = w * r ^ s * ∑ k ∈ range v.length, v.getD k 0 • r ^ k
  | [], _ => by simp
  | x :: v, s => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, sum_numbered w r v, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_succ, pow_zero, mul_add, mul_sum, mul_smul_comm, mul_one]
    rw [add_comm]; congr 1
    exact sum_congr rfl fun k _ => by congr 1; ring

/-- Once all relations have opened, join gives them as one claim. -/
theorem join_spec {r : relations.Relations} {pts : Bool → ℕ → Fp} {seen sent} (h : RelationsIs r pts seen [] sent)
    {first ratio : extension.Ext field.Fp 8#usize} {w ρ : Kp} (hw : KIs first w) (hρ : KIs ratio ρ) :
    relations.Relations.join r first ratio ⦃ c => ClaimIs c w ρ (joined (· pts) w ρ seen) ∧
      c.x.val.length = (seen.map (·.1.1.length)).sum ∧
      c.y.val.length = (seen.map (·.1.1.length)).sum ∧ c.x = r.x ∧ c.y = r.y ⦄ := by
  have hx := h.x; have hy := h.y; have hr := h.rest; have hp := h.products; have room := h.room
  simp only [pairsOf, List.flatMap_nil, List.append_nil, List.map_nil] at hx hy hr hp room
  have lx := hx.length; have ly := hy.length
  rw [List.length_map] at lx ly
  have ls : (seen.flatMap (·.1.1)).length = (seen.map (·.1.1.length)).sum := List.length_flatMap
  obtain ⟨v, hv⟩ : ∃ v, v = seen.map fun s => s.2 - s.1.2 pts := ⟨_, rfl⟩
  have ez : (joined (· pts) w ρ seen).z = w * ∑ k ∈ range v.length, v.getD k 0 • ρ ^ k := by
    have := sum_numbered w ρ v 0
    rw [pow_zero, mul_one] at this
    rw [← this, hv, List.zipIdx_map, List.map_map]; rfl
  rw [← hv] at hr
  unfold relations.Relations.join
  simp only [secret_deref, secret_new, bind_tc_ok]
  step as ⟨b, eb⟩
  refine spec_bind (Pₘ := fun x : U64 => FpOk x ∧ fpOf x = v.getD 0 0) ?_ fun head hh => ?_
  · split
    · rename_i e
      have : v = [] := List.eq_nil_of_length_eq_zero (by rw [← hr.length, show r.rest.val = [] from List.isEmpty_iff.1 (eb ▸ e)]; rfl)
      rw [this]; exact (spec_ok _).2 ⟨by unfold field.Fp.ZERO FpOk; decide, by unfold field.Fp.ZERO; rfl⟩
    · rename_i e
      have pos : 0 < r.rest.val.length := List.length_pos_iff.2 fun z => e (by rw [eb]; exact List.isEmpty_iff.2 z)
      step as ⟨x, ex⟩
      have := hr.get 0 pos
      rw [ex]; exact ⟨this.1, this.2.trans (List.getD_eq_getElem _ _ (hr.length ▸ pos)).symm⟩
  step as ⟨b1, eb1⟩
  refine spec_bind (Pₘ := fun i : Usize => i.val ≤ r.rest.val.length ∧
    r.rest.val.drop i.val = r.rest.val.tail) ?_ fun i ⟨hi, ei⟩ => ?_
  · split
    · rename_i e
      have : r.rest.val = [] := List.isEmpty_iff.1 (eb1 ▸ e)
      exact (spec_ok _).2 ⟨by simp, by rw [this]; rfl⟩
    · rename_i e
      have pos : 0 < r.rest.val.length := List.length_pos_iff.2 fun z => e (by rw [eb1]; exact List.isEmpty_iff.2 z)
      exact (spec_ok _).2 ⟨pos, List.drop_one⟩
  step as ⟨tail, et, _⟩
  refine spec_bind (k_of head hh.1) fun e he => ?_
  step as ⟨s, es⟩
  have es' : s.val = [] := List.eq_nil_of_length_eq_zero (by rw [es]; simp)
  have gt : ∀ x ∈ tail.val, FpOk x := fun x hx => hr.1 x (List.mem_of_mem_drop (et ▸ hx))
  refine spec_bind (weigh_spec fpLaws kLaws (by decide) (by decide) ratio tail s (k_iff.1 hρ).1 gt (by simp [es'])) fun e1 h1 => ?_
  have h1' : KIs e1 (weighed ρ v.tail) := k_iff.2 ⟨h1.1, by
    rw [h1.2, (k_iff.1 hρ).2, es', List.append_nil, ← hr.2, ← List.map_tail, et, ei]; rfl⟩
  refine spec_bind (k_add he h1') fun e2 h2 => spec_bind (k_mul hw h2) fun e3 h3 => (spec_ok _).2 ⟨?_, lx.trans ls, ly.trans ls, rfl, rfl⟩
  have at' (p : ℕ) := numbered (fun s : OpenedRelation => s.1.1) seen 0 p
  refine ⟨hw, hρ, hx.1, hy.1, by rw [hp, lx, ls], by rw [lx, ly], by simp [lx, ly], fun k hk => absurd hk (by simp), fun p hp' => ?_,
    fun p hp' => ?_, fun p hp' => ?_, ⟨e3, rfl, ?_⟩, by rw [ly]; omega⟩
  · have lt : p < (seen.flatMap (·.1.1)).length := lx ▸ hp'
    simp only [joined, at' p, List.getElem?_eq_getElem lt, Option.map_some, Option.elim_some, zero_add, hp, (hx.get p hp').2, List.getElem_map]
  · have lt : p < (seen.flatMap (·.1.1)).length := ly ▸ hp'
    simp only [joined, at' p, List.getElem?_eq_getElem lt, Option.map_some, Option.elim_some, (hy.get p hp').2, List.getElem_map]
  · have ge : (seen.flatMap (·.1.1)).length ≤ p := ly ▸ hp'
    simp only [joined, at' p, List.getElem?_eq_none ge, Option.map_none, Option.elim_none, and_self]
  · rw [ez]; convert h3 using 2
    rw [hh.2, weighed]
    cases v with
    | nil => simp
    | cons x v => rw [List.length_cons, sum_range_succ', add_comm, Algebra.algebraMap_eq_smul_one, pow_zero]; rfl
/-- The same with the first weight r: the claim of the check. -/
theorem join_self {r : relations.Relations} {pts : Bool → ℕ → Fp} {seen : List OpenedRelation} (h : RelationsIs r pts seen [] false)
    {e : extension.Ext field.Fp 8#usize} {ρ : Kp} (he : KIs e ρ) :
    relations.Relations.join r e e ⦃ c => ClaimIs c ρ ρ (combined (fun x : MoulinHelped.Affine => x pts) ρ seen) ∧ c.y = r.y ⦄ :=
  spec_mono (join_spec h he he) fun _ ⟨h, _, _, _, hy⟩ => ⟨joined_self _ ρ seen ▸ h, hy⟩
/-- The count of relations. -/
theorem len_spec {r : relations.Relations} {pts : Bool → ℕ → Fp} {seen wait cur sent} (h : Writing r pts seen wait cur sent) :
    relations.Relations.len r ⦃ n => n.val = seen.length + wait.length ⦄ := by
  have := congrArg List.length h.products
  exact (spec_ok _).2 (by simpa using this)
/-- The count of entries before the zeros. -/
theorem entries_spec (c : relations.Claim) : relations.Claim.entries c ⦃ n => n.val = c.y.val.length ⦄ := by
  unfold relations.Claim.entries
  simp only [secret_deref, bind_tc_ok]
  exact (spec_ok _).2 (by simp)
/-- The claim with no entry. -/
theorem empty_spec : relations.Claim.empty ⦃ c => ClaimIs c 0 0 ⟨0, 0, 0⟩ ∧ c.y.val.length = 0 ⦄ := by
  unfold relations.Claim.empty
  refine spec_bind default_spec fun r hr => spec_bind k_zero fun e he => spec_bind k_zero fun e1 he1 => ?_
  refine spec_mono (join_spec (hr 0) he he1) fun c ⟨h, _, hy, _⟩ => ⟨?_, hy⟩
  have e : joined (fun x => x 0) 0 0 [] = ⟨0, 0, 0⟩ := by simp only [joined]; congr
  exact e ▸ h
/-- One more entry in both vectors. -/
theorem push_spec {c : relations.Claim} {w r : Kp} {M : MClaim} (h : ClaimIs c w r M) {x : extension.Ext field.Fp 8#usize} {u : Kp}
    (hx : KIs x u) (y : U64) (hy : FpOk y) (room : c.y.val.length + 1 < 2 ^ 32) :
    relations.Claim.push c x y ⦃ c' => let n := c.y.val.length
      ClaimIs c' w r ⟨Function.update M.x n u, Function.update M.y n (algebraMap Fp Kp (fpOf y)), M.z⟩ ∧
      c'.y.val.length = n + 1 ∧ c'.x = c.x ⦄ := by
  have le := h.le; have tl := h.tail
  unfold relations.Claim.push
  refine spec_bind (push_secret _ c.tail x (by scalar_tac)) fun t et => spec_bind (push_secret _ c.y y (by scalar_tac)) fun s es => ?_
  change t.val = _ at et; change s.val = _ at es
  have ls : s.val.length = c.y.val.length + 1 := by rw [es]; simp
  have lt : t.val.length = c.tail.val.length + 1 := by rw [et]; simp
  refine (spec_ok _).2 ⟨⟨h.first, h.ratio, h.xs, fun z hz => ?_, h.products, by dsimp only; omega, by dsimp only; omega, fun k hk => ?_,
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, h.z, by dsimp only; omega⟩, ls, rfl⟩
  · rcases List.mem_append.1 (es ▸ hz) with a | a
    exacts [h.ys z a, List.mem_singleton.1 a ▸ hy]
  · dsimp only at hk ⊢
    by_cases e : k < c.tail.val.length
    · rw [Function.update_of_ne (by omega)]; simp only [et, List.getElem_append_left e]; exact h.tailIs k e
    · rw [show c.x.val.length + k = c.y.val.length by omega, Function.update_self]
      simp only [et, List.getElem_append_right (Nat.le_of_not_lt e), List.getElem_singleton]; exact hx
  · dsimp only at hp ⊢
    rw [Function.update_of_ne (by omega)]; exact h.x p hp
  · dsimp only at hp ⊢
    by_cases e : p < c.y.val.length
    · rw [Function.update_of_ne (by omega)]; simp only [es, List.getElem_append_left e]; exact h.y p e
    · rw [show Function.update M.y c.y.val.length (algebraMap Fp Kp (fpOf y)) p = algebraMap Fp Kp (fpOf y) by
        rw [show p = c.y.val.length by omega, Function.update_self]]
      simp only [es, List.getElem_append_right (Nat.le_of_not_lt e), List.getElem_singleton]
  · dsimp only at hp ⊢
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h.past p (by omega)
/-- The matrix by which readers step from one relation to the next. -/
theorem step_spec {c : relations.Claim} {w r : Kp} {M : MClaim} (h : ClaimIs c w r M) :
    relations.Claim.step c ⦃ m => Ext.MatrixIs fpLaws (7 : Fp) m r ⦄ := Ext.matrix_spec _ _ Ext.names_p (by decide) h.ratio
end Refine.Helped.Eng
