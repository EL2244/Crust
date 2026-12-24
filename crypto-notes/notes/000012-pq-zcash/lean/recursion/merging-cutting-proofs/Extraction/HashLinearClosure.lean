import Extraction.HashLinearTest
/-! Proof that a hash-linear test becomes the equations of a slot. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.NodeRounds
variable {B K J I A1 A2 T2 E σ Q : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K]
  [IsScalarTower F2 B K] [Fintype B] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E]
  {S : Sys F2 B K J I A1 A2 T2 E σ Q} {Rt Cp H Rr Ep : Type} [Fintype Rt] [Fintype Cp] [Fintype H] [Fintype Rr] [Fintype Ep]
  {Ca Bf Ve Cn : Type} [Fintype Ca] [Fintype Bf] [Fintype Ve] [Fintype Cn] {p : St B K Rt Cp → St B K Rt Cp}
  {hw : H → Rt → K} (sh : Shape S Ca Bf Ve Cn) (cf : Coef S Rt H Ca Bf Ve Cn)
/-- If prev is acyclic, the blocks have exactly one run: the sponge. -/
theorem runs_unique (rk : Ca → ℕ) (hr : ∀ x x', sh.prev x = some x' → rk x' < rk x) (bl : Ca → Rt → B) :
    ∃! st, Runs p sh bl st := by
  have inj : ∀ bl st st', Runs p sh bl st → Runs p sh bl st' → st = st' := fun bl st st' a b => funext fun x => by
    induction' e : rk x using Nat.strong_induction_on with n ih generalizing x
    rw [a x, b x]
    cases hx : sh.prev x with
    | none => rfl
    | some x' => rw [Option.elim_some, Option.elim_some, ih _ (e ▸ hr x x' hx) x' rfl]
  let it : ℕ → Ca → St B K Rt Cp := fun n => Nat.rec 0 (fun _ s x => (bl x, 0) + (sh.prev x).elim 0 fun x' => p (s x')) n
  have st : ∀ n x m, rk x < n → n ≤ m → it m x = it n x := fun n => by
    induction n with
    | zero => intro x m h; omega
    | succ n ih =>
      intro x m h hm
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      change _ + (sh.prev x).elim 0 (fun x' => p (it m x')) = _ + (sh.prev x).elim 0 fun x' => p (it n x')
      cases hx : sh.prev x with
      | none => rfl
      | some x' => rw [Option.elim_some, Option.elim_some, ih x' m (by have := hr x x' hx; omega) (by omega)]
  have r : Runs p sh bl (it (univ.sup rk + 1)) := fun x =>
    (st _ x (univ.sup rk + 2) (Nat.lt_succ_of_le (le_sup (mem_univ x))) (by omega)).symm
  exact ⟨_, r, fun _ r' => inj _ _ _ r' r⟩

namespace Fits
variable {h : Holds S p hw Rr Ep} {c : Fin S.cb} {JK Sp : Type} [Fintype JK] [Fintype Sp] (L : Fits Ca Bf Ve Cn h c JK Sp)
  (W : S.Rows)
noncomputable def z (x : Ca) := h.inp (W (L.pr (.inl (x, h.r0))))
noncomputable def bl (x : Ca) : Rt → B := (L.z W x).1.1 - (sh.prev x).elim 0 fun x' => (p (L.z W x').1).1
def Calls : Prop := ∀ x e, ∑ r, S.form (h.gp e r) (h.upw e r) (up (W (L.pr (.inl (x, r))))) = 0
noncomputable def Y (y : Bf × Fin (Module.finrank F2 B)) : K :=
  ∑ j, L.βK j * up (W (L.pr (.inr (.inr (L.sp (y, j)).1)))) (L.sp (y, j)).2
noncomputable def wide (w : Ve) (n : Fin S.k) : K := ∑ j, L.βK j * up (W (L.pr (.inr (.inl (w, j))))) n
variable (hco : S.co c = L.co)
include hco
theorem cells : (∀ x, S.cell W c (L.pc (.inl x)).1 (L.pc (.inl x)).2 = up (W (L.pr (.inl x)))) ∧
    (∀ w, S.cell W c (L.pc (.inr (.inl w))).1 (L.pc (.inr (.inl w))).2 = L.wide W w) ∧
    ∀ s, S.cell W c (L.pc (.inr (.inr s))).1 (L.pc (.inr (.inr s))).2 = up (W (L.pr (.inr (.inr s)))) := by
  refine ⟨fun x => ?_, fun w => ?_, fun s => ?_⟩ <;> funext n <;>
    simp only [Sys.cell, hco, co, Prod.mk.eta, L.pc.injective.extend_apply, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply, sum_mul]
  · simp [Pi.single_apply, up]
  · rw [sum_comm]; simp [Pi.single_apply, up, wide]
  · simp [Pi.single_apply, up]
theorem parse_word : L.parse sh (S.word W c) = (L.bl sh W, fun x => (L.z W x).2) := by
  have : ∀ x, L.rd x (S.word W c (L.pc (.inl (x, h.r0))).1) = L.z W x := fun x =>
    L.rd_eq x (S.cell W c _) _ ((L.cells W hco).1 _)
  simp only [parse, this]; rfl
/-- All steps are equivalences. -/
theorem eqs_iff (ok : S.OK) (tr : S.tr = Algebra.trace F2 B) (hU : S.U c = L.U sh) (y : Cn → K) :
    let st := fun x => (L.z W x).1; let sel := fun x => (L.z W x).2
    S.Eqs W c (L.Γ sh cf) (L.rhs y) ↔ L.Calls W ∧ Runs p sh (L.bl sh W) st ∧
      (∀ y, aff p hw (L.bl sh W) st sel (Ya cf y) = L.Y W y) ∧ (∀ w, vec p hw sh cf (L.bl sh W) st sel w = L.wide W w) ∧
      Test p hw sh cf (L.bl sh W) st sel y := by
  intro st sel
  obtain ⟨c1, c2, c3⟩ := L.cells W hco
  set lG := lin fun z j => MvPolynomial.eval (S.cell W c z.1 z.2) (S.gate j) with hG
  set lU := lin fun z => S.cell W c z.1 z.2 with hU'
  have fm : ∀ (G : A1 × A2 → Fin S.m → K) (U : A1 × A2 → Fin S.k → K),
      ∑ a, ∑ b, S.form (G (a, b)) (U (a, b)) (S.cell W c a b) = lG G + lU U := fun G U => by
    simp only [hG, hU', lin, Sys.form, sum_add_distrib, Fintype.sum_prod_type, LinearMap.coe_mk, AddHom.coe_mk]
  have ex : ∀ {q : Type} (pe : q ↪ E) G U r, (∀ e, lG (Function.extend pe G 0 e) + lU (Function.extend pe U 0 e) =
      Function.extend pe r 0 e) ↔ ∀ e, lG (G e) + lU (U e) = r e := fun pe G U r => ⟨fun a e => by
    simpa only [pe.injective.extend_apply] using a (pe e), fun a e => by
    by_cases m : ∃ x, pe x = e
    · obtain ⟨x, rfl⟩ := m; simpa only [pe.injective.extend_apply] using a x
    · simp only [Function.extend_apply' _ _ _ m, Pi.zero_apply, map_zero, add_zero]⟩
  simp only [Sys.Eqs, hU, Γ, U, rhs, fm, ex, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall]
  refine (and_congr_left' (forall₂_congr fun x e => ?_)).trans (and_congr_right fun cl => ?_)
  · simp only [map_sum, map_smul, hG, hU', lin_at, c1, smul_eq_mul, Sys.form, sum_add_distrib, Pi.zero_apply]
  have s := fun x => h.sound _ (cl x)
  have o : ∀ x v, lG (L.out x v) = (p (st x)).get v := fun x v => by rw [out, hG, lin_at, c1]; exact ((s x).1 v).2
  have d : ∀ x v, lG (L.dif sh x v) = (st x - (sh.prev x).elim 0 fun x' => p (st x')).get v := fun x v => by
    rw [dif, map_sub, hG, lin_at, c1, ← hG, ((s x).1 v).1]
    cases sh.prev x <;> cases v <;> simp [o, St.get, st, z]
  have a : ∀ a, lG (L.gA sh a) = aff p hw (L.bl sh W) st sel a := fun a => by
    simp only [gA, map_add, map_sum, map_smul, smul_eq_mul, apply_ite lG, o, d, aff]
    simp only [hG, lin_at, c1, (s _).2, h.one_eq, map_one, mul_one]
    refine congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun v _ => congrArg _ ?_) rfl) rfl
    unfold sym bl; split_ifs
    · rfl
    · cases sh.prev v.1 <;> rfl
  have u : ∀ y i, lU (L.uY y i) = L.Y W y ^ 2 ^ i := fun y i => by
    obtain ⟨f, hf, hb⟩ := frob (K := K) i
    simp only [uY, map_sum, map_smul, smul_eq_mul, hU', lin_at, c3, Y, ← hf, map_mul, up, hb]
  refine and_congr (forall_congr' fun x => ?_) ((and_congr_left' (forall₂_congr fun φ i => ?_)).trans
    (and_congr_right fun hY => ?_))
  · simp only [d, Pi.zero_apply, map_zero, add_zero, St.get, Sum.elim_inr, Prod.ext_iff, bl, funext_iff (f := (st x).2)]
    cases sh.prev x <;> simp [st, sub_eq_zero]
  · rw [a, map_neg, u, pow_zero, pow_one, Pi.zero_apply, add_neg_eq_zero]
  have b : ∀ v, lU (L.uB v) = ∑ φ, v φ * bits p cf (L.bl sh W) st φ := fun v => by
    simp only [uB, map_sum, map_smul, smul_eq_mul, u, ← hY, bits_eq cf ok tr]
  refine (and_congr_left' (forall_congr' fun w => ?_)).trans (and_congr_right fun hv => forall_congr' fun e => ?_)
  · simp only [a, map_sub, b, funext_iff, vec, Pi.zero_apply, ← add_sub_assoc, sub_eq_zero]
    simp only [hU', lin_at, c2]
  · simp only [map_add, a, b, map_sum, map_smul, smul_eq_mul, hv]
    simp only [hG, lin_at, c2, add_right_comm]
omit W in
/-- A hash-linear test becomes the equations of a slot. The rows outside L.pr are free, so slots with disjoint rows are solved together. -/
theorem closure (ok : S.OK) (tr : S.tr = Algebra.trace F2 B) (hU : S.U c = L.U sh) (y : Cn → K) :
    (∀ W, S.Eqs W c (L.Γ sh cf) (L.rhs y) → let z := L.parse sh (S.word W c)
      ∃ st, Runs p sh z.1 st ∧ Test p hw sh cf z.1 st z.2 y) ∧
    ∀ bl st sel, Runs p sh bl st → Test p hw sh cf bl st sel y → ∃ W0 : _ → Fin S.k → F2, ∀ W, (∀ x, W (L.pr x) = W0 x) →
      S.Eqs W c (L.Γ sh cf) (L.rhs y) ∧ L.parse sh (S.word W c) = (bl, sel) := by
  refine ⟨fun W e => ?_, fun bl st sel r t => ?_⟩
  · obtain ⟨-, r, -, -, t⟩ := (L.eqs_iff sh cf W hco ok tr hU y).mp e
    rw [L.parse_word sh W hco]; exact ⟨_, r, t⟩
  choose w w1 w2 using fun x => h.complete (st x, sel x)
  refine ⟨Sum.elim (fun x => w x.1 x.2) (Sum.elim (fun x n => L.βK.repr (vec p hw sh cf bl st sel x.1 n) x.2) fun s n =>
    Function.extend L.sp (fun x => L.βK.repr (aff p hw bl st sel (Ya cf x.1)) x.2) 0 (s, n)), fun W hW => ?_⟩
  have hz : ∀ x, L.z W x = (st x, sel x) := fun x => by rw [z, hW]; exact w2 x
  have hb : L.bl sh W = bl := funext fun x => by
    simp only [Fits.bl, hz]; rw [r x]; cases sh.prev x <;> simp
  have sm : ∀ v : K, v = ∑ j, L.βK j * algebraMap F2 K (L.βK.repr v j) := fun v =>
    (L.βK.sum_repr v).symm.trans (sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm])
  refine ⟨(L.eqs_iff sh cf W hco ok tr hU y).mpr ?_, by simp only [L.parse_word sh W hco, hb, hz]⟩
  simp only [hb, hz]
  refine ⟨fun x e => by simpa only [hW, Sum.elim_inl] using w1 x e, r, fun y => ?_, fun v => funext fun n => ?_, t⟩
  · simpa only [Y, hW, up, Sum.elim_inr, Prod.mk.eta, L.sp.injective.extend_apply] using sm _
  · simpa only [wide, hW, up, Sum.elim_inr, Sum.elim_inl] using sm _
end Fits
end TapeTheorems.NodeRounds
