import Extraction.HashLinearClosure
import MainLines.SlotSoundness
/-! The checks of the node on an encoded body are hash-linear, with one form on bits and one vector
for each slot. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.NodeRounds
open Sys
variable {B K' K J I A1 A2 T2 E σ Q : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K]
  [Algebra B K'] [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K] [Fintype J]
  [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E] [Fintype σ] [Fintype Q]
  (S : Sys F2 B K J I A1 A2 T2 E σ Q)
variable (K') in
/-- Where the messages stand among the symbols V: an element of K or K' is a fixed combination of symbols. -/
structure Enc (V : Type) where
  y : Fin S.cb → E → V → K
  g : Fin (S.k + S.r) → V → K'
  P1 : Fin S.cb → Fin ((S.d + 1) * (Fintype.card A1 - 1) + 1) → V → K
  P' : Fin S.cb → Fin (Fintype.card A1 - 1 + 1) → V → K
  P2 : Fin S.cb → Fin ((S.d + 1) * (Fintype.card A2 - 1) + 1) → V → K
  Jp : Fin S.cb → Fin (2 * S.m - 2 + 1) → V → K
  v : Fin S.cb → Fin S.k → V → K
  g' : Fin (S.k - 1 + S.w + 1) → V
  col : Q → I → V
/-- What Check reads from a record. -/
structure Coins (K' : Type) [Field K'] where
  ψ : I → K'[X]
  ρ2 : (σ → K) × (A1 → K) × (T2 → K)
  ρ3 : K × K
  ξ2 : K
  ρ5 : S.Th × K × K
  ρ6 : ∀ q, S.St q
  (ω nv : Fin S.cb → K)
/-- Σ_v a_v ς_v -/
noncomputable def rd {V R : Type} [Fintype V] [Field R] [Algebra B R] (s : V → B) : (V → R) →ₗ[R] R where
  toFun a := ∑ v, a v * algebraMap B R (s v)
  map_add' _ _ := by simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum, RingHom.id_apply]
variable {S} {V : Type} [Fintype V] (e : Enc K' S V) (ρ : Coins S K')
/-- The six checks for slot c on the messages read from the symbols s. -/
def Enc.Acc (s : V → B) (f : I → S.Dom → B) (c : Fin S.cb) : Prop :=
  S.Accept c (fun x => rd s (e.y c x)) (ρ.nv c) f ρ.ψ (vp fun n => rd s (e.g n)) ρ.ρ2 (vp fun n => rd s (e.P1 c n))
    (vp fun n => rd s (e.P' c n)) (ρ.ω c) ρ.ρ3 (vp fun n => rd s (e.P2 c n)) ρ.ξ2 (fun c n => rd s (e.v c n))
    (vp fun n => rd s (e.Jp c n)) ρ.ρ5 (vp fun n => s (e.g' n)) ρ.ρ6
noncomputable def pw {n : ℕ} (t : Fin n → V → K) (x : K) : V → K := ∑ j : Fin n, x ^ (j : ℕ) • t j
theorem rd_pw {n : ℕ} (s : V → B) (t : Fin n → V → K) (x : K) : rd s (pw t x) = (vp fun j => rd s (t j)).eval x := by
  simp only [pw, map_sum, map_smul, smul_eq_mul, vp, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, mul_comm]
theorem rd_one [DecidableEq V] (s : V → B) (v : V) : rd s (Pi.single v (1 : K)) = algebraMap B K (s v) := by simp [rd, Pi.single_apply]
/-- The weights on symbols and the constant of each check. -/
noncomputable def Enc.lin : (Fin S.cb × Fin 5) ⊕ Unit ⊕ (Q × Bool) → (V → K) × K
  | .inl (c, 0) => (∑ a, pw (e.P1 c) (S.p1 a) - ∑ x, S.la ρ.ρ2.1 x • e.y c x, 0)
  | .inl (c, 1) => (∑ a, ρ.ρ2.2.1 a • pw (e.P' c) (S.p1 a), -ρ.ω c)
  | .inl (c, 2) => (∑ b, pw (e.P2 c) (S.p2 b) - (pw (e.P1 c) ρ.ρ3.1 + ρ.ρ3.2 • pw (e.P' c) ρ.ρ3.1), 0)
  | .inl (c, 3) => (e.Jp c ⟨S.m - 1, by omega⟩ + ∑ n, (S.U2 c ρ.ρ2.1 ρ.ρ3.1 ρ.ξ2 n + ρ.ρ3.2 * S.U' c ρ.ρ2.2.2 ρ.ξ2 n) • e.v c n -
      pw (e.P2 c) ρ.ξ2, 0)
  | .inl (c, 4) => (pw (e.Jp c) ρ.ρ5.2.2, 0)
  | .inr (.inl _) => (-∑ c : Fin S.cb, ρ.ρ5.2.1 ^ (c : ℕ) • pw (e.v c) ρ.ρ5.1, 0)
  | .inr (.inr (q, false)) => (pw (fun n v => algebraMap K' K (e.g n v)) (algebraMap B K (ρ.ρ6 q).1) -
      ∑ i, algebraMap K' K ((ρ.ψ i).eval (algebraMap B K' (ρ.ρ6 q).1)) • Pi.single (e.col q i) 1, 0)
  | .inr (.inr (q, true)) => (pw (fun n => Pi.single (e.g' n) 1) (algebraMap B K (ρ.ρ6 q).1) -
      ∑ i, algebraMap B K ((S.ψh ρ.ρ3.1 ρ.ξ2 ρ.ρ5.2.1 ρ.ρ5.1 i).eval (ρ.ρ6 q).1.1) • Pi.single (e.col q i) 1, 0)
/-- The one form on bits, for the fifth check, and the gate weights, for the fourth. -/
noncomputable def Enc.γ (v : V) (j : J) : K :=
  ∑ n, (Pi.single (e.g' n) (ρ.ρ5.1.1 ^ (n : ℕ) * algebraMap F2 K (S.tr (S.β j))) : V → K) v
noncomputable def gw (x : (Fin S.cb × Fin 5) ⊕ Unit ⊕ (Q × Bool)) (c : Fin S.cb) (j : Fin S.m) : K :=
  if x = .inl (c, 4) then -(ρ.nv c * ρ.ρ5.2.2 ^ (j : ℕ)) else 0
/-- The six checks are hash-linear. -/
theorem Enc.linear (ok : S.OK) (cb : 0 < S.cb) (s : V → B) (f : I → S.Dom → B) (hf : ∀ q i, f i (ρ.ρ6 q) = s (e.col q i)) :
    (∀ c, e.Acc ρ s f c) ↔ ∀ x, rd s (e.lin ρ x).1 + (e.lin ρ x).2 +
      (if x = .inr (.inl ()) then 1 else 0) * ∑ v, ∑ j, e.γ ρ v j * algebraMap F2 K (S.β.coord j (s v)) +
      ∑ c, ∑ j, gw ρ x c j * MvPolynomial.eval (fun n => rd s (e.v c n)) (S.gate j) = 0 := by
  have k1 := ok.k1
  have e5 : ∑ v, ∑ j, e.γ ρ v j * algebraMap F2 K (S.β.coord j (s v)) = aeval ρ.ρ5.1.1 (AllButCoins.cf S.tr (vp fun n => s (e.g' n))) := by
    have : ∀ (n : ℕ) b, AllButCoins.cf S.tr (C b * X ^ n) = C (∑ j, S.tr (S.β j) * S.β.coord j b) * X ^ n := fun n b => by
      ext i; rw [AllButCoins.cf_coeff, coeff_C_mul_X_pow, coeff_C_mul_X_pow]; split_ifs
      · conv_lhs => rw [← S.β.sum_repr b, map_sum]
        exact sum_congr rfl fun j _ => (map_smul _ _ _).trans (mul_comm _ _)
      · simp
    simp only [γ, vp, map_sum, this, map_mul, aeval_C, map_pow, aeval_X, sum_mul]
    refine (sum_comm.trans (sum_congr rfl fun j _ => sum_comm.trans (sum_congr rfl fun n _ => ?_))).trans sum_comm
    simp only [Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]; ring
  have e6 : ∀ q, S.Fit f ρ.ψ (vp fun n => rd s (e.g n)) (ρ.ρ6 q) ↔ rd s (e.lin ρ (.inr (.inr (q, false)))).1 = 0 := fun q => by
    simp only [lin, map_sub, map_sum, map_smul, rd_one, pw, smul_eq_mul, sub_eq_zero]
    rw [Fit, ← (algebraMap K' K).injective.eq_iff]
    simp [vp, eval_finset_sum, rd, hf, ← IsScalarTower.algebraMap_apply, mul_comm]
  have e7 : ∀ q, (vp fun n => s (e.g' n)).eval (ρ.ρ6 q).1.1 = ∑ i, (S.ψh ρ.ρ3.1 ρ.ξ2 ρ.ρ5.2.1 ρ.ρ5.1 i).eval (ρ.ρ6 q).1.1 *
      f i (ρ.ρ6 q) ↔ rd s (e.lin ρ (.inr (.inr (q, true)))).1 = 0 := fun q => by
    simp only [lin, map_sub, map_sum, map_smul, rd_one, pw, smul_eq_mul, sub_eq_zero]
    rw [← (algebraMap B K).injective.eq_iff]
    simp only [vp, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, hf, map_sum, map_mul, map_pow,
      mul_comm (algebraMap B K (s (e.g' _)))]
  have e4 : ∀ c, ∑ c', ∑ j, gw ρ (.inl (c, 4)) c' j * MvPolynomial.eval (fun n => rd s (e.v c' n)) (S.gate j) =
      -(ρ.nv c * (S.Sh fun n => rd s (e.v c n)).eval ρ.ρ5.2.2) := fun c => by
    rw [sum_eq_single c (fun c' _ n => by simp [gw, n.symm]) (by simp)]
    simp only [gw, if_true, Sh, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have e3 : ∀ c, (vp fun n => rd s (e.Jp c n)).coeff (S.m - 1) = rd s (e.Jp c ⟨S.m - 1, by omega⟩) := fun c => by
    rw [vp, finset_sum_coeff, sum_eq_single ⟨S.m - 1, by omega⟩ (fun j _ n => by
      rw [coeff_C_mul_X_pow, if_neg fun z => n (Fin.ext z.symm)]) (by simp), coeff_C_mul_X_pow, if_pos rfl]
  have ev : ∀ c, ∑ n, rd s (e.v c n) * ρ.ρ5.1.1 ^ (n : ℕ) = (vp fun n => rd s (e.v c n)).eval ρ.ρ5.1.1 := fun c => by
    simp [vp, eval_finset_sum]
  simp only [Sum.forall, Prod.forall, Fin.forall_fin_succ, Bool.forall_bool, forall_const, Fin.reduceSucc, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, e4, e5]
  simp only [gw, reduceCtorEq, if_false, if_true, zero_mul, one_mul, sum_const_zero, add_zero, Sum.inl.injEq, Prod.mk.injEq,
    Fin.reduceEq, and_false, Sum.inr.injEq, show ∀ q b, (e.lin ρ (.inr (.inr (q, b)))).2 = 0 by rintro q (_ | _) <;> rfl,
    ← e6, ← e7]
  simp only [lin, map_sub, map_add, map_sum, map_smul, map_neg, rd_pw, smul_eq_mul, add_zero, sub_eq_zero, add_neg_eq_zero,
    neg_add_eq_zero, ← e3, ← ev]
  exact ⟨fun h => ⟨fun c => ⟨(h c).c1.1, (h c).c1.2, (h c).c2, (h c).c3, (h c).c4⟩, fun _ => (h ⟨0, cb⟩).c5.symm, (h ⟨0, cb⟩).c6⟩,
    fun ⟨a, b, d⟩ c => ⟨degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ((vp_deg _).trans_lt (by omega))), vp_deg _, vp_deg _,
      vp_deg _, vp_deg _, vp_deg _, ⟨(a c).1, (a c).2.1⟩, (a c).2.2.1, (a c).2.2.2.1, (a c).2.2.2.2, (b ()).symm, d⟩⟩

variable {Rt Cp H Ca Tc Tt : Type} [Fintype Rt] [Fintype Cp] [Fintype H] [Fintype Ca] [Fintype Tc] [Fintype Tt]
/-- The shape of Check: the six checks, symbols that are constants Tc (tags, padding, digests), and ties Tt between two
symbols (path steps). One form on bits, one vector a slot. -/
noncomputable def shape (S : Sys F2 B K J I A1 A2 T2 E σ Q) (Tc Tt : Type) (prev : Ca → Option Ca) (x0 : Ca) :
    Shape S Ca Unit (Fin S.cb) (((Fin S.cb × Fin 5) ⊕ Unit ⊕ (Q × Bool)) ⊕ Tc ⊕ Tt) :=
  ⟨prev, x0, fun x _ => if x = .inl (.inr (.inl ())) then 1 else 0, 0⟩
variable (e : Enc K' S (Ca × Bool × Rt)) (cst : Tc → (Ca × Bool × Rt) × B) (tie : Tt → (Ca × Bool × Rt) × Ca × Bool × Rt)
noncomputable def Enc.coef : Coef S Rt H Ca Unit (Fin S.cb) (((Fin S.cb × Fin 5) ⊕ Unit ⊕ (Q × Bool)) ⊕ Tc ⊕ Tt) where
  ca := Sum.elim (fun x => ((e.lin ρ x).1, 0, (e.lin ρ x).2)) (Sum.elim
    (fun t => (Pi.single (cst t).1 1, 0, -algebraMap B K (cst t).2)) fun t => (Pi.single (tie t).1 1 - Pi.single (tie t).2 1, 0, 0))
  γ _ := e.γ ρ
  va c n := (e.v c n, 0, 0)
  g := Sum.elim (gw ρ) 0
/-- The checks of the node on an encoded body are hash-linear, with one form on bits and one vector for each slot. -/
theorem Enc.check (ok : S.OK) (cb : 0 < S.cb) (p : St B K Rt Cp → St B K Rt Cp) (hw : H → Rt → K) (prev x0 bl st sel)
    (f : I → S.Dom → B) (hf : ∀ q i, f i (ρ.ρ6 q) = sym p bl st (e.col q i)) :
    Test p hw (shape S Tc Tt prev x0) (e.coef ρ cst tie) bl st sel 0 ↔ (∀ c, e.Acc ρ (sym p bl st) f c) ∧
      (∀ t, sym p bl st (cst t).1 = (cst t).2) ∧ ∀ t, sym p bl st (tie t).1 = sym p bl st (tie t).2 := by
  have a : ∀ u c, aff p hw bl st sel (u, 0, c) = rd (sym p bl st) u + c := fun u c => by simp [aff, rd]
  have v : ∀ c, vec p hw (shape S Tc Tt prev x0) (e.coef ρ cst tie) bl st sel c = fun n => rd (sym p bl st) (e.v c n) :=
    fun c => funext fun n => by simp [vec, shape, coef, a]
  rw [e.linear ρ ok cb _ f hf, Test, Sum.forall, Sum.forall (α := Tc)]
  simp only [v]
  simp only [shape, coef, bits, a, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, Sum.inl.injEq, Pi.zero_apply, reduceCtorEq,
    if_false, zero_mul, sum_const_zero, add_zero, map_sub, rd_one, add_neg_eq_zero, sub_eq_zero,
    (algebraMap B K).injective.eq_iff]
end TapeTheorems.NodeRounds
