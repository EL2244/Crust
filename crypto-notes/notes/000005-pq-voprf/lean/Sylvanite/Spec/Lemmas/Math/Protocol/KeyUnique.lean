import Sylvanite.Spec.Lemmas.Math.Protocol.Correct
import Sylvanite.Spec.Math.Privacy.Ideal
/-!
Uniqueness of the key: under `K2` and `KeyNoWrap`, every short witness that encrypts an honest public key carries its
key.
-/
open Matrix
namespace Sylvanite
open _root_.Sylvanite.Neg
namespace Params
variable {P : Params}

/-- The entry of `t (Eᵀ P_r - Sᵀ P_u) + K` for a witness, where `K = k~ I + t P_v`. -/
noncomputable def keyPhase (c : P.KeyCoins) (w : P.PkWit) (i : Fin P.m) (j : P.Col) : P.Rz :=
  P.tz * (∑ a, c.E a i * w.Pr a j - ∑ a, c.S a i * w.Pu a j + w.Pv i j) + w.diag i j

theorem keyPhase_wit (c : P.KeyCoins) (i j) : keyPhase c c.wit i j = c.G' i j := by
  simp [keyPhase, KeyCoins.G', PkWit.K, KeyCoins.wit, mul_apply]; ring

theorem red_keyPhase {c : P.KeyCoins} {A : P.MatA} {w : P.PkWit} (h : w.Encrypts ⟨c.pub A, A⟩)
    (i j) : P.red (keyPhase c w i j)
      = (P.tq • ((c.pub A).V - (c.S.map P.red)ᵀ * (c.pub A).U)) i j := by
  obtain ⟨hU, hV⟩ := h
  dsimp only at hU hV
  have hB : (c.pub A).B = A * c.S.map P.red + c.E.map P.red := rfl
  have ht : P.tq • P.tinv • w.diag.map P.red = w.diag.map P.red := by
    rw [smul_smul, tq_mul_tinv, one_smul]
  have e : P.tq • ((c.pub A).V - (c.S.map P.red)ᵀ * (c.pub A).U) =
      P.tq • ((c.E.map P.red)ᵀ * w.Pr.map P.red - (c.S.map P.red)ᵀ * w.Pu.map P.red
        + w.Pv.map P.red) + w.diag.map P.red := by
    rw [hU, hV, hB]
    simp only [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      smul_add, smul_sub, ht]
    abel
  rw [e]
  simp [keyPhase, tq, mul_apply, map_sum, mul_add]

/-- The numeric condition; `F` bounds the squared norm of the whole witness. -/
def KeyNoWrap (P : Params) (t2 F : ℤ) : Prop :=
  4 * ((P.CL : ℤ) ^ 2 + (P.L : ℤ) ^ 2 * (t2 + 2)) * (F + (P.CL : ℤ) ^ 2) < (P.L : ℤ) ^ 2 * (P.q : ℤ) ^ 2

theorem key_unique [Nonempty (Fin P.m)] {c : P.KeyCoins} (hK : c.K2) {A : P.MatA} {w : P.PkWit}
    (h : w.Encrypts ⟨c.pub A, A⟩) {F : ℤ}
    (hF : ∑ i, ∑ j, nsq (w.Pr i j) + ∑ i, ∑ j, nsq (w.Pu i j) + ∑ i, ∑ j, nsq (w.Pv i j)
      + ∑ b, nsq (w.kt b) ≤ F) (hN : P.KeyNoWrap (nsq P.t) F) : w.key = c.k := by
  funext b
  obtain ⟨i⟩ := ‹Nonempty (Fin P.m)›
  have hd : ∀ v : P.PkWit, v.diag i (b, i) = P.incl (v.kt b) := fun v => by simp [PkWit.diag]
  have hq : P.red (keyPhase c w i (b, i) - c.G' i (b, i)) = 0 := by
    rw [map_sub, ← keyPhase_wit, red_keyPhase h,
      red_keyPhase (c := c) (A := A) (w := c.wit) ⟨rfl, rfl⟩, sub_self]
  have h0 := lift_eq hq fun k => by
    let u : (Fin P.n ⊕ Fin P.n) ⊕ Fin 3 → P.Rz :=
      Sum.elim (Sum.elim (fun a => P.tz * c.E a i) fun a => -(P.tz * c.S a i)) ![P.tz, 1, -1]
    let v : (Fin P.n ⊕ Fin P.n) ⊕ Fin 3 → P.Rz :=
      Sum.elim (Sum.elim (fun a => w.Pr a (b, i)) fun a => w.Pu a (b, i))
        ![w.Pv i (b, i), P.incl (w.kt b), c.G' i (b, i)]
    have cs := coeff_sum_mul_sq_le u v k
    have e1 : ∑ j, u j * v j = keyPhase c w i (b, i) - c.G' i (b, i) := by
      simp [u, v, keyPhase, hd, Fintype.sum_sum_type, Fin.sum_univ_three, mul_add, mul_sub,
        Finset.mul_sum, mul_assoc]
      ring
    rw [e1] at cs
    have k2 := hK i
    have g0 := nsqV_nonneg (c.G' i)
    have g1 := nsq_le_nsqV (c.G' i) (b, i)
    have e0 := nsqV_nonneg fun a => P.tz * c.E a i
    have s0 := nsqV_nonneg fun a => P.tz * c.S a i
    have hu : (P.L : ℤ) ^ 2 * nsqV u ≤ (P.CL : ℤ) ^ 2 + (P.L : ℤ) ^ 2 * (nsq P.t + 2) := by
      have : nsqV u = nsqV (fun a => P.tz * c.E a i) + nsqV (fun a => P.tz * c.S a i)
          + (nsq P.t + 2) := by
        simp [u, nsqV, Fintype.sum_sum_type, Fin.sum_univ_three, P.nsq_tz, add_assoc]
      rw [this]; linarith
    have hv : nsqV v ≤ F + (P.CL : ℤ) ^ 2 := by
      have row : ∀ {ι : Type} [Fintype ι] (M : Matrix ι P.Col P.Rz),
          ∑ a, nsq (M a (b, i)) ≤ ∑ a, ∑ j, nsq (M a j) := fun M =>
        Finset.sum_le_sum fun a _ => nsq_le_nsqV (M a) _
      have a1 := row w.Pr
      have a2 := row w.Pu
      have a3 := (nsq_le_nsqV (fun a => w.Pv a (b, i)) i).trans (row w.Pv)
      have a4 : nsq (w.kt b) ≤ ∑ b, nsq (w.kt b) := nsq_le_nsqV w.kt b
      have a5 : nsq (P.incl (w.kt b)) = nsq (w.kt b) := nsq_incl _ _
      have a6 : 0 ≤ (P.L : ℤ) ^ 2 * (nsqV (fun a => P.tz * c.E a i)
        + nsqV fun a => P.tz * c.S a i) := by positivity
      simp only [v, nsqV, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three,
        cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons] at *
      linarith
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, sq_abs]
    refine lt_of_mul_lt_mul_left (a := (P.L : ℤ) ^ 2) (lt_of_le_of_lt ?_ hN) (by positivity)
    have := mul_le_mul hu hv (nsqV_nonneg _) (le_trans (by have := nsqV_nonneg u; positivity) hu)
    have := mul_le_mul_of_nonneg_left cs (sq_nonneg (P.L : ℤ))
    nlinarith
  have h1 := sub_eq_zero.1 (h0.symm.trans lift_zero)
  rw [← keyPhase_wit, keyPhase, keyPhase, hd, hd] at h1
  have hs : 0 < P.s := Nat.pos_of_ne_zero fun e => NeZero.ne P.N (by rw [P.hN, e, zero_mul])
  have one : piSlot (P := P) ⟨0, hs⟩ (ofSlots P.hN fun _ => 1) = 1 := by
    simp [piSlot, slot_ofSlots]
  have h2 := congrArg (fun x => piSlot ⟨0, hs⟩ (x * ofSlots P.hN fun _ => 1)) h1
  simp only [add_mul, mul_assoc, map_add, piSlot_tz_mul, piSlot_incl_mul, one, zero_add,
    mul_one] at h2
  exact h2.trans (congrFun (wit_key c) b)

theorem key_unique_K1s [Nonempty (Fin P.m)] {c : P.KeyCoins} (hK : c.K2) {A : P.MatA}
    {w : P.PkWit} (h : w.Encrypts ⟨c.pub A, A⟩) {F0 F1 F2 : ℕ} {σ₁ σv : ℝ}
    (hw : Privacy.K1s F0 F1 F2 σ₁ σv w) (hN : P.KeyNoWrap (nsq P.t) (F0 + F1 + F2 : ℕ)) :
    w.key = c.k := by
  refine key_unique hK h ?_ hN
  have := add_le_add (add_le_add hw.1 hw.2.1) hw.2.2.1
  exact_mod_cast this

end Params

end Sylvanite
