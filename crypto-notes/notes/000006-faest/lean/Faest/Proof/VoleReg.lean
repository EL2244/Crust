import Faest.Proof.VoleT3
import Faest.Proof.AvgReg
/-! With uniform hidden streams and uniform `u_hi`, the values `(u, c, ū)` are uniform. -/
namespace Faest

/-- A map that can be translated by every element of the codomain is regular. -/
theorem Reg.of_shift {α β : Type} [Enum α] [Enum β] [Nonempty α] [Nonempty β] {f : α → β}
    (op : β → β → β) (hop : ∀ y t t', op y t = op y t' → t = t')
    (h : ∀ t, ∃ σ : α → α, (∀ a b, σ a = σ b → a = b) ∧ ∀ a, f (σ a) = op (f a) t) : Reg f := by
  intro g
  have h1 : ∀ t, avg (fun a => g (f a)) = avg fun a => g (op (f a) t) := fun t => by
    obtain ⟨σ, hi, hf⟩ := h t
    rw [← avg_inj σ hi fun a => g (f a)]; simp only [hf]
  rw [← avg_const (α := β) (avg fun a => g (f a)), avg_congr h1, avg_comm,
    avg_congr fun a => avg_inj (op (f a)) (hop _) g, avg_const]

namespace Ctx
variable {C : Ctx}

abbrev PreT (C : Ctx) := BitVec C.P.ell × Vector (BitVec C.P.ell) (C.P.tau - 1) × Vector C.K 10

def preOf (us : Nat → C.Stream) (uhi : BitVec (10 * C.P.w)) : PreT C :=
  ((us 0).setWidth _, Vector.ofFn fun i => (us 0).setWidth _ ^^^ (us (i + 1)).setWidth _,
    Vector.ofFn fun m => C.Phi (C.ulow us m) (uhi.extractLsb' (m * C.P.w) C.P.w))

def preAdd (x y : PreT C) : PreT C :=
  (x.1 ^^^ y.1, Vector.ofFn fun i => x.2.1[i] ^^^ y.2.1[i], Vector.ofFn fun m => x.2.2[m] + y.2.2[m])

theorem preAdd_inj (y t t' : PreT C) (h : preAdd y t = preAdd y t') : t = t' := by
  simp only [preAdd, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine Prod.ext ((BitVec.xor_right_inj _).1 h1) (Prod.ext ?_ ?_)
  · apply Vector.ext; intro i hi
    simpa using congrArg (·[i]) h2
  · apply Vector.ext; intro i hi
    have := congrArg (fun v => v[i].val) h3
    apply GF.ext; simpa using this

theorem ulow_xor (a b : Nat → C.Stream) (m : Nat) :
    C.ulow (fun i => a i ^^^ b i) m = C.ulow a m ^^^ C.ulow b m := by
  unfold ulow; rw [← concatBlocks_xor]; simp only [extractLsb'_xor', BitVec.toNat_xor]

theorem preOf_xor (a b : Nat → C.Stream) (x y : BitVec (10 * C.P.w)) :
    preOf (fun i => a i ^^^ b i) (x ^^^ y) = preAdd (preOf a x) (preOf b y) := by
  simp only [preOf, preAdd, Prod.mk.injEq, setWidth_xor', true_and, ulow_xor, extractLsb'_xor',
    Phi_xor, Fin.getElem_fin, Vector.getElem_ofFn, and_true]
  congr 1; funext i; ac_rfl

variable (hP : ParamsOK C.P)
include hP

theorem preOf_congr {a b : Nat → C.Stream} (h : ∀ i, i < C.P.tau → a i = b i)
    (x : BitVec (10 * C.P.w)) : preOf a x = preOf b x := by
  simp only [preOf, h 0 (Params.tau_pos hP), Prod.mk.injEq, true_and]
  constructor
  · congr 1; funext i; rw [h _ (by omega)]
  · congr 1; funext m; congr 1
    exact concatBlocks_congr hP fun i hi => by rw [h i hi]

theorem signerPre_eq_preOf {R : List (List C.Stream)} (hR : C.Shape R) (uhi : BitVec (10 * C.P.w)) :
    ((C.signerPre R uhi).u, (C.signerPre R uhi).c, (C.signerPre R uhi).ubar) =
      preOf (C.uOf R) uhi := by
  rw [signerPre_u hP hR, signerPre_c hP hR, signerPre_ubar hP hR]; rfl

omit hP in
theorem div_mod_block {d m t : Nat} (ht : t < d) : (m * d + t) / d = m ∧ (m * d + t) % d = t := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]; simp

theorem preOf_surj (hT : C.TablesOK) (t : PreT C) : ∃ s b, preOf s b = t := by
  obtain ⟨u, c, ub⟩ := t
  have hab : ∀ m : Nat, ∃ p : C.Chal × BitVec C.P.w, C.Phi p.1 p.2 = ub.getD m 0 := fun m => by
    obtain ⟨a, b, h⟩ := Phi_surj hP hT (ub.getD m 0); exact ⟨(a, b), h⟩
  obtain ⟨ab, hab⟩ := Classical.axiomOfChoice hab
  let s : Nat → C.Stream := fun i => bvOfFn _ fun r =>
    if r < C.P.ell then (u ^^^ if i = 0 then 0 else c.getD (i - 1) 0).getLsbD r
    else (ab ((r - C.P.ell) / C.P.d 0)).1.getLsbD (C.P.lo i + (r - C.P.ell) % C.P.d 0)
  have hs : ∀ i, (s i).setWidth C.P.ell = u ^^^ if i = 0 then 0 else c.getD (i - 1) 0 := fun i =>
    bv_ext fun r hr => by
      have : r < C.P.lhat := by unfold Params.lhat; omega
      simp only [s, BitVec.getLsbD_setWidth, getLsbD_bvOfFn, hr, this, decide_true, Bool.true_and,
        ite_true]
  refine ⟨s, bvOfFn _ fun r => (ab (r / C.P.w)).2.getLsbD (r % C.P.w), ?_⟩
  simp only [preOf, hs, Prod.mk.injEq]
  refine ⟨by simp, ?_, ?_⟩
  · apply Vector.ext; intro i hi
    simp [vec_getD_eq _ _ hi, ← BitVec.xor_assoc]
  · apply Vector.ext; intro m hm
    rw [Vector.getElem_ofFn, ← vec_getD_eq ub m hm 0, ← hab m]
    congr 1
    · refine chal_ext hP fun i hi => ?_
      rw [idx_ulow hP _ _ hi]
      apply Nat.eq_of_testBit_eq; intro t
      rw [← BitVec.getLsbD, BitVec.getLsbD_extractLsb', testBit_idx]
      by_cases ht : t < C.P.d i
      · have h0 := Params.d_le_d0 C.P i
        have hd := div_mod_block (m := m) (show t < C.P.d 0 by omega)
        have hm' : m * C.P.d 0 ≤ 9 * C.P.d 0 := Nat.mul_le_mul_right _ (by omega)
        have hl : C.P.ell + m * C.P.d 0 + t < C.P.lhat := by unfold Params.lhat; omega
        simp only [s, getLsbD_bvOfFn, hl, decide_true, Bool.true_and]
        rw [ite_eq_right (by omega), show C.P.ell + m * C.P.d 0 + t - C.P.ell = m * C.P.d 0 + t by omega,
          hd.1, hd.2]
      · simp [ht]
    · apply bv_ext; intro t ht
      have hd := div_mod_block (m := m) ht
      have hm' : m * C.P.w ≤ 9 * C.P.w := Nat.mul_le_mul_right _ (by omega)
      simp only [BitVec.getLsbD_extractLsb', getLsbD_bvOfFn, ht, hd.1, hd.2,
        show m * C.P.w + t < 10 * C.P.w by omega, decide_true, Bool.true_and]

/-- Uniform hidden streams and `u_hi` give uniform `(u, c, ū)`. -/
theorem reg_signerPre (hT : C.TablesOK) {R : List (List C.Stream)} (hR : C.Shape R) (δ : C.Chal) :
    Reg fun p : Vector C.Stream C.P.tau × BitVec (10 * C.P.w) =>
      let pre := C.signerPre (C.setHid R δ p.1) p.2
      (pre.u, pre.c, pre.ubar) := by
  haveI : Nonempty (Vector C.Stream C.P.tau) := ⟨Vector.replicate _ 0⟩
  haveI : Nonempty (PreT C) := ⟨preOf (fun _ => 0) 0⟩
  refine Reg.of_shift (β := PreT C) preAdd preAdd_inj fun t => ?_
  obtain ⟨s, b, rfl⟩ := preOf_surj hP hT t
  refine ⟨fun p => (Vector.ofFn fun i => p.1[i] ^^^ s i, p.2 ^^^ b), fun p q h => ?_, fun p => ?_⟩
  · simp only [Prod.mk.injEq] at h
    refine Prod.ext ?_ ((BitVec.xor_left_inj _).1 h.2)
    apply Vector.ext; intro i hi
    simpa using congrArg (·[i]) h.1
  · simp only []
    rw [signerPre_eq_preOf hP (hR.setHid _ _), signerPre_eq_preOf hP (hR.setHid _ _), ← preOf_xor]
    refine preOf_congr hP (fun i hi => ?_) _
    rw [uOf_setHid hR _ _ hi, uOf_setHid hR _ _ hi, getD_ofFn _ _ hi, vec_getD_eq _ _ hi]
    simp only [Fin.getElem_fin]
    ac_rfl

end Ctx
end Faest
