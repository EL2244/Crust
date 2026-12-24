import Sylvanite.Proof.Math.Privacy.Blind

/-!
# What the server sees of one Blind attempt is a function of the shifted noise

With r* = r + P_r β, e* = e₀ + P_u β and w* = w + K β, the ciphertext depends only on
(w*, r*, e*), and the projected vectors are a function of (w*, r*, e*) plus a linear image of β.
-/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators
open Matrix Params

variable (P : Params)

/-- Rows of ξ = (r, e, β, L β, e'). -/
abbrev Row := Fin P.n ⊕ Fin P.n ⊕ P.Col ⊕ P.Col ⊕ (Fin P.e × Fin P.m)

/-- The noise (w, r, e₀). -/
abbrev Noise := Vec P (Fin P.m) × Vec P (Fin P.n) × Vec P (Fin P.n)

variable {P}

/-- The coefficients of the first projected vector ξ, modulo q. -/
noncomputable def xiQ (K : P.FullKey) (h : Fin P.e → P.F) (ct : P.Ct) (w : P.ClWit)
    (x : Idx P (Row P)) : ZMod P.q :=
  Neg.coeff (Sum.elim (w.r x.1) (Sum.elim (w.e K ct x.1) (Sum.elim (w.β x.1)
    (Sum.elim (fun c => (P.L : P.Rq) * w.β x.1 c) (w.e' h x.1)))) x.2.1) x.2.2

/-- The coefficients of the second projected vector ŵ, modulo q. -/
noncomputable def whQ (K : P.FullKey) (ct : P.Ct) (w : P.ClWit) (x : Idx P (Fin P.m)) : ZMod P.q :=
  Neg.coeff (w.wh K ct x.1 x.2.1) x.2.2

/-- R s + y modulo q. -/
def projQ {J X : Type} [Fintype X] (R : Matrix J X ℤ) (s : X → ZMod P.q) (y : J → ℤ) :
    J → ZMod P.q := R.map (↑) *ᵥ s + fun j => (y j : ZMod P.q)

theorem projQ_cast {J X : Type} [Fintype X] (R : Matrix J X ℤ) (s : X → ℤ) (y : J → ℤ) :
    projQ (P := P) R (fun x => (s x : ZMod P.q)) y = fun j => (((R *ᵥ s + y) j : ℤ) : ZMod P.q) := by
  funext j; simp [projQ, mulVec, dotProduct]

/-- A ring matrix applied to each ciphertext's vector. -/
noncomputable def mulM {ι κ : Type} [Fintype ι] (M : Matrix κ ι P.Rz) : Vec P ι →+ Vec P κ :=
  AddMonoidHom.mk' (fun a g => M *ᵥ a g) fun a b => by funext g; simp [mulVec_add]

@[simp] theorem mulM_apply {ι κ : Type} [Fintype ι] (M : Matrix κ ι P.Rz) (a : Vec P ι) (g) :
    mulM M a g = M *ᵥ a g := rfl

variable (w : P.PkWit) (K : P.FullKey) (h : Fin P.e → P.F)

/-- β ↦ (K β, P_r β, P_u β). -/
noncomputable def shiftN : TagB P →+ Noise P :=
  ((mulM w.K).prod ((mulM w.Pr).prod (mulM w.Pu))).comp (blocks h)

/-- The part of ξ that depends on β: (-P_r β, -P_u β, β, L β, e'). -/
noncomputable def xiB : TagB P →+ Vec P (Row P) :=
  AddMonoidHom.mk' (fun x g => Sum.elim (-(w.Pr *ᵥ blocks h x g)) (Sum.elim (-(w.Pu *ᵥ blocks h x g))
    (Sum.elim (blocks h x g) (Sum.elim (fun c => (P.L : P.Rz) * blocks h x g c) (x.2 g)))))
    fun a b => by
      funext g i
      rw [map_add]
      generalize blocks h a = a'; generalize blocks h b = b'
      rcases i with i | i | i | i | i <;> simp [mulVec_add, mul_add, add_comm]

/-- The part of ŵ that depends on β: -K β. -/
noncomputable def whB : TagB P →+ Vec P (Fin P.m) := (mulM (-w.K)).comp (blocks h)

/-- The ciphertext, from the shifted noise. -/
noncomputable def ctN (v : Noise P) : P.Ct := encrypt K v.2.1 v.2.2 0 v.1

/-- The part of ξ that is a function of the shifted noise. -/
noncomputable def xiN (v : Noise P) : Vec P (Row P) := fun g =>
  Sum.elim (v.2.1 g)
    (Sum.elim (fun a => Neg.lift (((ctN K v).u g - K.Aᵀ *ᵥ (P.red ∘ v.2.1 g)) a)) 0)

/-- The part of ŵ that is a function of the shifted noise. -/
noncomputable def whN (v : Noise P) : Vec P (Fin P.m) := fun g i =>
  Neg.lift ((P.tq • ((ctN K v).v g - K.Bᵀ *ᵥ (P.red ∘ v.2.1 g))) i)

theorem red_mulVec {ι κ : Type} [Fintype ι] (M : Matrix κ ι P.Rz) (a : ι → P.Rz) :
    P.red ∘ (M *ᵥ a) = M.map P.red *ᵥ (P.red ∘ a) := funext fun i => RingHom.map_mulVec _ _ _ i

theorem red_add {ι : Type} (a b : ι → P.Rz) : P.red ∘ (a + b) = P.red ∘ a + P.red ∘ b := by
  funext i; simp

theorem map_K : w.K.map P.red = w.diag.map P.red + P.tq • w.Pv.map P.red := by
  ext i j : 1; simp [PkWit.K, tq]

variable {w K}

theorem tq_smul_V (hE : w.Encrypts K) :
    P.tq • K.V = P.tq • (K.Bᵀ * w.Pr.map P.red) + w.K.map P.red := by
  rw [hE.2, map_K, smul_add, smul_add, smul_smul, P.tq_mul_tinv, one_smul]; abel

theorem V_eq (hE : w.Encrypts K) :
    K.V = K.Bᵀ * w.Pr.map P.red + P.tinv • w.K.map P.red := by
  rw [hE.2, map_K, smul_add, smul_smul, mul_comm P.tinv, P.tq_mul_tinv, one_smul]; abel

theorem encrypt_eq (hE : w.Encrypts K) (ν : Noise P) (x : TagB P) :
    encrypt K ν.2.1 ν.2.2 (blocks h x) ν.1 = ctN K (ν + shiftN w h x) := by
  have z : ∀ g, P.red ∘ (0 : Vec P P.Col) g = 0 := fun g => by funext i; simp
  ext1 <;> funext g a
  · simp only [ctN, encrypt, shiftN, hE.1, z, AddMonoidHom.comp_apply, AddMonoidHom.prod_apply,
      Prod.snd_add, Prod.fst_add]
    refine congrArg _ (congrFun ?_ _)
    simp only [Pi.add_apply _ _ g, mulM_apply, red_add, red_mulVec, add_mulVec, mulVec_add,
      ← mulVec_mulVec, mulVec_zero]
    abel
  · simp only [ctN, encrypt, shiftN, V_eq hE, z, AddMonoidHom.comp_apply, AddMonoidHom.prod_apply,
      Prod.snd_add, Prod.fst_add]
    refine congrArg _ (congrFun ?_ _)
    simp only [Pi.add_apply _ _ g, mulM_apply, red_add, red_mulVec, add_mulVec, mulVec_add,
      ← mulVec_mulVec, mulVec_zero, smul_mulVec, smul_add]
    abel

/-- The witness that Blind commits to. -/
noncomputable def witOf (r : Vec P (Fin P.n)) (β : Vec P P.Col) : P.ClWit :=
  ⟨fun g a => P.red (r g a), fun g a => P.red (β g a)⟩

theorem coeff_red (a : P.Rz) (i) : Neg.coeff (P.red a) i = (Neg.coeff a i : ℤ) :=
  Neg.coeff_map _ a i

theorem xiQ_eq (hE : w.Encrypts K) (ν : Noise P) (x : TagB P) :
    xiQ K h (ctN K (ν + shiftN w h x)) (witOf ν.2.1 (blocks h x)) = fun y =>
      (((coeffs P _ (xiN K (ν + shiftN w h x)) + coeffs P _ (xiB w h x)) y : ℤ) : ZMod P.q) := by
  funext ⟨g, i, k⟩
  rw [← map_add, coeffs_apply, ← coeff_red, xiQ]
  refine congrArg (Neg.coeff · k) ?_
  rcases i with i | i | i | i | i
  · simp [witOf, xiN, xiB, shiftN]
  · have := congrFun (red_mulVec w.Pu (blocks h x g)) i
    simp only [Function.comp] at this
    simp only [xiN, xiB, Sum.elim_inr, Sum.elim_inl, Pi.add_apply, AddMonoidHom.mk'_apply, map_add,
      Neg.cast_lift, Pi.neg_apply, map_neg, this, ClWit.e, hE.1]
    simp only [shiftN, AddMonoidHom.comp_apply, AddMonoidHom.prod_apply, Prod.snd_add,
      Prod.fst_add, Pi.add_apply _ _ g, mulM_apply, red_add, red_mulVec, add_mulVec, mulVec_add,
      ← mulVec_mulVec, witOf, Pi.sub_apply, Pi.add_apply]
    simp only [Function.comp_def]
    abel
  · simp [witOf, xiN, xiB]
  · simp [witOf, xiN, xiB]
  · obtain ⟨b, c⟩ := i
    have := P.tq_mul_tinv
    simp only [tq] at this
    simp [witOf, xiN, xiB, ClWit.e', hz]
    rw [← mul_assoc, mul_comm P.tinv, this, one_mul]

theorem whQ_eq (hE : w.Encrypts K) (ν : Noise P) (x : TagB P) :
    whQ K (ctN K (ν + shiftN w h x)) (witOf ν.2.1 (blocks h x)) = fun y =>
      (((coeffs P _ (whN K (ν + shiftN w h x)) + coeffs P _ (whB w h x)) y : ℤ) : ZMod P.q) := by
  funext ⟨g, i, k⟩
  rw [← map_add, coeffs_apply, ← coeff_red, whQ]
  refine congrArg (Neg.coeff · k) ?_
  have := congrFun (red_mulVec w.K (blocks h x g)) i
  simp only [Function.comp] at this
  simp only [whN, whB, Pi.add_apply, map_add, Neg.cast_lift, AddMonoidHom.comp_apply, mulM_apply,
    neg_mulVec, Pi.neg_apply, map_neg, this, ClWit.wh, smul_sub, ← smul_mulVec, tq_smul_V hE]
  simp only [shiftN, AddMonoidHom.comp_apply, AddMonoidHom.prod_apply, Prod.snd_add,
    Prod.fst_add, Pi.add_apply _ _ g, mulM_apply, red_add, red_mulVec, add_mulVec, mulVec_add,
    smul_mulVec, ← mulVec_mulVec, witOf, Pi.sub_apply, Pi.add_apply]
  simp only [Function.comp_def]
  abel

/-- The slots of K β are the tag's key times the slots of block 0. -/
theorem slots_shiftN (x : TagB P) :
    P.slots (shiftN w h x).1 = fun j => P.tagKey w.key h * P.slots x.1 j := by
  have e : (shiftN w h x).1 = (∑ b, fun g i => P.incl (w.kt b) * blocks h x g (b, i)) +
      fun g i => P.tz * (w.Pv *ᵥ blocks h x g) i := by
    funext g i
    simp [shiftN, PkWit.K, PkWit.diag, Finset.sum_apply, mulVec,
      dotProduct, Fintype.sum_prod_type, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [e, slots_add', slots_tz, add_zero]
  refine (map_sum (slotsHom P) _ _).trans ?_
  funext j
  have := fun b => congrFun (congrFun (full_π_blocks h x) b) j
  simp only [full, slotsB_apply] at this
  simp only [slotsHom, AddMonoidHom.mk'_apply, Finset.sum_apply, P.slots_incl_mul, this, tagKey,
    dotProduct, Finset.sum_mul, PkWit.key]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Sylvanite.Privacy
