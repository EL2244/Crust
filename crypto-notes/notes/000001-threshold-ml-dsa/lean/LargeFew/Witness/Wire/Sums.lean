import LargeFew.Proof.Wire.Fresh.Ends

/-! # On values: what honest messages sum to

A job holds a key, a vault and the named points. The streams r and the guards gd are any values. The *rest* is what the coordinator forms from the rows that were sent
and from the points of the corrupt helpers. -/
noncomputable section
namespace LargeFew.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical LargeFew.Wire LargeFew.Wire.Fresh
open MoulinTables (Name)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {v : View p} {J : Job R}

variable (C C' Cs J) in
/-- The rest, from the rows of honest hand-offs. -/
def rest (x : p.Req) (gd : Name → Guards R) (r : p.Helper → p.Signer → Rows R) : Slot R → Rows R := restOf C x J (rowsOf C' Cs x J (guardsOf x gd) r)
theorem shares_sum (ok : Fine R C Cs C') {x : p.Req} (sz : Sized x) (hJ : J.Ok C x) (gd r) {s : Slot R} (hs : s.val < x.slots) :
    (∑ j ∈ x.signers \ Cs, weigh x C (r · j) + rest C C' Cs J x gd r) s = held x J (guardsOf x gd) s := by
  have e : rest C C' Cs J x gd r s = restOf C x J (fun a => points C' x J (guardsOf x gd) a - ∑ j ∈ x.signers \ Cs, r a j) s :=
    funext fun z => weigh_congr (fun hz a ha _ => by by_cases c : a ∈ C <;> simp only [c, if_true, if_false, rowsOf, sentBy, hz, ha, and_self]) s
  rw [Pi.add_apply, e, ← eq_sub_iff_add_eq, ← weigh_rows ok sz hJ _ _ hs]
  simp only [weigh_eq, ← map_sum]
  refine congrArg (weighH x C · s) (funext fun a => ?_)
  rw [Finset.sum_apply, Pi.sub_apply, sub_sub_cancel]
/-- **The terms of all honest signers and of the rest sum to the true values,** and so do the responses. -/
theorem terms_sum (ok : Fine R C Cs C') (h : Sound R v) (fit : Fits v.list.coin.1) (hJ : J.Ok C v.list.coin.1) (gd r) :
    ∑ j ∈ v.list.signers \ Cs, terms (weigh v.list.coin.1 C (r · j)) v + terms (rest C C' Cs J v.list.coin.1 gd r) v = only v (totals J v fun i => gd (v.list.at i).kit) ∧
    ∀ i < v.list.positions.length, ∑ j ∈ v.list.signers \ Cs, response (weigh v.list.coin.1 C (r · j)) v i + response (rest C C' Cs J v.list.coin.1 gd r) v i =
      modq (∑ t, J.vault.noise v.list.coin.1 (v.list.at i).attempt t).1 + modq (scale (chal v i) J.key.2.1) := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← terms_held ok h fit, ← terms_congr ok h fit fun s hs => shares_sum ok fit.1 hJ gd r hs]
    simp only [terms_eq, map_add, map_sum]; rfl
  · rw [← response_held ok h fit J (guardsOf _ gd) hi, ← response_congr ok h fit hi fun s hs z _ => congrFun (shares_sum ok fit.1 hJ gd r hs) z]
    simp only [response_eq, map_add, map_sum]; rfl
/-- **The true W has the number T'(c) + ρ.** -/
theorem number_true (ok : Fine R C Cs C') (h : Sound R v) (fit : Fits v.list.coin.1) (J : Job R) (Γ : Fin 16 → Guards R) (i : Fin 16) (hi : i < v.list.positions.length) :
    R.wide.number ((totals J v Γ).1 i) = J.number v i := by
  simp only [totals]
  rw [whole_eq ok h fit J hi, withNumber, number_hom, map_add, map_nsmul, ← number_hom, ← number_hom, number_one ok.rings]
  simp
/-- **True replies open the keys.** On a true W*, Open shows -a, and a' with λ' at a pass. On these replies the sum for ξ_l has no part from a position, and the sum
for σ^b has none at the true verdict b. -/
theorem keys_show (J : Job R) (Γ : Fin 16 → Guards R) :
    (∀ i : Fin 16, (said R v).1 i = (totals J v Γ).1 i → (totals J v Γ).2.1 i = (-(Γ i).1.2.2.1, (if J.Passes v i then (Γ i).2.1 else 0) + (Γ i).2.2.1)) ∧
    ((∀ i : Fin 16, Answers v i → ((said R v).2 i).1 = -(Γ i).1.2.2.1) → ∀ l, (totals J v Γ).2.2.1 l = 0) ∧
    ∀ (i : Fin 16) (b : Bool), ((said R v).2 i).2 = (if b then (Γ i).2.1 else 0) + (Γ i).2.2.1 → ∀ l, (totals J v Γ).2.2.2 i l b = 0 := by
  refine ⟨fun i e => ?_, fun e l => ?_, fun i b e l => ?_⟩
  · simp only [totals] at e ⊢; rw [e, sub_self, mul_zero, zero_sub]
  · simp only [totals]
    refine sum_eq_zero fun i _ => ?_
    split_ifs with c
    · rw [e i c, neg_add_cancel, mul_zero]
    · rfl
  · simp only [totals, e]
    rw [add_assoc, add_assoc, ← add_assoc ((Γ i).2.2.1), CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero, mul_zero]

end LargeFew.Witness
