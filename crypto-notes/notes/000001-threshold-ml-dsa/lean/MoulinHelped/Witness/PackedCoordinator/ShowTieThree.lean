import MoulinHelped.Witness.PackedCoordinator.ShowFalse
import MoulinHelped.Witness.PackedCoordinator.ShowPass
import MoulinHelped.Witness.PackedCoordinator.ShowTieTwo
open Common Moulin
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Show
open Classical Finset MoulinHelped Moulin.Proof Shared.Games MoulinHelped.Packed.Prog
variable {G : Setup} {t : Task G}

def tieCell (t : Task G) (r : Broadcast G) (J s : ℕ) : ℕ := tieAt t (tiedOf t r 11 J) s

theorem tieAt_inj (hw : 0 < width t) {n n' s s' : ℕ} (hs : s < t.slots) (hs' : s' < t.slots) (h : tieAt t n s = tieAt t n' s') :
    n = n' ∧ s = s' := by
  unfold tieAt at h
  have hm : n % width t = n' % width t := by
    have := congrArg (· % width t) h
    simpa [Nat.mul_add_mod, Nat.mod_mod] using this
  have hd : t.slots * (n / width t) + s = t.slots * (n' / width t) + s' := by
    have := congrArg (· / width t) h
    simpa [Nat.mul_add_div hw, Nat.div_eq_of_lt (Nat.mod_lt _ hw)] using this
  have hkp : 0 < t.slots := by omega
  have hq : n / width t = n' / width t := by
    have := congrArg (· / t.slots) hd
    simpa [Nat.mul_add_div hkp, Nat.div_eq_of_lt hs, Nat.div_eq_of_lt hs'] using this
  have hss : s = s' := by
    have := congrArg (· % t.slots) hd
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs'] using this
  refine ⟨?_, hss⟩
  rw [← Nat.div_add_mod n (width t), ← Nat.div_add_mod n' (width t), hq, hm]

theorem tie_inj (hw : 0 < width t) (r : Broadcast G) {J J' s s' : ℕ} (hJ : 2 * attemptGroups t ≤ J) (hJ' : 2 * attemptGroups t ≤ J')
    (hs : s < t.slots) (hs' : s' < t.slots) (h : tieCell t r J s = tieCell t r J' s') : J = J' ∧ s = s' := by
  obtain ⟨hn, hss⟩ := tieAt_inj hw hs hs' h
  refine ⟨?_, hss⟩
  simp only [tiedOf, show (11 : ℕ) ≠ 6 by decide, if_false] at hn
  omega
def εT (t : Task G) (γ γ₀ : ℕ → Broadcast G) (J s : ℕ) : Fp := ((γ 11).word (t.slots * J + s)).1 - ((γ₀ 11).word (t.slots * J + s)).1
def Emv (t : Task G) (ρ : Broadcast G) (γ γ₀ : ℕ → Broadcast G) (n : ℕ) : Fp := ∑ j ∈ range (242 * attemptGroups t), ∑ s ∈ range t.slots,
  if n = tieCell t ρ (2 * attemptGroups t + j) s then εT t γ γ₀ (2 * attemptGroups t + j) s else 0

theorem Emv_at (hw : 0 < width t) (ρ : Broadcast G) (γ γ₀ : ℕ → Broadcast G) {j s : ℕ} (hj : j < 242 * attemptGroups t) (hs : s < t.slots) :
    Emv t ρ γ γ₀ (tieCell t ρ (2 * attemptGroups t + j) s) = εT t γ γ₀ (2 * attemptGroups t + j) s := by
  unfold Emv
  rw [Finset.sum_eq_single j, Finset.sum_eq_single s]
  · rw [if_pos rfl]
  · intro s' hs' hne
    rw [if_neg fun h => hne (tie_inj hw ρ (by omega) (by omega) hs (mem_range.1 hs') h).2.symm]
  · intro h; exact absurd (mem_range.2 hs) h
  · intro j' hj' hne
    refine Finset.sum_eq_zero fun s' hs' => ?_
    rw [if_neg fun h => hne (by have := (tie_inj hw ρ (by omega) (by omega) hs (mem_range.1 hs') h).1; omega)]
  · intro h; exact absurd (mem_range.2 hj) h

variable {r : ℕ → Broadcast G} {T : Table G} {δ : Party G → ℕ → Pair} {i : Party G} {Δ : MoulinMajority.Vals}

theorem eleven_moved (run : TrueRun) (causal : Causal) (sizes : Sizes) (shapes : Shapes) (splits : Splits) (ht : Ok t)
    (hF : FieldsOk t r) (htie : TieMove t Δ) (hi : i ∈ t.parties) (hun : ¬ Unlucky t (values t (pointsOf t (Wit.oOf t r T δ)))) :
    Test t (γM t r T δ i Δ) 11 := by
  have hk := ht.packed
  have hs := sizes G t ht
  have hkp : 0 < t.slots := Nat.pos_of_ne_zero hk
  have hw : 0 < width t := by
    have h1 := hs.sizes.2.2.2.1
    unfold width; unfold deg at h1; omega
  have htrue := Wit.true_all ht causal run hs hF.2.1 hun
  have hR := run G t ht _ _ 17 (by omega) htrue hun
  have h3₀ : Test t (Wit.γOf t r T δ) 3 := htrue.audited (by omega)
  have hγ3 : γM t r T δ i Δ 3 = Wit.γOf t r T δ 3 := γM_low (by omega)
  have h3 : Test t (γM t r T δ i Δ) 3 := by rw [test_three, hγ3]; exact h3₀
  have S₀ := shapes G t ht _ h3₀
  have S := shapes G t ht _ h3
  obtain ⟨R, M₀, G₀⟩ := (splits G t ht _ _ S₀).1 (hR.2.2 (by omega))
  refine test_eleven' (V := movedV (values t (pointsOf t (Wit.oOf t r T δ)))
    (Emv t (Wit.γOf t r T δ 3) (γM t r T δ i Δ) (Wit.γOf t r T δ))) ht S (roots_movedV.2 R)
    (maskedLow_movedV S M₀.masked) ?_ ?_
  · intro j hj s hs'
    rw [truth11_movedV S, G₀ j hj s hs']
    simp only [got]
    rw [word_moved hi, Nat.mul_add_div hkp, Nat.div_eq_of_lt hs', add_zero, htie j hj]
    simp
  · intro j hj s hs'
    rw [truth11_movedV S, M₀.ties j hj s hs']
    simp only [got, if_neg (show ¬ (2 * attemptGroups t + j < 2 * attemptGroups t) by omega), hγ3, held_apply]
    show _ + _ = (values t (pointsOf t (Wit.oOf t r T δ)) true (tieCell t (Wit.γOf t r T δ 3) (2 * attemptGroups t + j) s) -
      Emv t (Wit.γOf t r T δ 3) (γM t r T δ i Δ) (Wit.γOf t r T δ) (tieCell t (Wit.γOf t r T δ 3) (2 * attemptGroups t + j) s)) + _
    rw [Emv_at hw _ _ _ hj hs']
    unfold εT
    show values t (pointsOf t (Wit.oOf t r T δ)) true (tieCell t (Wit.γOf t r T δ 3) (2 * attemptGroups t + j) s) + _ = _
    ring
theorem passesM (run : TrueRun) (causal : Causal) (sizes : Sizes) (shapes : Shapes) (splits : Splits) : PassesM := by
  intro G t ht r T δ i Δ hF htie hi hun
  dsimp only
  have hk := ht.packed
  have hs := sizes G t ht
  have htrue := Wit.true_all ht causal run hs hF.2.1 hun
  have hR := run G t ht _ _ 17 (by omega) htrue hun
  have hg := Wit.goes_all ht causal run hs hF.2.1 hun 16 (by omega)
  have hrows : (γM t r T δ i Δ 3).rows = fun _ _ => false := by
    rw [γM_fin (by omega) (by omega)]; exact hF.2.2
  exact ⟨squared_moved hk hR.1, audit_moved ht.setup ht hs hrows,
    goes_moved_of hk hg (eleven_moved run causal sizes shapes splits ht hF htie hi hun)⟩
end MoulinHelped.Packed.CoordinatorWitness.Show
