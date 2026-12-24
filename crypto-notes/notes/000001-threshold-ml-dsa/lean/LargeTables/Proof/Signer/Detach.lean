import LargeTables.Proof.Signer.Fresh
import MoulinTables.Proof.Detach
import Common.Tools.Law

/-! # The signer on fresh values is the vault with no oracle -/
noncomputable section
namespace LargeTables.Signer
open MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits)
open scoped ENNReal
variable {p : Profile} {N : Counts}

namespace Detach
/-- The count of attempts is at most 16 for each call. -/
def Inv (s : Option (Seen₁ p × Vault p) × ℕ) : Prop := ∀ t ∈ s.1, s.2 ≤ 16 * t.1.calls
theorem step (ok : p.Ok) (ball : Seed → Out) {key : Key} (good : GoodKey key) (x : Ask p) (s : Option (Seen₁ p × Vault p) × ℕ) (hs : Inv s) :
    (detached (ruled p N) N.caps ball key x s).map (fun r => (r.1, r.2.1)) = vaultWith N ball key.1.2 (plainAnswer key) x s.1 ∧
      ∀ r ∈ (detached (ruled p N) N.caps ball key x s).support, Inv r.2 := by
  obtain ⟨_ | s, n⟩ := s
  · have e : detached (ruled p N) N.caps ball key x (none, n) = .pure ((x.refuse, []), none, n) := by
      cases x <;> exact PMF.pure_map ..
    rw [e]
    exact ⟨PMF.pure_map .., fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact nofun⟩
  have hn : n ≤ 16 * s.1.calls := hs s rfl
  have lost (y : x.Reply) : ∀ r ∈ (PMF.pure ((y, []), none, n) : PMF (x.Shown × Option (Seen₁ p × Vault p) × ℕ)).support, Inv r.2 :=
    fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact nofun
  simp only [detached, vaultWith, guarded]
  rcases Fresh.complete_or x with ⟨l, rfl⟩ | hx
  · rw [Fresh.ruled_complete]
    by_cases al : s.1.Allows N (.complete l)
    · rw [if_pos ⟨good, al⟩, if_pos (show s.1.Allows N (Ask.complete l).use from al), vaultAnswer]
      split_ifs with gs
      · simp only [lawWith_pure, PMF.pure_map]; exact ⟨rfl, lost _⟩
      · have len : l.positions.length ≤ 16 := al.1.2.2.1
        have lt : s.1.calls < N.calls := al.2
        rw [lawWith_map, MoulinTables.Detach.law_open (p := p.base) ok.ranks good.2.1 ball l _ n [] (by omega)]
        simp only [PMF.map_comp]
        refine ⟨rfl, fun r hr => ?_⟩
        obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        rintro t ⟨⟩
        show n + l.positions.length ≤ 16 * (s.1.calls + 1)
        omega
    · rw [if_neg fun h => al h.2, if_neg (show ¬ s.1.Allows N (Ask.complete l).use from al)]
      simp only [lawWith_pure, PMF.pure_map]; exact ⟨rfl, lost _⟩
  · rw [Fresh.ruled_other _ hx]
    by_cases al : s.1.Allows N x.use
    · have va : vaultAnswer ball key.1.2 (plainAnswer key) x s = (fun r => ((r.1, []), some r.2)) <$> plainAnswer key x s := by
        cases x with
        | complete l => exact absurd rfl (hx l)
        | _ => rfl
      rw [if_pos ⟨good, al⟩, if_pos al, va, lawWith_map, lawWith_sample]
      simp only [PMF.map_comp]
      refine ⟨rfl, fun r hr => ?_⟩
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
      rintro t ⟨⟩
      show n ≤ 16 * (s.1.calls + 1)
      omega
    · rw [if_neg fun h => al h.2, if_neg al]
      simp only [lawWith_pure, PMF.pure_map]; exact ⟨rfl, lost _⟩
end Detach

theorem stepDetach : StepDetach := by
  intro p N ball key ok real
  refine ⟨fun good D => ?_, fun bad D => ?_⟩
  · have e := MoulinTables.Detach.abs_inv Prod.fst Detach.Inv (Detach.step (N := N) ok ball good) D (s := (some ({}, {}), 0)) fun _ _ => Nat.zero_le _
    simp only [Run.odds, real]
    rw [← e, PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..)) (MeasureTheory.measure_mono ?_)
    rintro r ⟨h, t, ht, -⟩
    exact ⟨h, fun e => by cases (show some t = none from (show r.2.1 = some t from ht).symm.trans e)⟩
  · have keep := lawWith_inv (h := detached (ruled p N) N.caps ball key) (Inv := fun s => ¬ (ruled p N).valid s.1) (fun x s _ r hr => by
      have e : ruledStep N key x s.1 = pure (x.refuse, none) := by
        rcases s with ⟨_ | t, n⟩
        · cases x <;> rfl
        · rcases Fresh.complete_or x with ⟨l, rfl⟩ | hx
          · exact (Fresh.ruled_complete ..).trans (if_neg fun h => bad h.1)
          · exact (Fresh.ruled_other _ hx _).trans (if_neg fun h => bad h.1)
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rw [show (ruled p N).step key x s.1 = ruledStep N key x s.1 from rfl, e, lawWith_pure, PMF.mem_support_pure_iff] at hw
      subst hw
      rintro ⟨t, ht, -⟩; cases ht) D (s := (some ({}, {}), 0)) (by rintro ⟨t, ⟨⟩, h⟩; exact h)
    simp only [Run.odds, real]
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun r hr h => keep r hr h.2), ENNReal.toReal_zero]

end LargeTables.Signer
