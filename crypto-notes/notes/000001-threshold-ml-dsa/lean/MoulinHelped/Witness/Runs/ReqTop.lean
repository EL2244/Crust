import MoulinHelped.Proof.AlgShift
import MoulinHelped.Witness.Runs.KeyAlgFit1
import MoulinHelped.Witness.Runs.KeyAlgVal
import MoulinHelped.Witness.Runs.KeyValTop2
import MoulinHelped.Witness.Runs.ReqGen
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem mk0_dealers : mk0.dealers.toFinset = mk0.parties := by
  refine (dealers_subset mk0).antisymm fun j hj => List.mem_toFinset.2 ?_
  exact mk0_seats false j hj

theorem keepK_zero (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) {N : ℕ} (hN : 2 ≤ N) (κ : PrepResult (trio 1))
    (j : Party (trio 1)) : keepK T δ r N (fun _ => κ) (fun _ => 0) j =
      κ.out j (own' mk0 T δ j) + Pi.single .pad (padOver j mk0.parties (own' mk0 T δ j).streams .online) := by
  have hN1 : N - 1 + 1 = N := by omega
  simp only [keepK, entryAt, hN1, own_ge_two mk0 T δ r rfl hN j, passedAfter]
  simp [Task.padSet, Task.receivers, Task.holders]

theorem key_goes_trio {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} (haud : (r 2).audited = ∅) {N : ℕ}
    {κ : PrepResult (trio 1)} (hT : ∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg0 n) (hE : KeyEarly T δ r N fun _ => κ)
    (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) :
    KeyGoes g mk0 univ (keepK T δ r N (fun _ => κ) fun _ => 0) (D mk0 T δ r N) :=
  have i₀ : Party (trio 1) := ⟨0, by decide⟩
  key_goes_gen (trio_ok 1) mk0 0 rfl mk0_ok T δ r haud N κ hT i₀ (hE.done i₀) (pad_cancel_all mk0 T δ mk0_dealers) g hA univ
    ⟨i₀, mem_univ _⟩ _ (fun j _ => keepK_zero T δ r hE.long κ j) _

theorem key_late_goes {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → MoulinMajority.Vals} (hwd : ∀ j, wd j ∈ (fixed g drawWideMask).support)
    (h : KeyGoes g mk0 univ (keepK T δ r N κ wd) (D mk0 T δ r N)) : ∃ key, KeyLate g T δ r N κ wd 9 key := by
  obtain ⟨key, hh, hs, hr⟩ := h.stores
  exact ⟨key, key_late_of' hwd h.nofail (fun j => ⟨8, by norm_num, hs j⟩) (fun j => ⟨9, le_rfl, hr j⟩) hh⟩

theorem key_values_at (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) :
    ∃ T δ N κ key, (∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg0 n) ∧ KeyEarly T δ keyR N (fun _ => κ) ∧
      KeyLate g T δ keyR N (fun _ => κ) (fun _ => 0) 9 key := by
  obtain ⟨δ, hδ⟩ : ∃ δ : Row → ℕ → Pair, ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support :=
    ⟨fun row => (PMF.support_nonempty _).some, fun row => (PMF.support_nonempty _).some_mem⟩
  obtain ⟨T, N, κ, hT, hE⟩ := key_early_of' planned shifts sg0 sg0_ne δ hδ keyR
    (fun j => ⟨rfl, fun j' i h => by simp only [keyR, if_true, Sum.inl.injEq] at h; subst h; exact j'.2⟩) rfl
    fun t htm T hT => program_sure_make t 0 htm _ fun n h1 h2 =>
      (hT n h2).trans (sg0_gate n h1)
  obtain ⟨key, hl⟩ := key_late_goes (fun _ => wide_zero g) (key_goes_trio rfl hT hE g hA)
  exact ⟨T, δ, N, κ, key, hT, hE, hl⟩
end MoulinHelped.Witness
