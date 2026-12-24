import MoulinHelped.Proof.Packed.AlgAll
import MoulinHelped.Proof.Packed.FindShift
import MoulinHelped.Witness.PackedControls.GameFitEnds
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem crew_handed {G : Setup} (t : Task G) (r : ℕ → Broadcast G) (T T' : Table G) (δ : Party G → ℕ → Pair) (j : Party G) :
    ((Wit.crewOf t r T δ).holds T' j).received = (Wit.oOf t r T δ j).received := rfl

def V5 (T : Table G5) : Dealt := values tq (pointsOf tq (Wit.oOf tq r5 T 0))

theorem V5_crew (T T' : Table G5)
    (h2 : ∀ i ∈ tq.parties, (Find.dealSent tq i).body (Wit.own₀ T 0 i) = (Find.dealSent tq i).body (Wit.own₀ T' 0 i))
    (b : Bool) {n : ℕ} (hn : (if b then n else n / tq.slots) < (count tq b).1) :
    V5 T' b n = Find.totalsOf tq ((Wit.crewOf tq r5 T 0).holds T') b n := by
  have hk : tq.slots ≠ 0 := okq.packed
  have e : ∀ j ∈ tq.parties \ G5.corrupt, Find.SameDeal tq ((Wit.crewOf tq r5 T 0).holds T' j) (Wit.oOf tq r5 T' 0 j) := fun j hj =>
    ⟨by rw [Wit.oOf, Wit.build_keys]; exact Wit.keys_honest (mem_sdiff.1 hj).2 T',
     by rw [crew_handed]; exact (Wit.reply2_of (t := tq) (r := r5) (T := T) (δ := 0) okq h2 j).symm⟩
  simp only [V5, Find.totalsOf, if_neg hk]
  exact Find.values_congr hk e b hn

theorem shift_ex : ∃ shift : (Bool → Vals) → Table G5, ∀ δ, Find.Untied tq δ → Find.Blind tq (shift δ) ∧
    ∀ S : SessionView G5, S.Keyed tq.parties tq.parties → ∀ T b n, (if b then n else n / tq.slots) < (count tq b).1 →
      Find.totalsOf tq (S.holds (T + shift δ)) b n = Find.totalsOf tq (S.holds T) b n + (δ b n).1 :=
  Find.packed_shift (shifts sizes) okq
def shift5 : (Bool → Vals) → Table G5 := shift_ex.choose

theorem V5_shift {δ : Bool → Vals} (hδ : Find.Untied tq δ) (T : Table G5) (b : Bool) {n : ℕ}
    (hn : (if b then n else n / tq.slots) < (count tq b).1) : V5 (T + shift5 δ) b n = V5 T b n + (δ b n).1 := by
  obtain ⟨hbl, hmv⟩ := shift_ex.choose_spec δ hδ
  have h2 : ∀ i ∈ tq.parties, (Find.dealSent tq i).body (Wit.own₀ T 0 i) = (Find.dealSent tq i).body (Wit.own₀ (T + shift5 δ) 0 i) :=
    fun i hi => by
      have hiC : i ∉ G5.corrupt := Finset.notMem_empty i
      rw [Wit.dealSent_keys (Wit.keys_honest (r := r5) (T := T) hiC T),
        Wit.dealSent_keys (Wit.keys_honest (r := r5) (T := T) hiC (T + shift5 δ))]
      exact (hbl _ (Wit.crewOf_keyed T) T i (mem_sdiff.2 ⟨hi, hiC⟩)).symm
  rw [V5_crew T (T + shift5 δ) h2 b hn, V5_crew T T (fun _ _ => rfl) b hn]
  exact hmv _ (Wit.crewOf_keyed T) T b n hn
end MoulinHelped.Packed.Ablation.Game.Fit
