import MoulinHelped.Proof.Packed.AlgAll
import MoulinHelped.Witness.Packed.Lucky
import MoulinHelped.Witness.PackedControls.GameCoverFacts
import MoulinHelped.Witness.PackedControls.GameCoverRarePlan
import MoulinHelped.Witness.PackedControls.GameCoverTrue
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover.Rare
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Packed.Ablation.Walk (buildS own₀C buildS_keys)

section
variable {G : Setup} {t : Task G} {r : ℕ → Broadcast G} {T : Table G} {K : Party G → Party G → PairStreams × PairStreams}
  {δ : Party G → ℕ → Pair} {bump : ℕ → Party G → Bool → Vals} {S : Walk.Says G}
  {Gv : Walk.Gives G}

theorem buildS_reply2 {n : ℕ} (hn : 2 ≤ n) (j : Party G) :
    t.receives 1 0 ((buildS t r T K δ bump S Gv n).2 j).received = t.receives 1 0 ((buildS t r T K δ bump S Gv 2).2 j).received := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    show t.receives 1 0 (t.receives (n + 1 - 1) _ _) = _
    rw [Nat.add_sub_cancel, Find.hands_later hn, ih]

theorem buildS_two (j : Party G) : t.receives 1 0 ((buildS t r T K δ bump S Gv 2).2 j).received =
    t.receives 1 0 (fun b i => if i = j then Walk.dueS S Gv (buildS t r T K δ bump S Gv 2).1
      (buildS t r T K δ bump S Gv 1).2 2 b j + bump 2 j b else 0) := by
  show t.receives 1 0 (t.receives 1 _ _) = _
  rw [Find.hands_hands]
  rfl
end

theorem reply2C (δ : Party Gc → ℕ → Pair) (T : Table Gc) (j : Party Gc) :
    tc.receives 1 0 (oT bareCopy T δ j).received = tc.receives 1 0 fun b i =>
      if i = j then outputs tc (fun i' => ((Find.dealSent tc i').body (own₀C T Kc (dRound δ) i')).deal b j) else 0 := by
  show tc.receives 1 0 ((bB tc rc T Kc (dRound δ) 18).2 j).received = _
  rw [buildS_reply2 (show 2 ≤ 18 by omega), buildS_two]
  refine congrArg (tc.receives 1 0) (funext fun b => funext fun i => ?_)
  split_ifs with h
  · subst h
    rw [dueB_two tcPack hu_tc b i, Wit.due_two tcPack]
    simp only [Pi.zero_apply, add_zero]
    have hk' : ∀ i', (oB tc rc T Kc (dRound δ) i').streams = (own₀C T Kc (dRound δ) i').streams := fun i' =>
      buildS_keys tc rc T Kc (dRound δ) 0 (Walk.saidC tc bareCopy) (bareGives tc) 18 i'
    exact congrArg (outputs tc) (funext fun i' => by rw [Wit.dealSent_keys (hk' i')])
  · rfl

def crewC (δ : Party Gc → ℕ → Pair) (T₀ : Table Gc) : SessionView Gc :=
  ⟨tc, tc.plan, fun j => (⟨fun i => if i ∈ Gc.corrupt ∨ j ∈ Gc.corrupt then some (Kc j i) else none, (oT bareCopy T₀ δ j).received, ∅⟩,
    dRound δ j)⟩
theorem crewC_keyed (δ : Party Gc → ℕ → Pair) (T₀ : Table Gc) : (crewC δ T₀).Keyed tc.parties tc.parties :=
  fun i hi j hj _ => ⟨if_neg (by simp [(mem_sdiff.1 hi).2, (mem_sdiff.1 hj).2]),
    if_neg (by simp [(mem_sdiff.1 hi).2, (mem_sdiff.1 hj).2])⟩
theorem crewC_keys (δ : Party Gc → ℕ → Pair) (T₀ T' : Table Gc) (j : Party Gc) :
    ((crewC δ T₀).holds T' j).streams = (own₀C T' Kc (dRound δ) j).streams := by
  funext i
  simp only [SessionView.holds, crewC, own₀C]
  split_ifs with h h' <;> first | rfl | (simp_all)

theorem crewC_handed (δ : Party Gc → ℕ → Pair) (T₀ T' : Table Gc) (j : Party Gc) :
    ((crewC δ T₀).holds T' j).received = (oT bareCopy T₀ δ j).received := by
  simp only [SessionView.holds, crewC]

theorem Vc_crew (δ : Party Gc → ℕ → Pair) (T T' : Table Gc)
    (h2 : ∀ i ∈ tc.parties \ Gc.corrupt, (Find.dealSent tc i).body ((crewC δ T).holds T' i) = (Find.dealSent tc i).body ((crewC δ T).holds T i))
    (b : Bool) {n : ℕ} (hn : (if b then n else n / tc.slots) < (count tc b).1) :
    Vc δ T' b n = Find.totalsOf tc ((crewC δ T).holds T') b n := by
  have hk : tc.slots ≠ 0 := tcPack.packed
  have hbody : ∀ i, (Find.dealSent tc i).body (own₀C T' Kc (dRound δ) i) = (Find.dealSent tc i).body (own₀C T Kc (dRound δ) i) := by
    intro i
    by_cases hi : i ∈ Gc.corrupt
    · refine Wit.dealSent_keys (funext fun l => ?_)
      simp only [own₀C, if_pos (Or.inr hi)]
    · rw [Wit.dealSent_keys (crewC_keys δ T T' i).symm, Wit.dealSent_keys (crewC_keys δ T T i).symm]
      exact h2 i (mem_sdiff.2 ⟨hu_tc i, hi⟩)
  have hsame : ∀ j, tc.receives 1 0 (oT bareCopy T' δ j).received = tc.receives 1 0 (oT bareCopy T δ j).received := fun j => by
    rw [reply2C, reply2C]
    refine congrArg (tc.receives 1 0) (funext fun b' => funext fun i => ?_)
    split_ifs
    · exact congrArg (outputs tc) (funext fun i' => by rw [hbody i'])
    · rfl
  have e : ∀ j ∈ tc.parties \ Gc.corrupt, Find.SameDeal tc ((crewC δ T).holds T' j) (oT bareCopy T' δ j) := fun j _ =>
    ⟨(buildS_keys tc rc T' Kc (dRound δ) 0 (Walk.saidC tc bareCopy) (bareGives tc) 18 j).trans
      (crewC_keys δ T T' j).symm, by rw [crewC_handed]; exact hsame j⟩
  simp only [Vc, Find.totalsOf, if_neg hk]
  exact Find.values_congr hk e b hn

theorem shift_ex : ∃ shift : (Bool → Vals) → Table Gc, ∀ d, Find.Untied tc d → Find.Blind tc (shift d) ∧
    ∀ S : SessionView Gc, S.Keyed tc.parties tc.parties → ∀ T b n, (if b then n else n / tc.slots) < (count tc b).1 →
      Find.totalsOf tc (S.holds (T + shift d)) b n = Find.totalsOf tc (S.holds T) b n + (d b n).1 :=
  Find.packed_shift (shifts sizes) tcPack

theorem movesC : MovesC := fun δ => ⟨shift_ex.choose, fun d hd T b n hn => by
  obtain ⟨hbl, hmv⟩ := shift_ex.choose_spec d hd
  have h2 : ∀ i ∈ tc.parties \ Gc.corrupt, (Find.dealSent tc i).body ((crewC δ T).holds (T + shift_ex.choose d) i) =
      (Find.dealSent tc i).body ((crewC δ T).holds T i) := hbl _ (crewC_keyed δ T) T
  rw [Vc_crew δ T _ h2 b hn, Vc_crew δ T T (fun _ _ => rfl) b hn]
  exact hmv _ (crewC_keyed δ T) T b n hn⟩
end MoulinHelped.Packed.Ablation.Game.Cover.Rare
