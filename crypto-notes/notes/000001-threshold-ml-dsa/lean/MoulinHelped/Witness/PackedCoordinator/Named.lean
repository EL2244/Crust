import MoulinHelped.Witness.PackedCoordinator.Nine
import MoulinHelped.Witness.Runs.MoreJudgeAll
open MoulinHelped.Ablation
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)

def S9 : List (Party nine) := List.finRange 9
def W7 : List (Party nine) := S9.take 7
def s0 : Party nine := ⟨0, by decide⟩
def s7 : Party nine := ⟨7, by decide⟩
abbrev sz9 : Size := ⟨4, 2, 7, ((univ : Finset (Party nine)).filter fun j => j.val < 7).image nine.point⟩
abbrev tn (key : KeyInfo) : Task nine := .batch S9.toFinset key sz9
def shownAct (key : KeyInfo) : CorruptReply nine := saying key fun _ => .disclosed 0 0

theorem nine_t (ρ : ℕ) : nine.threshold ρ = 7 := by simp [nine]
theorem nine_least (ρ : ℕ) : nine.minBatch ρ = 7 := rfl

theorem pick_nine (z : Search nine) : ({} : Selector nine).pick 0 z = ({ allowed := S9 }, some W7) := by
  rw [Judge.pick_start Judge.pickPlain z 0 (by rw [nine_on0, nine_least]; show 7 ≤ #(univ : Finset (Fin 9)); simp), nine_sort, nine_least]
  rfl

theorem widen_nine : ({ allowed := S9 } : Selector nine).widen 0 W7 = (S9, 2, 7) := by
  have h := nine_widen; rw [nine_sort] at h; exact h

theorem S9_all : S9.toFinset = univ := eq_univ_of_forall fun j => List.mem_toFinset.2 (List.mem_finRange j)

theorem s7_helps : s7 ∈ nine.corrupt ∧ Helps S9 s7 := ⟨by rw [nine_C]; decide, List.length_finRange, List.mem_finRange _,
  by show (⟨7, by decide⟩ : Fin 9) ∉ (List.finRange 9).take 7; decide⟩

variable {g : Oracles} {xs : List (Move nine)} {key : KeyInfo}

theorem s7_named {w : Party nine → Response nine} (hw : w s7 = .disclosed 0 0) (due : Response nine → Prop) (hd : ¬ due (.disclosed 0 0)) :
    s7 ∈ (sortMessages (tn key) w due).blamed := by
  simp only [sortMessages, List.mem_filter, Task.sortedParties, mem_sort, hw]
  refine ⟨by rw [show (tn key).parties = S9.toFinset from rfl, S9_all]; exact mem_univ _, ?_⟩
  simp [hd]

theorem early_named (T : Table nine) (δ : Row → ℕ → Pair) (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    (r : ℕ → Broadcast nine) (w₀ : World nine) (s : State nine) (hok : (tn key).Ok)
    (hs : ∀ j ∈ hon (tn key), (later nine g).takes (tn key) j (s, false) = true) (hnb : w₀.runs.length + nine.n ≤ nine.maxRuns)
    (hcap : w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tn key).cap.1) < (tn key).cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ nine.corrupt, b.own.1.named i = none) (hun : w₀.tables.lookup (rid₀ (tn key) T δ r) = none)
    (m : CoordRuns nine) (i : Party nine) :
    ∃ y m' w', More.Goes g (More.listed xs fun _ => shownAct key) (coordBeforeCommit (tn key) key ((tn key).plan.party (tn key) i) {} {} 0) m
      ((1 + 1 : ℕ), (w₀, s)) (.inl y) m' ((1 + 2 : ℕ), (w', s)) ∧ s7 ∈ y.blamed ∧ y.misfit = none := by
  obtain ⟨k, hk⟩ := member_first (tn key) i
  obtain ⟨w, at', m', w', hg, hC, -, -, -⟩ := gather_start g (tn key) T δ r xs (fun _ => shownAct key) 1 rfl hδ hok w₀ s hs
    hnb hcap hnamed hun {} true m
  have hw : w s7 = .disclosed 0 0 := hC s7 (by rw [nine_C]; decide)
  apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine ⟨?hU, ?hn, ?hm⟩
  case hU =>
    rw [hk]
    simp only [coordBeforeCommit, List.length_nil, decide_true, ↓reduceIte]
    apply More.Goes.bind hg
    dsimp only
    split
    · exact More.Goes.pure _ _ _
    · rename_i hn; exact absurd (Or.inl (List.ne_nil_of_mem (s7_named hw _ (by simp)))) hn
  case hn => exact s7_named hw _ (by simp)
  case hm => rfl
end MoulinHelped.Packed.CoordinatorWitness
