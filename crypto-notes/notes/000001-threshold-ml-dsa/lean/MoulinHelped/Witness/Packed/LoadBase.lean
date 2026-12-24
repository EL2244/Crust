import MoulinHelped.Witness.Packed.AtLock
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common

abbrev ta (key : KeyInfo) : Task five := .batch three key 4

variable (z : Play five) (key : KeyInfo) (T : Table five) (δ : Row → ℕ → Pair)

def loadP : List (SessionId five × (Party five → OutputShares)) :=
  passedAfter z.1.committed (ridK (tk key) (vK key z.1.runs.length T δ))
def loadE (j : Party five) : Entry five :=
  entryAtK (tk key) T δ (vK key z.1.runs.length T δ) (loadP z key T δ) 17 j (κK key z.1.runs.length T δ)
def loadOwn (j : Party five) : OutputShares := update (loadE z key T δ j).out .key (cut (2944, 1280) ((z.2.1.share (ta key) j).getD 0))
def loadNo (j : Party five) : ℕ := (loadE z key T δ j).runNo
def loadD₀ : Transcript five := (DK (tk key) (vK key z.1.runs.length T δ) 18).afterCommit
def loadQ (j : Party five) : PostCommit five (Option ReadyBatch) := batchQ (ta key) key (loadD₀ z key T δ) (κK key z.1.runs.length T δ).revealed j
def loadIdx (j : Party five) : ℕ := z.2.1.runs.length + j.val

theorem loadE_dg (j : Party five) : (loadE z key T δ j).transcript = loadD₀ z key T δ := rfl
theorem loadE_told (j : Party five) : (loadE z key T δ j).revealed = (κK key z.1.runs.length T δ).revealed := rfl
theorem loadE_seat (j : Party five) : (loadE z key T δ j).party = j := rfl

theorem share_recs {s s' : State five} (h : s'.stored = s.stored) (t : Task five) (j : Party five) : s'.share t j = s.share t j := by
  unfold State.share; rw [h]

def loadRun (j : Party five) : OnlineRun five :=
  batchRun0 (ta key) key (loadD₀ z key T δ) (κK key z.1.runs.length T δ).revealed (loadNo z key T δ j) (loadOwn z key T δ j) j

def enter1 (j : Party five) (s : State five) : State five :=
  enteredBatch three key 4 (loadE z key T δ j) (update (loadE z key T δ j).out .key (cut (2944, 1280) ((s.share (.batch three key 4) j).getD 0))) s

theorem enterAllK_cons (j : Party five) (l : List (Party five)) (s : State five) :
    enterAllK (tk key) T δ (vK key z.1.runs.length T δ) key three (loadP z key T δ) 17 (fun _ => κK key z.1.runs.length T δ)
      (j :: l) s = enterAllK (tk key) T δ (vK key z.1.runs.length T δ) key three (loadP z key T δ) 17
      (fun _ => κK key z.1.runs.length T δ) l (enter1 z key T δ j s) := rfl

theorem enter1_eq {j : Party five} {s : State five} (hs : s.stored = z.2.1.stored) :
    enter1 z key T δ j s = ⟨s.runs ++ [loadRun z key T δ j], batchTags (ta key) key (loadD₀ z key T δ)
      (κK key z.1.runs.length T δ).revealed (loadOwn z key T δ j) j s.tags, s.stored, s.reports, s.sessions, s.attemptsSpent, s.fast⟩ := by
  simp only [enter1, enteredBatch, loadRun, loadOwn, loadNo, loadE_dg, loadE_told, loadE_seat, share_recs hs]

theorem enterAllK_facts : ∀ (l : List (Party five)) (s : State five), s.stored = z.2.1.stored →
    (enterAllK (tk key) T δ (vK key z.1.runs.length T δ) key three (loadP z key T δ) 17 (fun _ => κK key z.1.runs.length T δ) l s).runs =
      s.runs ++ l.map (loadRun z key T δ) ∧
    (enterAllK (tk key) T δ (vK key z.1.runs.length T δ) key three (loadP z key T δ) 17 (fun _ => κK key z.1.runs.length T δ) l s).stored =
      s.stored ∧
    (enterAllK (tk key) T δ (vK key z.1.runs.length T δ) key three (loadP z key T δ) 17 (fun _ => κK key z.1.runs.length T δ) l s).reports =
      s.reports ∧
    (enterAllK (tk key) T δ (vK key z.1.runs.length T δ) key three (loadP z key T δ) 17 (fun _ => κK key z.1.runs.length T δ) l s).sessions =
      s.sessions ∧
    (∀ x ∈ s.tags, x ∈ (enterAllK (tk key) T δ (vK key z.1.runs.length T δ) key three (loadP z key T δ) 17
      (fun _ => κK key z.1.runs.length T δ) l s).tags) ∧
    ∀ j ∈ l, ∀ x ∈ batchTags (ta key) key (loadD₀ z key T δ) (κK key z.1.runs.length T δ).revealed (loadOwn z key T δ j) j [],
      x ∈ (enterAllK (tk key) T δ (vK key z.1.runs.length T δ) key three (loadP z key T δ) 17
        (fun _ => κK key z.1.runs.length T δ) l s).tags
  | [], s, _ => ⟨by simp [enterAllK], rfl, rfl, rfl, fun _ h => h, fun _ h => by simp at h⟩
  | j :: l, s, hs => by
    rw [enterAllK_cons, enter1_eq z key T δ (j := j) hs]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := enterAllK_facts l ⟨s.runs ++ [loadRun z key T δ j], batchTags (ta key) key
      (loadD₀ z key T δ) (κK key z.1.runs.length T δ).revealed (loadOwn z key T δ j) j s.tags, s.stored, s.reports, s.sessions, s.attemptsSpent, s.fast⟩ hs
    refine ⟨by rw [h1]; simp, h2, h3, h4, fun x hx => h5 x ((batchTags_sup (ta key) key (loadD₀ z key T δ)
      (κK key z.1.runs.length T δ).revealed (loadOwn z key T δ j) j s.tags).1 x hx), fun i hi x hx => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact h5 x ((batchTags_sup (ta key) key (loadD₀ z key T δ) (κK key z.1.runs.length T δ).revealed
        (loadOwn z key T δ i) i s.tags).2 x hx)
    · exact h6 i hi x hx

end MoulinHelped.Packed.Wit
