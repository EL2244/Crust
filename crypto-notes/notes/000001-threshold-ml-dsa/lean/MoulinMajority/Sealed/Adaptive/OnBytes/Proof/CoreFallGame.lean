import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallDefs
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreCaps
import MoulinMajority.Sealed.Adaptive.Proof.Inner.Falls
/-! # A fall: what stays in the game -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Adaptive.Approvals (early late)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {F : List (Party G)} {z : GameState G} {i j : Party G} {c : ℕ}

/-! ## The class of a list -/
theorem corrupt_list (F : List (Party G)) : @Setup.corrupt (at' F) G = F.toFinset := corrupt_of _
theorem mem_at : i ∈ @Setup.corrupt (at' F) G ↔ i ∈ F := by rw [corrupt_list, List.mem_toFinset]
theorem mem_at_snoc : i ∈ @Setup.corrupt (at' (F ++ [j])) G ↔ i ∈ @Setup.corrupt (at' F) G ∨ i = j := by
  rw [mem_at, mem_at, List.mem_append, List.mem_singleton]
theorem ok_at (fit : G.Fit) (h : G.Bears F.toFinset) : @Setup.Ok (at' F) G := fit.ok h

/-! ## The game after the fall -/
/-- The run a after the fall of j. -/
abbrev left' (F : List (Party G)) (z : GameState G) (j : Party G) (a : PrepRun G) : PrepRun G := (⟨F, z.1, z.2, []⟩ : Stand G).leave j a
theorem gone_good (h : @Sessions.Good G (at' F) z) (j : Party G) : @Sessions.Good G (at' (F ++ [j])) (gone F z j) :=
  good_fall (z := ⟨F, z.1, z.2, []⟩) h j
theorem gone_tags : (gone F z j).1.tags = z.1.tags := rfl
theorem gone_tables : (gone F z j).1.tables = z.1.tables := rfl
theorem gone_committed : (gone F z j).1.committed = z.1.committed := rfl
theorem gone_tags' : (gone F z j).2.tags = z.2.tags := rfl
theorem gone_stored : (gone F z j).2.stored = z.2.stored := rfl
theorem gone_reports : (gone F z j).2.reports = z.2.reports := rfl
theorem gone_sessions : (gone F z j).2.sessions = z.2.sessions := rfl
theorem gone_length : (gone F z j).1.runs.length = z.1.runs.length := List.length_map _
theorem gone_length' : (gone F z j).2.runs.length = z.2.runs.length := List.length_map _
theorem gone_early : early (gone F z j) = early z := early_without (z := ⟨F, z.1, z.2, []⟩)
theorem gone_late : late (gone F z j) = late z := late_without (z := ⟨F, z.1, z.2, []⟩)
theorem gone_led (S k) : ledAt S k (gone F z j).1 = ledAt S k z.1 := led_without (z := ⟨F, z.1, z.2, []⟩) S k
theorem gone_leads : leads (gone F z j).1 = leads z.1 := leads_congr gone_led
theorem gone_spentBy (S) : spentBy S (gone F z j).2 = spentBy S z.2 := by
  rw [spentBy_eq, spentBy_eq]; exact congrArg (fun l => (l.map (cost S)).sum) gone_late
theorem gone_spent : spent (gone F z j).2 = spent z.2 := by simp only [spent, gone_spentBy]
theorem gone_runsOf (i : Party G) : runsOf i (gone F z j).1 = runsOf i z.1 := runsOf_without (z := ⟨F, z.1, z.2, []⟩) i
theorem gone_run (c : ℕ) : (gone F z j).1.runs[c]? = (z.1.runs[c]?).map (left' F z j) := List.getElem?_map
theorem gone_run' {a : OnlineRun G} (h : z.2.runs[c]? = some a) (n : a.party ≠ j) : (gone F z j).2.runs[c]? = some a :=
  without_late (z := ⟨F, z.1, z.2, []⟩) h n
/-- Each run holds what it held. -/
theorem gone_own (a : PrepRun G) : @World.own (at' (F ++ [j])) G (gone F z j).1 (left' F z j a) = @World.own (at' F) G z.1 a :=
  without_own (z := ⟨F, z.1, z.2, []⟩)
theorem gone_fresh {t : Task G} (h : z.1.runs[c]? = some (freshRun i t)) (n : i ≠ j) : (gone F z j).1.runs[c]? = some (freshRun i t) := by
  rw [gone_run, h, Option.map_some, left', leave_fresh rfl n]
theorem gone_lateAt {r₁ a} (h : ∃ a' ∈ z.2.runs[c]?, Late r₁ a a') (n : a.party ≠ j) : ∃ a' ∈ (gone F z j).2.runs[c]?, Late r₁ a a' :=
  let ⟨a', m, u⟩ := h; ⟨a', gone_run' m (u.seat ▸ n), u⟩
theorem gone_tagAt {r₁ m y} : tagAt (gone F z j) r₁ m i y ↔ tagAt z r₁ m i y := Iff.rfl
/-- The runs of the memory are those of another party than j. -/
def Other (m : Memory G) (j : Party G) : Prop := (∀ a ∈ m.batch, a.party ≠ j) ∧ ∀ a ∈ m.phases 0, a.party ≠ j
theorem Mirror.gone {r₁ spent p} {m : Memory G} (h : @Mirror (at' F) G z r₁ spent p m) (n : Other m j) : @Mirror (at' (F ++ [j])) G (gone F z j) r₁ spent p m := by
  unfold Mirror at h ⊢
  split at h
  · rename_i a e₁ e₂
    obtain ⟨ld, a', m', h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    exact ⟨ld, left' F z j a', by rw [gone_run, show z.1.runs[p.no]? = some a' from m']; rfl, h₁, h₂, h₃,
      (if_neg (h₁ ▸ n.1 a e₂)).trans h₄, gone_own a' ▸ h₅, h₆⟩
  · rename_i a e₁
    obtain ⟨c, ld, u⟩ := h
    exact ⟨c, ld, gone_lateAt u (n.2 a e₁)⟩
  · exact h
/-- This holds for the runs of j too. -/
theorem Stayed.gone {r₁ no b} (h : @Stayed (at' F) G z.1 r₁ no b) : @Stayed (at' (F ++ [j])) G (gone F z j).1 r₁ no b := fun a m => by
  obtain ⟨a', m', h₁, h₂, h₃, h₄, h₅⟩ := h a m
  exact ⟨left' F z j a', by rw [gone_run, show z.1.runs[no]? = some a' from m']; rfl, h₁, h₂, h₃, gone_own a' ▸ h₄, h₅⟩
theorem Twin.gone {r₁ spent p} {m : Memory G} (h : @Twin (at' F) G z r₁ spent p m) (n : Other m j) : @Twin (at' (F ++ [j])) G (gone F z j) r₁ spent p m :=
  ⟨h.1.gone n, fun s => (h.2 s).gone⟩

/-! ## What the fall shows -/
theorem shows_row {I : SessionId G} (m : j ∈ I.1.parties ∪ I.1.receivers) : (shows z j).rows.lookup I = (z.1.tables.lookup I).map fun T i => (T j i, T i j) :=
  history_row (z := ⟨[], z.1, z.2, []⟩) m
theorem shows_zip {α : Type} {l : List α} {no : α → ℕ} (h : l.map no <+: runsOf j z.1) :
    (∀ x ∈ l.zip (shows z j).prep.reverse, ∃ a, z.1.runs[no x.1]? = some a ∧ a.party = j ∧ x.2 = a.own) ∧ (l.zip (shows z j).prep.reverse).map (·.1) = l :=
  zip_prep (z := ⟨[], z.1, z.2, []⟩) h
theorem shows_shares (keep : KeyInfo → Bool) : let l := z.2.stored.filter (keep ·.2.1)
    refill j (l.map fun y => (y.1, y.2.1)) (((shows z j).stored.filter (·.1 ∈ l.map (·.2.1))).map (·.2)) = mine l j :=
  (refill_same ..).trans (refill_mine (z := ⟨[], z.1, z.2, []⟩) keep)
/-- The fall in the game with falls, on the two states. -/
theorem stand_fall (y : Stand G) (j : Party G) : y.history j = shows (y.w, y.s) j ∧
    y.without j = ⟨y.falls ++ [j], (gone y.falls (y.w, y.s) j).1, (gone y.falls (y.w, y.s) j).2, y.opened⟩ := ⟨rfl, rfl⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
