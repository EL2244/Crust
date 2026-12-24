import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.IdealLink
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Shape
-- A copy of `MoulinUnaided.Proof.EngineWire.IdealWorld`, cut to what is used here, with no constant changed.
/-! # What both forms of the network share -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
variable {G : Setup} {F : Face G}

/-- A run without its code and without what the party does not read. -/
def trim (a : Run G) : Run G :=
  { a with rest := none, given := if a.party ∈ a.dg.1.new then a.given else 0
           wait := a.wait.map fun x => (x.1, fun _ => failure), kept := a.kept.map ({ · with given := 0 }) }
/-- A tag keeps its value only where it serves as a toss. -/
def norm (τ : Tag G) : Tag G :=
  { τ with coin := if (honest τ.dg.1.old).head? = some τ.party ∧ τ.echo ∈ [Echo.one, .two, .three] then τ.coin else none }
def clean (w : World G) : World G := ⟨w.runs.map trim, w.tags.map norm, w.fours, w.passed⟩
variable (w : World G) (e : Echo) (d : Digest G) (j : Party G)
theorem clean_tag : (clean w).tag e d j = (w.tag e d j).map norm := List.find?_map ..
theorem clean_nearTag : (clean w).nearTag e d j = (w.nearTag e d j).map norm := List.find?_map ..
theorem clean_run : (clean w).run d j = (w.run d j).map trim := List.find?_map ..
theorem clean_nearTagged : (clean w).NearTagged e d ↔ w.NearTagged e d := by
  simp only [World.NearTagged, clean_nearTag, Option.isSome_map]
theorem clean_tagged : (clean w).Tagged e d ↔ w.Tagged e d := by simp only [World.Tagged, clean_tag, Option.isSome_map]
theorem clean_tests : (clean w).Tests j e d ↔ w.Tests j e d := by
  unfold World.Tests; split_ifs
  exacts [clean_tagged .., clean_nearTagged ..]
theorem clean_dealing (x) : ((clean w).nearTag e d j).elim 0 (·.dealing x) = (w.nearTag e d j).elim 0 (·.dealing x) := by
  rw [clean_nearTag]; cases w.nearTag e d j <;> rfl
theorem near_fst : d.near.1 = d.1 := by unfold Digest.near; split <;> rfl
theorem held_fst : (d.held j).1 = d.1 := by unfold Digest.held; split_ifs; exacts [rfl, near_fst d]
theorem tag_spec {w : World G} {e d j τ} (h : w.tag e d j = some τ) : τ.party = j ∧ τ.echo = e ∧ τ.dg.held j = d.held j := by
  simpa using List.find?_some (show w.tags.find? _ = _ from h)
theorem clean_coin (h : e ∈ [Echo.one, .two, .three]) : (clean w).coin e d = w.coin e d := by
  unfold World.coin
  cases hi : (honest d.1.old).head? with
  | none => rfl
  | some i =>
    rw [Option.bind_some, Option.bind_some, clean_tag]
    cases ht : w.tag e d i with
    | none => rfl
    | some τ =>
      have := tag_spec ht
      have e1 : τ.dg.1 = d.1 := by rw [← held_fst τ.dg i, this.2.2, held_fst]
      simp only [Option.map_some, Option.bind_some, norm, e1, hi, this.1, this.2.1, h, and_self, if_true]
theorem final_coin (h : ∀ τ ∈ w.tags, τ.echo = .final → τ.coin = none) : w.coin .final d = (0, 0, 1, 0) := by
  unfold World.coin
  cases (honest d.1.old).head? with
  | none => rfl
  | some i =>
    rw [Option.bind_some]
    cases ht : w.tag .final d i with
    | none => rfl
    | some τ => rw [Option.bind_some, h τ (List.mem_of_find?_eq_some ht) (tag_spec ht).2.1]; rfl
theorem rid_fst : d.rid.1 = d.1 := rfl
theorem clean_holds : (clean w).holds d j = w.holds d j := by
  unfold World.holds
  split_ifs with h
  · rw [show (clean w).runs = w.runs.map trim from rfl, List.find?_map]
    show (Option.map trim (w.runs.find? fun a => a.party = j ∧ a.dg.rid.near = d.rid.near)).elim _ _ = _
    cases ht : w.runs.find? fun a => a.party = j ∧ a.dg.rid.near = d.rid.near with
    | none => rfl
    | some a =>
      have : a.party = j ∧ a.dg.rid.near = d.rid.near := by simpa using List.find?_some ht
      have e1 : a.dg.1 = d.1 := by rw [← rid_fst a.dg, ← near_fst, this.2, near_fst, rid_fst]
      exact if_pos (by rw [this.1, e1]; exact h)
  · exact sum_congr rfl fun i _ => clean_dealing ..
theorem clean_entry (ρ : Rules G) (s s' : Crs G) (a : Run G) : (clean w).entry ρ s (trim a) = w.entry ρ s' a := by
  have k (j) : ((clean w).run a.dg j).bind (·.kept) = ((w.run a.dg j).bind (·.kept)).map ({ · with given := 0 }) := by
    rw [clean_run]; cases w.run a.dg j <;> rfl
  have k1 (j) : (((clean w).run a.dg j).bind (·.kept)).elim 0 (·.σ) = ((w.run a.dg j).bind (·.kept)).elim 0 (·.σ) := by
    rw [k]; cases (w.run a.dg j).bind (·.kept) <;> rfl
  have k2 (j) : (((clean w).run a.dg j).bind (·.kept)).elim 0 (·.lo.2.2) = ((w.run a.dg j).bind (·.kept)).elim 0 (·.lo.2.2) := by
    rw [k]; cases (w.run a.dg j).bind (·.kept) <;> rfl
  unfold World.entry
  show _ = _
  simp only [show (trim a).dg = a.dg from rfl, k1, k2, funext (clean_holds w a.dg), show (trim a).kept = a.kept.map ({ · with given := 0 }) from rfl]
  cases a.kept <;> rfl
def shown (a : Run G) : Party G × Digest G × Option Echo := (a.party, a.dg, a.wait.bind (·.1))
theorem shown_trim (a : Run G) : shown (trim a) = shown a := by unfold shown trim; cases a.wait <;> rfl
theorem clean_look : (clean w).runs.map shown = w.runs.map shown := by
  simp only [clean, List.map_map, comp_def, shown_trim]

/-- The code that waits in both forms is the same but for what the party does not read. -/
def Waits (left : Option ℕ) (a' a : Run G) : Prop := ∀ e k' k, a'.wait = some (e, k') → a.wait = some (e, k) → ∃ rank four, ∀ r' r,
  Hears (a.party ∈ a.dg.1.old) (a.party ∈ a.dg.1.new) e r' r → Twins (a.party ∈ a.dg.1.old) (a.party ∈ a.dg.1.new)
    (Ends (a.party ∈ a.dg.1.new)) ⟨a.dg.2.length + 1, rank, left, four⟩ (k' r') (k r)
structure Alike (n : ℕ → Option ℕ) (w' w : World G) : Prop where
  eq : clean w' = clean w
  waits : ∀ c a' a, w'.runs[c]? = some a' → w.runs[c]? = some a → Waits (n c) a' a
  final' : ∀ τ ∈ w'.tags, τ.echo = .final → τ.coin = none
  final : ∀ τ ∈ w.tags, τ.echo = .final → τ.coin = none
variable {w e d j} {w' : World G} {n : ℕ → Option ℕ}
theorem Alike.runs (h : Alike n w' w) : w'.runs.map trim = w.runs.map trim := congrArg World.runs h.eq
theorem Alike.length (h : Alike n w' w) : w'.runs.length = w.runs.length := by simpa using congrArg List.length h.runs
theorem Alike.get (h : Alike n w' w) (c : ℕ) : w'.runs[c]?.map trim = w.runs[c]?.map trim := by
  rw [← List.getElem?_map, h.runs, List.getElem?_map]
theorem Alike.look (h : Alike n w' w) : w'.runs.map shown = w.runs.map shown := by rw [← clean_look, h.eq, clean_look]
theorem Alike.coin (h : Alike n w' w) (he : e ≠ .four) : w'.coin e d = w.coin e d := by
  by_cases f : e = .final
  · rw [f, final_coin _ _ h.final', final_coin _ _ h.final]
  · have : e ∈ [Echo.one, .two, .three] := by cases e <;> simp_all
    rw [← clean_coin _ _ _ this, h.eq, clean_coin _ _ _ this]
/-- Run `c` and the tags change alike. -/
theorem Alike.set (h : Alike n w' w) {c : ℕ} {a' a : Run G} {τ' τ : List (Tag G)} {left} (e : trim a' = trim a) (k : Waits left a' a)
    (t : τ'.map norm = τ.map norm) (f' : ∀ x ∈ τ', x.echo = .final → x.coin = none) (f : ∀ x ∈ τ, x.echo = .final → x.coin = none) :
    Alike (update n c left) { w' with runs := w'.runs.set c a', tags := τ' ++ w'.tags } { w with runs := w.runs.set c a, tags := τ ++ w.tags } := by
  have h1 : w'.tags.map norm = w.tags.map norm := congrArg World.tags h.eq
  have h2 : w'.fours = w.fours := (congrArg World.fours h.eq :)
  have h3 : w'.passed = w.passed := (congrArg World.passed h.eq :)
  refine ⟨by simp only [clean, List.map_set, List.map_append, h.runs, e, t, h1, h2, h3], fun i b' b hb' hb => ?_,
    fun x hx => (List.mem_append.1 hx).elim (f' x) (h.final' x), fun x hx => (List.mem_append.1 hx).elim (f x) (h.final x)⟩
  by_cases hc : c = i
  · subst hc
    rw [List.getElem?_set_self'] at hb hb'
    obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.1 hb'
    rw [update_self]; exact k
  · rw [List.getElem?_set_ne hc] at hb hb'
    rw [update_of_ne (Ne.symm hc)]; exact h.waits i _ _ hb' hb
theorem Alike.push (h : Alike n w' w) {a : Run G} (ha : a.wait = none) :
    Alike n { w' with runs := w'.runs ++ [a] } { w with runs := w.runs ++ [a] } := by
  have h1 : w'.tags.map norm = w.tags.map norm := congrArg World.tags h.eq
  have h2 : w'.fours = w.fours := (congrArg World.fours h.eq :)
  have h3 : w'.passed = w.passed := (congrArg World.passed h.eq :)
  refine ⟨by simp only [clean, List.map_append, h.runs, h1, h2, h3], fun i b' b hb' hb => ?_, h.final', h.final⟩
  by_cases hi : i < w.runs.length
  · rw [List.getElem?_append_left hi] at hb
    rw [List.getElem?_append_left (h.length ▸ hi)] at hb'
    exact h.waits i _ _ hb' hb
  · rw [List.getElem?_append_right (not_lt.1 hi)] at hb
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hb)
    intro e k' k _ c; rw [ha] at c; cases c
/-- The count of a run that waits for nothing may change. -/
theorem Alike.idle (h : Alike n w' w) {c left} (hc : ∀ a, w.runs[c]? = some a → a.wait = none) : Alike (update n c left) w' w :=
  ⟨h.eq, fun i a' a ha' ha => by
    by_cases e : i = c
    · subst e; intro _ _ _ _ x; rw [hc a ha] at x; cases x
    · rw [update_of_ne e]; exact h.waits i _ _ ha' ha, h.final', h.final⟩
end MoulinUnaided.EngineWire
