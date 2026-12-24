import RobustTools.Proof.BatchToPlan
/-! An order of acts that is not strict does not read which sums are fixed. -/
noncomputable section
namespace RobustTools.Proof.Batch.Values
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {Q τ : Type} {R : Q → Type}

/-- The core that marks no sum as fixed. -/
def mute (k : E.Core Q R τ) : E.Core Q R τ := { k with entry m i n c u x := (fun r => ((r.1.1, False), r.2)) <$> k.entry m i n c u x }
def flat (m : E.Mem) : E.Mem := { m with tally := { m.tally with tight := fun _ => False } }

variable {hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)} {hash' : E.Hash → Prog Q R G.Dg} {k : E.Core Q R τ}
  (he : ∀ m, k.entry (flat m) = k.entry m) (hs : ∀ m, k.shows (flat m) = k.shows m)
include he

theorem commits_mute (m i n check u x) : (fun r => (r.1, flat r.2.1, r.2.2)) <$> commits' X hash' k m i n check u x =
    commits' X hash' (mute k) (flat m) i n check u x := by
  unfold commits'
  dsimp only
  by_cases o : m.tally.Open (tag check u.view) i (frame X check u.req.prog u.view)
  · rw [if_pos o, if_pos (show (flat m).tally.Open _ _ _ from o)]
    simp only [mute, he, map_bind, bind_map_left, Committing.State.commitTo, via_bind, via_pure, bind_assoc, pure_bind, map_pure]
    refine bind_congr fun y => bind_congr fun s => bind_congr fun g => congrArg pure ?_
    simp only [flat, Committing.State.put, Mem.put, update_eq_self]
  · rw [if_neg o, if_neg (show ¬ (flat m).tally.Open _ _ _ from o)]
    rfl

include hs
theorem front_mute (c : E.Call) (m : E.Mem) (x : τ) : (fun r => (r.1, flat r.2.1, r.2.2)) <$> Extra.front X hash hash' k False c (m, x) =
    Extra.front X hash hash' (mute k) False c (flat m, x) := by
  have lat (m a) : latches hash' False (flat m) a = (fun r => (r.1, flat r.2)) <$> latches hash' False m a := by
    simp only [latches, Functor.map_map]; rfl
  rcases c with (z | z) | c
  · simp only [Extra.front, Functor.map_map]
  · simp only [Extra.front, Functor.map_map]
  cases c with
  | fix => simp only [Extra.front, mute, Functor.map_map]
  | draw => simp only [Extra.front, mute, Functor.map_map]
  | result => simp only [Extra.front, mute, Functor.map_map]
  | start i y priv =>
    simp only [Extra.front, map_bind]
    refine bind_congr fun r => ?_
    rcases r with ⟨_ | ⟨n, q, rid⟩, y'⟩
    · rfl
    · simp only [← commits_mute he, Functor.map_map]
  | root i n ρ =>
    simp only [Extra.front, show (flat m).runs = m.runs from rfl]
    rcases m.runs i n with _ | u
    · rfl
    · simp only [Option.elim]
      split_ifs <;> try rfl
      have this (κ) : (flat m).tally.reveal κ i ρ = ((m.tally.reveal κ i ρ).1, { (m.tally.reveal κ i ρ).2 with tight := fun _ => False }) := by
        simp only [Committing.State.reveal, show (flat m).tally.seat = m.tally.seat from rfl]
        split
        · split_ifs <;> rfl
        · rfl
      rw [this]; rfl
  | pads i n r =>
    simp only [Extra.front, show (flat m).runs = m.runs from rfl]
    rcases m.runs i n with _ | u
    · rfl
    · simp only [Option.elim]; split_ifs <;> rfl
  | entry i n =>
    simp only [Extra.front, show (flat m).runs = m.runs from rfl]
    rcases m.runs i n with _ | u
    · rfl
    · simp only [Option.elim]
      split_ifs <;> try rfl
      simp only [Committing.State.give, show (flat m).tally.seat = m.tally.seat from rfl, show (flat m).tally.freed = m.tally.freed from rfl]
      split
      · split_ifs <;> rfl
      · rfl
  | list i n l =>
    have test (κ) : (flat m).tally.test κ False i l = (fun r => (r.1, { r.2 with tight := fun _ => False })) <$> m.tally.test κ False i l := by
      simp only [Committing.State.test, show (flat m).tally.seat = m.tally.seat from rfl]
      split
      · split
        · split_ifs
          · simp only [Functor.map_map, false_imp_iff]; rfl
          · rfl
        · rfl
      · rfl
    simp only [Extra.front, show (flat m).runs = m.runs from rfl]
    rcases m.runs i n with _ | u
    · rfl
    · simp only [Option.elim]
      split_ifs <;> try rfl
      all_goals
        simp only [test, via_map, bind_map_left, map_bind]
        refine bind_congr fun r => ?_
        split_ifs <;> try rfl
        all_goals
          have this (a) : latches hash' False ⟨m.runs, { r.2 with tight := fun _ => False }, (flat m).locks⟩ a = _ := lat { m with tally := r.2 } a
          simp only [this, bind_map_left, map_bind, map_pure, Functor.map_map]
          rfl
  | reply i n e =>
    simp only [Extra.front, show (flat m).runs = m.runs from rfl, show (flat m).locks = m.locks from rfl]
    rcases m.runs i n with _ | u
    · rfl
    · simp only [Option.elim]
      split_ifs <;> try rfl
      all_goals
        simp only [map_bind]
        refine bind_congr fun r => ?_
        rcases r with ⟨_ | ⟨v, _ | q⟩, y'⟩
        · rfl
        · simp only [← commits_mute he, Functor.map_map]
        · rfl
  | ready i n pre =>
    simp only [Extra.front, show (flat m).runs = m.runs from rfl]
    rcases m.runs i n with _ | u
    · rfl
    · simp only [Option.elim]
      split_ifs <;> try rfl
      simp only [lat, bind_map_left, map_bind]
      refine bind_congr fun r => ?_
      split_ifs
      · simp only [Functor.map_map]; rfl
      · rfl
  | «open» i n =>
    simp only [Extra.front, show (flat m).runs = m.runs from rfl]
    rcases m.runs i n with _ | u
    · rfl
    · simp only [Option.elim]
      split_ifs <;> try rfl
      simp only [mute, hs, Functor.map_map]; rfl

omit he hs in
theorem worth_mute {M : G.Program → G.Matching} {α : Type} {k : E.Core (Ask₁ E) (Ans₁ E) τ} (he : ∀ m, k.entry (flat m) = k.entry m)
    (hs : ∀ m, k.shows (flat m) = k.shows m) (x : τ) (bad : τ → Prop) (A : Prog E.Call (Call.Ans E) α) (g : α → ℝ≥0∞) :
    worth₁ X M k False x bad A g = worth₁ X M (mute k) False x bad A g := by
  refine mean_congr _ fun t _ => ?_
  have := lawWith_abs (h := hostOf X M k False) (h' := hostOf X M (mute k) False)
    (fun s : (E.Mem × τ) × RS G × Tb₁ E => ((flat s.1.1, s.1.2), s.2)) (fun c s => by
      simp only [hostOf, under]
      rw [← front_mute he hs, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl) A ((.start, x), ((realFirst t, Tape.first), .start), fun _ => none)
  have e := congrArg (mean · fun r : α × (E.Mem × τ) × RS G × Tb₁ E => if bad r.2.1.2 then 1 else g r.1) this
  rwa [mean_map] at e

end RobustTools.Proof.Batch.Values
