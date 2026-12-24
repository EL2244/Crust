import ExactSeeds.Prep.Proof.KeyDrawsWalk
/-! # The places that the simulator of the engine asks for, and the runs that it keeps -/
noncomputable section
namespace ExactSeeds.Prep.Key.Draws
open Classical Finset Function Common
open SeedEngine (Setting)
open SeedEngine.Setting (put Adv grow trees advance follows spoilsBy sendsRound sends fails)
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {X : G.Profile} {ok : G.Adv → Prop}

/-- The call neither shows places nor proposes a pass. -/
def Calm : G.Adv → Prop | .show .. | .judge _ _ (some _) => False | _ => True
variable (hq : ∀ x, Calm x → ok x)
include hq
theorem hash_walk (z) : Walk ok (call (R := Adv.Ans G) (.hash z)) fun _ => True := .call (hq _ trivial)
theorem grow_walk (g j) {part} (h : ∀ i z, Walk ok (part i z) fun _ => True) (n) :
    Walk ok (grow (fun z => call (R := Adv.Ans G) (.hash z)) g j part n) fun _ => True := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih.bind fun _ _ => (h ..).bind fun _ _ => (hash_walk hq _).bind fun _ _ => trivial
theorem trees_walk (P g m l) : Walk ok (trees (fun z => call (R := Adv.Ans G) (.hash z)) P g m l) fun _ => True := by
  induction l with
  | nil => trivial
  | cons j l ih => exact (grow_walk hq _ _ (fun _ _ => Walk.pure trivial) _).bind fun _ _ => ih.bind fun _ _ => trivial
theorem advance_walk (P j v sent e) : Walk ok (advance (fun z => call (R := Adv.Ans G) (.hash z)) X P j v sent e)
    fun o => ∀ v' ∈ o, v'.rid = v.rid ∧ v'.len = v.len + 1 := by
  unfold advance
  dsimp only
  split
  · exact nofun
  have fin (c : Prop) [Decidable c] (x) : ∀ v' ∈ (if c then none else some (⟨v.rid, v.steps ++ [x]⟩ : G.View)),
      v'.rid = v.rid ∧ v'.len = v.len + 1 := by
    split_ifs <;> simp [Setting.View.len]
  refine .ite (fun _ => nofun) fun _ => (hash_walk hq _).bind fun a _ => ?_
  repeat' first
    | with_reducible refine Walk.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Walk.bind (P := fun _ => True) ?_ fun _ _ => ?_
    | exact Walk.pure (fin _ _)
    | exact Walk.pure trivial
    | exact trees_walk hq ..
    | exact (hash_walk hq _).map
theorem follows_walk (P v T) (hs : ∀ places, (∀ p ∈ places, P.round p ≤ v.len) → ok (.show v.rid places)) :
    Walk ok (follows P v T) fun _ => True := by
  unfold follows
  dsimp only
  repeat' first
    | with_reducible refine Walk.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Walk.bind (P := fun _ => True) ?_ fun _ _ => ?_
    | exact Walk.pure trivial
    | exact Walk.sample _
    | exact Walk.call (hq _ trivial)
    | exact Walk.call (hs _ fun p hp => (mem_filter.1 hp).2.1.1.le)
theorem spoilsBy_walk (D P t rid T) : Walk ok (spoilsBy D P t rid T) fun _ => True := by
  refine .ite (fun _ => (Walk.call (hq _ (by trivial))).bind fun a _ => ?_) fun _ => trivial
  split
  · trivial
  · split_ifs
    exacts [(Walk.sample _).map, trivial]
theorem sendsRound_walk (s j n L T) (hs : ∀ places, (∀ p ∈ places, L.req.prog.round p ≤ L.view.len + 1) → ok (.show L.view.rid places)) :
    Walk ok (sendsRound s j n L T) fun _ => True := by
  unfold sendsRound
  refine (Walk.call (hq _ (by trivial))).bind fun _ _ => (Walk.call (hs _ fun p hp => ?_)).bind fun _ _ => (Walk.sample _).bind fun _ _ =>
    (Walk.sample _).bind fun _ _ => (Walk.call (hq _ (by trivial))).bind fun _ _ =>
    (grow_walk hq _ _ (fun _ _ => .ite (fun _ => .pure trivial) fun _ => .sample _) _).bind fun _ _ => trivial
  have := (mem_filter.1 hp).2.1.1
  simp only [Setting.Program.when] at this
  split at this
  exacts [(Nat.succ_ne_zero _ this.symm).elim, this.le]
theorem sends_walk (M s j n L T) (hs : ∀ places, (∀ p ∈ places, L.req.prog.round p ≤ L.view.len + 1) → ok (.show L.view.rid places)) :
    Walk ok (sends X M s j n L T) fun o => o.1 ≠ .stop ∧ ∃ L', o.2.runs = put s.runs j n (.live L') ∧ L'.req = L.req ∧ L'.view = L.view :=
  .ite (fun _ => .ite (fun _ => (sendsRound_walk hq s j n L T hs).bind fun _ _ => ⟨nofun, _, rfl, rfl, rfl⟩)
    fun _ => ⟨nofun, _, rfl, rfl, rfl⟩) fun _ => (Walk.call (hq _ (by trivial))).bind fun _ _ => (Walk.call (hq _ (by trivial))).bind fun _ _ =>
      (Walk.sample _).bind fun _ _ => ⟨nofun, _, rfl, rfl, rfl⟩
theorem fails_walk (s i n) : Walk ok (fails s i n) fun s' => s'.runs = put s.runs i n .over :=
  ((Walk.call (hq _ (by trivial))).mono fun _ _ => rfl).map
end ExactSeeds.Prep.Key.Draws
