import MoulinCores.Proof.Engine.KeyedFirst.Plan

/-! # First kind on keys: the last game is the game on the functionality -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire.First (Label Lot Twin Tag Named Table Desk look testing)
open MoulinCores.Wire (Rings)
open Frame.Supply (Port Post stacked)
open First.Swap (hosting barePorts play_eq play_passing)
open Run.Keyed (starPr)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  (L : Later K) {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts)

/-- A message comes from the signer that the call names, and it is no answer. -/
theorem note_some {R : Rings p} {W : Desk R} {named pool Bk} {x : MoulinCores.Call p} {r j l} (h : (W.note named pool Bk x r).2 = some (j, l)) :
    sender x = some j ∧ ∀ a v e, l ≠ .answer a v e := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try cases h
  cases x <;> rcases r with _ | r <;> try cases h
  · exact ⟨rfl, nofun⟩
  · simp only [Desk.note] at h
    split at h <;> cases h
    exact ⟨rfl, nofun⟩
  · obtain ⟨v, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact ⟨rfl, nofun⟩
theorem booked_some {x s r j l req} (h : (booked (F := F) (C := C) (C' := C') x s r).2 = some ((j, l), req)) : sender x = some j ∧ ∀ a v e, l ≠ .answer a v e := by
  obtain ⟨m, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact note_some e
theorem extra_eq (u : Side Z) (j) {l : Label F.rings} (h : ∀ a v e, l ≠ .answer a v e) : extra panel L Z w u j l = u.2.added panel L (keyAt L Z w u.1 j) j l := by
  cases l <;> first | rfl | exact absurd rfl (h _ _ _)
theorem lifted_call {β : Type} (x : First.Code F (F.setting C C').Both (Both.Ans _) β) : lifted call x = x := by
  refine Eq.trans (congrArg (x.via ·) (funext ?_)) (via_self x)
  rintro ((c | z) | z) <;> rfl

theorem host_right (key : Key) (c) (u : Full Z) :
    (fun r => (r.1, (r.2.1.2, r.2.1.1))) <$> hostBy panel X L opens Z w ν N key (right panel Z) c u =
      stacked (relay panel X L opens Z w) (hosting panel N ν (barePorts F C C') key) c (u.1.2, u.1.1) := by
  have plain (h : hostBy panel X L opens Z w ν N key (right panel Z) c u = (fun r => (r.1, r.2, u.2)) <$> lifted call (common panel X L opens Z w ν N key c u.1)) :
      (fun r => (r.1, (r.2.1.2, r.2.1.1))) <$> hostBy panel X L opens Z w ν N key (right panel Z) c u =
        stacked (relay panel X L opens Z w) (hosting panel N ν (barePorts F C C') key) c (u.1.2, u.1.1) := by
    rw [h, lifted_call, common, Functor.map_map, Functor.map_map]; rfl
  rcases c with _ | (_ | _ | _ | _ | ⟨j, m, x⟩ | _ | ⟨x, reply⟩ | ⟨j, y, x⟩ | ⟨a, j, e⟩ | _) | _ <;> try exact plain rfl
  all_goals clear plain
  · simp only [hostBy, collectBy, right, lifted_call, common, stacked, _root_.map_bind, bind_map_left]
    refine (congrArg _ (funext fun r => ?_)).trans (bind_pure_comp ..)
    split <;> rfl
  · simp only [hostBy, lateBy, stacked, relay]
    by_cases g : ∀ j, sender x = some j → j ∈ u.1.2.2.keyed
    swap
    · rw [if_neg g, if_neg fun h => g h.2.2]; rfl
    rw [if_pos g, serve_seq, serve_call, _root_.map_bind]
    simp only [hosting, First.turn]
    by_cases a : Frame.Late x ∧ (desk u.1.1.base.toFront u.1.1.more).Admits N x
    swap
    · rw [if_neg a, if_neg fun h => a ⟨h.1, h.2.1⟩]
      cases sender x <;> rfl
    rw [if_pos a, if_pos ⟨a.1, a.2, g⟩, _root_.map_bind, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun r => ?_)
    have e := @booked_some p F C C' x u.1.1 r
    revert e
    simp only [booked]
    generalize (Option.bind _ _ : Option ((p.Party × Label F.rings) × MoulinCores.Request p)) = o
    generalize testing r.2 x r.1 = t
    intro e
    obtain _ | ⟨⟨j, l⟩, req⟩ := o
    · obtain _ | ⟨a, j, v⟩ := t
      · cases sender x <;> rfl
      · simp only [_root_.map_bind, LawfulMonad.bind_assoc, pure_bind, map_pure]
        refine congrArg _ (funext fun T => ?_)
        cases sender x <;> rfl
    · simp only [right, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind, map_pure, (e rfl).1, extra_eq panel L Z w _ _ (e rfl).2]
      refine congrArg _ (funext fun m => ?_)
      cases l <;> rfl
  · simp only [hostBy, depositBy, stacked, relay]
    by_cases g : j ∈ u.1.2.2.keyed
    swap
    · rw [if_neg g, dif_neg fun h => g h.1]; rfl
    rw [if_pos g, serve_map, serve_call, Functor.map_map]
    simp only [hosting, First.turn]
    by_cases a : ∃ c, Deposits panel C u.1.1.base.toFront u.1.1.more j y c
    · rw [dif_pos a, dif_pos ⟨g, a⟩, Functor.map_map, Functor.map_map]; rfl
    · rw [dif_neg a, dif_neg fun h => a h.2]; rfl
  · simp only [hostBy, answerBy, stacked, relay, serve_map, serve_call, Functor.map_map, hosting, First.turn]
    split
    · next v r h₁ h₂ =>
      simp only [h₁, h₂]
      split
      · rfl
      · rw [Functor.map_map, Functor.map_map]; rfl
    · next h =>
      split
      · next v r h₁ h₂ => exact (h v r h₁ h₂).elim
      · rfl

variable {Y : Type} (show' : Vec 5 ℤ → PMF Y)
theorem play_right (P : Y → Caller K B RB (Bytes × Sig)) : Prod.fst <$> playBy panel X L opens Z w ν N (right panel Z) show' P =
    play panel N ν (barePorts F C C') show' fun o => Prod.fst <$> (P o).serve (relay panel X L opens Z w) (K.first Z w, {}) := by
  have out {Y : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {Q : Type} {A : Q → Type} {γ δ : Type} (f : γ → δ) (x : Prog (Q ⊕ Y) (Two A U) γ) :
      f <$> aside ν x = aside ν (f <$> x) := by simp only [aside, serve_map, Functor.map_map]
  rw [play_eq, playBy, out, out]
  congr 2
  simp only [inner, _root_.map_bind, serve_map, Run.Stack.serve_stacked, bind_map_left]
  refine congrArg _ (funext fun key => congrArg _ (funext fun o => ?_))
  rw [← serve_abs (fun u : Full Z => (u.1.2, u.1.1)) (host_right panel X L opens Z w ν N key) (P o) (({}, K.first Z w, {}), fun _ _ _ => none, []), bind_map_left]
  rfl

theorem stepRight : StepRight := fun p F panel C C' K X L N ν Y show' B RB opens Z P => by
  rw [starPr, onRuns, funext fun y => through_eq panel X L opens Z (P y), ← (Stack.play_draw panel N ν _ _ _).pr, via_bind, via_sample]
  refine congrArg _ (congrArg _ (funext fun w => ?_))
  rw [play_right, play_passing]

end MoulinCores.Run.First.Keyed
