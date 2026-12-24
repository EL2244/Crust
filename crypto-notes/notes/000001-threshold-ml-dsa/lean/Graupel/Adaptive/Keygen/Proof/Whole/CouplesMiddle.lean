import Graupel.Adaptive.Keygen.Proof.Made.CouplesPeer
import Graupel.Adaptive.Keygen.Proof.Whole.Renames
/-! # Keys from the KEM in many sessions: the real game, with a class for each half that makes a new key -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Entire.Coupling
open Classical Finset Function Common Common.Threshold Common.Channels
open Moulin.Engine (Crs)
open Net (Seat Base)
open Rounds (Joint)
open ManyRounds (Move)
open RoundsKeyed (joint Naming Book under)
open SessionsKeyed (inner)
open Made (Label Drawn drawn spread Side)
open Made.Coupling (Mid lift readAt handing forget ground handing_forget each_fold serve_still via_family cells joined serve_onto planting draws_via)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {T N : ℕ} {J : Joint N} (loads : Table → Prop) {E : Evaluator} {F : Primitives E} (c : Count) {n : ℕ} (Q : ℕ)
  {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀} (d : Drawn n κ N) (K : RoundsKeyed.Keys (2 * n)) (s : Crs (Base N))

def low : (x : Move T (joint J (2 * n)) F ⊕ Side κ N) → SessionsKeyed.Stage T J (2 * n) F →
    Mid N n κ (Two (Move.Ans T _ F) (Side.Ans κ) x × SessionsKeyed.Stage T J (2 * n) F)
  | .inl x, u => lift ((inner T J _ loads F n Q s x u).via fun z => under J _ K (.inl z))
  | .inr (.inl z), u => (·, u) <$> lift (call (Sum.inr (Sum.inr z)))
  | .inr (.inr z), u => (·, u) <$> readAt ⟨z, none⟩
variable (T J F n κ) in
abbrev Middle := ((Book (N := N) (2 * n) × Made.Holding n N) × Made.Coupling.Numbers N n κ) × SessionsKeyed.Stage T J (2 * n) F
def middle : (x : Call T J F n κ) → Middle T J F n κ → Mid N n κ (x.Ans × Middle T J F n κ)
  | .hand j i y, (((b, w), k), u) => if j.party ∈ b.fallen ∨ (w j i).isSome then pure ((), ((b, w), k), u) else
      (fun r => ((), ((b, update w j (update (w j) i (some (spread r.1)))), r.2), u)) <$> handing d b.fallen j i y (List.finRange N) (default, k)
  | x, u => (fun r => (r.1.1, (r.1.2, u.1.2), r.2)) <$> (answer T J F n κ d K.2 x u.1.1).serve (low loads Q K s) u.2
def midRun (A : Adversary T J F n κ) : Mid N n κ Prop := do
  let r ← (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)).serve (middle loads Q d K s) (((.start _, fun _ _ => none), fun _ => none), .start T J _ F)
  lift (closing T J F c K r.1 r.2.2)

/-! ## The real game is this game -/
def beside : (x : Move T (joint J (2 * n)) F ⊕ Side κ N) → SessionsKeyed.Stage T J (2 * n) F →
    Prog (RoundsKeyed.Inner J (2 * n) ⊕ Side κ N) (Two (RoundsKeyed.Inner.Ans J _) (Side.Ans κ))
      (Two (Move.Ans T _ F) (Side.Ans κ) x × SessionsKeyed.Stage T J (2 * n) F)
  | .inl x, u => RoundsKeyed.up J _ (inner T J _ loads F n Q s x u) | .inr z, u => (·, u) <$> call (Sum.inr z)
theorem low_forget (x) (u : SessionsKeyed.Stage T J (2 * n) F) :
    (low (κ := κ) loads Q K s x u).via forget = (beside loads Q s x u).via (ground K) := by
  rcases x with x | z | z
  · simp only [low, beside, lift, RoundsKeyed.up, via_via, via_call]; rfl
  · rfl
  · rfl
theorem middle_forget (x) (u : Middle T J F n κ) : (fun r => (r.1, r.2.1.1, r.2.2)) <$> (middle loads Q d K s x u).via forget =
    ((fun r => (r.1.1, r.1.2, r.2)) <$> (answer T J F n κ d K.2 x u.1.1).serve (beside loads Q s) u.2).via (ground K) := by
  have plain : (fun r => (r.1, r.2.1.1, r.2.2)) <$> ((fun r => (r.1.1, (r.1.2, u.1.2), r.2)) <$>
      (answer T J F n κ d K.2 x u.1.1).serve (low loads Q K s) u.2 : Mid N n κ (x.Ans × Middle T J F n κ)).via forget =
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (answer T J F n κ d K.2 x u.1.1).serve (beside loads Q s) u.2).via (ground K) := by
    simp only [via_map, via_serve, low_forget, Functor.map_map]
  obtain ⟨⟨⟨b, w⟩, k⟩, u⟩ := u
  cases x with
  | hand j i y =>
    simp only [middle, answer]
    split_ifs
    · rfl
    have := handing_forget d b.fallen j i y _ (default, k) (List.nodup_finRange N) fun _ _ => rfl
    rw [← each_fold] at this
    rw [bind_pure_comp, serve_map, serve_still (g := fun p : Seat N => if p = j then pure (default : Naming (2 * n)) else do
      let a : Key ← call (R := Two (RoundsKeyed.Inner.Ans J _) (Side.Ans κ)) (.inr (.inr (κ.decaps (d.1 j).2 (y p), p, j, y p, (d.2 (j, i, p)).1)))
      let a' : Key ← call (R := Two (RoundsKeyed.Inner.Ans J _) (Side.Ans κ)) (.inr (.inr ((d.2 (j, i, p)).2, j, p, (d.2 (j, i, p)).1, y p)))
      pure (.inr (a + a'))) fun p => by split_ifs <;> rfl]
    simp only [via_map, Functor.map_map, via_family, via_ite]
    erw [← this, Functor.map_map]
  | _ => exact plain
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws in
theorem forge_eq (A : Adversary T J F n κ) : .ofReal (forge T J loads F c n Q κ A) = mean (drawn n κ) fun d => mean (unif _) fun K =>
    mean (Moulin.Engine.distM 0 (Moulin.Engine.crs (G := Base N))) fun s => mean (unif ((Party × Party) × Fin (2 * n + 1) → Key)) fun v =>
      win (Keygen.Links.both (cells N) (Keygen.Links.Plant.planted v)) (midRun loads c Q d K s A) (fun _ => none, fun _ => none, fun _ => False) := by
  rw [forge, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ((mean_lawWith_sample_seq ..).trans (mean_congr _ fun d _ => (mean_lawWith_sample_seq ..).trans (mean_congr _ fun K _ => ?_)))
  have body : (SessionsKeyed.played T J (2 * n) loads F c n Q fun s => Prod.fst <$>
      (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)).serve (answer T J F n κ d K.2) (.start _, fun _ _ => none)).via (ground K) =
      Moulin.Engine.draws Moulin.Engine.crs >>= fun s => (midRun loads c Q d K s A).via forget := by
    rw [SessionsKeyed.played, via_bind, draws_via]
    refine bind_congr fun s => Eq.trans (congrArg (fun h => (Prog.serve h _ _ >>= _).via (ground K))
      (show _ = beside loads Q s from funext₂ fun x u => by cases x <;> rfl)) ?_
    have e := serve_onto (fun u : Middle T J F n κ => (u.1.1, u.2)) (h := fun x u => (middle loads Q d K s x u).via forget)
      (h' := fun x u => ((fun r => (r.1.1, r.1.2, r.2)) <$> (answer T J F n κ d K.2 x u.1).serve (beside loads Q s) u.2).via (ground K))
      (middle_forget loads Q d K s)
      (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)) (((.start _, fun _ _ => none), fun _ => none), .start T J _ F)
    rw [midRun, via_bind, via_bind, serve_map]
    erw [serve_serve_pair]
    rw [via_map, via_map, via_serve, via_serve]
    erw [← e]
    rw [Functor.map_map, Functor.map_map, bind_map_left]
    refine bind_congr fun r => ?_
    simp only [lift, closing, RoundsKeyed.up, via_via, via_call]
    rfl
  refine Eq.trans ?_ ((congrArg (fun p => mean (lawWith (joined N κ) p fun _ => none) fun r => ind r.1) body).trans
    ((Net.mean_draws ..).trans (mean_congr _ fun s _ => ?_)))
  · exact congrArg (fun g => mean (lawWith (joined N κ) (Prog.via g _) fun _ => none) fun r => ind r.1)
      (funext fun z => by rcases z with z | z | z <;> rfl)
  exact planting _
end Graupel.Adaptive.Keygen.Entire.Coupling
