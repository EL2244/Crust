import RobustTables.Proof.Joined.Whole.Shared

/-! # Points of a pair key go out for pairs with a corrupt end alone -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Sworn (passes)
namespace Pointing
variable {Z : Setup E J} {g : Fns E J} {N : Note C J} {t : PairKeys Y.firm}

/-- A signed sketch of an honest end is the sketch of its pair. -/
theorem own_sketch (ok : J.Ok C) {s L O A} {b : Keys J.Y} (h : Books Z g s L O A b N) (good : ¬ Bad t N) {j e d ψ} (hj : j ∉ C) (a : Asked g N (.sketch e d))
    (c : j ∈ b.shown ∨ (j, J.Y.code (.sketch j (more g (.sketch e d)) ψ)) ∈ b.signed) : ψ = After.sketchOf C (wiresOf (mid g).low) (latesOf (mid g).low) d e := by
  rcases h.signed _ _ (c.resolve_left fun x => hj (h.shown j x)) with ⟨_, _, _, _, _, x, -⟩ | ⟨l, d', x, y⟩
  · cases ok.ledger.code x
  · have x := ok.ledger.code x
    injection x with _ x₁ x₂
    obtain ⟨rfl, rfl⟩ := sketch_inj good a y x₁
    exact x₂
/-- The points of the key and of the mask of a pair with a corrupt end read known values. -/
theorem known (a : Under E J) (s : Inside E J.toJoint) (L : Book' C C' J) (side d) {e} (m : Meets C e) (i : p.Party) :
    let h := Joint.hand C' (worldOf Z a t s L ⟨[], [], [d], []⟩ side).rest i; let h' := Joint.hand C' (falseOf Z a t L ⟨[], [], [d], []⟩ side).rest i
    (h .key (.pair e), h .key (.mask d e none), h .wide (.mask d e none)) = (h' .key (.pair e), h' .key (.mask d e none), h' .wide (.mask d e none)) := by
  simp only [Joint.hand, Firm.World.hand, worldOf, falseOf, named, List.mem_singleton, if_true, if_pos m]
theorem check_seq {Q τ β : Type} {A : Q → Type} (ex : (z : Added J C) → Prog Q A z.Val) (H : (z : Q) → τ → PMF (A z × τ)) (L : Acts C J) (b : Keys J.Y) (u : τ) (j m s)
    (f : Prop → Over J C Q A β) : lawWith (tower ex H) (service (.check j m s) >>= f) (L, b, u) =
      lawWith (tower ex H) (f (J.Y.Γ.checks (b.key j).1 m s ∧ ¬ (True ∧ b.Forged j m s))) (L, b, u) := by
  rw [lawWith_seq, tower_check, PMF.pure_bind]
end Pointing
open Pointing

theorem onPoint : OnPoint := by
  rintro p F Y C C' E J _ _ Z ε good g g' _ k ⟨i, j, l, d, ψ, ψ', σ, σ', rfl⟩ ⟨⟨s₀, L₀, O₀⟩, A, b₀, ⟨⟩⟩ ⟨⟨L, O⟩, A', b, N, s, ⟨⟩⟩ h
  obtain rfl : s₀ = wiped s := h.state
  obtain rfl : L₀ = L := h.log
  obtain rfl : O₀ = O := h.oath
  obtain rfl : b₀ = b := h.book
  rw [left_deed (x := .point ..) fun _ => nofun, right_deed (x := .point ..) fun _ => nofun]
  simp only [deed, lawWith_map, PMF.map_comp, pointing]
  rcases O₀.fixed with _ | f
  · simp only [Option.elim_none, lawWith_pure, PMF.pure_map]
    exact .pure (.inr ⟨rfl, h⟩)
  simp only [Option.elim_some]
  split_ifs with c
  swap
  · simp only [lawWith_pure, PMF.pure_map]
    exact .pure (.inr ⟨rfl, h⟩)
  have h' := h.note (subset_noted (.sketch s(j, l) d) (more g' (.sketch s(j, l) d)) N)
  rw [tower_port_seq (x := (honest Z (wiped s) L₀).extra (.inl (.sketch s(j, l) d))) _ _ _ _ _ (true_more k (z := .sketch s(j, l) d) (fun _ _ _ => nofun) ()),
    tower_port_seq _ _ _ _ _ (false_more L₀ (z := .sketch s(j, l) d) (fun _ _ _ => nofun) N s)]
  rw [check_seq, check_seq, check_seq, check_seq]
  simp only [false_imp_iff, and_true, true_imp_iff]
  by_cases m : Meets C s(j, l)
  · simp only [m, and_true]
    split_ifs
    · rw [tower_port_map _ _ _ _ _ (true_world k s L₀ ⟨[], [], [d], []⟩ f.1 ()),
        tower_port_map _ _ _ _ _ (false_world Z g' _ h.kept.ties (src := ⟨[], [], [d], []⟩) nofun _), PMF.pure_map, PMF.pure_map]
      exact .pure (.inr ⟨congrArg some (known _ _ _ _ _ m i), h'⟩)
    · simp only [lawWith_pure, PMF.pure_map]
      exact .pure (.inr ⟨rfl, h'⟩)
  simp only [m, and_false, if_false, lawWith_pure, PMF.pure_map]
  by_cases bad : Bad (keysIn g') (noted (.sketch s(j, l) d) (more g' (.sketch s(j, l) d)) N)
  · exact .of_forall _ fun y hy _ => by rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact .inl bad
  rw [if_neg fun y => ?_, lawWith_pure, PMF.pure_map]
  · exact .pure (.inr ⟨rfl, h'⟩)
  · have a : Asked g' (noted (.sketch s(j, l) d) (more g' (.sketch s(j, l) d)) N) (.sketch s(j, l) d) := List.mem_cons_self
    exact c.2.2 ((own_sketch good.ok h'.books bad (fun x => m ⟨j, by simp, x⟩) a (passes _ y.1)).trans
      (own_sketch good.ok h'.books bad (fun x => m ⟨l, by simp, x⟩) a (passes _ y.2)).symm)

end RobustTables.Whole.Knit.Hop
