import RobustTables.Proof.Joined.Game.Shared
import RobustTables.Proof.Sworn.OnPoint

/-! # Points of a pair key go out for pairs with a corrupt end alone -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding law_byFun gives_fixed law_foldlM foldl_masks passes)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Pointing
variable {U : Sets p.Party p.f} {w : Hid J C} {key : Key} {g : Fns J C} {N : Note J C} {t : PairKeys X}

/-- A signed sketch of an honest end is the sketch of its pair. -/
theorem own_sketch (ok : J.Ok C) {s O L} {b : Keys J.Y} (h : Books U w key g s O L b N) (good : ¬ Bad t N) {j e d ψ} (hj : j ∉ C) (a : Asked g N (.sketch e d))
    (c : j ∈ b.shown ∨ (j, J.Y.code (.sketch j (more g (.sketch e d)) ψ)) ∈ b.signed) : ψ = After.sketchOf C (wiresOf (low g)) (latesOf (low g)) d e := by
  rcases h.signed _ _ (c.resolve_left fun x => hj (h.shown j x)) with ⟨_, _, _, _, _, _, x, -⟩ | ⟨l, d', x, y⟩
  · cases ok.ledger.code x
  · have x := ok.ledger.code x
    injection x with _ x₁ x₂
    obtain ⟨rfl, rfl⟩ := sketch_inj good a y x₁
    exact x₂
/-- The points of the key and of the mask of a pair with a corrupt end read known values. -/
theorem known (a : All X) (s : J.Inside C) (B : J.Board) (side d) {e} (m : Meets C e) (i : p.Party) :
    let h := hand U (worldOf w key a t s ⟨[], [d]⟩ [] side) i; let h' := hand U (falseOf C a t B ⟨[], [d]⟩ [] side) i
    (h .key (.pair e), h .key (.mask d e none), h .wide (.mask d e none)) = (h' .key (.pair e), h' .key (.mask d e none), h' .wide (.mask d e none)) :=
  Sworn.Pointing.known (Y := J.Y) (C' := U.1) (key := key) (t := t) a (F := s.1.1.1) (F' := B.front) s.1.1.2.2 side d m i
theorem check_seq {Q τ β : Type} {A : Q → Type} (ex : (z : J.Extra C) → Prog Q A z.Val) (H : (z : Q) → τ → PMF (A z × τ)) (L : Log J C) (b : Keys J.Y) (u : τ) (j m s)
    (f : Prop → J.Over C Q A β) : lawWith (tower ex H) (service (.check j m s) >>= f) (L, b, u) =
      lawWith (tower ex H) (f (J.Y.Γ.checks (b.key j).1 m s ∧ ¬ (True ∧ b.Forged j m s))) (L, b, u) := by
  rw [lawWith_seq, tower_check, PMF.pure_bind]
end Pointing
open Pointing

theorem onPoint : OnPoint := by
  rintro p X J _ _ C U w Q ε key g g' _ - ok k ⟨i, j, l, d, ψ, ψ', σ, σ', rfl⟩ ⟨⟨s₀, K, O₀⟩, L, b₀, ⟨⟩⟩ ⟨⟨u, O⟩, L', b, N, s, ⟨⟩⟩ h
  obtain rfl : s₀ = wiped s := h.state
  obtain rfl : K = u.1.records := h.records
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
  rw [tower_port_seq (x := (truePorts w.1 w.2 key (wiped s)).extra (.inl (.sketch s(j, l) d))) _ _ _ _ _
      (true_more k (z := .sketch s(j, l) d) (fun _ _ _ => nofun) ()),
    tower_port_seq _ _ _ _ _ (false_more u.1 (z := .sketch s(j, l) d) (fun _ _ _ => nofun) N s)]
  rw [check_seq, check_seq, check_seq, check_seq]
  simp only [false_imp_iff, and_true, true_imp_iff]
  by_cases m : Meets C s(j, l)
  · simp only [m, and_true]
    split_ifs
    · rw [tower_port_map _ _ _ _ _ (true_world k s ⟨[], [d]⟩ [] f.1 ()), tower_port_map _ _ _ _ _ (false_world U w Q key g' _ s u.1 _ _ _), PMF.pure_map,
        PMF.pure_map]
      exact .pure (.inr ⟨congrArg some (known _ _ _ _ _ m i), h'⟩)
    · simp only [lawWith_pure, PMF.pure_map]
      exact .pure (.inr ⟨rfl, h'⟩)
  simp only [m, and_false, if_false, lawWith_pure, PMF.pure_map]
  by_cases bad : Bad (keysIn g') (noted (.sketch s(j, l) d) (more g' (.sketch s(j, l) d)) N)
  · exact .of_forall _ fun y hy _ => by rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact .inl bad
  rw [if_neg fun y => ?_, lawWith_pure, PMF.pure_map]
  · exact .pure (.inr ⟨rfl, h'⟩)
  · have a : Asked g' (noted (.sketch s(j, l) d) (more g' (.sketch s(j, l) d)) N) (.sketch s(j, l) d) := List.mem_cons_self
    exact c.2.2 ((own_sketch ok h'.books bad (fun x => m ⟨j, by simp, x⟩) a (passes _ y.1)).trans
      (own_sketch ok h'.books bad (fun x => m ⟨l, by simp, x⟩) a (passes _ y.2)).symm)

end RobustTables.Knitting
