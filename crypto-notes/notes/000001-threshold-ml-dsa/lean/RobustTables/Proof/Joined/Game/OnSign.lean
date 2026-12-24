import RobustTables.Proof.Joined.Game.Shared
import RobustTables.Proof.Joined.Game.KeepsCore
import RobustTables.Proof.Sworn.Truth
import RobustTables.Proof.Sworn.Rows
import RobustTables.Proof.Sworn.RowWide

/-! # An end signs the sketch of its pair -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding law_byFun gives_fixed law_foldlM foldl_masks)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open MoulinCores (coupled_maps)
namespace Signing
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g g' : Fns J C} {N : Note J C} {ε : ℝ}

/-- The test on a held list changes the record of ideal signatures alone. -/
theorem false_holds (fine : X.Fine C U.1 ε) {l : Left J C} {u O L b s} (h : Tied U w key g l ((u, O), L, b, N, s, ())) (B : J.Board) (j n i) :
    ∃ s', lawWith (inner U w Q key g) ((falsePorts B).holds j n i) (N, s, ()) = .pure (Holding s.1.1 j n i, N, s', ()) ∧
      Tied U w key g l ((u, O), L, b, N, s', ()) := by
  obtain ⟨S, e⟩ := fixed_sign (C := C) U Q key (low g) s.1.1 j n i
  have k := (keepsCore p X J C U w Q ε key (low g) fine).2 (.late (.sign j n i)) s _ s.1.2.2 h.kept nofun
    (Holding s.1.1 j n i, s.1.1.1, { s.1.1.2.1 with signed := S }, s.1.1.2.2) (by rw [e]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
  refine ⟨(((s.1.1.1, { s.1.1.2.1 with signed := S }, s.1.1.2.2), s.1.2), s.2), ?_, h.state, h.records, h.oath, h.said, h.book, h.tracks, k.1,
    h.books.grow (List.Subset.refl _) k.2⟩
  exact (inner_play U w Q key g N s _).trans (by rw [below_plain U w Q key _ s rfl e, PMF.pure_map])
/-- A signature on the sketch of the pair. -/
theorem signed {s O L} {b : Keys J.Y} (h : Books U w key g s O L b N) {j l d} (a : Asked g N (.sketch s(j, l) d)) : Books U w key g s O L { b with
    signed := (j, J.Y.code (.sketch j (more g (.sketch s(j, l) d)) (After.sketchOf C (wiresOf (low g)) (latesOf (low g)) d s(j, l)))) :: b.signed } N := by
  refine ⟨h.fair, h.shown, fun i m e => ?_, h.proved, h.first⟩
  rcases List.mem_cons.1 e with e | e
  · cases e; exact .inr ⟨l, d, rfl, a⟩
  · exact h.signed i m e
end Signing
open Signing

theorem onSign : OnSign := by
  rintro p X J _ _ C U w Q ε key g g' _ fine ok k ⟨j, l, d, mine, ψ, rfl⟩ ⟨⟨s₀, K, O₀⟩, L, b₀, ⟨⟩⟩ ⟨⟨u, O⟩, L', b, N, s, ⟨⟩⟩ h
  obtain rfl : s₀ = wiped s := h.state
  obtain rfl : O₀ = O := h.oath
  obtain rfl : b₀ = b := h.book
  rw [left_deed (x := .sign ..) fun _ => nofun, right_deed (x := .sign ..) fun _ => nofun]
  simp only [deed, lawWith_map, PMF.map_comp, signing]
  by_cases hj : j ∈ C
  · simp only [if_pos hj, lawWith_pure, PMF.pure_map]
    exact .pure (.inr ⟨rfl, h⟩)
  obtain ⟨s', e, h'⟩ := false_holds (Q := Q) fine h u.1 j d.view.list.coin l
  simp only [if_neg hj]
  rw [tower_port_seq (v := Told s.1.1 j (.inr (.row d mine ψ))) (t' := ()) _ _ _ _ _ rfl,
    tower_port_seq (v := Holding s.1.1 j d.view.list.coin l) (t' := ()) _ _ _ _ _ rfl,
    tower_port_seq _ _ _ _ _ (false_told U w Q key g' N h.kept.old hj u.1 _), tower_port_seq _ _ _ _ _ e]
  split_ifs with c
  swap
  · simp only [lawWith_pure, PMF.pure_map]
    exact .pure (.inr ⟨rfl, h'⟩)
  have v : ψ l = _ := (Sworn.truth_of (Sworn.rowsExact_of Sworn.rowKey Sworn.rowWide) p X J.Y C U.1 ε key (low g') (keysIn g') s.1.1 j fine ok.ledger
    h.kept.old).2 d mine ψ l c.1 (let ⟨a, x, _, y⟩ := c.2; ⟨a, x, y⟩)
  rw [tower_port_seq (x := (truePorts w.1 w.2 key (wiped s)).extra (.inl (.sketch s(j, l) d))) _ _ _ _ _
      (true_more k (z := .sketch s(j, l) d) (fun _ _ _ => nofun) ()),
    tower_port_seq _ _ _ _ _ (false_more u.1 (z := .sketch s(j, l) d) (fun _ _ _ => nofun) N s'), tower_sign, tower_sign, PMF.map_comp, PMF.map_comp, v]
  refine coupled_maps _ fun σ _ => .inr ⟨rfl, ?_⟩
  have h'' := h'.note (subset_noted (.sketch s(j, l) d) (more g' (.sketch s(j, l) d)) N)
  exact ⟨h''.state, h''.records, rfl, h''.said, rfl, h''.tracks, h''.kept, signed h''.books List.mem_cons_self⟩

end RobustTables.Knitting
