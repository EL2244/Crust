import RobustTables.Proof.Sworn.Shared
import RobustTables.Proof.Sworn.Keeps
import RobustTables.Proof.Sworn.Truth
import RobustTables.Proof.Sworn.Rows
import RobustTables.Proof.Sworn.RowWide

/-! # An end signs the sketch of its pair -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open MoulinCores (coupled_maps)
namespace Signing
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g g' : Fns Y C} {N : Note Y C} {ε : ℝ}

/-- The test on a held list changes the record of ideal signatures alone. -/
theorem false_holds (fine : X.Fine C C' ε) {l : Left Y C} {u O L b s} (h : Tied C' key g l ((u, O), L, b, N, s, ())) (F : X.Front) (j n i) :
    ∃ s', lawWith (inner C' Q key g) ((falsePorts F).holds j n i) (N, s, ()) = .pure (Holding s j n i, N, s', ()) ∧
      Tied C' key g l ((u, O), L, b, N, s', ()) := by
  obtain ⟨S, e⟩ := fixed_sign C' Q key g s j n i
  have k := (keeps p X C C' Q ε key (low g) fine).2 (.late (.sign j n i)) s h.kept nofun
    (Holding s j n i, s.1, { s.2.1 with signed := S }, s.2.2) (by rw [e]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
  refine ⟨(s.1, { s.2.1 with signed := S }, s.2.2), ?_, h.state, h.oath, h.said, h.book, h.tracks, k.1, h.books.grow (List.Subset.refl _) k.2⟩
  exact (inner_play C' Q key g N s _).trans (by rw [e, PMF.pure_map])
/-- A signature on the sketch of the pair. -/
theorem signed {s O L} {b : Keys Y} (h : Books C' key g s O L b N) {j l d}  (a : Asked g N (.sketch s(j, l) d)) : Books C' key g s O L { b with
    signed := (j, Y.code (.sketch j (more g (.sketch s(j, l) d)) (After.sketchOf C (wiresOf (low g)) (latesOf (low g)) d s(j, l)))) :: b.signed } N := by
  refine ⟨h.fair, h.shown, fun i m e => ?_, h.proved, h.first⟩
  rcases List.mem_cons.1 e with e | e
  · cases e; exact .inr ⟨l, d, rfl, a⟩
  · exact h.signed i m e
end Signing
open Signing

theorem onSign : OnSign := by
  rintro p X Y C C' Q ε key g g' _ fine ok k ⟨j, l, d, mine, ψ, rfl⟩ ⟨⟨s₀, O₀⟩, L, b₀, ⟨⟩⟩ ⟨⟨u, O⟩, L', b, N, s, ⟨⟩⟩ h
  obtain rfl : s₀ = unsign s := h.state
  obtain rfl : O₀ = O := h.oath
  obtain rfl : b₀ = b := h.book
  rw [left_deed (x := .sign ..) fun _ => nofun, right_deed (x := .sign ..) fun _ => nofun]
  simp only [deed, lawWith_map, PMF.map_comp, signing]
  by_cases hj : j ∈ C
  · simp only [if_pos hj, lawWith_pure, PMF.pure_map]
    exact .pure (.inr ⟨rfl, h⟩)
  obtain ⟨s', e, h'⟩ := false_holds (Q := Q) fine h u.1 j d.view.list.coin l
  simp only [if_neg hj]
  rw [tower_port_seq (v := Told s j (.inr (.row d mine ψ))) (t' := ()) _ _ _ _ _ rfl,
    tower_port_seq (v := Holding s j d.view.list.coin l) (t' := ()) _ _ _ _ _ rfl,
    tower_port_seq _ _ _ _ _ (false_told C' Q key g' N h.kept hj u.1 _), tower_port_seq _ _ _ _ _ e]
  split_ifs with c
  swap
  · simp only [lawWith_pure, PMF.pure_map]
    exact .pure (.inr ⟨rfl, h'⟩)
  have w : ψ l = _ := (truth_of (rowsExact_of rowKey rowWide) p X Y C C' ε key (low g') (keysIn g') s j fine ok h.kept).2 d mine ψ l c.1
    (let ⟨a, x, _, y⟩ := c.2; ⟨a, x, y⟩)
  rw [tower_port_seq (x := (truePorts key (unsign s)).extra (.inl (.sketch s(j, l) d))) _ _ _ _ _ (true_more k (z := .sketch s(j, l) d) (fun _ _ _ => nofun) ()),
    tower_port_seq _ _ _ _ _ (false_more u.1 (z := .sketch s(j, l) d) (fun _ _ _ => nofun) N s'), tower_sign, tower_sign, PMF.map_comp, PMF.map_comp, w]
  refine coupled_maps _ fun σ _ => .inr ⟨rfl, ?_⟩
  have h'' := h'.note (subset_noted (.sketch s(j, l) d) (more g' (.sketch s(j, l) d)) N)
  exact ⟨h''.state, rfl, h''.said, rfl, h''.tracks, h''.kept, signed h''.books List.mem_cons_self⟩

end RobustTables.Sworn
