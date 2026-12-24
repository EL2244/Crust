import RobustTables.Proof.Sworn.Shared
import RobustTables.Proof.Sworn.Fits
import RobustTables.Proof.Sworn.Shapes
import RobustTables.Proof.Sworn.Truth
import RobustTables.Proof.Sworn.Rows
import RobustTables.Proof.Sworn.RowWide

/-! # Steps 1 to 3 of an account give one reply in both games -/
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
open MoulinCores (coupled_maps coupled_binds)
variable {C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {g g' : Fns Y C} {N N' : Note Y C} {s : X.State} {O : Y.Oath C} {L : Log Y C} {b : Keys Y}
  {j : p.Party} {c : X.Fore ⊕ X.Aft} {k : X.Side × Y.Streams C}
namespace Proving

/-- The record of accounts after one more. -/
def given (O : Y.Oath C) (j : p.Party) (c : X.Fore ⊕ X.Aft) (r : Option ((Y.accounting C).Talk × Option Y.Γ.Sig)) : Y.Oath C :=
  { O with proved := update O.proved j (update (O.proved j) c (some r)) }
theorem given_self (r) : (given O j c r).proved j c ≠ none := by simp [given]
theorem given_old (r) {j' c'} (h : O.proved j' c' ≠ none) : (given O j c r).proved j' c' ≠ none := by
  by_cases a : j' = j
  · subst a
    by_cases e : c' = c
    · subst e; exact given_self r
    · simpa [given, e] using h
  · simpa [given, a] using h
variable (C' key g s j c k) in
/-- The hands of all holders in the account of `j` on the claim `c`. -/
abbrev hands : p.Party → (Y.accounting C).Hand := fun l => withKnown k.2 j (more g (.name j c)) (statementOf Y (low g) s.1 j c) l
  (handOf Y C' (worldOf key (low g) (keysIn g) s.1 s.2.2 (sourcesOf c) k.1) l)

/-- A new claim has a new digest. -/
theorem fresh (h : Books C' key g s O L b N) (m : N ⊆ N') (a : Asked g N' (.name j c)) (z : ¬ Bad (keysIn g) N') (e : O.proved j c = none) :
    L.proved j (more g (.name j c)) = none := by
  by_contra u
  obtain ⟨c', x, y, w⟩ := h.proved j _ u
  exact x ((name_inj z (m y) a w).2 ▸ e)
/-- The account of an honest party on values that it has sent keeps all promises. -/
theorem no_foul (fine : X.Fine C C' ε) (ok : Y.Ok C) (kept : Kept C C' key (low g) s) (hj : j ∉ C) (told : Told s j c)
    (e : L.proved j (more g (.name j c)) = none) : ¬ L.Fouls (.prove j (more g (.name j c)) (statementOf Y (low g) s.1 j c) (hands C' key g s j c k)) := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := shapes p X Y C C' ε (low g) s.1 j c fine ok
  have t := ((truth_of (rowsExact_of rowKey rowWide) p X Y C C' ε key (low g) (keysIn g) s j fine ok kept).1 c told).2 k.1
  rintro (u | u | u)
  · exact hj u
  · exact u e
  · refine u ⟨a₁, a₂, a₃, t _ _ fun _ => rfl, fun r => ⟨?_, (fits p X Y C C' ε k.2 fine ok).1 _ _ _ _ r, fun i hi => ?_⟩⟩
    · rw [(a₄ r).1]; exact Nat.zero_le _
    · rw [(a₄ r).2] at hi; exact absurd hi (Nat.not_lt_zero _)
/-- The records after the message. -/
theorem books_message (fine : X.Fine C C' ε) (ok : Y.Ok C) (kept : Kept C C' key (low g) s) (hj : j ∉ C) (told : Told s j c) (h : Books C' key g s O L b N)
    (m : N ⊆ N') (a : Asked g N' (.name j c)) (z : ¬ Bad (keysIn g) N') (e : O.proved j c = none) (r t) :
    Books C' key g s (given O j c r) (proved L j (more g (.name j c)) (statementOf Y (low g) s.1 j c) (hands C' key g s j c k) t) b N' := by
  have f := fresh h m a z e
  have h := h.grow m (.refl _ _)
  refine ⟨fun u => u.elim h.fair (no_foul fine ok kept hj told f), h.shown, fun j' x u => (h.signed j' x u).imp_left ?_, fun j' st u => ?_, h.first⟩
  · rintro ⟨src, st, S, t', k', x₁, x₂, x₃, x₄, x₅⟩
    refine ⟨src, st, S, t', k', x₁, x₂, x₃, x₄, ?_⟩
    rw [proved_proved, if_neg, x₅]
    rintro ⟨rfl, rfl⟩
    rw [f] at x₅; cases x₅
  · rw [proved_proved] at u
    split_ifs at u with w
    · obtain ⟨rfl, rfl⟩ := w
      exact ⟨c, given_self r, a, rfl⟩
    · obtain ⟨c', x, y⟩ := h.proved j' st u
      exact ⟨c', given_old r x, y⟩
/-- The prover signs its own summary. -/
theorem books_signed (h : Books C' key g s O L b N) {src st S t} (fix : O.fixed = some k) (named : Named s.1 src)
    (a : Asked g N (.summary ⟨j, src, st, S, t, fun _ => [], fun _ => (0, 0)⟩))
    (e : L.proved j st = some (S, fun l => withKnown k.2 j st S l (handOf Y C' (worldOf key (low g) (keysIn g) s.1 s.2.2 src k.1) l), some t)) :
    Books C' key g s O L { b with signed := (j, Y.code (.summary j (more g (.summary ⟨j, src, st, S, t, fun _ => [], fun _ => (0, 0)⟩)))) :: b.signed } N := by
  refine ⟨h.fair, h.shown, fun j' x u => ?_, h.proved, h.first⟩
  rcases List.mem_cons.1 u with u | u
  · cases u
    exact .inl ⟨src, st, S, t, k, rfl, a, fix, named, e⟩
  · exact h.signed j' x u
end Proving
open Proving

theorem onProve : OnProve := by
  rintro p X Y C C' Q ε key g g' _ fine ok link ⟨j, c, rfl⟩ ⟨⟨s₀, fix, done⟩, L, b, ⟨⟩⟩ ⟨⟨u, O₀⟩, L', b₀, N, s, ⟨⟩⟩ tied
  obtain ⟨e₁, e₂, said, e₃, tracks, kept, books⟩ := id tied
  dsimp only at e₁ e₂ e₃ said tracks kept books
  subst e₁ e₂ e₃
  rw [left_deed (x := .prove j c) fun _ => nofun, right_deed (x := .prove j c) fun _ => nofun]
  refine Coupled.map ?_
  simp only [deed, proving]
  cases fix with
  | none => exact .pure (.inr ⟨rfl, tied⟩)
  | some k =>
  cases old : done j c with
  | some r => exact .pure (.inr ⟨rfl, tied⟩)
  | none =>
  simp only [Option.elim_some, Option.elim_none]
  by_cases hj : j ∈ C
  · simp only [if_pos hj]; exact .pure (.inr ⟨rfl, tied⟩)
  simp only [if_neg hj]
  rw [tower_port_seq (v := Told s j c) (t' := ()) _ _ _ _ _ (by cases c <;> rfl), tower_port_seq _ _ _ _ _ (false_told C' Q key g' N kept hj u.1 c)]
  by_cases told : Told s j c
  swap
  · simp only [if_neg told]; exact .pure (.inr ⟨rfl, tied⟩)
  simp only [if_pos told]
  have named := ((truth_of (rowsExact_of rowKey rowWide) p X Y C C' ε key (low g') (keysIn g') s j fine ok kept).1 c told).1
  rw [tower_port_seq (x := (truePorts key (unsign s)).world _ _) _ _ _ _ _ (true_world link (unsign s) _ _ ()), tower_port_seq _ _ _ _ _ (true_statement link (unsign s) _ j c ()),
    tower_port_seq (x := (truePorts key (unsign s)).extra _) _ _ _ _ _ (true_more link (z := .name j c) (fun _ _ _ => nofun) ()),
    tower_port_seq _ _ _ _ _ (false_world C' Q key g' N s u.1 _ _), tower_port_seq _ _ _ _ _ (false_statement C' Q key g' N s tracks.1 j c),
    tower_port_seq _ _ _ _ _ (false_more u.1 (z := .name j c) (fun _ _ _ => nofun) N s),
    lawWith_seq, lawWith_seq, true_prove link, false_prove, PMF.bind_map, PMF.bind_map]
  refine coupled_binds _ fun t _ => ?_
  have m := subset_noted (.name j c) (more g' (.name j c)) N
  have a : Asked g' (noted (.name j c) (more g' (.name j c)) N) (.name j c) := List.mem_cons_self
  cases t with
  | none =>
    refine .pure (or_iff_not_imp_left.2 fun z => ⟨rfl, rfl, rfl, said, rfl, tracks, kept, ?_⟩)
    exact books_message fine ok kept hj told books m a z old none none
  | some t =>
    simp only [comp_apply, Option.elim_some, LawfulMonad.bind_assoc]
    rw [tower_port_seq (x := (truePorts key (unsign s)).extra _) _ _ _ _ _ (true_more link (z := .summary _) (fun _ _ _ => nofun) ()),
      tower_port_seq _ _ _ _ _ (false_more u.1 (z := .summary _) (fun _ _ _ => nofun) _ s),
      lawWith_seq, lawWith_seq, lawWith_map, lawWith_map, tower_sign, tower_sign]
    simp only [PMF.map_comp, PMF.bind_map]
    refine coupled_binds _ fun σ _ => .pure (or_iff_not_imp_left.2 fun z => ⟨rfl, rfl, rfl, said, rfl, tracks, kept, ?_⟩)
    dsimp only [comp_apply] at z ⊢
    refine books_signed (books_message fine ok kept hj told books (List.Subset.trans m (subset_noted _ _ _)) (subset_noted _ _ _ a) z old (some (t, σ)) (some t))
      rfl named List.mem_cons_self ?_
    rw [proved_proved, if_pos ⟨rfl, rfl⟩]

end RobustTables.Sworn
