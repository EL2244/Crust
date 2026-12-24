import RobustTables.Proof.Joined.Game.Shared
import RobustTables.Proof.Joined.Game.Fits

/-! # Steps 1 to 3 of an account give one reply in both games -/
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
open MoulinCores (coupled_maps coupled_binds)
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g g' : Fns J C} {N N' : Note J C} {s : J.Inside C} {O : J.Oath C} {L : Log J C}
  {b : Keys J.Y} {j : p.Party} {c : J.Matter} {k : X.Side × J.Streams C} {S : J.Statement}
namespace Proving

/-- The record of accounts after one more. -/
def given (O : J.Oath C) (j : p.Party) (c : J.Matter) (r : Option ((J.accounting C).Talk × Option J.Y.Γ.Sig)) : J.Oath C :=
  { O with proved := update O.proved j (update (O.proved j) c (some r)) }
theorem given_self (r) : (given O j c r).proved j c ≠ none := by simp [given]
theorem given_old (r) {j' c'} (h : O.proved j' c' ≠ none) : (given O j c r).proved j' c' ≠ none := by
  by_cases a : j' = j
  · subst a
    by_cases e : c' = c
    · subst e; exact given_self r
    · simpa [given, e] using h
  · simpa [given, a] using h
variable (U w key g s j c k S) in
/-- The hands of all holders in the account of `j` on the matter `c`. -/
abbrev hands : p.Party → (J.accounting C).Hand := fun l => withKnown k.2 j (more g (.name j c)) S l
  (hand U (worldOf w key (low g) (keysIn g) s (sourcesOf c).1 (sourcesOf c).2 k.1) l)

/-- A new matter has a new digest. -/
theorem fresh (h : Books U w key g s O L b N) (m : N ⊆ N') (a : Asked g N' (.name j c)) (z : ¬ Bad (keysIn g) N') (e : O.proved j c = none) :
    L.proved j (more g (.name j c)) = none := by
  by_contra u
  obtain ⟨c', x, y, v⟩ := h.proved j _ u
  exact x ((name_inj z (m y) a v).2 ▸ e)
/-- The account of an honest party on true rows within the caps keeps all promises. -/
theorem no_foul (fine : X.Fine C U.1 ε) (ok : J.Ok C) (hj : j ∉ C) (caps : Allowed C S)
    (sound : Checks.Sound (G := (J.accounting C).toChecks) (flat C S) (hands U w key g s j c k S j)
      (Groups.part (G := (J.accounting C).toChecks) S [] (hands U w key g s j c k S j)))
    (e : L.proved j (more g (.name j c)) = none) : ¬ L.Fouls (.prove j (more g (.name j c)) S (hands U w key g s j c k S)) := by
  rintro (u | u | u)
  · exact hj u
  · exact u e
  · exact u ⟨caps.1, caps.2.1, caps.2.2.1, sound, fun r => ⟨caps.2.2.2 r, (fits p X J C U ε k.2 fine ok).1 _ _ _ _ r, fun i _ => ⟨_, rfl⟩⟩⟩
/-- The records after the message. -/
theorem books_message (fine : X.Fine C U.1 ε) (ok : J.Ok C) (hj : j ∉ C) (caps : Allowed C S)
    (sound : Checks.Sound (G := (J.accounting C).toChecks) (flat C S) (hands U w key g s j c k S j)
      (Groups.part (G := (J.accounting C).toChecks) S [] (hands U w key g s j c k S j)))
    (h : Books U w key g s O L b N) (m : N ⊆ N') (a : Asked g N' (.name j c)) (z : ¬ Bad (keysIn g) N') (e : O.proved j c = none) (r t) :
    Books U w key g s (given O j c r) (proved L j (more g (.name j c)) S (hands U w key g s j c k S) t) b N' := by
  have f := fresh h m a z e
  have h := h.grow m (.refl _ _)
  refine ⟨fun u => u.elim h.fair (no_foul fine ok hj caps sound f), h.shown, fun j' x u => (h.signed j' x u).imp_left ?_, fun j' st u => ?_, h.first⟩
  · rintro ⟨src, runs, st, S', t', k', x₁, x₂, x₃, x₄, x₅⟩
    refine ⟨src, runs, st, S', t', k', x₁, x₂, x₃, x₄, ?_⟩
    rw [proved_proved, if_neg, x₅]
    rintro ⟨rfl, rfl⟩
    rw [f] at x₅; cases x₅
  · rw [proved_proved] at u
    split_ifs at u with v
    · obtain ⟨rfl, rfl⟩ := v
      exact ⟨c, given_self r, a, rfl⟩
    · obtain ⟨c', x, y⟩ := h.proved j' st u
      exact ⟨c', given_old r x, y⟩
/-- The prover signs its own summary. -/
theorem books_signed (h : Books U w key g s O L b N) {src runs st t} (fix : O.fixed = some k) (named : Named s src runs)
    (a : Asked g N (.summary ⟨j, src, runs, st, S, t, fun _ => [], fun _ => (0, 0)⟩))
    (e : L.proved j st = some (S, fun l => withKnown k.2 j st S l (hand U (worldOf w key (low g) (keysIn g) s src runs k.1) l), some t)) :
    Books U w key g s O L
      { b with signed := (j, J.Y.code (.summary j (more g (.summary ⟨j, src, runs, st, S, t, fun _ => [], fun _ => (0, 0)⟩)))) :: b.signed } N := by
  refine ⟨h.fair, h.shown, fun j' x u => ?_, h.proved, h.first⟩
  rcases List.mem_cons.1 u with u | u
  · cases u
    exact .inl ⟨src, runs, st, S, t, k, rfl, a, fix, named, e⟩
  · exact h.signed j' x u
end Proving
open Proving

theorem onProve_of (truth : Truth) : OnProve := by
  rintro p X J _ _ C U w Q ε key g g' _ fine ok link ⟨j, c, rfl⟩ ⟨⟨s₀, K, fix, done⟩, L, b, ⟨⟩⟩ ⟨⟨u, O₀⟩, L', b₀, N, s, ⟨⟩⟩ tied
  obtain ⟨e₁, e₄, e₂, said, e₃, tracks, kept, books⟩ := id tied
  dsimp only at e₁ e₂ e₃ e₄ said tracks kept books
  subst e₁ e₂ e₃ e₄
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
  have known : u.1.known = s.1.2.1.known := tracks.2.1
  rw [known, show (boardOf (wiped s) u.1.records).known = s.1.2.1.known from rfl]
  by_cases no : j ∈ C ∨ s.1.2.1.known = none
  · simp only [if_pos no]; exact .pure (.inr ⟨rfl, tied⟩)
  simp only [if_neg no]
  obtain ⟨hj, stands⟩ := not_or.1 no
  rw [tower_port_seq _ _ _ _ _ (true_stated link s u.1.records j c ()), tower_port_seq _ _ _ _ _ (false_stated U w Q key g' N kept.old hj tracks.1.1 c)]
  cases hS : (statedOf (low g') s u.1.records j c).filter fun S => decide (Allowed C S) with
  | none => exact .pure (.inr ⟨rfl, tied⟩)
  | some S =>
  obtain ⟨told, caps⟩ := Option.filter_eq_some_iff.1 hS
  replace caps : Allowed C S := of_decide_eq_true caps
  obtain ⟨named, sound⟩ := truth p X J C U w ε key (low g') (keysIn g') s _ j c S fine ok kept stands told
  have sound := sound k.1 (hands U w key g' s j c k S j) fun _ => rfl
  simp only [Option.elim_some]
  rw [tower_port_seq _ _ _ _ _ (true_world link s _ _ _ ()),
    tower_port_seq (x := (truePorts w.1 w.2 key (wiped s)).extra _) _ _ _ _ _ (true_more link (z := .name j c) (fun _ _ _ => nofun) ()),
    tower_port_seq _ _ _ _ _ (false_world U w Q key g' N s u.1 _ _ _),
    tower_port_seq _ _ _ _ _ (false_more u.1 (z := .name j c) (fun _ _ _ => nofun) N s),
    lawWith_seq, lawWith_seq, true_prove link, false_prove, PMF.bind_map, PMF.bind_map]
  refine coupled_binds _ fun t _ => ?_
  have m := subset_noted (.name j c) (more g' (.name j c)) N
  have a : Asked g' (noted (.name j c) (more g' (.name j c)) N) (.name j c) := List.mem_cons_self
  cases t with
  | none =>
    refine .pure (or_iff_not_imp_left.2 fun z => ⟨rfl, rfl, rfl, rfl, said, rfl, tracks, kept, ?_⟩)
    exact books_message fine ok hj caps sound books m a z old none none
  | some t =>
    simp only [comp_apply, Option.elim_some, LawfulMonad.bind_assoc]
    rw [tower_port_seq (x := (truePorts w.1 w.2 key (wiped s)).extra _) _ _ _ _ _ (true_more link (z := .summary _) (fun _ _ _ => nofun) ()),
      tower_port_seq _ _ _ _ _ (false_more u.1 (z := .summary _) (fun _ _ _ => nofun) _ s),
      lawWith_seq, lawWith_seq, lawWith_map, lawWith_map, tower_sign, tower_sign]
    simp only [PMF.map_comp, PMF.bind_map]
    refine coupled_binds _ fun σ _ => .pure (or_iff_not_imp_left.2 fun z => ⟨rfl, rfl, rfl, rfl, said, rfl, tracks, kept, ?_⟩)
    dsimp only [comp_apply] at z ⊢
    refine books_signed (books_message fine ok hj caps sound books (List.Subset.trans m (subset_noted _ _ _)) (subset_noted _ _ _ a) z old (some (t, σ)) (some t))
      rfl named List.mem_cons_self ?_
    rw [proved_proved, if_pos ⟨rfl, rfl⟩]

end RobustTables.Knitting
