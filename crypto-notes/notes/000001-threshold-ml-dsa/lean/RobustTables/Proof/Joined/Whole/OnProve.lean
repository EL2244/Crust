import RobustTables.Proof.Joined.Whole.Shared

/-! # Steps 1 to 3 of an account give one reply in both games -/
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
open RobustTables.Knitting (answered proved answered_first proved_proved)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]

open MoulinCores (coupled_maps coupled_binds)
variable {Z : Setup E J} {ε : ℝ} {g g' : Fns E J} {N N' : Note C J} {s : Inside E J.toJoint} {L : Book' C C' J} {O : Oath J C} {A : Acts C J}
  {b : Keys J.Y} {j : p.Party} {c : J.Matter} {k : Y.firm.Side × Streams J.toJoint C} {S : Statement J}
namespace Proving

/-- The record of accounts after one more. -/
def given (O : Oath J C) (j : p.Party) (c : J.Matter) (r : Option ((accounting J.toJoint C).Talk × Option J.Y.Γ.Sig)) : Oath J C :=
  { O with proved := update O.proved j (update (O.proved j) c (some r)) }
theorem given_self (r) : (given O j c r).proved j c ≠ none := by simp [given]
theorem given_old (r) {j' c'} (h : O.proved j' c' ≠ none) : (given O j c r).proved j' c' ≠ none := by
  by_cases a : j' = j
  · subst a
    by_cases e : c' = c
    · subst e; exact given_self r
    · simpa [given, e] using h
  · simpa [given, a] using h
variable (Z g s L j c k S) in
/-- The hands of all holders in the account of j on the matter c. -/
abbrev hands : p.Party → (accounting J.toJoint C).Hand := fun l => withKnown k.2 j (more g (.name j c)) S l
  (hand Z.X (L.sources j c) (worldOf Z (mid g) (keysIn g) s L (L.sources j c) k.1) l)

/-- A new matter has a new digest. -/
theorem fresh (h : Books Z g s L O A b N) (m : N ⊆ N') (a : Asked g N' (.name j c)) (z : ¬ Bad (keysIn g) N') (e : O.proved j c = none) :
    A.proved j (more g (.name j c)) = none := by
  by_contra u
  obtain ⟨c', x, y, v⟩ := h.proved j _ u
  exact x ((name_inj z (m y) a v).2 ▸ e)
/-- The records after the message of an honest party on true rows within the caps. -/
theorem books_message (fits : Fits) (good : Good Z ε) (hj : j ∉ C) (caps : Allowed C S)
    (sound : Checks.Sound (G := (accounting J.toJoint C).toChecks) (flat C S) (hands Z g s L j c k S j) (Groups.part (G := (accounting J.toJoint C).toChecks) S [] (hands Z g s L j c k S j)))
    (h : Books Z g s L O A b N) (m : N ⊆ N') (a : Asked g N' (.name j c)) (z : ¬ Bad (keysIn g) N') (e : O.proved j c = none) (r t) :
    Books Z g s L (given O j c r) (proved A j (more g (.name j c)) S (hands Z g s L j c k S) t) b N' := by
  have f := fresh h m a z e
  have fair : ¬ A.Fouls (.prove j (more g (.name j c)) S (hands Z g s L j c k S)) := by
    rintro (u | u | u)
    · exact hj u
    · exact u f
    · exact u ⟨caps.1, caps.2.1, caps.2.2.1, sound, fun r => ⟨caps.2.2.2 r, (fits p F Y C C' E J Z ε good k.2).1 _ _ _ _ _ r, fun i _ => ⟨_, rfl⟩⟩⟩
  have h := h.note m
  refine ⟨fun u => u.elim h.fair fair, h.shown, fun j' x u => (h.signed j' x u).imp_left ?_, fun j' st u => ?_, h.first⟩
  · rintro ⟨src, st, S', t', k', x₁, x₂, x₃, x₄, x₅⟩
    refine ⟨src, st, S', t', k', x₁, x₂, x₃, x₄, ?_⟩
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
theorem books_signed (h : Books Z g s L O A b N) {src st t} (fix : O.fixed = some k) (named : L.Stands Z.many src)
    (a : Asked g N (.summary ⟨j, src, st, S, t, fun _ => [], fun _ => (0, 0)⟩))
    (e : A.proved j st = some (S, fun l => withKnown k.2 j st S l (hand Z.X src (worldOf Z (mid g) (keysIn g) s L src k.1) l), some t)) :
    Books Z g s L O A { b with signed := (j, J.Y.code (.summary j (more g (.summary ⟨j, src, st, S, t, fun _ => [], fun _ => (0, 0)⟩)))) :: b.signed } N := by
  refine ⟨h.fair, h.shown, fun j' x u => ?_, h.proved, h.first⟩
  rcases List.mem_cons.1 u with u | u
  · cases u
    exact .inl ⟨src, st, S, t, k, rfl, a, fix, named, e⟩
  · exact h.signed j' x u
end Proving
open Proving

theorem onProve_of (fits : Fits) (claims : TrueClaims) (runs : TrueRuns) : OnProve := by
  rintro p F Y C C' E J _ _ Z ε good g g' _ link ⟨j, c, rfl⟩ ⟨⟨s₀, L, fix, done⟩, A, b, ⟨⟩⟩ ⟨⟨L₀, O₀⟩, A', b₀, N, s, ⟨⟩⟩ tied
  obtain ⟨e₁, e₄, e₂, said, e₃, kept, books⟩ := id tied
  dsimp only at e₁ e₂ e₃ e₄ said kept books
  subst e₁ e₂ e₃ e₄
  have truth : TrueOn Z c := by
    rcases c with c | c
    exacts [claims p F Y C C' E J Z ε good c, runs p F Y C C' E J Z ε good c]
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
  by_cases no : j ∈ C ∨ ¬ L.Stands Z.many (L.sources j c)
  · simp only [if_pos no]; exact .pure (.inr ⟨rfl, tied⟩)
  simp only [if_neg no]
  obtain ⟨hj, stands⟩ := not_or.1 no
  replace stands := not_not.1 stands
  rw [tower_port_seq _ _ _ _ _ (true_stated link s L j c ()), tower_port_seq _ _ _ _ _ (false_stated Z g' N kept.ties j c)]
  cases hS : (statedOf (mid g') s L j c).filter fun S => decide (Allowed C S) with
  | none => exact .pure (.inr ⟨rfl, tied⟩)
  | some S =>
  obtain ⟨told, caps⟩ := Option.filter_eq_some_iff.1 hS
  replace caps : Allowed C S := of_decide_eq_true caps
  have sound := truth (mid g') (keysIn g') s L j S kept hj stands told k.1 (hands Z g' s L j c k S j) fun _ => rfl
  simp only [Option.elim_some]
  rw [tower_port_seq _ _ _ _ _ (true_world link s _ _ _ ()),
    tower_port_seq (x := (honest Z (wiped s) L).extra _) _ _ _ _ _ (true_more link (z := .name j c) (fun _ _ _ => nofun) ()),
    tower_port_seq _ _ _ _ _ (false_world Z g' N kept.ties (fits_of Z stands) _),
    tower_port_seq _ _ _ _ _ (false_more L (z := .name j c) (fun _ _ _ => nofun) N s),
    lawWith_seq, lawWith_seq, true_prove link, false_prove, PMF.bind_map, PMF.bind_map]
  refine coupled_binds _ fun t _ => ?_
  have m := subset_noted (.name j c) (more g' (.name j c)) N
  have a : Asked g' (noted (.name j c) (more g' (.name j c)) N) (.name j c) := List.mem_cons_self
  cases t with
  | none =>
    refine .pure (or_iff_not_imp_left.2 fun z => ⟨rfl, rfl, rfl, rfl, said, rfl, kept, ?_⟩)
    exact books_message fits good hj caps sound books m a z old none none
  | some t =>
    simp only [comp_apply, Option.elim_some, LawfulMonad.bind_assoc]
    rw [tower_port_seq (x := (honest Z (wiped s) L).extra _) _ _ _ _ _ (true_more link (z := .summary _) (fun _ _ _ => nofun) ()),
      tower_port_seq _ _ _ _ _ (false_more L (z := .summary _) (fun _ _ _ => nofun) _ s),
      lawWith_seq, lawWith_seq, lawWith_map, lawWith_map, tower_sign, tower_sign]
    simp only [PMF.map_comp, PMF.bind_map]
    refine coupled_binds _ fun σ _ => .pure (or_iff_not_imp_left.2 fun z => ⟨rfl, rfl, rfl, rfl, said, rfl, kept, ?_⟩)
    dsimp only [comp_apply] at z ⊢
    refine books_signed (books_message fits good hj caps sound books (List.Subset.trans m (subset_noted _ _ _)) (subset_noted _ _ _ a) z old (some (t, σ)) (some t))
      rfl stands List.mem_cons_self ?_
    rw [proved_proved, if_pos ⟨rfl, rfl⟩]

end RobustTables.Whole.Knit.Hop
