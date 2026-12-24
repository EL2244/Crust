import RobustTables.Proof.Joined.Game.Shared

/-! # The short calls give one reply in both games -/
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

theorem onSmall : OnSmall := by
  rintro p X J _ _ C U w Q ε key g g' x fine ok k hx ⟨⟨s₀, K, O₀⟩, L, b₀, ⟨⟩⟩ ⟨⟨u, O⟩, L', b, N, s, ⟨⟩⟩ h
  obtain rfl : s₀ = wiped s := h.state
  obtain rfl : O₀ = O := h.oath
  obtain rfl : b₀ = b := h.book
  rcases hx with ⟨z, rfl⟩ | rfl | rfl | ⟨j, rfl⟩ | ⟨a, y, rfl⟩ <;> rw [left_deed (fun _ e => by cases e), right_deed (fun _ e => by cases e)] <;>
    simp only [deed]
  · erw [tower_port_map _ _ _ _ _ (true_extra (.inl z) ()), PMF.pure_map]
    by_cases e : ∃ l e u, z = .pad l e u
    · obtain ⟨l, e, v, rfl⟩ := e
      have y := k.pad l e v
      by_cases c : Meets C e ∧ v = keysIn g' e
      · have : lawWith (inner U w Q key g') ((falsePorts u.1).extra (.inl (.pad l e v))) (N, s, ()) = .pure (latesOf (low g') (.inl (.known l)) e, N, s, ()) := by
          simp only [falsePorts]
          rw [lawWith_seq, inner_keys, PMF.pure_bind, if_pos c, lawWith_map]
          erw [false_late]; exact PMF.pure_map _ _
        rw [tower_port_map _ _ _ _ _ this, PMF.pure_map]
        exact .pure (.inr ⟨y.trans ((if_pos c.2).trans (if_pos c.1)), h⟩)
      · have : lawWith (inner U w Q key g') ((falsePorts u.1).extra (.inl (.pad l e v))) (N, s, ()) =
            .pure (more g' (.pad l e v), ⟨.pad l e v, more g' (.pad l e v)⟩ :: N, s, ()) := by
          simp only [falsePorts]
          rw [lawWith_seq, inner_keys, PMF.pure_bind, if_neg c]
          exact inner_more ..
        rw [tower_port_map _ _ _ _ _ this, PMF.pure_map]
        by_cases d : v = keysIn g' e
        · subst d
          exact .pure (.inl (.inr (.inr ⟨l, e, _, List.mem_cons_self, fun m => c ⟨m, rfl⟩⟩)))
        · exact .pure (.inr ⟨y.trans (if_neg d), h.note (List.subset_cons_self ..)⟩)
    · have e' : ∀ l e u, z ≠ .pad l e u := fun l y u c => e ⟨l, y, u, c⟩
      rw [tower_port_map _ _ _ _ _ (false_more u.1 e' N s), PMF.pure_map]
      exact .pure (.inr ⟨k.rest z e', h.note (subset_noted ..)⟩)
  · erw [tower_port_map _ _ _ _ _ (true_extra (.inr ()) ()), tower_port_map _ _ _ _ _ (inner_keys U w Q key g' N s), PMF.pure_map, PMF.pure_map]
    exact .pure (.inr ⟨congrArg (fun t : PairKeys X => fun e => if Meets C e then t e else 0) k.keys, h⟩)
  · rw [lawWith_map, lawWith_map, tower_keys, tower_keys]
    simp only [PMF.pure_map]
    exact .pure (.inr ⟨rfl, h⟩)
  · split_ifs with e
    · rw [lawWith_map, lawWith_map, tower_show, tower_show]
      simp only [PMF.pure_map]
      refine .pure (.inr ⟨rfl, rfl, h.records, rfl, h.said, rfl, h.tracks, h.kept, h.books.fair, ?_, h.books.signed, h.books.proved, h.books.first⟩)
      rintro l (rfl | c)
      exacts [e, h.books.shown l c]
    · simp only [lawWith_pure, PMF.pure_map]
      exact .pure (.inr ⟨rfl, h⟩)
  · simp only [lawWith_pure, PMF.pure_map]
    have c {v} (e : O₀.fixed = some v) : some (O₀.fixed.getD (a, y)) = some v := by rw [e]; rfl
    exact .pure (.inr ⟨trivial, rfl, h.records, rfl, h.said, rfl, h.tracks, h.kept, h.books.fair, h.books.shown,
      fun j m e => (h.books.signed j m e).imp_left fun ⟨x₁, x₂, x₃, x₄, x₅, x₆, y₁, y₂, y₃, y₄⟩ => ⟨x₁, x₂, x₃, x₄, x₅, x₆, y₁, y₂, c y₃, y₄⟩, h.books.proved,
      fun j sm v e => let ⟨x₁, x₂, y₁, y₂, y₃, y₄, y₅⟩ := h.books.first j sm v e; ⟨x₁, x₂, y₁, y₂, y₃, c y₄, y₅⟩⟩)

end RobustTables.Knitting
