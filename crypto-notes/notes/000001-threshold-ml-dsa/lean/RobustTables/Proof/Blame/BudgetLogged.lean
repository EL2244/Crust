import RobustTables.Proof.Blame.BudgetCut
import RobustTables.Proof.Luck.Logged

/-! # The record of the coordinator on ends within the budget -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open Luck Luck.Record
variable {p : Profile} {X : Firm p} {C : Finset p.Party} {Z : X.Cheats} {α σ : Type}
  {h : (x : Bytes ⊕ X.Move) → σ → PMF (Two (fun _ => Out) Firm.Move.Reply x × σ)}

/-- Each counted entry stands for one call that the budget covers. -/
theorem count_at (c : X.Office' α) (s : X.Net Z.σ × X.Log) (u : σ) (b : Count) :
    ∀ r ∈ (lawWith h (cut moveFee (c.serve (noting C Z) s) b) u).support, ∀ a, r.1 = some a → a.2.2.countP Counted ≤ s.2.countP Counted + b.2.1 := by
  induction c generalizing s u b with
  | ret a => intro r hr y e; rw [mem_lawWith_pure.1 hr] at e; cases e; exact Nat.le_add_right _ _
  | draw l f ih => intro r hr; obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih v s u b r hr
  | ask x f ih =>
    obtain ⟨N, L⟩ := s
    intro r hr a e
    have one {y : X.Move} (ty : y.Tries = true) {k : y.Reply → x.Reply × X.Net Z.σ} {w}
        (hr : r ∈ (lawWith h (cut moveFee (.ask (.inr y) fun v => (f (k v).1).serve (noting C Z) ((k v).2, w :: L)) b) u).support) :
        a.2.2.countP Counted ≤ L.countP Counted + b.2.1 := by
      obtain ⟨le, v, -, hr⟩ := cut_ask hr e
      have := ih _ _ _ _ r hr a e
      have le' := le.2.1
      simp only [moveFee, ty, if_true, List.countP_cons, Prod.snd_sub, Prod.fst_sub] at this le'
      split at this <;> omega
    rcases x with x | x
    · by_cases hx : Counted (X := X) (.inl x) = true
      · rcases x with z | x
        · cases hx
        · cases x with
          | late z => exact one (y := .late (.ask z)) rfl (k := fun v => (v, N)) hr
          | early z => exact one (y := .ask z) rfl (k := fun v => (v, N)) hr
          | _ => cases hx
      · obtain ⟨y, hy, b', le, hr⟩ := cut_bind (c := noting C Z (.inl x) (N, L)) (f := fun y => (f y.1).serve (noting C Z) y.2) hr e
        obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hy
        have := ih _ _ _ _ r hr a e
        have le' := le.2.1
        simp only [List.countP_cons, if_neg hx] at this
        dsimp only
        omega
    · obtain ⟨t, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      exact one (y := .late (.ask (.lanes x.v x.i t))) rfl (k := fun v => ((t, v), N)) hr

theorem loggedAt : LoggedAt := fun p X C C' Z Q key next n b ν P g r hr a e => by
  rw [played_eq] at hr
  have hr' : (r.1.1, r.1.2, r.2) ∈ (lawWith (mv C C' Q key ν P g) (stopped C Q Z next n b) (({}, {}, {}), fun _ => none)).support :=
    (mem_onMove C C' Q key _).2 hr
  have k := lawWith_serve_inv (Inv := fun (s : X.Net Z.σ × X.Log) (u : X.State × Tabs X) => Read C P s.2 u.2 ∧ Record.Holds P s.1.asked u.2)
    (fun x s u i => keeps_noting x s u i) (coordinator' X Q next n) (s := ({ own := Z.start }, [])) (t := (({}, {}, {}), fun _ => none))
    ⟨⟨by simp, by simp, by simp, by simp⟩, fun _ _ _ e => by cases e⟩ _ (mem_cut hr' e)
  exact ⟨k.1, by simpa using count_at _ _ _ b _ hr' a e, k.2⟩

end RobustTables.Blame
