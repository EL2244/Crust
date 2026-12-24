import RobustTables.Proof.Blame.ApartTools
import RobustTables.Proof.Sworn.Truth
import RobustTables.Proof.Sworn.Rows
import RobustTables.Proof.Sworn.RowWide

/-! # The signatures of a dispute -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open MoulinCores (coupled_seq coupled_binds coupled_right)
namespace Parting
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {Z : Y.Cheats C} {b : Keys Y} {u u' : Sim Y C} {ε : ℝ}
variable {S : Finset p.Party} {d : X.Dispute} {ψ : p.Party → p.Party → X.Both} {other : p.Party → p.Party}

variable (g) in
/-- The text that the end `j` signs. -/
def sketchText (d : X.Dispute) (j l : p.Party) (y : X.Both) : Bytes := Y.code (.sketch j (more g (.sketch s(j, l) d)) y)
variable (d ψ other) in
/-- The end has sent the values of its row, and holds the list. -/
abbrev Signer (s : X.State) (j : p.Party) : Prop := Sworn.Told s j (.inr (.row d (d.dl j) (ψ j))) ∧ Sworn.Holding s j d.view.list.coin (other j)
theorem signer_bare {s t : X.State} (e : bare s = bare t) (j) : Signer d ψ other t j ↔ Signer d ψ other s j := by
  obtain ⟨a, o, rfl⟩ := of_bare e; rfl
theorem count_other {n : Count} {x : Y.Deed C} (h : x.Tries = false) : (n + deedFee (.inr x)).2.2 = n.2.2 + 1 := by simp [deedFee, h]
theorem count_eq {x r} (record : Recorded) (fine : X.Fine C C' ε) (ok : Y.Ok C) (h : Step C' Q key g x u r u') : u'.count = u.count + deedFee x :=
  (record p X Y C C' Q ε key g fine ok x u r u' h).1
theorem count_le {x r} (record : Recorded) (fine : X.Fine C C' ε) (ok : Y.Ok C) (h : Step C' Q key g x u r u') : u.count ≤ u'.count := by
  rw [count_eq record fine ok h]; exact le_self_add

/-- A call that leaves no bad event. -/
theorem step_of {x : Y.Deed C} {r : x.Reply} (h : Path (fun x s r t => (r, t) ∈ (onDeed C' Q key g x s).support ∧ ¬ t.Bad) (Ledger.does x) u r u') :
    Step C' Q key g (.inr x) u r u' ∧ ¬ u'.Bad := path_call.1 h

variable (record : Recorded) (keeps : Keeps) (small : OnSmall) (pair : OnPair) (along : Along) (tells : Tells) (fine : X.Fine C C' ε) (ok : Y.Ok C)
include along tells fine ok in
/-- The cheaters act in the simulated run. -/
theorem sim_tell {w} {N : Y.Net Z.σ} {r} (h : Path (fun x s r t => (r, t) ∈ (onDeed C' Q key g x s).support ∧ ¬ t.Bad) (Ledger.tell Z w N) u r u') (n : ¬ u.Bad)
    (up : Upheld C' key g u) (front : N.front = u.front) (named : ∀ y, u.front.names (some y) ≠ none → y ∈ N.fixed) :
    (∃ o T, r.2 = { N with own := o, asked := T }) ∧ Upheld C' key g u' ∧ Grows u u' ∧ Calm u.state u'.state ∧ u'.front = u.front :=
  (along p X Y C C' Q ε key g fine ok _ (Ledger.tell Z w N) (fun r => ∃ o T, r.2 = { N with own := o, asked := T }) N.fixed u.state (fun _ => False) u r u'
    (front ▸ tells p X Y C Z w N _ _) up (Calm.refl _) named (h.mono fun _ _ _ _ e => e.1)).resolve_left (clean_end h n)
include record keeps small pair along tells fine ok in
/-- The round in the simulated run. -/
theorem sim_sign {N N₁ : Y.Net Z.σ} {a} (up : Upheld C' key g u) (ready : Ready u) (front : N.front = u.front) (named : ∀ y, u.front.names (some y) ≠ none → y ∈ N.fixed)
    (h : Acts C' Q key g (Ledger.network Z (.inr (.round S (.sign d ψ other))) N) u (a, N₁) u') (good : ¬ u'.Bad) :
    (∃ o T σ, N₁ = { N with own := o, asked := T, signed := σ } ∧ ∀ j ∈ S, a j ≠ none → ∃ s, σ j = some s ∧ Passes u'.book j (sketchText g d j (other j) (ψ j (other j))) s) ∧
      u.count.2.2 + #(S \ C) ≤ u'.count.2.2 ∧ ∀ j ∉ C, a j = if j ∈ S ∧ Signer d ψ other u.state j then some () else none := by
  obtain ⟨n₀, h⟩ := path_clean (B := Sim.Bad) (fun x s r t e => (record p X Y C C' Q ε key g fine ok x s r t e).2.1) h good
  obtain ⟨⟨σ, N₂⟩, u₂, hg, h⟩ := path_bind.1 h
  obtain ⟨a₀, u₁, he, hg⟩ := path_bind.1 hg
  obtain ⟨⟨c, N₃⟩, u₃, ht, e, rfl⟩ := path_bind.1 hg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨⟨i₁, i₂, i₃, i₄, i₅, i₆⟩, p₁, p₂⟩ := path_round (S := S \ C)
    (I := fun D s => Upheld C' key g s ∧ Grows u s ∧ bare s.state = bare u.state ∧ s.front = u.front ∧ u.count.2.2 + #D ≤ s.count.2.2 ∧
      ∀ j ∈ D, Signer d ψ other u.state j → j ∈ s.book.shown ∨ (j, sketchText g d j (other j) (ψ j (other j))) ∈ s.book.signed)
    (P := fun j r => if Signer d ψ other u.state j then ∃ s, r = some s ∧ Y.Γ.checks (u.book.key j).1 (sketchText g d j (other j) (ψ j (other j))) s else r = none)
    (fun D j s r t hj hD ⟨i₁, i₂, i₃, i₄, i₅, i₆⟩ hp => by
      obtain ⟨hp, n⟩ := step_of (x := .sign j (other j) d (d.dl j) (ψ j)) hp
      obtain ⟨k₁, k₂⟩ := keeps p X Y C C' Q ε key g fine ok (.inr (.sign j (other j) d (d.dl j) (ψ j))) s r t trivial i₁ trivial hp
      obtain ⟨e₁, -, e₂, e₃⟩ := (pair p X Y C C' Q ε key g fine ok s t i₁).1 j (other j) d (d.dl j) (ψ j) r (mem_sdiff.1 hj).2 hp
      replace e₃ := e₃.resolve_left n
      have e₄ : t.count.2.2 = s.count.2.2 + 1 := by rw [count_eq record fine ok hp]; exact count_other rfl
      have e₅ := signer_bare (d := d) (ψ := ψ) (other := other) i₃.symm j
      refine ⟨⟨k₂.resolve_left n, grows_trans i₂ k₁, e₂.trans i₃, (congrArg (·.1.1) e₁).trans i₄, by rw [card_insert_of_notMem hD]; omega, fun x hx y => ?_⟩, ?_⟩
      · rcases mem_insert.1 hx with rfl | hx
        · rw [if_pos (e₅.2 y)] at e₃
          obtain ⟨_, -, w⟩ := e₃; exact w.2
        · exact (i₆ x hx y).imp (fun w => k₁.shown w) fun w => k₁.signed w
      · split_ifs with y
        · rw [if_pos (e₅.2 y)] at e₃
          obtain ⟨w, e, z⟩ := e₃; exact ⟨w, e, by rw [← i₂.key, ← k₁.key]; exact z.1⟩
        · rwa [if_neg fun z => y (e₅.1 z)] at e₃) he ⟨up, .refl u, rfl, rfl, by simp, nofun⟩
  obtain ⟨⟨o, T, eN⟩, -, j₁, -⟩ := sim_tell along tells fine ok ht (clean_end he n₀) i₁ (front.trans i₄.symm) (by rw [i₄]; exact named)
  obtain ⟨k, u₄, hk, h⟩ := path_bind.1 h
  replace hk := (step_of (x := .keys) hk).1
  obtain ⟨rfl, ek⟩ := (small p X Y C C' Q ε key g fine ok _ u₄).2.2.2.1 k hk
  obtain ⟨D, u₅, hD, e, rfl⟩ := path_bind.1 h
  obtain ⟨⟨m₁, m₂⟩, m₃⟩ := path_each (I := fun _ s => s.book = u₄.book ∧ u₄.count ≤ s.count) (P := fun j (y : Y.Dg) => y = more g (.sketch s(j, other j) d))
    (fun j s y t i hp => by
      have hp := (step_of (x := .ask (.sketch s(j, other j) d)) hp).1
      obtain ⟨e₁, e₂, -⟩ := (small p X Y C C' Q ε key g fine ok s t).1 (.sketch _ d) y (fun _ _ _ => nofun) hp
      exact ⟨⟨e₂.2.2.1.trans i.1, i.2.trans (count_le record fine ok hp)⟩, e₁⟩) hD ⟨rfl, le_rfl⟩
  obtain rfl : D = _ := funext m₃
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have book : u'.book = u₂.book := m₁.trans (congrArg (·.2.2.1) ek)
  have keyed : u₂.book.key = u.book.key := j₁.key.trans i₂.key
  dsimp only at eN
  refine ⟨⟨o, T, _, by rw [eN], fun j hj n => ?_⟩, i₅.trans ((j₁.count.trans ((count_le record fine ok hk).trans m₂)).2.2), fun j hj => ?_⟩
  · obtain ⟨s, e₁, e₂⟩ : ∃ s ∈ (if j ∈ S ∩ C then c j else a₀ j), Y.Γ.checks (u₂.book.key j).1 (sketchText g d j (other j) (ψ j (other j))) s :=
      by_contra fun z => n (if_neg z)
    refine ⟨s, e₁, book ▸ e₂, ?_⟩
    rw [book]
    by_cases m : j ∈ C
    · exact .inl (j₁.shown (i₂.shown (ready.shown j m)))
    have y := p₁ j (mem_sdiff.2 ⟨hj, m⟩)
    rw [if_neg fun z => m (mem_inter.1 z).2] at e₁
    by_cases z : Signer d ψ other u.state j
    · exact (i₆ j (mem_sdiff.2 ⟨hj, m⟩) z).imp (fun w => j₁.shown w) fun w => j₁.signed w
    · rw [if_neg z] at y; rw [y] at e₁; cases e₁
  · have out : j ∉ S ∩ C := fun z => hj (mem_inter.1 z).2
    simp only [if_neg out]
    by_cases z : j ∈ S ∧ Signer d ψ other u.state j
    · have y := p₁ j (mem_sdiff.2 ⟨z.1, hj⟩)
      rw [if_pos z.2] at y
      obtain ⟨s, e₁, e₂⟩ := y
      rw [if_pos z, if_pos ⟨s, e₁, by rw [keyed]; exact e₂⟩]
    · have y : a₀ j = none := by
        by_cases m : j ∈ S
        · have y := p₁ j (mem_sdiff.2 ⟨m, hj⟩); rwa [if_neg fun w => z ⟨m, w⟩] at y
        · exact p₂ j fun w => m (mem_sdiff.1 w).1
      rw [if_neg z, if_neg fun ⟨_, w, _⟩ => by rw [y] at w; cases w]

/-- The honest ends in the ideal run. -/
theorem ideal_sign {s : X.State} (k : Kept C C' key (low g) s) {v : Ideal X} (e : bare s = bare v.2) {r}
    (h : r ∈ (lawWith (onMove C' Q key g) (each p.N fun j => if j ∈ S \ C then (Round.sign d ψ other).honest j else pure none) v).support) :
    bare r.2.2 = bare v.2 ∧ r.2.1 = v.1 + (0, 0, 2 * #(S \ C)) ∧ (∀ j ∈ S \ C, Signer d ψ other s j → (j, other j, d, ψ j (other j)) ∈ r.2.2.2.1.signed) ∧
      ∀ j ∉ C, r.1 j = if j ∈ S ∧ Signer d ψ other s j then some () else none := by
  obtain ⟨⟨i₁, i₂, i₃⟩, p₁, p₂⟩ := path_round (S := S \ C)
    (I := fun D (w : Ideal X) => bare w.2 = bare v.2 ∧ w.1 = v.1 + (0, 0, 2 * #D) ∧ ∀ j ∈ D, Signer d ψ other s j → (j, other j, d, ψ j (other j)) ∈ w.2.2.1.signed)
    (P := fun j (r : Option Unit) => r = if Signer d ψ other s j then some () else none)
    (fun D j w r t hj hD ⟨i₁, i₂, i₃⟩ hp => by
      obtain ⟨t₁, w₁, h₁, hp⟩ := path_bind.1 hp
      obtain ⟨t₂, w₂, h₂, rfl, rfl⟩ := path_bind.1 hp
      obtain ⟨m₁, c₁⟩ := mem_onMove (path_call.1 h₁)
      obtain ⟨m₂, c₂⟩ := mem_onMove (path_call.1 h₂)
      obtain ⟨e₁, e₂⟩ := plays_judge (c := .inr (.row d (d.dl j) (ψ j))) (path_call.2 m₁)
      obtain ⟨a, o, e₃⟩ := of_bare (e.trans i₁.symm)
      obtain ⟨n, z⟩ := w; obtain ⟨n₁, z₁⟩ := w₁; obtain ⟨n₂, F₂, W₂, V₂⟩ := t
      dsimp only at e₁ e₂ e₃ c₁ c₂ m₂ i₁ i₂ i₃ ⊢
      subst e₁ e₃
      have told : t₁ ↔ Sworn.Told s j (.inr (.row d (d.dl j) (ψ j))) :=
        e₂.trans ⟨fun y => y.2.resolve_left (mem_sdiff.1 hj).2, fun y => ⟨(k.whole.1.told j _ y).2, .inr y⟩⟩
      obtain ⟨e₄, m₂⟩ := (plays_late (by simp) (by simp)).1 (path_call.2 m₂)
      have count : n₂ = v.1 + (0, 0, 2 * #(insert j D)) := by
        rw [c₂, c₁, i₂, card_insert_of_notMem hD, add_assoc, add_assoc]; rfl
      have fact : (t₂ ↔ Sworn.Holding s j d.view.list.coin (other j)) ∧ V₂ = s.2.2 ∧ ∃ a', W₂ = { s.2.1 with signed := a', opened := o } ∧ a ⊆ a' ∧
          (Signer d ψ other s j → (j, other j, d, ψ j (other j)) ∈ a') := by
        simp only [step, mem_fixed_pure, Sworn.Holding] at m₂ ⊢
        rcases y : s.2.1.answered j d.view.list.coin with _ | x
        · rw [y] at m₂
          cases m₂
          exact ⟨by simp, rfl, a, rfl, subset_rfl, fun z => by obtain ⟨_, w, _⟩ := z.2; rw [y] at w; cases w⟩
        · rw [y, Option.elim_some] at m₂
          split_ifs at m₂ with c
          · cases m₂
            refine ⟨⟨fun _ => ⟨x, rfl, c⟩, fun _ => trivial⟩, rfl, _, rfl, Set.subset_insert _ _, fun z => ?_⟩
            obtain rfl : x = (d, ψ j) := Option.some.inj (y.symm.trans (k.rows j d _ _ z.1).2)
            exact Set.mem_insert _ _
          · cases m₂
            have no : ¬ Sworn.Holding s j d.view.list.coin (other j) := fun ⟨_, w, z⟩ => c (by rw [y] at w; cases w; exact z)
            exact ⟨⟨False.elim, fun ⟨_, w, z⟩ => c (by cases w; exact z)⟩, rfl, a, rfl, subset_rfl, fun z => (no z.2).elim⟩
      obtain ⟨hold, rfl, a', rfl, sub, new⟩ := fact
      obtain rfl : F₂ = s.1 := e₄
      refine ⟨⟨i₁, count, fun x hx y => ?_⟩, if_congr (and_congr told hold) rfl rfl⟩
      rcases mem_insert.1 hx with rfl | hx
      exacts [new y, sub (i₃ x hx y)]) (mem_path.1 h) ⟨rfl, by simp, nofun⟩
  refine ⟨i₁, i₂, i₃, fun j hj => ?_⟩
  by_cases m : j ∈ S
  · rw [p₁ j (mem_sdiff.2 ⟨m, hj⟩)]; simp only [m, true_and]
  · rw [p₂ j fun w => m (mem_sdiff.1 w).1, if_neg fun w => m w.1]

end Parting
end RobustTables.Blame
