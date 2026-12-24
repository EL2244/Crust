import RobustTables.Proof.PassesJoined.ApartTools

/-! # The signatures of a dispute -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Blame (mem_path)
open RobustTables.Blame.Parting (Signer signer_bare path_clean clean_end path_round)
namespace Parting
set_option linter.unusedSectionVars false
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {Z : J.Cheats C} {b : Keys J.Y} {u u' : Sim J C} {ε : ℝ}
variable {S : Finset p.Party} {d : X.Dispute} {ψ : p.Party → p.Party → X.Both} {other : p.Party → p.Party}

variable (g) in
/-- The text that the end `j` signs. -/
def sketchText (d : X.Dispute) (j l : p.Party) (y : X.Both) : Bytes := J.Y.code (.sketch j (more g (.sketch s(j, l) d)) y)
theorem count_other {n : Count} {x : J.Deed C} (h : x.Tries = false) : (n + deedFee (.inr x)).2.2 = n.2.2 + 1 := by simp [deedFee, h]
theorem count_eq {x r} (record : Recorded) (fine : X.Fine C U.1 ε) (ok : J.Ok C) (h : Step U w Q key g x u r u') : u'.count = u.count + deedFee x :=
  (record p X J C U w Q ε key g fine ok x u r u' h).1
theorem count_le {x r} (record : Recorded) (fine : X.Fine C U.1 ε) (ok : J.Ok C) (h : Step U w Q key g x u r u') : u.count ≤ u'.count := by
  rw [count_eq record fine ok h]; exact le_self_add

/-- A call that leaves no bad event. -/
theorem step_of {x : J.Deed C} {r : x.Reply} (h : Path (fun x s r t => (r, t) ∈ (onDeed U w Q key g x s).support ∧ ¬ t.Bad) (Knit.does x) u r u') :
    Step U w Q key g (.inr x) u r u' ∧ ¬ u'.Bad := path_call.1 h

variable (record : Recorded) (keeps : Keeps) (small : OnSmall) (pair : OnPair) (along : Along) (tells : Tells) (fine : X.Fine C U.1 ε) (ok : J.Ok C)
include along tells fine ok in
/-- The cheaters act in the simulated run. -/
theorem sim_tell {x} {N : J.Net Z.σ} {r} (h : Path (fun x s r t => (r, t) ∈ (onDeed U w Q key g x s).support ∧ ¬ t.Bad) (Knit.tell Z x N) u r u') (n : ¬ u.Bad)
    (up : Upheld U w key g u) (front : N.front = u.front) (named : ∀ y, u.front.names (some y) ≠ none → y ∈ N.fixed) (begun : ∀ n ∈ N.begun, u.board.offers n ≠ none) :
    (∃ o T, r.2 = { N with own := o, asked := T }) ∧ Upheld U w key g u' ∧ Grows u u' ∧ Calm u.state u'.state ∧ u'.front = u.front :=
  (along p X J C U w Q ε key g fine ok _ (Knit.tell Z x N) (fun r => ∃ o T, r.2 = { N with own := o, asked := T }) N.fixed N.begun u.state (fun _ => False) u r u'
    (front ▸ (tells p X J C Z x N _ _).mono (fun _ e => e.1) fun _ => id) up (Blame.Calm.refl _) named begun (h.mono fun _ _ _ _ e => e.1)).resolve_left (clean_end h n)
include record keeps small pair along tells fine ok in
/-- The round in the simulated run. -/
theorem sim_sign {N N₁ : J.Net Z.σ} {a} (up : Upheld U w key g u) (ready : Ready u) (front : N.front = u.front) (named : ∀ y, u.front.names (some y) ≠ none → y ∈ N.fixed)
    (begun : ∀ n ∈ N.begun, u.board.offers n ≠ none) (h : Acts U w Q key g (Knit.network Z (.inr (.round S (.sign d ψ other))) N) u (a, N₁) u') (good : ¬ u'.Bad) :
    (∃ o T σ, N₁ = { N with own := o, asked := T, signed := σ } ∧ ∀ j ∈ S, a j ≠ none → ∃ s, σ j = some s ∧ Blame.Passes u'.book j (sketchText g d j (other j) (ψ j (other j))) s) ∧
      u.count.2.2 + #(S \ C) ≤ u'.count.2.2 ∧ ∀ j ∉ C, a j = if j ∈ S ∧ Signer d ψ other u.state j then some () else none := by
  obtain ⟨n₀, h⟩ := path_clean (B := Sim.Bad) (fun x s r t e => (record p X J C U w Q ε key g fine ok x s r t e).2.1) h good
  obtain ⟨⟨σ, N₂⟩, u₂, hg, h⟩ := path_bind.1 h
  obtain ⟨a₀, u₁, he, hg⟩ := path_bind.1 hg
  obtain ⟨⟨c, N₃⟩, u₃, ht, e, rfl⟩ := path_bind.1 hg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨⟨i₁, i₂, i₃, i₄, i₅, i₆⟩, p₁, p₂⟩ := path_round (S := S \ C)
    (I := fun D s => Upheld U w key g s ∧ Grows u s ∧ bare s.state = bare u.state ∧ s.front = u.front ∧ u.count.2.2 + #D ≤ s.count.2.2 ∧
      ∀ j ∈ D, Signer d ψ other u.state j → j ∈ s.book.shown ∨ (j, sketchText g d j (other j) (ψ j (other j))) ∈ s.book.signed)
    (P := fun j r => if Signer d ψ other u.state j then ∃ s, r = some s ∧ J.Y.Γ.checks (u.book.key j).1 (sketchText g d j (other j) (ψ j (other j))) s else r = none)
    (fun D j s r t hj hD ⟨i₁, i₂, i₃, i₄, i₅, i₆⟩ hp => by
      obtain ⟨hp, n⟩ := step_of (x := .sign j (other j) d (d.dl j) (ψ j)) hp
      obtain ⟨k₁, k₂⟩ := keeps p X J C U w Q ε key g fine ok (.inr (.sign j (other j) d (d.dl j) (ψ j))) s r t trivial i₁ trivial hp
      obtain ⟨e₁, -, e₂, -, -, e₃⟩ := (pair p X J C U w Q ε key g fine ok s t i₁).1 j (other j) d (d.dl j) (ψ j) r (mem_sdiff.1 hj).2 hp
      replace e₃ := e₃.resolve_left n
      have e₄ : t.count.2.2 = s.count.2.2 + 1 := by rw [count_eq record fine ok hp]; exact count_other rfl
      have e₅ := signer_bare (d := d) (ψ := ψ) (other := other) i₃.symm j
      refine ⟨⟨k₂.resolve_left n, grows_trans i₂ k₁, e₂.trans i₃, (congrArg (·.1.1.front) e₁).trans i₄, by rw [card_insert_of_notMem hD]; omega, fun x hx y => ?_⟩, ?_⟩
      · rcases mem_insert.1 hx with rfl | hx
        · rw [if_pos (e₅.2 y)] at e₃
          obtain ⟨_, -, w⟩ := e₃; exact w.2
        · exact (i₆ x hx y).imp (fun y => k₁.shown y) fun y => k₁.signed y
      · split_ifs with y
        · rw [if_pos (e₅.2 y)] at e₃
          obtain ⟨w, e, z⟩ := e₃; exact ⟨w, e, by rw [← i₂.key, ← k₁.key]; exact z.1⟩
        · rwa [if_neg fun z => y (e₅.1 z)] at e₃) he ⟨up, grows_refl u, rfl, rfl, by simp, nofun⟩
  obtain ⟨⟨o, T, eN⟩, -, j₁, -⟩ := sim_tell along tells fine ok ht (clean_end he n₀) i₁ (front.trans i₄.symm) (by rw [i₄]; exact named) fun n hn => offers_grow up i₁ i₂ (begun n hn)
  obtain ⟨k, u₄, hk, h⟩ := path_bind.1 h
  replace hk := (step_of (x := .keys) hk).1
  obtain ⟨rfl, ek⟩ := (small p X J C U w Q ε key g fine ok _ u₄).2.2.2.1 k hk
  obtain ⟨D, u₅, hD, e, rfl⟩ := path_bind.1 h
  obtain ⟨⟨m₁, m₂⟩, m₃⟩ := path_each (I := fun _ s => s.book = u₄.book ∧ u₄.count ≤ s.count) (P := fun j (y : J.Y.Dg) => y = more g (.sketch s(j, other j) d))
    (fun j s y t i hp => by
      have hp := (step_of (x := .ask (.sketch s(j, other j) d)) hp).1
      obtain ⟨e₁, e₂, -⟩ := (small p X J C U w Q ε key g fine ok s t).1 (.sketch _ d) y (fun _ _ _ => nofun) hp
      exact ⟨⟨e₂.2.2.1.trans i.1, i.2.trans (count_le record fine ok hp)⟩, e₁⟩) hD ⟨rfl, le_rfl⟩
  obtain rfl : D = _ := funext m₃
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have book : u'.book = u₂.book := m₁.trans (congrArg (·.2.2.1) ek)
  have keyed : u₂.book.key = u.book.key := j₁.key.trans i₂.key
  dsimp only at eN
  refine ⟨⟨o, T, _, by rw [eN], fun j hj n => ?_⟩, i₅.trans ((j₁.count.trans ((count_le record fine ok hk).trans m₂)).2.2), fun j hj => ?_⟩
  · obtain ⟨s, e₁, e₂⟩ : ∃ s ∈ (if j ∈ S ∩ C then c j else a₀ j), J.Y.Γ.checks (u₂.book.key j).1 (sketchText g d j (other j) (ψ j (other j))) s :=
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

end Parting

end RobustTables.Passes.Onward
