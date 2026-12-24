import Seed.Whole.Witness.Moves
/-! # What the game on expanded secrets gives the adversary on tails -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Whole
open Classical Finset Common Seed.Session Seed.Session.Frame Seed.Session.Real
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK O Rn Sg Gs Lg : Type} [Fintype Pr] (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (real : Bool)
  (kem : Kem Sd Cn EK DK Ct K) (d : XDraws w Dg Y Ss Gs Lg) (xs : List (XCall w Dg O Rn Sg Gs Lg))

/-- While no test stands, a test of a tail is answered exactly if the run has a record, the tail was not opened, at most f parties
are exposed for tails, and fewer than T are corrupt, exposed or have voted on the row. The real world answers with the
tail of P(0), and the other with a fresh value. -/
theorem tail_test_answers (h : (after sig kem d xs).book.seedTests = ∅ ∧ (after sig kem d xs).book.tailTests = ∅)
    (r : w.τ.Run) (v : V) :
    let σ := after sig kem d xs; let w' := withSecrets w (expand d).1.1 (onSeeds kem)
    xAnswer sig real kem d xs (game (.testTail r v)) = some ((σ.record r).bind fun D =>
      if (r, v) ∉ σ.book.tails ∧ #(w'.exposedIn σ.book.exposedTail r) ≤ p.f r.1 ∧
        #{j ∈ p.committee r.1 | p.party r.1 j ∈ σ.book.corrupt ∨ j ∈ w'.exposedIn σ.book.exposed r ∨
          (r, v, j) ∈ σ.book.votes} < p.T r.1 then
        some (if real then (Real.value σ r D v 0).2 else d.1.1.2.freshTail r v) else none) := by
  intro σ w'
  have key : (r, v) ∈ (Real.step ((expand d).1.2.to w') σ Safe (.testTail r v)).book.tailTests ↔
      (r, v) ∉ σ.book.tails ∧ Safe σ.book r v true := by
    have h1 : σ.book.seedTests = ∅ := h.1
    have h2 : σ.book.tailTests = ∅ := h.2
    change (r, v) ∈ (σ.book.step Safe (.testTail r v)).tailTests ↔ _
    by_cases t : (r, v) ∈ σ.book.tails
    · have e : σ.book.move (.testTail r v) = σ.book := if_neg (not_not.2 t)
      rw [Book.step, e, ite_self]
      exact iff_of_false (h2 ▸ notMem_empty _) fun a => a.1 t
    have e : σ.book.move (.testTail r v) = { σ.book with tailTests := insert (r, v) σ.book.tailTests } := if_pos t
    rw [Book.step, e]
    split_ifs with c
    · exact iff_of_true (mem_insert_self ..) ⟨t, c.2 _ (mem_insert_self ..)⟩
    · refine iff_of_false (h2 ▸ notMem_empty _) fun a => c ⟨fun _ y => absurd (h1 ▸ y) (notMem_empty _), fun y hy => ?_⟩
      obtain rfl : y = (r, v) := (mem_insert.1 hy).resolve_right (h2 ▸ notMem_empty _)
      exact a.2
  rw [ask_kem _ _ _ _ _ (.game (.testTail r v)) id]
  refine congrArg some (congrArg (σ.record r).bind (funext fun D => ?_))
  by_cases c : (r, v) ∉ σ.book.tails ∧ Safe σ.book r v true
  · exact (if_pos (key.2 c)).trans (if_pos c).symm
  · exact (if_neg (mt key.1 c)).trans (if_neg c).symm

/-- Before any test the tail of each row of a run with a record is opened on request. -/
theorem tail_opens (h : (after sig kem d xs).book.seedTests = ∅ ∧ (after sig kem d xs).book.tailTests = ∅)
    (r : w.τ.Run) (v : V) :
    xAnswer sig real kem d xs (game (.tail r v)) = some (((after sig kem d xs).record r).map fun D =>
      (Real.value (after sig kem d xs) r D v 0).2) := by
  set σ := after sig kem d xs
  have e : σ.book.move (.tail r v) = { σ.book with tails := insert (r, v) σ.book.tails } :=
    if_pos (h.2 ▸ notMem_empty _)
  have key : (r, v) ∈ (σ.book.step Safe (.tail r v)).tails := by
    rw [Book.step, e, if_pos ⟨fun _ y => absurd (h.1 ▸ y) (notMem_empty _), fun _ y => absurd (h.2 ▸ y) (notMem_empty _)⟩]
    exact mem_insert_self ..
  rw [ask_kem _ _ _ _ _ (.game (.tail r v)) id, Option.map_eq_bind]
  exact congrArg some (congrArg (σ.record r).bind (funext fun D => if_pos key))

/-- Before any test a corruption shows the tails, if any, that a process keeps until its second erasure. -/
theorem carry_shows (h : (after sig kem d xs).book.seedTests = ∅ ∧ (after sig kem d xs).book.tailTests = ∅) (π : Pr)
    (hπ : π ∉ (after sig kem d xs).book.cleared) :
    let w' := withSecrets w (expand d).1.1 (onSeeds kem); let z := (expand d).1.2.to w'
    let m := (after sig kem d xs).mem π
    xAnswer sig real kem d (game (.corrupt (p.party (w.attempt π) (w.point π))) :: xs) (game (.carry π)) =
      some (carry (Real.plan z) (Real.env z π m.joins) m) := by
  intro w' z m
  set a := p.party (w.attempt π) (w.point π)
  have e : after sig kem d (game (.corrupt a) :: xs) = { after sig kem d xs with
      book := (after sig kem d xs).book.move (.corrupt a) } := by
    rw [book_after _ _ _ _ _ id]
    simp only [Real.Call.to, Real.step]
    rw [Book.step, if_pos ⟨fun _ y => absurd (h.1 ▸ y) (notMem_empty _), fun _ y => absurd (h.2 ▸ y) (notMem_empty _)⟩]
  have x : π ∈ (after sig kem d (game (.corrupt a) :: xs)).book.exposedTail :=
    e ▸ mem_union_right _ (mem_filter.2 ⟨mem_compl.2 hπ, rfl⟩)
  refine (ask_kem _ _ _ _ _ _ id).trans (congrArg some ((if_pos x).trans ?_))
  exact (congrArg (fun σ : Real.State w' Dg => carry (Real.plan z) (Real.env z π (σ.mem π).joins) (σ.mem π)) e).trans rfl
end Seed.Witness.Whole
