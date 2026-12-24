import Seed.Whole.Statement
/-! # What the game on expanded secrets gives the adversary

These statements pin the moves of the game, so that a move which is barred or a rule which is narrowed shows. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Whole
open Classical Finset Common Seed.Session Seed.Session.Frame Seed.Session.Real
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK O Rn Sg Gs Lg : Type} [Fintype Pr] (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (real : Bool)
  (kem : Kem Sd Cn EK DK Ct K) (d : XDraws w Dg Y Ss Gs Lg) (xs : List (XCall w Dg O Rn Sg Gs Lg))

/-- The state after the calls xs. -/
abbrev after := sState sig kem (expand d) (xs.filterMap XCall.signed?)
abbrev game (x : Real.Call w Dg) : XCall w Dg O Rn Sg Gs Lg := .signed (.kem (.game x))
theorem book_after (x : Real.Call w Dg) (h : ¬ KCall.Bare (.game x)) :
    after sig kem d (game x :: xs) = Real.step ((expand d).1.2.to _) (after sig kem d xs) Safe (x.to _) := if_neg h
theorem ask_kem (x : KCall w Dg) (h : ¬ x.Bare) : xAnswer sig real kem d xs (.signed (.kem x)) =
    some (answerAt _ real (expand d).1.2 (after sig kem d xs) x) := if_neg h

/-- Before any test each corruption stands, however many came before. It shows the party's long-term secret, its seeds,
and seeds and memory of each of its processes that has not erased. -/
theorem corruption_shows (h : (after sig kem d xs).book.seedTests = ∅ ∧ (after sig kem d xs).book.tailTests = ∅) (a : P) :
    let ask := xAnswer sig real kem d (game (.corrupt a) :: xs)
    ask (.longTerm a) = some (d.2.2.1 a) ∧ ask (.signed (.signSeed (.inr a))) = some (d.1.2 (.inr a)) ∧
    ask (.signed (.kem (.keySeed (.inr a)))) = some (some (d.2.2.2.lasting (d.2.2.1 a)).1) ∧
    ask (.signed (.kem (.lasting a))) = some (some (d.2.2.2.lasting (d.2.2.1 a)).2) ∧
    ∀ π ∉ (after sig kem d xs).book.wiped, p.party (w.attempt π) (w.point π) = a →
      ask (.processSeed π) = some (d.2.1 π) ∧
      ask (.signed (.signSeed (.inl π))) = some (d.2.2.2.pre (w.attempt π) (w.point π) (d.2.1 π)).2 ∧
      ask (.signed (.kem (.keySeed (.inl π)))) = some (some (d.2.2.2.pre (w.attempt π) (w.point π) (d.2.1 π)).1) ∧
      ask (game (.memory π)) = some (some ((after sig kem d xs).mem π)) := by
  have e : after sig kem d (game (.corrupt a) :: xs) = { after sig kem d xs with
      book := (after sig kem d xs).book.move (.corrupt a) } := by
    rw [book_after _ _ _ _ _ id]
    simp only [Real.Call.to, Real.step]
    rw [Book.step, if_pos ⟨fun _ y => absurd (h.1 ▸ y) (notMem_empty _), fun _ y => absurd (h.2 ▸ y) (notMem_empty _)⟩]
  have c : a ∈ (after sig kem d (game (.corrupt a) :: xs)).book.corrupt := e ▸ mem_insert_self ..
  refine ⟨if_pos c, if_pos c, (ask_kem _ _ _ _ _ _ id).trans (congrArg some (if_pos c)),
    (ask_kem _ _ _ _ _ _ id).trans (congrArg some (if_pos c)), fun π a1 a2 => ?_⟩
  have x : π ∈ (after sig kem d (game (.corrupt a) :: xs)).book.exposed :=
    e ▸ mem_union_right _ (mem_filter.2 ⟨mem_compl.2 a1, a2⟩)
  refine ⟨if_pos x, if_pos x, (ask_kem _ _ _ _ _ (.keySeed (.inl π)) id).trans (congrArg some (if_pos x)),
    (ask_kem _ _ _ _ _ _ id).trans (congrArg some ((if_pos x).trans ?_))⟩
  exact (congrArg (fun σ : Real.State _ Dg => some (σ.mem π)) e).trans rfl

/-- The first test of a seed is answered exactly if the run has a record, at most f parties are exposed in it, and fewer
than T are corrupt, exposed or have voted on the row. The real world answers with the hash of the head of P(0). -/
theorem test_answers (h : (after sig kem d xs).book.seedTests = ∅ ∧ (after sig kem d xs).book.tailTests = ∅)
    (r : w.τ.Run) (u : U) :
    let σ := after sig kem d xs; let w' := withSecrets w (expand d).1.1 (onSeeds kem)
    xAnswer sig true kem d xs (game (.testSeed r u)) = some ((σ.record r).bind fun D =>
      if #(w'.exposedIn σ.book.exposed r) ≤ p.f r.1 ∧ #{j ∈ p.committee r.1 | p.party r.1 j ∈ σ.book.corrupt ∨
        j ∈ w'.exposedIn σ.book.exposed r ∨ (r, p.row u, j) ∈ σ.book.votes} < p.T r.1 then
        some (d.1.1.2.seed (d.1.1.2.hash (.run r)) u (Real.value σ r D (p.row u) 0).1) else none) := by
  intro σ w'
  have key : (r, u) ∈ (Real.step ((expand d).1.2.to w') σ Safe (.testSeed r u)).book.seedTests ↔
      Safe σ.book r (p.row u) false := by
    have h1 : σ.book.seedTests = ∅ := h.1
    have h2 : σ.book.tailTests = ∅ := h.2
    change (r, u) ∈ (σ.book.step Safe (.testSeed r u)).seedTests ↔ _
    rw [Book.step]
    split_ifs with c
    · exact iff_of_true (mem_insert_self ..) (c.1 _ (mem_insert_self ..))
    · refine iff_of_false (h1 ▸ notMem_empty _) fun a => c ⟨fun y hy => ?_, fun _ y => absurd (h2 ▸ y) (notMem_empty _)⟩
      obtain rfl : y = (r, u) := (mem_insert.1 hy).resolve_right (h1 ▸ notMem_empty _)
      exact a
  rw [ask_kem _ _ _ _ _ (.game (.testSeed r u)) id]
  refine congrArg some (congrArg (σ.record r).bind (funext fun D => ?_))
  by_cases c : Safe σ.book r (p.row u) false
  · exact (if_pos (key.2 c)).trans (if_pos c).symm
  · exact (if_neg (mt key.1 c)).trans (if_neg c).symm

/-- Before any test each vote is answered, with the short key under the party's own secret or under any ciphertext. -/
theorem vote_answers (h : (after sig kem d xs).book.seedTests = ∅ ∧ (after sig kem d xs).book.tailTests = ∅)
    (r : w.τ.Run) (v : V) (j i : F) (c : Ct) :
    let l := d.2.2.2.lasting (d.2.2.1 (p.party r.1 j))
    xAnswer sig real kem d xs (game (.vote r v j i c)) = some (some (d.1.1.2.key (d.1.1.2.hash (.run r)) v j i
      (if i = 0 then l.2 else kem.decaps (kem.keygen l.1).2 c))) := by
  refine (ask_kem _ _ _ _ _ _ id).trans (congrArg some ((if_pos ?_).trans rfl))
  simp only [Real.Call.to, Real.step]
  rw [Book.step, if_pos ⟨fun _ y => absurd (h.1 ▸ y) (notMem_empty _), fun _ y => absurd (h.2 ▸ y) (notMem_empty _)⟩]
  exact mem_insert_self ..
end Seed.Witness.Whole
