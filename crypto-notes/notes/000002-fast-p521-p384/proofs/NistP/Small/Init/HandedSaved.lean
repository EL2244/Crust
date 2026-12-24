import NistP.Small.Init.HandedBy
import NistP.Small.Init.Saved
import NistP.Small.Init.SavedBy
/-! # Chains of calls, for every return address and all saved registers -/
namespace NistP.Small.Init
open Isa NistP.Edge NistP.Edge.Sym NistP.Small.Text NistP.Small.Prep
set_option maxRecDepth 100000
variable {C : Curve} {D E : Dump} {X : Format C.p}

/-- As Handed (E = D) and HandedBy (E is D with routines), where each call of the assembly finds any return address and saved registers: e, e' and e'' give them. -/
def HandedSaved (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (run : Dump → List ℕ → Run) (st : List ℕ) (C : Curve) (X : Format C.p) (D E : Dump) (now : List ℕ) (paces : ℕ → List ℕ)
    (P P' P'' : Program) (head : List ℕ) (known a n : ℕ) : Prop :=
  let i := 3 * (a - 4)
  ∃ (g : ℕ → ℕ → List W → List W) (g' : ℕ → List W → List W) (g'' : ℕ → ℕ → List W → List W),
    (∀ j ∈ [0, 1], ∀ v ∈ now, ∀ k (hk : k < (D.pieces j).length), Performs env p A (call (run (D.paced v) (D.pieces j)[k].1)) 0 (g j k)) ∧
    (∀ v ∈ now, ∀ k (hk : k < (D.pieces i).length), Performs env p A (call (run (D.paced v) (D.pieces i)[k].1)) 0 (g' k)) ∧ (∀ j ∈ E.numbers, ∀ v ∈ paces j, Performs env p A (call ((E.paced v).runOf j)) j (g'' v j)) ∧
    ∀ (J J' J'' e e' e'' : ℕ → List W → List W) control, (∀ i x, (J'' i x).length = memoryWords) →
      Hands (Prep.outside ((both D).pieces 0).length (fun k x => merged st (if k < (D.pieces 0).length then g 0 k else g 1 (k - (D.pieces 0).length)) (J k) (trailed (1 + memoryWords) (e k x) x)) control)
        (Prep.outside (D.pieces i).length (fun k x => merged st (g' k) (J' k) (trailed (1 + memoryWords) (e' k x) x)) control)
        (outside E (fun i x => (List.range (E.runOf i).results).map ((g'' (Small.paceOf (paces i) (E.runOf i) x) i (trailed (E.runOf i).all (e'' i x) x)).getD · 0)) J'' control) C X E P P' P'' head known a n

section
variable {env : Isa.Core.Env} {p : Isa.Core.Program} {A : Abi} {call : Run → Call} {run : Dump → List ℕ → Run} {st now head : List ℕ} {P P' P'' : Program} {known a n : ℕ} {R : C.S}

/-- STATUS: `Handed.of`, for all return addresses and saved registers. -/
theorem HandedSaved.plain (ha : a = 4 ∨ a = 5) (l : laid D) (hs : 32 ≤ C.bytes ∧ D.form.size = C.bytes) (s : Small.Saved env p A call run st C R X D now)
    (h : Makes C X D P head known) (h' : Prepares C X D P' (3 * (a - 4))) (h'' : AnswersOver C D R X P'' a n) : HandedSaved env p A call run st C X D D now pacesOf P P' P'' head known a n := by
  obtain ⟨b, ⟨g, j, h1⟩, g'', e, h3⟩ := s
  obtain ⟨g', b, h2⟩ := b (3 * (a - 4)) (by rcases ha with rfl | rfl <;> decide)
  exact ⟨g, g', g'', fun i hi v hv k hk => (j i hi v hv k hk).2, fun v hv k hk => (b v hv k hk).2, e, fun J J' J'' x x' x'' control q =>
    Hands.of ha l hs (h1 J x control _ _ _ h) (h2 J' x' control _ h') (h3 J'' x'' control q _ _ _ h'')⟩

/-- STATUS: `HandedBy.of`, likewise. -/
theorem HandedSaved.chosen {c paces wide} (ha : a = 4 ∨ a = 5) (l : laid D) (hs : 32 ≤ C.bytes ∧ D.form.size = C.bytes) (s : Small.Saved env p A call run st C R X D now)
    (h : Makes C X D P head known) (h' : Prepares C X D P' (3 * (a - 4))) (w : Text.below (D.chosen c))
    (e : ∃ _ : Routines, JoinedAny env p A call C (D.chosen c) (D.chosen c) R X wide paces ∧ AnswersOver C (D.chosen c) R X P'' a n) :
    HandedSaved env p A call run st C X D (D.chosen c) now paces P P' P'' head known a n := by
  obtain ⟨b, ⟨g, j, h1⟩, -⟩ := s
  obtain ⟨g', b, h2⟩ := b (3 * (a - 4)) (by rcases ha with rfl | rfl <;> decide)
  obtain ⟨_, e, h''⟩ := e
  obtain ⟨g'', e, h3⟩ := e.saved ⟨_, rfl, rfl⟩ w
  exact ⟨g, g', g'', fun i hi v hv k hk => (j i hi v hv k hk).2, fun v hv k hk => (b v hv k hk).2, e, fun J J' J'' x x' x'' control q =>
    Hands.of (D := D.chosen c) ha l hs (h1 J x control _ _ _ h) (h2 J' x' control _ h') ((h3 J'' x'' control q).1 _ _ _ h'')⟩
end

end NistP.Small.Init
