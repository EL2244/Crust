import RobustTables.Statement.Claims
/-! # What the game of robust Frazil shows, and what wins it

The copy of the moves in `Witness/Controls/Rules` passes some moves on to the game unread. These claims fix them on each state, with the last test and the counts. -/
noncomputable section
namespace RobustTables.Witness.Moves
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key) (F : X.Front) (W : X.Held) (V : Vault p)

/-- The adversary reads each key of an attempt with a corrupt owner, the masks of pairs with a corrupt end and the pads of an opened pair. -/
theorem reads (a d l e) :
    (∃ g : X.Keys → X.Keys, Firm.move C C' Q key (.keys a) (F, W, V) = (fun k => (g k, F, W, V)) <$> keysOf a ∧ ∀ k o, o.Known C → g k o = k o) ∧
    (∃ g : (Sym2 p.Party → X.Both) → _, step C C' Q key (.masks d) (W, V) = (fun r => (g r, W, V)) <$> masksOf d ∧ ∀ r e, Meets C e → g r e = r e) ∧
    (e ∈ W.opened → step C C' Q key (.pads l e) (W, V) = (fun π => (some (π e), W, V)) <$> padsAt C l) :=
  ⟨⟨_, rfl, fun _ _ h => if_pos h⟩, ⟨_, rfl, fun _ _ h => if_pos h⟩, fun h => if_pos h⟩
/-- A member shows its salt and values on an audited attempt, and a corrupt end opens a pair against one signature of the other end. -/
theorem opens (j l a d ψ ψ') :
    (F.Audits j a → j ∈ members a → 
      Prod.fst <$> Firm.move C C' Q key (.audit j a) (F, W, V) = (fun c => some ((F.formed j a).1, c)) <$> truth C' F V a j) ∧
    (j ≠ l → ψ ≠ ψ' → j ∈ C → (l, j, d, ψ') ∈ W.signed → 
      step C C' Q key (.pair j l d ψ ψ') (W, V) = (fun r => (some (r s(j, l)), { W with opened := insert s(j, l) W.opened }, V)) <$> masksOf d) := by
  refine ⟨fun h m => ?_, fun a b c e => ?_⟩
  · simp [Firm.move, h, m]
  · simp only [step, if_pos (And.intro a (And.intro b (And.intro (Or.inl c) (Or.inr e))))]
/-- An admitted call runs the step of the book. On each outcome at which the record has a party send, this party's message shows with its tags. -/
theorem sends (x named) (a : W.desk.Admits x) (b : X.Allows x) : ∃ f, step C C' Q key (.call x named) (W, V) = lift (booked C Q key C' x (W.desk, V)) >>= f ∧
    ∀ r B V' D j l chals, W.toCore.note named B x r = (D, some (j, l, chals)) → Prod.fst <$> f ((r, B), V') =
      (fun u => (r, some (⟨l, u.1⟩, u.2))) <$> send C C' (D.desk.setting chals) (values key V') j l := by
  refine ⟨_, if_pos ⟨a, b⟩, fun r B V' D j l chals n => ?_⟩
  simp [n]
/-- A valid signature wins under a stored key if its own message is not signed, whatever else is. -/
theorem last_test (B : Book p) (y) (k : B.key ≠ none) (n : y.1 ∉ B.signed) :
    forged key B y = accepts call 55 key.pub.pk y.1 y.2 := by
  simp [forged, k, n]
/-- The premises stay met if batches get any other preparers, `T` or more, that hold the panels. -/
theorem any_crew {ε} (h : X.Ok ε) (crew : Name → Finset p.Party) (big : ∀ b, p.T ≤ #(crew b)) (holds : ∀ a, members a ⊆ crew (X.batch (.attempt a))) :
    Firm.Ok { X with crew := crew } ε :=
  ⟨h.profile, h.holders, h.rings, h.salts, h.items, big, fun a => ⟨(h.panels a).1, (h.panels a).2.1, holds a⟩, h.nested⟩
/-- A call of `H`, a call of another oracle and a look at keys count once each, apart. -/
theorem counted_apart (x z a) : Firm.Player.Calls (X := X) (.ask (.inl x) fun _ => .ask (.inr (.ask z)) fun _ => .ask (.inr (.keys a)) fun _ => .ret ()) 1 1 1 := by
  simp [Firm.Player.Calls, Law.Calls, Move.Tries]
end RobustTables.Witness.Moves
