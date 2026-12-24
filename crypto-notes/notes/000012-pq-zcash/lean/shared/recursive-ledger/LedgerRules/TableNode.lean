import LedgerRules.BranchRecord
import LedgerRules.LaneScheduleNode
/-! The node under a table: each block passes checkRow at the row of its height. It is a run of checkNode, so every end over AcceptedN holds. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {o : Ops W4} {P : Par} {Hs : Hist} (F : Fam o P Hs) (A : Table W4) (L : Nat → Lim) (Lb : LaneB W4) (Ck : W4 → List W4 → List (W4 × W4) → Bytes → Bool)
/-- the verifier that the row names; at? tests the table -/
inductive AcceptedR : List (((W4 × W4) × W4) × Bytes × Bytes) → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) × Lb.S → Prop
  | nil : AcceptedR [] [] (genesis o P Hs, Lb.init)
  | cons {xs ch s x b s' r} : AcceptedR xs ch s → A.at? (F.at' s.1.n).branch = some r → r.par = P.re (F.sch s.1.n).1 →
      checkRow (Hs.re (F.sch s.1.n).2) r o (L s.1.n) Lb (Ck r.pin) s x.1 x.2.1 x.2.2 = .ok (s', b) → AcceptedR (x :: xs) (b :: ch) s'
/-- the port at height t, on the bytes X t of that block -/
def portR (X : Nat → Bytes) (t : Nat) (st : List W4) (ev : Bytes) : Bool := (A.at? (F.at' t).branch).any fun r => r.port o (Ck r.pin) (X t) st ev
variable {F A L Lb Ck}
theorem AcceptedR.node' {xs ch s} (h : AcceptedR F A L Lb Ck xs ch s) {X} (e : ∀ x r, x :: r <:+ xs → X r.length = x.2.2) :
    AcceptedN o P Hs F.sch L Lb (portR F A Ck X) xs ch s ∧ xs.length = ch.length ∧ ∀ b r, b :: r <:+ ch → ∃ B ∈ A.at? (F.at' r.length).branch, B.takes b.1 = true := by
  induction h with
  | nil => exact ⟨.nil, rfl, fun _ _ u => nomatch suffix_nil.1 u⟩
  | @cons xs ch s x _ _ r _ a p c ih =>
    obtain ⟨i, l, t⟩ := ih fun y q u => e y q (u.trans (suffix_cons ..))
    have n : s.1.n = ch.length := by simpa using i.split.1.toNode.split.1.n F.sch_ok
    obtain ⟨c, k⟩ := (checkRow_ok ..).1 c
    have g : portR F A Ck X s.1.n = r.port o (Ck r.pin) x.2.2 := by funext st ev; rw [portR, a, ← e x xs (suffix_refl _), l, n]; rfl
    refine ⟨.cons i (by rw [g, ← p]; exact c), congrArg (· + 1) l, fun b q u => (suffix_cons_iff.1 u).elim (fun z => ?_) (t b q)⟩
    cases z; exact ⟨r, n ▸ a, k⟩
theorem AcceptedR.node {xs ch s} (h : AcceptedR F A L Lb Ck xs ch s) : AcceptedN o P Hs F.sch L Lb (portR F A Ck fun t => (xs.reverse.map (·.2.2)).getD t []) xs ch s ∧
    ∀ b r, b :: r <:+ ch → ∃ B ∈ A.at? (F.at' r.length).branch, B.takes b.1 = true :=
  (h.node' fun x r ⟨u, e⟩ => by simp [← e]).imp_right (·.2)
end LedgerRules.Safe
#print axioms LedgerRules.Safe.AcceptedR.node
