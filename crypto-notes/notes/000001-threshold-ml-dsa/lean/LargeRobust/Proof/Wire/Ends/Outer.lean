import LargeRobust.Proof.Wire.Ends.Det

/-! # The caller of the board: the book of the steps, the true vault and the names -/
noncomputable section
namespace LargeRobust.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open scoped Polynomial
open MoulinTables (Name Item)
open LargeTables (Profile Listing)
open LargeTables.Signer.Ruled (withHash)
variable {p : Profile} {W : Wires p} [Fintype W.E] (R : Rings W)

variable (W) in
/-- The caller is dead once a test has passed that the steps do not allow. It then wins. -/
structure State where (book : Book W := {}) (vault : Vault W := {}) (names : Names W := {}) (dead : Prop := False)
variable (W) in
abbrev Out' := Prog (Post W) Post.Reply
def post (x : Post W) : Out' W x.Reply := call (R := Post.Reply) x
def vals (key : Key) (V : Vault W) (v : View W) : Values W :=
  { coin := R.enc (V.base.coins v.list.coin), number := V.value key v.attempt v.kit (v.chal.getD 0), bit := V.Bit v.kit v.number, response := respond key V v }
def junk : (x : Move W) → x.Reply
  | .hash (.wrap ..) | .hash (.lock ..) | .hash (.tag ..) => 0 | .call x => x.refuse
  | .hold .. | .list .. | .number .. | .release .. | .burn .. | .dispute .. | .pass .. | .finish .. | .show .. | .help .. => none
def named (N : Names W) (y : Item) (x : Named W) : Names W := { N with item := update N.item y (some ((N.item y).getD x)) }
variable (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key)
def won (a : Bytes × Sig) (B : Book W) : P Prop := do pure ((← accepts call 55 key.pub.pk a.1 a.2) ∧ B.key ≠ none ∧ a.1 ∉ B.signed)
namespace State
variable (s : State W)
def run (x : Call W) : Option (Shown W) × State W := let r := keyed C key (zero C' key s.vault) s.vault s.book x; (r.1, { s with book := r.2 })
def law (x : Call W) : PMF (x.Reply × State W) :=
  (lawWith (withHash g (Vault.answer key)) (s.book.step C C' Q x) s.vault).map fun r => (r.1.1, { s with book := r.1.2, vault := r.2 })
def ask (l : Listing p) : State W := (s.run C C' key (.ask l.coin)).2
def onward (r : Option (Shown W) × State W) (u : State W → Out' W (Sent W × State W)) : Out' W (Option (Sent W) × State W) :=
  if r.1.isSome then (fun y => (some y.1, y.2)) <$> u r.2 else pure (none, r.2)
def sends (v : View W) (j : p.Party) (last : Prop) : Out' W (Sent W × State W) := (·, s) <$> post (.send s.names v (vals R key s.vault v) j last)
def bares (o : Opening) (v : View W) (j : p.Party) : Out' W (Sent W × State W) :=
  (·, s) <$> post (.bare o s.names v (vals R key s.vault v) j (s.book.lists j v.list.coin = some (s.names.down C' v)))
def votes (w : Vote W) (j : p.Party) : Out' W (Sent W × State W) := (·, s) <$> post (.vote w j)
def voted (w : Vote W) : Finset p.Party := {i | s.names.downVote C' w ∈ s.book.votes i}
def counting (w : Vote W) (j : p.Party) (G : Finset p.Party) (t : p.Party → W.E) (u : Finset p.Party → Out' W (Option (Sent W) × State W)) :
    Out' W (Option (Sent W) × State W) := do
  let G' : Finset p.Party ← post (.count w j G t (s.voted C' w))
  if ∀ i ∈ G', i ∈ C ∨ i = j ∨ i ∈ s.voted C' w then u G' else pure (none, { s with dead := True })
def keying (v : View W) (j : p.Party) (k : W.E) (ok : Prop) (u : Out' W (Option (Sent W) × State W)) : Out' W (Option (Sent W) × State W) := do
  let b : Prop ← post (.key v j k ok)
  if b then (if ok then u else pure (none, { s with dead := True })) else pure (none, s)
def Passed (n : Name) (v : View W) : Prop := ∃ r ∈ s.book.records n, r.list = v.list ∧ r.passed = some true
def act : (x : Move W) → Out' W (x.Reply × State W)
  | .hash z => (·, s) <$> post (.hash z)
  | .hold j y x => let r := s.run C C' key (.hold j y); pure (r.1.map fun _ => {}, if r.1.isSome then { r.2 with names := named s.names y x } else r.2)
  | .list j l => onward (s.run C C' key (.list j l)) fun s => s.sends R key (base W l) j (s.book.Agreed C (base W l))
  | .number j n toss y => do
    onward (← sample (s.law g C C' Q key (.number j n toss))) fun s => (s.book.lists j n).elim (pure ({}, s)) fun v =>
      { s with names := s.names.name v y }.sends R key v j (s.book.Agreed C v)
  | .release j n P k => (s.book.lists j n).elim (pure (none, s)) fun v => if v.chal ≠ none ∧ v.poly = none ∧ s.book.Holds j v then
      s.keying v j k (s.book.Keyed n v) (onward (s.run C C' key (.release j n ((s.names.down C' (v.third P)).poly.getD 0))) fun s =>
        let last := s.book.Agreed C (s.names.down C' (v.third P)); (if last then s.ask C C' key v.list else s).sends R key (v.third P) j last)
    else pure (none, s)
  | .burn j v G t y => let s := { s with names := s.names.name v y }
    s.counting C C' (.burn v) j G t fun G => onward (s.run C C' key (.burn j (s.names.down C' v) G)) (·.votes (.burn v) j)
  | .dispute j v G t => s.counting C C' (.burn v) j G t fun G => onward (s.run C C' key (.dispute j (s.names.down C' v) G)) fun s =>
      if v.poly = none then s.bares R C' key .second v j else (s.ask C C' key v.list).bares R C' key .third v j
  | .pass j v P => onward (s.run C C' key (.pass j (s.names.down C' v) (s.names.downBit C' v P))) (·.votes (.pass v P) j)
  | .finish j v P G t => s.counting C C' (.pass v P) j G t fun G =>
      onward (s.run C C' key (.finish j (s.names.down C' v) (s.names.downBit C' v P) G)) (·.bares R C' key .fourth v j)
  | .show j n k => (s.book.lists j n).elim (pure (none, s)) fun v => if v.poly ≠ none then
      s.keying (s.names.up C' v) j k (s.Passed n v) (onward (s.run C C' key (.show j n)) (·.votes (.unlock (s.names.up C' v)) j)) else pure (none, s)
  | .help j v G t => s.counting C C' (.unlock v) j G t fun G => onward (s.run C C' key (.help j (s.names.down C' v) G)) (·.bares R C' key .long v j)
  | .call x => if Plain x then sample (s.law g C C' Q key x) else pure (x.refuse, s)
def move (x : Move W) : Out' W (x.Reply × State W) := if s.dead then pure (junk x, s) else s.act R g C C' Q key x
end State
def host : (x : Bytes ⊕ Move W) → State W → Out' W (Two (fun _ => Out) Move.Reply x × State W)
  | .inl z, s => pure (g z, s) | .inr x, s => s.move R g C C' Q key x
def outer (A : Player W (Bytes × Sig)) : Out' W Prop := do
  let key ← sample (ideal Stock.key)
  let r ← A.serve (host R g C C' Q key) {}
  (fun b => r.2.dead ∨ b) <$> sample (fixed (V := fun _ => Out) g (won key r.1 r.2.book))

end LargeRobust.Wire.Ends
