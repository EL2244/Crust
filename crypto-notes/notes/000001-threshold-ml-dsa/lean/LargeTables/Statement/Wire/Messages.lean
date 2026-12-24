import LargeTables.Statement.Wire.Rings
import LargeTables.Statement.Sampled

/-! # Frazil for large groups on messages: Commit and the steps after the message

This is the code of an honest holder on its own points, as in sections 2 to 4 of proofs/frazil-large.md. The holders keep the marks and lists of
Book.step. There the ideal List and Number get fixed answers that nobody reads. The book notes only that a list is complete, and so that its message is
signed.

* Layer keys and own keys are ideal. The pads and MACs of honest pairs and the keys of honest parties are random functions of their labels, which nobody else
  calls. Pads and MACs with a corrupt end are known, and are left out.
* A label holds the view in place of its digest, and the keys of a chain in place of the chain value. Collisions of digests and of chain values, and
  calls that guess one, are not priced. A label does not hold the challenges and offsets, which follow from the view.
* Streams are added where specs/frazil-large.md takes the exclusive or, a MAC is an element of K, and 1 + b is written 1 - b.
* A term of Commit for w is sent whole, where Commit in proofs/frazil.md sends its top digits.
* A false showing and a failed test of a keeper close nothing, where proofs/frazil-large.md closes the list at the first and specs/frazil-large.md at the
  second. The adversary may close it itself. -/
noncomputable section
namespace LargeTables.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Row Plus Position Item Shares lookUp)
open MoulinCores (Chal)
variable {p : Profile} (R : Rings p)

/-! ## What a view fixes -/
section
variable (v : View p)
def position (i : ℕ) : Position := v.list.positions.getD i ⟨0, 0, 0⟩
/-- The view of step 2. -/
def numbered : View p := { list := v.list, toss := v.toss }
/-- The last request asks for the body of position i. -/
def Released (i : ℕ) : Prop := v.counts.dropLast.sum ≤ i ∧ i < v.sent
/-- The view on which the body of position i was sent. -/
def home (i : ℕ) : View p := { v with counts := v.counts.take (#{k ∈ range v.counts.length | (v.counts.take (k + 1)).sum ≤ i} + 1) }
/-- The index j₀ of the verdict bit for the reported number of position i. -/
def cellOf (i : ℕ) : Fin 128 := .ofNat 128 (index (v.numbers.getD i 0) % 128).toNat
end

/-! ## Oracles -/
/-- The label of a round of messages. -/
inductive Label (p : Profile) | commit (a : Name) | list (l : Listing p) | number (v : View p) | release (v : View p)
/-- A term for each owner. -/
abbrev Terms := p.Party → R.K
/-- A point of the number for each position. -/
abbrev Numbers := Fin 16 → R.long.P
/-- The terms under pads. A body holds those for lock and those for next. -/
abbrev Label.Msg : Label p → Type | commit _ => Vec 5 Fq × Vec 6 Fq | list _ => R.K | number _ => Terms R | release _ => Fin 16 → Terms R × Terms R
instance (l : Label p) : AddCommGroup (l.Msg R) := match l with | .commit _ | .list _ | .number _ | .release _ => inferInstance
/-- The points under streams: those of the numbers with the MACs toward the keepers, and those of the responses. -/
abbrev Label.Shut : Label p → Type | commit _ | list _ => Unit | number _ => Numbers R × Terms R | release _ => Fin 16 → Vec 5 Fq
instance (l : Label p) : AddCommGroup (l.Shut R) := match l with | .commit _ | .list _ | .number _ | .release _ => inferInstance
/-- A message. -/
abbrev Message := (l : Label p) × l.Msg R × l.Shut R
/-- The uses of a key. -/
inductive Use | wrap | lock | next
/-- The oracle Hash: the streams of a wrap, a lock and a body. The chain value of a body is ξ with the keys ξ'' of the earlier positions. -/
inductive Hash
  | wrap (v : View p) (j : p.Party) (k : R.K) | lock (v : View p) (i : Fin 16) (j : p.Party) (k : R.K)
  | body (v : View p) (i : Fin 16) (j : p.Party) (k : R.K × List R.K)
/-- All oracles beside H and H₊. -/
inductive Table
  | hash (z : Hash R) | pads (l : Label p) | key (u : Use) (v : View p) (i : ℕ) (j : p.Party)
  | mac (v : View p) (sender receiver : p.Party) (y : Numbers R)
variable {R} in
abbrev Hash.Val : Hash R → Type | wrap .. => Numbers R × Terms R | lock .. => Vec 5 Fq | body .. => (Terms R × Terms R) × Vec 5 Fq
variable {R} in
abbrev Table.Val : Table R → Type | hash z => z.Val | pads l => Sym2 p.Party → l.Msg R | key .. | mac .. => R.K
variable {R} in
/-- Each value is uniform. -/
def Table.law : (z : Table R) → PMF z.Val
  | hash (.wrap ..) | hash (.lock ..) | hash (.body ..) | pads (.commit _) | pads (.list _) | pads (.number _) | pads (.release _)
  | key .. | mac .. => unif _
/-- Code that calls a family X of calls and these oracles. -/
abbrev With (X : Type) (Y : X → Type) := Prog (X ⊕ Table R) (Two Y Table.Val)
variable {R} {X : Type} {Y : X → Type}
def look (z : Table R) : With R X Y z.Val := call (R := Two Y Table.Val) (.inr z)

/-! ## Messages -/
/-- The entries of a message that j sends. g O gives the entries for the senders O. All others are zero. -/
def Label.gather (j : p.Party) : (l : Label p) → (Finset p.Party → l.Msg R) → l.Msg R
  | commit a, g => (fun i => if j ∈ p.wide a i then (g (p.wide a i)).1 i else 0, fun i => if j ∈ p.narrow a i then (g (p.narrow a i)).2 i else 0)
  | list l, g => g l.signers
  | number v, g => fun l => if l ∈ v.list.signers then g v.list.signers l else 0
  | release v, g => fun i => let S := v.list.signers
    (fun l => if Released v i ∧ l ∈ S then (g S i).1 l else 0, fun l => if Released v i ∧ l ∈ S ∧ p.chain then (g S i).2 l else 0)
/-- The keys that j adds to its terms for itself. -/
def keyed (j : p.Party) : (l : Label p) → With R X Y (l.Msg R)
  | .number v => Pi.single j <$> look (.key .wrap v 0 j)
  | .release v => each 16 fun i => do pure (Pi.single j (← look (.key .lock v i j)), Pi.single j (← look (.key .next v i j)))
  | _ => pure 0
/-- The chain value of j at the body of position i. -/
def chain (v : View p) (i : ℕ) (j : p.Party) : With R X Y (R.K × List R.K) := do
  pure (← look (.key .wrap (numbered v) 0 j), ← (List.range i).mapM fun n => look (.key .next (home v n) n j))
/-- The streams over the bodies, in a chain. -/
def bodies (j : p.Party) : (l : Label p) → With R X Y (l.Msg R × l.Shut R)
  | .release v => (fun b => (Label.gather j (.release v) fun _ i => (b i).1, fun i => (b i).2)) <$>
      each 16 fun i => if p.chain ∧ Released v i then do look (.hash (.body v i j (← chain v i j))) else pure 0
  | _ => pure 0
/-- The MACs of j on the points y, toward the other honest keepers. -/
def macs (C : Finset p.Party) (v : View p) (j : p.Party) (y : Numbers R) : With R X Y (Terms R) :=
  each p.N fun g => if g ∈ (keepers v.list.signers \ C).erase j then look (.mac v j g y) else pure 0

namespace Mine
variable (C : Finset p.Party) (m : Mine R) (j : p.Party) (chals : List Chal)
/-- The shares of j at Commit, on its panels. -/
def shares (a : Name) : Shares :=
  (fun i => if j ∈ p.wide a i then (m.places a).map fun x => (share (p.wide a i) j Row.three.k₁ (x.x₁ i) ((m.attempt a).x₁ i)).val else none,
    fun i => if j ∈ p.narrow a i then (m.places a).map fun x => (share (p.narrow a i) j Row.three.k₂ (x.x₂ i) ((m.attempt a).x₂ i)).val else none)
/-- The points of the numbers of all positions. -/
def numbers (v : View p) : Numbers R := fun i =>
  if i.val < v.list.positions.length then m.masked (position v i).attempt (position v i).kit (chals.getD i 0) else 0
/-- The terms of j among the senders O, with the noise y, before keys and pads. -/
def term (A : Mat) (y : Pair) : (l : Label p) → Finset p.Party → l.Msg R
  | .commit a, O => let μ := weighted (R := R) O j (m.attempt a).μ; (modq y.1 - μ, modq y.2 + A.app μ)
  | .list l, O => R.ptsK.weight R.slotK O j * m.coin l.coin
  | .number v, O => fun l => R.ptsK.weight R.slotK O j * (m.attempt (position v 0).attempt).blindOf O l *
      (m.coin v.list.coin - (v.toss.map R.enc).getD 0)
  | .release v, O => fun i => let b := (m.kit (position v i).kit).bit (cellOf v i)
    let w (l : p.Party) := R.ptsK.weight R.slotK O j * (m.attempt (position v i).attempt).blindOf O l
    (fun l => w l * (1 - b), fun l => w l * b)
/-- The points under the wrap or the locks. -/
def shut : (l : Label p) → With R X Y (l.Shut R)
  | .number v => do
    let y := m.numbers chals v
    pure ((y, ← macs C v j y) + (← look (.hash (.wrap v j (← look (.key .wrap v 0 j))))))
  | .release v => each 16 fun i => if Released v i then do
      pure (m.response (position v i).attempt (chals.getD i 0) + (← look (.hash (.lock v i j (← look (.key .lock v i j)))))) else pure 0
  | _ => pure 0
/-- The message of j under the label l: terms, keys and pads with the other honest senders, then shut points, and the streams of bodies over both. -/
def send (A : Mat) (y : Pair) (l : Label p) : With R X Y (Message R) := do
  let pads ← look (.pads l); let keys ← keyed j l
  let u := l.gather j fun O => m.term j A y l O + keys + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))
  pure ⟨l, (u, ← m.shut C j chals l) + (← bodies j l)⟩
end Mine

variable (R) in
/-- What a keeper gets with the numbers: the points of other members of S, and one sum of MACs. -/
structure Proof where (senders : Finset p.Party) (points : p.Party → Numbers R) (sum : R.K)
/-- The points at z of the polynomials through the given points and the own points y of the keeper g. -/
def Proof.at (π : Proof R) (g : p.Party) (y : Numbers R) (z : R.long.P) : Numbers R := fun i =>
  R.long.extend (insert g π.senders) (fun l => update π.points g y l i) z
/-- The test of the keeper g on the view v of its first release, with its own points y from memory. It gets the points of f other members, the sum is that of the
MACs of all others on their points as given or computed, and the trace of each value is the reported number. -/
def Proof.holds (π : Proof R) (C : Finset p.Party) (v : View p) (g : p.Party) (y : Numbers R) : With R X Y Prop := do
  let S := v.list.signers
  let tags ← each p.N fun l => if l ∈ (S \ C).erase g then look (.mac (numbered v) l g (π.at g y (R.long.pts.x l))) else pure 0
  pure (π.senders ⊆ S.erase g ∧ #π.senders = p.f ∧ π.sum = ∑ l, tags l ∧ ∀ i : Fin 16, i.val < v.list.positions.length →
    ((R.long.tr (π.at g y (R.long.slots.a R.base) i)).val : Long) = v.numbers.getD i 0)

end LargeTables.Wire
