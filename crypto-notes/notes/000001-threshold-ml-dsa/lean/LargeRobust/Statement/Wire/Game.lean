import LargeRobust.Statement.Claims
import SeedEngine.Statement.Spare

/-! # Robust Frazil for large groups on messages: the steps after the message

This is the game of Steps on messages. It writes section 3 of proofs/tables-large-robust.md as messages, built on the steps of proofs/tables-large-absent.md,
section 3. Key generation, batches and Commit stay ideal.
The holders keep the book of Steps. Its tests of keys, votes and points are now tests on messages. Its records change no reply, and the win reads
the signed messages. The moves burn, dispute, pass, finish, show and help are (D1) or (E1), (D2) or (E2), (E3), (E4), (Z1) and (Z2).

* A value and the points of the f holders C⁺ fix all points of a wire. The adversary names those of C⁺ as values: for an item at its first pass, and for the number
  and the response under a challenge at the first request that reads them, which may be a refused burn. It also names the offsets of honest points of μ.
* Coins, blinds, keys, MACs and the points of bits lie in one field E, which stands for the field K of proofs/frazil-large.md, with 256 bits at points of eight bits.
  The refusal blind is one element of it.
* One run of pair keys, one set of turns and one κ_z serve all lists. So each honest pair has one common key.
* Subkeys and own keys are ideal. Pads and votes of honest pairs and keys of honest signers are random functions of their labels. A shown subkey stands as the pads
  that it gives, so calls that guess a subkey are not priced. Pads and votes with a corrupt end, and the stream of the link over the refusal, are known and left out.
* A label holds the view in place of its digest. Streams are added where specs/frazil-large.md takes the exclusive or, and the term 1 + b of proofs/frazil-large.md is written 1 - b.
* A failed test changes nothing else. A vote goes to all honest holders. -/
noncomputable section
namespace LargeRobust.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item)
open LargeTables (Profile Listing Long)
variable {p : Profile} (W : Wires p) [Fintype W.E]

/-- The coin as an element of the finite field E, and the points and slots of the bundles of residues. The claims read no premise on them. -/
structure Rings where
  enc : p.Toss ≃ W.E
  (ptsQ : Points p.Party Fq) (κz : ℕ) (slotsQ : Fin κz → Fq)
/-- The points of C⁺ on the wires of an item. Only the fields of its kind are read. -/
structure Named where (coin refusal : p.Party → W.E := 0) (blind : p.Party → Fin p.T → W.E := 0) (bit : p.Party → Fin 128 → W.E := 0)
variable {W} in
/-- The points of C⁺ on z + ϖ and on the bundles of μ + c s₁, and the offsets of honest points. -/
structure Later (W : Wires p) where (number : p.Party → W.F := 0) (response offset : p.Party → Vec 5 Fq := 0)
/-- All that is named. -/
structure Names where (item : Item → Option (Named W) := fun _ => none) (later : Name × Name × Option Chal → Option (Later W) := fun _ => none)
/-- The values of the wires that a list reads: coin, blinds, refusal blind, value of z + ϖ, bit at the told index and response. -/
structure Values where (coin refusal : W.E := 0) (blind : Fin p.T → W.E := 0) (number : W.F := 0) (bit : Prop := False) (response : Vec 5 Fq := 0)
/-- The points of one holder on these wires. -/
structure Mine where (coin refusal bit : W.E := 0) (blind : Fin p.T → W.E := 0) (number : W.F := 0) (response : Vec 5 Fq := 0)
variable {W} (R : Rings W) (C C' : Finset p.Party)
def Names.of (N : Names W) (y : Item) : Named W := (N.item y).getD {}
def Names.at (N : Names W) (v : View W) : Later W := (N.later (v.attempt, v.kit, v.chal)).getD {}
/-- The first naming counts. -/
def Names.name (N : Names W) (v : View W) (y : Later W) : Names W := { N with later := update N.later (v.attempt, v.kit, v.chal) (some ((N.later (v.attempt, v.kit, v.chal)).getD y)) }
/-- The point of j on the bundle with the first place i, of degree f + κ_z - 1 if slots and points differ. Other places hold zero. -/
def bundled (Z : Vec 5 Fq) (y : p.Party → Vec 5 Fq) (j : p.Party) : Vec 5 Fq := fun i => if R.κz ∣ i.val then
  lagrange (Sum.elim R.slotsQ R.ptsQ.x) (univ.disjSum C') (Sum.elim (fun ς => ∑ l : Fin (5 * 256) with l.val = i.val + ς.val, Z l) (y · i)) (R.ptsQ.x j) else 0
/-- The points of j for the view v, from the values x. On C⁺ they are the named ones, but for the response. -/
def points (N : Names W) (v : View W) (x : Values W) (j : p.Party) : Mine W :=
  let fill := W.ptsE.fill W.slotE C'; let a := N.of (.attempt v.attempt)
  { coin := fill x.coin (N.of (.coin v.list.coin)).coin j, refusal := fill x.refusal a.refusal j, blind := fun i => fill (x.blind i) (a.blind · i) j
    bit := fill (if x.bit then 1 else 0) ((N.of (.kit v.kit)).bit · (cell v.number)) j, number := W.pts.fill W.slot C' x.number (N.at v).number j
    response := bundled R C' x.response (N.at v).response j + (N.at v).offset j }

/-! ## Oracles and messages -/
variable (W) in
/-- The sums under pads: List, Number, Release and the refusal. -/
inductive Use | list | number | release | refusal
/-- 16 bytes. -/
abbrev Tag := ZMod (2 ^ 128)
variable (W) in
/-- The oracle Hash: the streams of a wrap and a lock, and tags. -/
inductive Hash | wrap (v : View W) (j : p.Party) (k : W.E) | lock (v : View W) (j : p.Party) (k : W.E) | tag (v : View W) (j : p.Party) (k : W.E)
abbrev Hash.Val : Hash W → Type | wrap .. => W.F | lock .. => Vec 5 Fq | tag .. => Tag
/-- All tables. The blinds of an attempt come from its batch. The key of j on a view is ξ_j under d₂ and ξ'_j under d₃. No honest holder reads the last three: they
hold what the translator sends in place of wraps, locks and tags. -/
inductive Table (R : Rings W)
  | hash (z : Hash W) | blinds (a : Name) | pads (u : Use) (v : View W) | key (v : View W) (j : p.Party) | vote (w : Vote W) (sender receiver : p.Party)
  | wrapped (v : View W) (j : p.Party) | locked (v : View W) (j : p.Party) | tagged (v : View W) (j : p.Party)
variable {R} in
abbrev Table.Val : Table R → Type
  | hash z => z.Val | blinds _ => (Fin p.T → W.E) × W.E | pads .. => Sym2 p.Party → p.Party → W.E | key .. | vote .. => W.E
  | wrapped .. => W.F | locked .. => Vec 5 Fq | tagged .. => Tag
variable {R} in
def Table.law : (z : Table R) → PMF z.Val
  | hash (.wrap ..) | hash (.lock ..) | hash (.tag ..) | blinds _ | pads .. | key .. | vote .. | wrapped .. | locked .. | tagged .. => unif _
abbrev With (X : Type) (Y : X → Type) := Prog (X ⊕ Table R) (Two Y Table.Val)
variable {R} {X : Type} {Y : X → Type}
def look (z : Table R) : With R X Y z.Val := call (R := Two Y Table.Val) (.inr z)

/-- The owners of the sums of a use. List and the refusal have one sum, under the first member of S. -/
def Use.owners (u : Use) (S : Finset p.Party) : Finset p.Party := match u with | number | release => S | _ => {l ∈ S | S.min = l}
/-- The blind of l: the one with the number of its rank in S. -/
def blindOf (m : Fin p.T → W.E) (S : Finset p.Party) (l : p.Party) : W.E := ∑ i : Fin p.T with i.val = #{l' ∈ S | l' < l}, m i
variable (R) in
/-- The terms of j for each owner, with its key k in the term for itself. -/
def term (u : Use) (v : View W) (m : Mine W) (k : W.E) (j l : p.Party) : W.E := let S := v.list.signers
  if l ∈ u.owners S then W.ptsE.weight W.slotE S j * (match u with
    | .list => m.coin | .number => blindOf m.blind S l * (m.coin - (v.toss.map R.enc).getD 0) | .release => blindOf m.blind S l * (1 - m.bit)
    | .refusal => m.refusal * m.bit) + if l = j ∧ (u = .number ∨ u = .release) then k else 0 else 0
/-- The terms t of j under its pads with the other honest signers. -/
def padded (u : Use) (v : View W) (π : Sym2 p.Party → p.Party → W.E) (t : p.Party → W.E) (j l : p.Party) : W.E :=
  if l ∈ u.owners v.list.signers then t l + ∑ i ∈ (v.list.signers \ C).erase j, signed j i (π s(j, i) l) else 0
variable (W) in
/-- What an honest holder sends: padded terms, the refusal, a wrap or a lock with a tag, votes, bare points, a key, and the pads of two uses toward each peer. -/
structure Sent where
  (terms refusal : p.Party → W.E := 0) (wrap : W.F := 0) (lock : Vec 5 Fq := 0) (tag : Tag := 0) (votes : p.Party → W.E := 0)
  (bare : Mine W := {}) (key : W.E := 0) (pads pads' : p.Party → p.Party → W.E := 0)
/-- The message of j for the step of the view v, on its points m. At none it holds nothing. -/
def send (v : View W) (m : Mine W) (j : p.Party) : With R X Y (Sent W) :=
  if v.toss = none then (fun π => { terms := padded C .list v π (term R .list v m 0 j) j }) <$> look (.pads .list v)
  else if v.chal = none then pure {} else do
    let k : W.E ← look (.key v j); let tag : Tag ← look (.hash (.tag v j k))
    if v.poly = none then do
      pure { terms := padded C .number v (← look (.pads .number v)) (term R .number v m k j) j, tag, wrap := m.number + (← look (.hash (.wrap v j k))) }
    else do
      pure { terms := padded C .release v (← look (.pads .release v)) (term R .release v m k j) j, tag, lock := m.response + (← look (.hash (.lock v j k)))
             refusal := padded C .refusal v (← look (.pads .refusal v)) (term R .refusal v m 0 j) j }
/-- The vote of j toward all other honest holders. -/
def voting (w : Vote W) (j : p.Party) : With R X Y (Sent W) := (fun t => { votes := t }) <$> each p.N fun i => if i ∉ C ∧ i ≠ j then look (.vote w j i) else pure 0
/-- The senders in G whose vote holds at j. Corrupt senders have theirs, and j counts by its memory. -/
def counted (w : Vote W) (j : p.Party) (G : Finset p.Party) (t : p.Party → W.E) : With R X Y (Finset p.Party) :=
  (fun y => {i ∈ G | i ∈ C ∨ i = j ∨ t i = y i}) <$> each p.N fun i => if i ∈ G \ C ∧ i ≠ j then look (.vote w i j) else pure 0
/-- The pads of j toward its honest peers in S. -/
def own (v : View W) (π : Sym2 p.Party → p.Party → W.E) (j i : p.Party) : p.Party → W.E := if i ∈ (v.list.signers \ C).erase j then π s(j, i) else 0
/-- The steps that show bare points. -/
inductive Opening | second | third | fourth | long
/-- The bare points of (D2), (E2), (E4) or (Z2). -/
def Opening.cut (o : Opening) (v : View W) (m : Mine W) : Mine W := match o with
  | second => { coin := m.coin, blind := m.blind, number := if v.chal = none then 0 else m.number } | third => { bit := m.bit, refusal := m.refusal }
  | fourth => { blind := m.blind, response := m.response } | long => { response := m.response }
/-- The uses whose subkeys a signer shows, and whether it shows its key. -/
def Opening.uses (o : Opening) (v : View W) : Option (Use × View W) × Option Use := match o with
  | second => (some (.list, { list := v.list }), if v.chal = none then none else some .number) | third => (some (.refusal, v), none)
  | fourth => (none, some .release) | long => (none, none)
/-- The message of j in such a step. A signer that has sent the step of this view adds pads and key. -/
def bare (o : Opening) (v : View W) (m : Mine W) (j : p.Party) (signer : Prop) : With R X Y (Sent W) :=
  if signer then do
    let π : Sym2 p.Party → p.Party → W.E ← (o.uses v).1.elim (pure 0) fun u => look (.pads u.1 u.2)
    let y : W.E × (Sym2 p.Party → p.Party → W.E) ← (o.uses v).2.elim (pure 0) fun u => do pure (← look (.key v j), ← look (.pads u v))
    pure { bare := o.cut v m, key := y.1, pads := own C v π j, pads' := own C v y.2 j }
  else pure { bare := o.cut v m }

/-! ## Moves -/
variable (W) in
/-- The adversary calls Hash, lets a holder pass, asks for a step with the key or the votes t that it tests, or makes another call of Steps. -/
inductive Move
  | hash (z : Hash W) | hold (j : p.Party) (y : Item) (named : Named W) | list (j : p.Party) (l : Listing p)
  | number (j : p.Party) (n : Name) (toss : p.Toss) (y : Later W) | release (j : p.Party) (n : Name) (P : W.F[X]) (k : W.E)
  | burn (j : p.Party) (v : View W) (G : Finset p.Party) (t : p.Party → W.E) (y : Later W) | dispute (j : p.Party) (v : View W) (G : Finset p.Party) (t : p.Party → W.E)
  | pass (j : p.Party) (v : View W) (P : W.E[X]) | finish (j : p.Party) (v : View W) (P : W.E[X]) (G : Finset p.Party) (t : p.Party → W.E)
  | show (j : p.Party) (n : Name) (k : W.E) | help (j : p.Party) (v : View W) (G : Finset p.Party) (t : p.Party → W.E) | call (x : Call W)
abbrev Move.Reply : Move W → Type | hash z => z.Val | call x => x.Reply | _ => Option (Sent W)
variable (W) in
abbrev Player (α : Type) := Prog (Bytes ⊕ Move W) (Two (fun _ => Out) Move.Reply) α
/-- The calls of Steps that need no message. -/
def Plain : Call W → Prop | .key | .nonce _ | .kit _ | .coin _ | .commit .. | .plus .. | .take .. | .close .. | .spend .. | .restart _ => True | _ => False
variable (W) in
structure Desk where (book : Book W := {}) (vault : Vault W := {}) (names : Names W := {})
variable (Q : ℕ) (key : Key)
namespace Desk
variable (D : Desk W)
/-- The true values for the view v, with the blinds b. -/
def values (v : View W) (b : (Fin p.T → W.E) × W.E) : Values W := let c := v.chal.getD 0
  { coin := R.enc (D.vault.base.coins v.list.coin), refusal := b.2, blind := b.1, number := D.vault.value key v.attempt v.kit c
    bit := D.vault.Bit v.kit v.number, response := D.vault.base.masks v.attempt + modq (scale c key.2.1) }
/-- The points of j for the view v. -/
def mine (v : View W) (j : p.Party) : With R X Y (Mine W) := (fun b => points R C' D.names v (D.values (R := R) key v b) j) <$> look (.blinds v.attempt)
/-- A step of the code of Steps, on the book as see shows it. Tests of points read the true points. The step gives the new book, but for the views of (D2) and for
the votes, where only those of the holders in J are new. -/
def booked (x : Call W) (J : Finset p.Party := ∅) (see : Book W → Book W := id) : With R Bytes (fun _ => Out) (x.Reply × Desk W) :=
  (fun r => (r.1.1, { D with book := { r.1.2 with votes := fun i => if i ∈ J then r.1.2.votes i else D.book.votes i, opened := D.book.opened }, vault := r.2 })) <$>
    (Book.step C C' Q x (see D.book)).serve (σ := Vault W) (fun
      | .inl z, V => (·, V) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
      | .inr (.onP i a κ c _ P), V => pure (P.eval (W.pts.x i) = W.pts.fill W.slot C' (V.value key a κ c) ((D.names.later (a, κ, some c)).getD {}).number i, V)
      | .inr (.onB i _ κ d _ P), V => pure (P.eval (W.ptsE.x i) = W.ptsE.fill W.slotE C' (if V.Bit κ d then 1 else 0) ((D.names.of (.kit κ)).bit · (cell d)) i, V)
      | .inr z, V => sample (Vault.answer key z V)) D.vault
end Desk
/-- The book as j sees it once the votes of G on w have held. -/
def heard (j : p.Party) (G : Finset p.Party) (w : Vote W) (B : Book W) : Book W := { B with votes := fun i => if i = j then B.votes j else {y | i ∈ G ∧ y = w} }
/-- The reply, if the step r went on. -/
def onward {ρ : Type} (r : Option ρ × Desk W) (u : Desk W → With R X Y (Sent W)) : With R X Y (Option (Sent W) × Desk W) :=
  if r.1.isSome then (fun y => (some y, r.2)) <$> u r.2 else pure (none, r.2)
/-- The message of j for the view that it now holds on the list n. -/
def sending (j : p.Party) (n : Name) (D : Desk W) : With R X Y (Sent W) := (D.book.lists j n).elim (pure {}) fun v => do send C v (← D.mine C' key v j) j
def baring (o : Opening) (v : View W) (j : p.Party) (D : Desk W) : With R X Y (Sent W) := do bare C o v (← D.mine C' key v j) j (D.book.lists j v.list.coin = some v)
def move : (x : Move W) → Desk W → With R Bytes (fun _ => Out) (x.Reply × Desk W)
  | .hash z, D => (·, D) <$> look (.hash z)
  | .hold j y named, D => (fun r => (r.1, if r.1.isSome then { r.2 with names := { D.names with item := update D.names.item y (some ((D.names.item y).getD named)) } }
      else r.2)) <$> (fun r => (r.1.map fun _ => {}, r.2)) <$> D.booked C C' Q key (.hold j y)
  | .list j l, D => do onward (← D.booked C C' Q key (.list j l)) (sending C C' key j l.coin)
  | .number j n toss y, D => do
    let r ← D.booked C C' Q key (.number j n toss)
    onward (r.1, { r.2 with names := ((r.2.book.lists j n).filter fun _ => r.1.isSome).elim D.names (D.names.name · y) }) (sending C C' key j n)
  -- The key is compared first, and the ideal test of the key is switched off.
  | .release j n P k, D => (D.book.lists j n).elim (pure (none, D)) fun v => if v.chal ≠ none ∧ v.poly = none ∧ D.book.Holds j v then do
      if k = (← look (.key v j)) then do onward (← D.booked C C' Q key (.release j n P) ∅ fun B => { B with opened := Set.univ }) (sending C C' key j n)
      else pure (none, D)
    else pure (none, D)
  | .burn j v G t y, D => do
    let G ← counted C (.burn v) j G t
    onward (← { D with names := D.names.name v y }.booked C C' Q key (.burn j v G) {j} (heard j G (.burn v))) fun _ => voting C (.burn v) j
  | .dispute j v G t, D => do
    let G ← counted C (.burn v) j G t
    onward (← D.booked C C' Q key (.dispute j v G) ∅ (heard j G (.burn v))) (baring C C' key (if v.poly = none then .second else .third) v j)
  | .pass j v P, D => do onward (← D.booked C C' Q key (.pass j v P) {j}) fun _ => voting C (.pass v P) j
  | .finish j v P G t, D => do
    let G ← counted C (.pass v P) j G t
    onward (← D.booked C C' Q key (.finish j v P G) ∅ (heard j G (.pass v P))) (baring C C' key .fourth v j)
  | .show j n k, D => (D.book.lists j n).elim (pure (none, D)) fun v => if v.poly ≠ none then do
      if k = (← look (.key v j)) then (fun y => (some y, { D with book := D.book.vote j (.unlock v) })) <$> voting C (.unlock v) j else pure (none, D)
    else pure (none, D)
  | .help j v G t, D => do
    let G ← counted C (.unlock v) j G t
    onward (← D.booked C C' Q key (.help j v G) ∅ (heard j G (.unlock v))) (baring C C' key .long v j)
  | .call x, D => if Plain x then D.booked C C' Q key x else pure (x.refuse, D)
variable (R) in
/-- The game of Steps on messages, for a set C' = C⁺ of f holders. -/
def game (A : Player W (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), D) ← aside (Table.law (R := R)) (A.serve (σ := Desk W) (fun
    | .inl z, D => (·, D) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, D => move C C' Q key x D) {})
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ D.book.key ≠ none ∧ msg ∉ D.book.signed)

end LargeRobust.Wire
