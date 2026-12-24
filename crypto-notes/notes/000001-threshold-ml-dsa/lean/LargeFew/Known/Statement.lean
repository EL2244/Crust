import LargeFew.Statement.Wire.Sampled

/-! # Frazil for large groups with few signers, on messages: values with a corrupt end

Wire/Game leaves out the streams, pads and MACs that the adversary knows. Here three kinds of them stand in the messages and tests: the streams r_aj between a
helper and a signer, the pads among makers and the MACs of a hand-off. They are any functions of their labels and of the public key, with the shown values beside
it, that are fixed before the game, and the adversary may read them. A stream from a corrupt helper enters the shares of an honest signer, and so the terms for ξ_l
before the cut. The claim is that each adversary here wins exactly as often as a written adversary with the same counts wins the game without these values, with
exact noise and with a sampler. So the bounds of Wire/Translator and Wire/Sampled hold here. The written adversary shifts the rows of the honest senders by the
points of a polynomial that is zero on C⁺ and has the known sums in the slots.

* The shift must stand when rows leave. So the claim is for one run of pair keys. A signer with a list of runs, which picks its key for a corrupt helper at
  Take, after the rows, is outside, as are keys that a corrupt party picks from answers in the game.
* Pads between an honest and a corrupt signer stay out. They are known terms that a message adds after the cut. -/
noncomputable section
namespace LargeFew.Wire.Known
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Shares)
variable {p : Profile} {R : Rings p} {X : Type} {Y : X → Type}

variable (R) in
/-- The values under keys with a corrupt end. Entries for honest pairs are not read. -/
structure Values where
  (streams : p.Req → p.Helper → p.Signer → Rows R) (makers : p.Req → Name → Sym2 p.Helper → Vec 6 Fq) (mac : p.Req → p.Helper → p.Signer → Word)
variable (t : Values R) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (key : Key)

/-! ## The games -/
/-- The hand-off with the streams toward corrupt signers, the pads toward corrupt makers and the MACs toward corrupt signers. -/
def whole (x : p.Req) (a : p.Helper) (u : Handed R) : Handed R where
  rows := u.rows - sentBy x a (∑ j ∈ x.signers ∩ Cs, t.streams x a j)
  terms g s := let n := nameOf x.attempts g s
    u.terms g s + if g ∈ x.groups ∧ s.val < x.slots ∧ a ∈ makers C x n then ∑ l ∈ univ.image (p.maker x n) ∩ C, signed a l (t.makers x n s(a, l)) else 0
  macs j := if j ∈ x.signers ∩ Cs ∧ p.self j ≠ some a then t.mac x a j else u.macs j
/-- The MACs of the corrupt members of L. -/
def macSum (j : p.Signer) (x : p.Req) : Word := ∑ a ∈ x.helpers ∩ C with p.self j ≠ some a, t.mac x a j
/-- The sum of the MACs of all other members of L. -/
def macsHold (j : p.Signer) (x : p.Req) (mac : Word) : With R X Y Prop :=
  (fun g => mac = ∑ a, g a + macSum t C j x) <$> each p.N fun a => if a ∈ x.helpers \ C ∧ p.self j ≠ some a then look (.mac x a j) else pure 0
/-- The shares of j, over all senders. -/
def shares (x : p.Req) (j : p.Signer) : With R X Y (Slot R → Rows R) :=
  (fun r => weigh x ∅ fun a => if a ∈ C then t.streams x a j else r a j) <$> look (.streams x)
/-- Wire.send and Wire.respond on these shares. -/
def send (j : p.Signer) (v : View p) : With R X Y (Message R) := do
  let u := terms (← shares t C v.list.coin.1 j) v + (← keys v j); let pad ← look (.pads v)
  pure ((only v (clip u + ∑ l ∈ (v.list.signers \ Cs).erase j, signed j l (pad s(j, l))), 0) + (← bodies v j))
def respond (j : p.Signer) (v : View p) (i : ℕ) : With R X Y (Vec 5 Fq) := do
  let z := response (← shares t C v.list.coin.1 j) v i
  (z + ·) <$> look (.hash (.lock v i j (← look (.sigma v i j true))))
/-- One move. Four moves read the known values, and the others are those of Wire/Game. -/
def move : (x : Move R) → Desk R → With R Bytes (fun _ => Out) (x.Reply × Desk R)
  | .hand a x ν, W => (fun r => (r.1.map (whole t C Cs x a), r.2)) <$> Wire.move C C' Cs Q key (.hand a x ν) W
  | .take j x w mac, W => do booked C Cs Q key (← if W.book.Takes j x then macsHold t C j x mac else pure False) (.take j x w) W
  | .step j n y count, W => (W.book.lists j n).elim (pure (none, W)) fun v => do
    let (r, W) ← booked C Cs Q key (Formed R v y) (.step j n (numbers R v y) count y) W
    ((W.book.lists j n).filter fun _ => decide r).elim (pure (none, W)) fun v => (fun u => (some u, W)) <$> send t C Cs j v
  | .respond j n i, W => do
    let (r, W) ← booked C Cs Q key True (.respond j n i) W
    ((W.book.lists j n).filter fun _ => decide r).elim (pure (none, W)) fun v => (fun u => (some u, W)) <$> respond t C j (home v i) i
  | x, W => Wire.move C C' Cs Q key x W
/-- The same where makers draw by ν. -/
def moveBy (ν : Shares → PMF Pair) : (x : Move R) → Stand R → With R Bytes (fun _ => Out) (x.Reply × Stand R)
  | .hand a x y, S => (fun r => (r.1.map (whole t C Cs x a), r.2)) <$> Wire.moveBy ν C C' Cs Q key (.hand a x y) S
  | x, (D, seen) => (fun r => (r.1, r.2, seen)) <$> move t C C' Cs Q key x D
/-- Wire.game and Wire.gameShown on these moves, where the values read the public key. -/
def game (t : Public → Values R) (A : Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), W) ← aside Table.law (A.serve (σ := Desk R) (fun
    | .inl z, W => (·, W) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, W => move (t key.pub) C C' Cs Q key x W) {})
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed)
def gameShown {W : Type} (t : W → Public → Values R) (ν : Shares → PMF Pair) (start : PMF (Key × W)) (A : W → Player R (Bytes × Sig)) : P Prop := do
  let (key, w) ← sample start
  let ((msg, σ), D, _) ← aside Table.law ((A w).serve (σ := Stand R) (fun
    | .inl z, D => (·, D) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, D => moveBy (t w key.pub) C C' Cs Q key ν x D)
      ({}, fun _ => none))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ D.book.key ≠ none ∧ msg ∉ D.book.signed)

/-! ## The written adversary -/
/-- The point of a for the values m in the slots of x, with zero on C⁺. A message for y has no weights, and its first honest sender takes the whole value. -/
def spread (x : p.Req) (a : p.Helper) : (z : Row R) → (Slot R → z.Val) → z.Val
  | .u .., m | .keyU .., m => through R.gridP {s | s.val < x.slots} C' m 0 a
  | .gram _, m | .keyGram .., m | .rho _, m | .key _, m | .screen _, m | .keyRho _, m | .factor .., m | .factorScreen .., m =>
    through R.gridP {s | s.val < x.slots} C' m 0 a
  | .screen₂ _, m | .keyBit .., m | .factor₂ .., m | .factorScreen₂ .., m => through R.gridK {s | s.val < x.slots} C' m 0 a
  | .s₁ _, m => through R.gridQ univ C' (fun _ => ∑ s with s.val = 0, m s) 0 a
  | .noise g s, m => if ((Line.noise g s : Row R).senders x \ C).min = a then m s else 0
/-- The shift of the stream from a to j. -/
def shift (x : p.Req) (a : p.Helper) (j : p.Signer) : Rows R := fun z => spread C C' x a z fun s => weigh x Cᶜ (t.streams x · j) s z
/-- One call is passed on for each call. The replies to hand-offs and the MACs that are told change. -/
def pass : (x : Bytes ⊕ Move R) → Player R (Two (fun _ => Out) Move.Reply x) :=
  let ask := call (R := Two (fun _ => Out) (Move.Reply (R := R)))
  fun
  | .inr (.hand a x ν) => Option.map (fun u => whole t C Cs x a { u with rows := u.rows + sentBy x a (∑ j ∈ x.signers \ Cs, shift t C C' x a j) }) <$>
      ask (.inr (.hand a x ν))
  | .inr (.take j x w mac) => ask (.inr (.take j x w (mac - macSum t C j x)))
  | x => ask x
/-- The same with the public key as a state, which is taken from the reply to the call for it. -/
def relay (t : Public → Values R) : (x : Bytes ⊕ Move R) → Option Public → Player R (Two (fun _ => Out) Move.Reply x × Option Public) :=
  let ask := call (R := Two (fun _ => Out) (Move.Reply (R := R)))
  fun
  | .inr (.call .key), k => (fun r => (r, k.or r)) <$> ask (.inr (.call .key))
  | x, k => (·, k) <$> k.elim (ask x) fun k => pass (t k) C C' Cs x
/-- The adversary against the game without the known values. -/
def shifted {α : Type} (t : Public → Values R) (A : Player R α) : Player R α := Prod.fst <$> A.serve (relay C C' Cs t) none

/-- **Known values change no chance and no count.** -/
def Shifts : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ), Fine R C Cs C' →
  (∀ (t : Public → Values R) A, Pr (game C C' Cs Q t A) = Pr (Wire.game C C' Cs Q (shifted C C' Cs t A))) ∧
  (∀ (W : Type) (t : W → Public → Values R) ν (start : PMF (Key × W)) A,
    Pr (gameShown C C' Cs Q t ν start A) = Pr (Wire.gameShown ν C C' Cs Q start fun w => shifted C C' Cs (t w) (A w))) ∧
  ∀ (α : Type) t (A : Player R α) h g m u k, A.Calls h g m u k → (shifted C C' Cs t A).Calls h g m u k
end LargeFew.Wire.Known
