import MoulinCores.Statement.Wire.Rings
import MoulinCores.Statement.Simulator

/-! # Serac on messages: the second kind

Key generation and batches stay ideal, and give points. Top, the low part, Mask and Release are now messages of honest signers, as in
section 2 of proofs/cores.md and section 3 of proofs/serac.md. The signers keep the memory and the tests of `Book.step`. The
ideal steps after the message answer with fixed values (`Ask.refuse`), which show only that all honest signers have called on one view.
Each accepted call of Top, of an opening or of Release gives the adversary the message of its signer. The adversary adds messages up as it
likes, and reports any values. All else is as in `Claims`: one key, static corruption, classical calls, a uniform matrix, noise that is drawn
exactly, and no copy of memory.

* Pair keys and seeds are ideal. The pads of honest pairs and the hidden pieces of keys and blinds are random functions of their labels,
  which nobody else calls. Pads with a corrupt party are known, and are left out. The adversary names the known pieces, as points.
* A label holds the attempt and the view in place of their digest. By rule (J2) of proofs/cores-joined.md the digest begins with the last
  digest of the batch. This one holds replies under fresh masks that are sent after `J`. So the game refuses a call for the weights of an
  attempt that is not yet rounded. Collisions of digests, and earlier calls that guess a digest, are not priced.
* The adversary names the points of the value on cores and of `W` for each attempt, also on a carried block.
* An opener sends its message whole. The schedule that sends top bits first and the variants are not covered, and the draw of residues
  modulo `P` from eight bytes is not priced. -/
noncomputable section
namespace MoulinCores.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} (R : Rings p)

/-! ## Oracles -/
/-- The label of a round of messages. -/
inductive Label | top (a : Name) (msg : Bytes) | stage (a : Name) (s : ℕ) (v : View) | release (a : Name) (v : View)
/-- One value for each wire and keeper, and a response. The *last values* are those of the fourth wire. -/
abbrev Last := (∀ t, Fin (p.f + 1) → R.Λ t) × Vec 5 Fq
/-- A message, and a pad: digits of the top, a low part with a value for Mask, or the values of Release. -/
abbrev Label.Msg : Label → Type | top .. => Place × Fin R.digits → R.Digit | stage .. => Vec 6 Fq × Fp | release .. => Last R
/-- The oracles that the adversary may call beside `H`: the weights of a view, and for a view and an owner the wrap under three keys and
the lock under four. `Hash` stands for all three. -/
inductive Hash
  | weights (a : Name) (v : View) | wrap (a : Name) (v : View) (j : p.Party) (k : R.Λ .top × R.Λ .low × R.Λ .mask)
  | lock (a : Name) (v : View) (j : p.Party) (k : ∀ t, R.Λ t)
/-- All oracles beside `H`. `pads` gives a pad for each pair, and `secrets` the hidden keys and blinds of a view. -/
inductive Table | hash (z : Hash R) | pads (l : Label) | secrets (a : Name) (v : View)
variable {R} in
abbrev Hash.Val : Hash R → Type | weights .. => R.Weights | wrap .. => Fin (p.f + 1) → R.Λ .pass | lock .. => Vec 5 Fq
variable {R} in
abbrev Table.Val : Table R → Type | hash z => z.Val | pads l => Sym2 p.Party → l.Msg R | secrets .. => R.Secrets
variable {R} in
/-- Each value is uniform. -/
def Table.law : (z : Table R) → PMF z.Val
  | hash (.weights ..) | hash (.wrap ..) | hash (.lock ..) | pads (.top ..) | pads (.stage ..) | pads (.release ..) | secrets .. => unif _

/-! ## Calls and the public record -/
/-- The adversary calls `Hash`, or makes a call of the game on ideal steps. With it come points. The first pass of a batch names those
of its outputs, the first pass of all also names those of the key (entry 0), and the first Release on a view names those of keys and blinds. -/
inductive Move | hash (z : Hash R) | call (x : Call p) (named : ℕ → R.Holds) (marks : R.Marks)
/-- A message of a signer. -/
abbrev Message := (l : Label) × l.Msg R
variable {R} in
abbrev Move.Reply : Move R → Type | hash z => Option z.Val | call x .. => x.Reply × Option (Message R)
abbrev Player (α : Type) := Prog (Bytes ⊕ Move R) (Two (fun _ => Out) Move.Reply) α
/-- The book, with what the adversary has named. `lead` holds the public part of each top, and `tested` the attempts on which a signer has called
Release. -/
structure Desk where
  book : Book p := {}
  named : Option ℕ → Option (ℕ → R.Holds) := fun _ => none
  marks : Name → View → Option R.Marks := fun _ _ => none
  lead : Name → High := 0
  tested : Finset Name := ∅
def Call.refuse : (x : Call p) → x.Reply | .key | .act .. => none | .propose _ | .drop .. | .restart _ => ()

namespace Desk
variable {R} (N : Counts) (W : Desk R)
/-- Release is called on at most `N.tests` attempts, and nobody asks for a verdict. -/
def Admits : Call p → Prop
  | .act n (.release i _) => (n, i) ∈ W.tested ∨ #W.tested < N.tests
  | .act _ (.ask _) => False
  | _ => True
/-- The weights of an attempt wait for its rounding. -/
def Answers : Hash R → Prop | .weights a _ => a ∈ W.book.rounded | _ => True
/-- The record after a call with the reply `r` and the book `B`, and the signer and label of the message that this call sends. -/
def note (named : ℕ → R.Holds) (marks : R.Marks) (B : Book p) : (x : Call p) → x.Reply → Desk R × Option (p.Party × Label)
  | .act n (.pass ..), some _ => ({ W with
      book := B, named := fun k => if k = none ∨ k = some n then some ((W.named k).getD named) else W.named k }, none)
  | .act n (.round i J ..), some _ => ({ W with book := B, lead := update W.lead (n, i) fun l => (J l / 2 ^ (p.r - 4) : ℕ) }, none)
  | .act n (.top i j msg), some _ => ({ W with book := B }, some (j, .top (n, i) msg))
  | .act n (.open i j _), some _ => ({ W with book := B }, match B.phase j (n, i) with
    | some (.after s, v) => some (j, .stage (n, i) s v) | _ => none)
  | .act n (.release i j), some _ => let v := (B.releases (n, i) j).getD { msg := [] }
    ({ W with
      book := B, tested := insert (n, i) W.tested
      marks := update W.marks (n, i) (update (W.marks (n, i)) v (some ((W.marks (n, i) v).getD marks))) }, some (j, .release (n, i) v))
  | _, _ => ({ W with book := B }, none)
/-- The points for an attempt: of the key, of the attempt, of its nonce and of the kit `κ`. -/
def holds (r : Request p) (a κ : Name) : R.Holds :=
  let at' (n : Option ℕ) (i : ℕ) : R.Holds := (W.named n).elim default (· i)
  { at' none 0 with
    top := (at' a.1 a.2).top, point := (at' a.1 a.2).point, product := (at' (r.nonce a.2).1 (r.nonce a.2).2).product
    mask := (at' κ.1 κ.2).mask, cells := (at' κ.1 κ.2).cells }
end Desk
def Label.attempt : Label → Name | top a _ | stage a .. | release a _ => a
def Label.kit : Label → Name | top .. => 0 | stage _ _ v | release _ v => v.kit
/-- The public values that the terms under a label read. -/
structure Setting where (crew : p.Crew) (holds : R.Holds) (marks : R.Marks) (lead : High)
variable {R} in
def Desk.setting (W : Desk R) (r : Request p) (l : Label) : Setting R where
  crew := r.crew
  holds := W.holds r l.attempt l.kit
  marks := (match l with | .release a v => W.marks a v | _ => none).getD fun _ _ => (0, default, 0)
  lead := W.lead l.attempt

/-! ## Terms and pads -/
variable {R} (C C' : Finset p.Party)
/-- The senders of each entry of a message under the crew `c`. `g O` gives the entries for the senders `O`. An entry that `j` does not send is zero. -/
def Label.gather (c : p.Crew) (j : p.Party) : (l : Label) → (Finset p.Party → l.Msg R) → l.Msg R
  | top .., g => fun e => let O := p.openers c (p.slot e.1); if j ∈ O then g O e else 0
  | stage _ s _, g => (fun i => let O := p.openers c (p.slot i); if p.stage (p.slot i) = s ∧ j ∈ O then (g O).1 i else 0,
      if s = p.last then (g (p.signers c)).2 else 0)
  | release .., g => g (p.signers c)
instance (l : Label) : AddCommGroup (l.Msg R) := match l with | .top .. | .stage .. | .release .. => inferInstance
/-- The term of `j` among the senders `O`, on the values `o` and with the noise `y`. Release also reads the secrets and the weights. -/
def term (σ : Setting R) (o : R.Values) (y : Vec 5 Fq) (sχ : R.Secrets × R.Weights) (j : p.Party) :
    (l : Label) → Finset p.Party → l.Msg R := fun l O =>
  let mine := R.weighted C' O j σ.holds o
  match l with
  | .top .. => fun e => R.prTop (mine.top e)
  | .stage _ _ v => (fun i => R.prLow (mine.low v.chal i), R.prMask (mine.masked v.chal))
  | .release _ v => (R.blinded C' σ.crew sχ.1 σ.marks sχ.2 σ.lead v σ.holds o j, y + mine.shift v.chal)
/-- Code that calls `H` or another family `Q` of calls, and the further oracles. -/
abbrev With (Q : Type) (A : Q → Type) := Prog (Q ⊕ Table R) (Two A Table.Val)
def look {Q : Type} {A : Q → Type} (z : Table R) : With (R := R) Q A z.Val := call (R := Two A Table.Val) (.inr z)
/-- The secrets and the weights of a Release. Other rounds read none. -/
def secretsOf {Q : Type} {A : Q → Type} : Label → With (R := R) Q A (R.Secrets × R.Weights)
  | .release a v => do pure (← look (.secrets a v), ← look (.hash (.weights a v)))
  | _ => pure (0, Classical.arbitrary _)
/-- The point of `Hash` for the wrap of the keeper `j` with the keys `k`. -/
def wrapAt (a : Name) (v : View) (j : p.Party) (k : ∀ t, R.Λ t) : Hash R := .wrap a v j (k .top, k .low, k .mask)
/-- A keeper adds its wrap to the last values and its lock to the response. -/
def cover {Q : Type} {A : Q → Type} (σ : Setting R) (s : R.Secrets) (j : p.Party) : (l : Label) → l.Msg R → With (R := R) Q A (l.Msg R)
  | .release a v, m => if h : ∃ n, R.keeper σ.crew n = j then do
      let k := R.keys C' σ.crew s σ.marks h.choose
      let wrap : Fin (p.f + 1) → R.Λ .pass ← look (.hash (wrapAt a v j k)); let lock : Vec 5 Fq ← look (.hash (.lock a v j k))
      pure (update m.1 .pass (m.1 .pass + wrap), m.2 + lock)
    else pure m
  | _, m => pure m

/-! ## The game -/
/-- The true values for an attempt and a kit. -/
def values (key : Key) (W : Desk R) (V : Vault p) (a κ : Name) : R.Values where
  top e := R.upTop (R.digitsOf (W.lead a) (V.tries a).arc e)
  point i := R.upLow ((V.tries a).point i)
  s₁ i := R.upLow (key.2.1 i)
  s₂ i := R.upLow (key.2.2 i)
  product i := R.upMask ((V.nonces (V.tries a).plan.nonce).product i)
  gamma i := R.upMask (cross key.2.1 key.2.1 i)
  mask := R.upMask (V.kits κ).mask
  cells c := if c.val = (V.kits κ).cell then 1 else 0
/-- The ideal steps that stay. -/
def Ask.Ahead : Ask p → Bool | .top .. | .settle .. | .low .. | .mask .. | .check .. | .truth .. | .verdict .. => false | _ => true
/-- The desk, the vault, and the first part `y_j` of each signer's noise. -/
abbrev State := Desk R × Vault p × (Name → p.Party → Vec 5 Fq)
/-- The message of `j` under the label `l`: its term, plus its pads with the other honest senders, under wrap and lock. -/
def send (σ : Setting R) (o : R.Values) (y : Vec 5 Fq) (j : p.Party) (l : Label) : With (R := R) Bytes (fun _ => Out) (l.Msg R) := do
  let sχ ← secretsOf l; let pads ← look (.pads l)
  cover C' σ sχ.1 j l (l.gather σ.crew j fun O => term C' σ o y sχ j l O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i)))
variable (N : Counts)
/-- One move under a key. -/
def move (key : Key) : (x : Move R) → State (R := R) → With (R := R) Bytes (fun _ => Out) (x.Reply × State (R := R))
  | .hash z, s => if s.1.Answers z then (fun y => (some y, s)) <$> look (.hash z) else pure (none, s)
  | .call x named marks, (W, V, y) => if W.Admits N x then do
      let ((r, B), V') ← (Book.step C N x W.book).serve (σ := Vault p) (fun
        | .inl z, V => (·, V) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
        | .inr z, V => if Ask.Ahead z then sample (Vault.answer key z V) else pure (z.refuse, V)) V
      let y := match x with
        | .act n (.enter i j ..) => update y (n, i) (update (y (n, i)) j (y (n, i) j + modq ((V'.tries (n, i)).noise.1 - (V.tries (n, i)).noise.1)))
        | _ => y
      let (W, sends) := W.note named marks B x r
      match sends.bind fun m => (B.requests[m.2.attempt.1]?).map (m, ·) with
      | some ((j, l), req) => do
        let m ← send C C' (W.setting req l) (values key W V' l.attempt l.kit) (y l.attempt j) j l
        pure ((r, some ⟨l, m⟩), W, V', y)
      | none => pure ((r, none), W, V', y)
    else pure ((Call.refuse x, none), W, V, y)
/-- The game of `Statement/Signers` on messages, for a set `C' = C⁺` of `f` holders. -/
def game (A : Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), W, _) ← aside Table.law (A.serve (σ := State) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' N key x s) ({}, {}, 0))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed)

end MoulinCores.Wire
