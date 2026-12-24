import RobustTables.Statement.Setting

/-! # Robust Frazil: the honest holders and the game

The holders run sections 2 and 3 of proofs/frazil-robust.md as code: roots, Commit, (A1), (A2) and single keys ahead of the message, and
List, Mask and Release with tags, held lists, disputes (D1) to (D3), (Z1) and (Z2) after it. The adversary plays the corrupt set `C`, the coordinator and
the network, and may send each request to each holder at any time.

**What stays ideal.** These are the tools of proofs/exact-robust.md, with Lemma 1 (a) and (b) and the rules of section 1 on rings, slots and layouts in accounts, which
are new in proofs/frazil-robust.md and are assumed here.
* *Batches.* A batch is the making of its items, as in `MoulinTables/Statement/Signers`. A preparer locks, and then becomes ready. The adversary may
  spoil a batch on which no honest party has become ready. It then reads the nonces, the masks `μ` and the kits, and nobody becomes ready.
* *The run for `u`.* The value `e_u` shows when the nonce is made, which is earlier than in proofs/frazil-robust.md. All parties that pass hold the true `e_u` and one set `K`. The
  run follows *ready*, so it is taken to show nothing but `e_u`, also if it fails. Join, the claims of a dead batch and its key dispute have no move, and are taken to
  show nothing beyond a spoil. So four rules of Table 5 are built in: `K` in the tally, one tally, `r` never opens, and the power of two. Controls drop the first three from the
  ideal run, and `Run/Game` has the run on messages. Messages are typed values, so the rules on forms, kinds of items and negative counts are built in too.
* *Accounts.* An account shows its constants, and whether its rows are zero on the true points of the prover. An honest prover is cleared only on a
  statement about values that it has sent. So the answer to (D1) holds the open elements in the clear. A corrupt prover may sign any summary in proofs/frazil-robust.md. By
  Lemma A (b) the answer reads points of `C` alone, so the game keeps only the four statements that honest parties make.
* *Signatures for claims* are a record of what honest parties have signed, and *pair keys* are random functions. (D3) opens all pads of the pair.
* *Values from seeds,* such as keys, seeds and blinds of coins and kits, noise keys, term keys and masks of sketches, are drawn, and digests and chain values are their inputs.
* *The cap* `Q` is one count for all holders. The rule of `2^64` attempts for each holder, which keeps `Q` under `2^65`, is not modelled.
* *Key generation* shows `ρ`, `A`, `t` and the masked values of `MoulinTables/Statement/Sampled`.

**More for the adversary.** It says when a party takes each item after it is ready or has passed, and may test a value against a key of a party outside `C⁺` (`probe`). A
party becomes ready and passes without waiting for the others, and a batch may be spoiled after all have locked. Commit, (A1), (A2) and single keys come attempt by
attempt and in any order, (Z1) runs without a cap, and signed sketches and statements outlast a restart. A refused request changes nothing.

**Other departures.** The adversary names the points of `C⁺` on each item once, before the first lock, which is the pass of the last tally of the batch. A spoil shows no coin and no key, seed or
blind of a kit or a coin, which is less than Lemma 1 allows. Such items are never held. The rule on the form of `M'` is not modelled, so honest signers list any bytes. Noise keys, term keys and masks of
sketches are drawn, as values of `F` under a new name are, and it reads those with a corrupt owner. The oracle for noise reads the shares too, and gives a draw of the
sampler. A member draws at all places, and shows all shares in (A1). The sum on `μ` in (A2) has one weight for each place, where the specification packs eleven
places into one element of `𝔽`. One sketch, one digest and one signature serve both rings. Timers are the moves `dismiss`, and on a
batch this also ends the taking of items and Commit. Positions count from 0. The protocol of proofs/frazil-robust.md hashes each `c̃` and offset into `d`. The model leaves them out but for
disputes, so it needs an `H` that gives one answer for an input. All departures of `MoulinTables/Statement/Wire/Game` stand, but that points are named by `name`, noise comes
from the sampler, pads with a corrupt end are added and terms for `w` are cut to their top digits. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal)

/-- Code for the first family of calls, inside two families. -/
def lift {Q Z α : Type} {A : Q → Type} {V : Z → Type} (x : Prog Q A α) : Prog (Q ⊕ Z) (Two A V) α := x.via fun z => call (R := Two A V) (.inl z)
/-- A call of the second family. -/
def own {Q Z : Type} {A : Q → Type} {V : Z → Type} (z : Z) : Prog (Q ⊕ Z) (Two A V) (V z) := call (R := Two A V) (.inr z)
/-- What a spoil shows of an item. -/
abbrev Hidden : Item → Type | .attempt _ => Pair × Vec 5 Fq | .kit _ => (Fp × Fp) × ℕ × ℕ | .coin _ => Unit
def hidden {p : Profile} (V : Vault p) : (y : Item) → Hidden y
  | .attempt a => ((V.nonces a).x, (V.nonces a).mask) | .kit κ => ((V.kits κ).hidden, (V.kits κ).coin) | .coin _ => ()

namespace Firm
variable {p : Profile} (X : Firm p)

/-! ## After the message -/
/-- Code that calls `H`, the oracles of Frazil on messages and those after the message. -/
abbrev Rear := Prog ((Bytes ⊕ Table X.R) ⊕ X.After) (Two (Two (fun _ => Out) Table.Val) After.Val)
/-- The desk of Frazil on messages, and a record of the last state in which a party has sent on each list. -/
structure Core where
  desk : Desk X.R := {}
  seen : p.Party → Name → Option (Open p) := fun _ _ => none
/-- Statements of accounts after the message: the sums of (Z1) under the challenge `c`, and the row of (D2). -/
inductive Aft
  | lanes (v : View p) (i : Fin 16) (c : Chal) (s : Salt) (y : Fin (p.T - p.f) → X.F) | row (d : X.Dispute) (mine : X.Opens) (ψ : p.Party → X.Both)
/-- The lists that are open or held, the disputes that a party has answered with its sketches, the signed sketches (signer, other end, label, value), the
pairs whose keys have opened, and the statements on values that a party has sent. -/
structure Held extends X.Core where
  holds : Set (p.Party × Name) := ∅
  answered : p.Party → Name → Option (X.Dispute × (p.Party → X.Both)) := fun _ _ => none
  signed : Set (p.Party × p.Party × X.Dispute × X.Both) := ∅
  opened : Set (Sym2 p.Party) := ∅
  told : p.Party → Set X.Aft := fun _ => ∅
/-- The moves after the message. `call` holds the calls of `Signers` that stay, List and the later requests among them. `masks` reads the masks of pairs with a corrupt
end, `pads` the pads of an opened pair, `probe` tests a value against a key, and `judge` is an account. -/
inductive Step
  | hash (z : Wire.Hash X.R) | ask (z : X.Late) | masks (d : X.Dispute) | pads (l : Label p) (e : Sym2 p.Party)
  | probe (v : View p) (i : Fin 16) (j : p.Party) (k : X.Keyed)
  | call (x : Call p) (named : Option Item → Named X.R) | show (j : p.Party) (n i : ℕ) (k : X.R.K)
  | dispute (j : p.Party) (n h : ℕ) (dl : p.Party → X.Opens) (ch : Chain X.R) | sign (j : p.Party) (n : Name) (l : p.Party)
  | pair (j l : p.Party) (d : X.Dispute) (ψ ψ' : X.Both)
  | lanes (j : p.Party) (n : Name) (i : Fin 16) (k : X.R.K) (s : Salt) | places (j : p.Party) (n : Name) (i : Fin 16) (k : X.R.K)
  | dismiss (j : p.Party) (n : Name) | judge (j : p.Party) (c : X.Aft)
variable {X}
abbrev Step.Reply : X.Step → Type
  | hash z => z.Val | ask z => z.Val | masks _ => Sym2 p.Party → X.Both | pads l _ => Option (l.Msg X.R) | probe .. | «show» .. | sign .. | judge .. => Prop
  | call x _ => x.Reply × Option (Message X.R × Tags) | dispute .. => Option (X.Opens × (p.Party → X.Both)) | pair .. => Option X.Both
  | lanes .. => Option (Fin (p.T - p.f) → X.F) | places .. => Option (Vec 5 Fq) | dismiss .. => Unit
/-- The list on which a call has a party send. -/
def listOf : Call p → Option (p.Party × Name) | .list j l => some (j, l.coin) | .step j n .. => some (j, n) | _ => none
/-- `Desk.note`, with the record of lists. -/
def Core.note (W : X.Core) (named : Option Item → Named X.R) (B : Book p) (x : Call p) (r : x.Reply) :
    X.Core × Option (p.Party × Label p × List Chal) := let n := W.desk.note named B x r
  (⟨n.1, fun j c => if n.2.isSome ∧ listOf x = some (j, c) then B.lists j c else W.seen j c⟩, n.2)
/-- A signer set lies among the preparers of each item that its request names. -/
def Allows (X : Firm p) : Call p → Prop | .list _ l => ∀ y ∈ .coin l.coin :: l.items, l.signers ⊆ X.makers y | _ => True

variable (C C' : Finset p.Party) (Q : ℕ)
def asked (z : X.Late) : X.Rear z.Val := own (V := After.Val) (.inl z)
def masksOf (d : X.Dispute) : X.Rear (Sym2 p.Party → X.Both) := own (V := After.Val) (.inr d)
def secrets (v : View p) : X.Rear (Secrets X.R) := lift (secretsOf (.step v))
/-- The pads of all pairs under a label. -/
def padsAt (l : Label p) : X.Rear (Sym2 p.Party → l.Msg X.R) := do
  let h : Sym2 p.Party → l.Msg X.R ← lift (look (.pads l)); let k : Sym2 p.Party → l.Msg X.R ← asked (.known l)
  pure fun e => if Meets C e then k e else h e
/-- The pads of `j` toward each party, at all places up to the view `v`. -/
def pairPads (j : p.Party) (v : View p) : X.Rear (p.Party → X.Opens) :=
  List.sum <$> (trail v).mapM fun l => (fun π i => spread l (l.gather j fun _ => π s(j, i))) <$> padsAt C l
/-- The tags of a Release, for code `tag` that gives a tag. -/
def tags {Z : Type} {Y : Z → Type} (tag : View p → Fin 16 → X.Keyed → Prog Z Y Tag) (σ : Setting X.R) (s : Secrets X.R) (j : p.Party) :
    Label p → Prog Z Y (Tags)
  | .step v => do
    let c ← if sent v < done v then tag v (.ofNat 16 (sent v)) (.chain (σ.chain C' v s (.ofNat 16 (sent v)) j)) else pure 0
    let k : Fin 16 → Bool → Tag ← each 16 fun i => if Released v i then do
        let t₀ ← tag v i (.seed false ((σ.kit v i).seeds C' (s.2 i) j).1); let t₁ ← tag v i (.seed true ((σ.kit v i).accept C' (s.2 i) j))
        pure fun b => if b then t₁ else t₀
      else pure 0
    pure (c, k)
  | _ => pure 0
/-- The message of `j` under the label of List or of a later request, with all its pads and its tags. -/
def send (σ : Setting X.R) (o : Values X.R) (j : p.Party) (l : Label p) : X.Rear ((l.Msg X.R × (Fin 16 → Vec 5 Fq)) × Tags) := do
  let s ← lift (secretsOf l); let π ← padsAt C l
  let m := l.gather j fun O => term C' σ o 0 s j l O + ∑ i ∈ O.erase j, signed j i (π s(j, i))
  let u := (m, ← lift (locked C' σ o s j l)) + (← lift (streams C' σ s j l))
  pure (u, ← tags C' (fun v i k => asked (.tag v i j k)) σ s j l)
/-- The terms of `j` at all places up to the view of a dispute. -/
def terms (W : Desk X.R) (o : Values X.R) (s : Secrets X.R) (v : View p) (chals : List Chal) (j : p.Party) : X.Opens :=
  gathered j v (term C' (W.setting chals) o 0 s j)
/-- The points of `j` of the response at position `i` under the challenge `c`. -/
def placesAt (key : Key) (W : Desk X.R) (V : Vault p) (v : View p) (i : ℕ) (c : Chal) (j : p.Party) : Vec 5 Fq := let a := (position v i).attempt
  places C' (W.at' none) (W.at' (some (.attempt a))) (modq key.2.1) (V.nonces a).mask c j
/-- The rows of a statement are zero on the true points of `j`. -/
def Aft.holds (key : Key) (W : Desk X.R) (V : Vault p) (j : p.Party) : X.Aft → X.Rear Prop
  | .lanes v i c s y => (fun χ => y = laneSums χ (placesAt C' key W V v i c j)) <$> asked (.lanes v i s)
  | .row d mine ψ => do
    let s ← secrets d.view; let ω : X.Weights ← asked (.weights d); let r ← masksOf d
    pure (rowSum d ω j (terms C' W (values key V) s d.view d.chals j) mine ψ r = 0)
/-- (Z1) and (Z2) run only on a true showing of the accept seed of a position whose body was sent. On an open list it is also Reclaim. -/
def onShowing {β : Type} (key : Key) (j : p.Party) (n : Name) (i : Fin 16) (k : X.R.K) (W : X.Held) (V : Vault p)
    (f : Open p → X.Held → X.Rear (β × X.Held)) : X.Rear (Option β × X.Held × Vault p) := (W.seen j n).elim (pure (none, W, V)) fun o =>
  if (j, n) ∈ W.holds ∧ i.val < o.sent then do
    let κ := (position o.view i).kit
    if k = (W.desk.at' (some (.kit κ))).accept C' (← lift (look (.kitKeys κ))) j then do
      let (_, D, _) ← lift (Wire.move C C' Q key (.show j n i k) (W.desk, V))
      (fun r => (some r.1, r.2, V)) <$> f o { W with desk := D }
    else pure (none, W, V)
  else pure (none, W, V)
/-- One move after the message, under a key. -/
def step (key : Key) : (x : X.Step) → X.Held × Vault p → X.Rear (x.Reply × X.Held × Vault p)
  | .hash z, s => (·, s) <$> lift (look (.hash z))
  | .ask z, s => (·, s) <$> asked z
  | .masks d, s => (fun r => (fun e => if Meets C e then r e else 0, s)) <$> masksOf d
  | .pads l e, s => if e ∈ s.1.opened then (fun π => (some (π e), s)) <$> padsAt C l else pure (none, s)
  | .probe v i j k, s => (fun t => (j ∉ C' ∧ k.Right C' (s.1.desk.setting []) t v i j, s)) <$> secrets v
  | .call x named, (W, V) => if W.desk.Admits x ∧ X.Allows x then do
      let ((r, B), V) ← lift (booked C Q key C' x (W.desk, V))
      let (D, sends) := W.toCore.note named B x r
      match sends with
      | some (j, l, chals) => do
        let u ← send C C' (D.desk.setting chals) (values key V) j l
        pure ((r, some (⟨l, u.1⟩, u.2)), { W with toCore := D, holds := W.holds ∪ {y | listOf x = some y} }, V)
      | none => pure ((r, none), { W with toCore := D, holds := {y ∈ W.holds | x ≠ .restart y.1} }, V)
    else pure ((x.refuse, none), W, V)
  | .show j n i k, (W, V) => (fun r => (r.1, { W with desk := r.2.1 }, V)) <$> lift (Wire.move C C' Q key (.show j n i k) (W.desk, V))
  -- (D1) and (D2). The height `h` shows the chain over the body of position `h - 1`. The signer closes the list and answers once.
  | .dispute j n h dl ch, (W, V) => (W.seen j n).elim (pure (none, W, V)) fun o =>
    if (j, n) ∈ W.holds ∧ W.answered j n = none ∧ h ≤ o.sent then do
      let s ← secrets o.view
      if h = 0 ∨ ch = (W.desk.setting o.chals).chain C' (bodyView o.view (h - 1)) s (.ofNat 16 (h - 1)) j then do
        let d : X.Dispute := ⟨o.view, o.chals, h, dl⟩; let S := o.view.list.signers.erase j
        let ω : X.Weights ← asked (.weights d); let r ← masksOf d; let π ← pairPads C j o.view
        let ψ l := if l ∈ S then sketch d ω (π l) (r s(j, l)) else 0
        let mine := below h (terms C' W.desk (values key V) s o.view o.chals j + ∑ l ∈ S, signed j l (π l))
        pure (some (mine, ψ), { W with
          desk := { W.desk with book := W.desk.book.leave j n fun _ => False }, answered := update W.answered j (update (W.answered j) n (some (d, ψ)))
          told := update W.told j (insert (.row d mine ψ) (W.told j)) }, V)
      else pure (none, W, V)
    else pure (none, W, V)
  -- (D3). An end signs the sketch that it has sent, and holders open a pair on two signatures with different values.
  | .sign j n l, (W, V) => pure ((W.answered j n).elim (False, W, V) fun a => if (j, n) ∈ W.holds ∧ l ∈ a.1.view.list.signers.erase j then
      (True, { W with signed := insert (j, l, a.1, a.2 l) W.signed }, V) else (False, W, V))
  | .pair j l d ψ ψ', (W, V) => if j ≠ l ∧ ψ ≠ ψ' ∧ (j ∈ C ∨ (j, l, d, ψ) ∈ W.signed) ∧ (l ∈ C ∨ (l, j, d, ψ') ∈ W.signed) then
      (fun r => (some (r s(j, l)), { W with opened := insert s(j, l) W.opened }, V)) <$> masksOf d
    else pure (none, W, V)
  | .lanes j n i k s, (W, V) => onShowing C C' Q key j n i k W V fun o W => do
      let v := bodyView o.view i; let c := o.chals.getD i 0
      let y := laneSums (← asked (.lanes v i s)) (placesAt C' key W.desk V v i c j)
      pure (y, { W with told := update W.told j (insert (.lanes v i c s y) (W.told j)) })
  | .places j n i k, (W, V) => onShowing C C' Q key j n i k W V fun o W => pure (placesAt C' key W.desk V o.view i (o.chals.getD i 0) j, W)
  | .dismiss j n, (W, V) => pure ((), { W with holds := W.holds \ {(j, n)} }, V)
  | .judge j c, (W, V) => (fun t => (t ∧ (j ∈ C ∨ c ∈ W.told j), W, V)) <$> c.holds C' key W.desk V j

/-! ## Ahead of the message -/
variable (X)
/-- Code that calls the oracles ahead of the message too. -/
abbrev Whole := Prog (((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead) (Two (Two (Two (fun _ => Out) Table.Val) After.Val) Ahead.Val)
/-- A preparer in a batch: it locks at its pass, becomes ready, and passes the run for `u`. -/
inductive Stage | fresh | locked | ready | passed | gone
/-- Statements of accounts ahead of the message: the sums of (A2), and the points of single keys. -/
inductive Fore | sums (a : Name) (K : Finset Name) (s : Salt) (y : X.Sums) | keys (a : Name) (y : X.Keys)
/-- The named points of items and of keys, the stages, the batches that are spoiled and those on which an honest party has become ready, the set `K` of
each batch, the salts and Commits that were formed, the answers to (A2), and the statements on values that a party has sent. -/
structure Front where
  (names : Option Item → Option (Named X.R) := fun _ => none) (points : Name → p.Party → X.Keys := 0)
  stage : p.Party → Name → Stage := fun _ _ => .fresh
  (spoiled live : Set Name := ∅)
  chosen : Name → Option (Finset Name) := fun _ => none
  formed : p.Party → Name → Salt × Sent := 0
  summed : Set (p.Party × Name) := ∅
  told : p.Party → Set X.Fore := fun _ => ∅
/-- All moves of the adversary beside `H`. -/
inductive Move
  | ask (z : X.Early) | keys (a : Name) | name (y : Option Item) (m : Named X.R) (n : p.Party → X.Keys)
  | spoil (b : Name) | shown (y : Item) | lock (j : p.Party) (b : Name) | ready (j : p.Party) (b : Name)
  | pass (j : p.Party) (b : Name) (K : Finset Name) | hold (j : p.Party) (y : Item)
  | commit (j : p.Party) (a : Name) | audit (j : p.Party) (a : Name) | sums (j : p.Party) (a : Name) (s : Salt) | single (j : p.Party) (a : Name)
  | dismiss (j : p.Party) (b : Name) | judge (j : p.Party) (c : X.Fore) | late (x : X.Step)
variable {X} in
/-- A Commit of a preparer that is no member is empty. -/
abbrev Move.Reply : X.Move → Type
  | ask z => z.Val | keys _ => X.Keys | shown y => Option (Hidden y) | lock .. => Option Dig | commit .. => Option (Option (Salt × Sent))
  | audit .. => Option (Salt × X.Claimed) | sums .. => Option X.Sums | single .. => Option X.Keys | judge .. => Prop | late x => x.Reply
  | name .. | spoil _ | ready .. | pass .. | hold .. | dismiss .. => Unit
abbrev Player (α : Type) := Prog (Bytes ⊕ X.Move) (Two (fun _ => Out) Move.Reply) α
abbrev State := X.Front × X.Held × Vault p
variable {X}
namespace Front
variable (F : X.Front)
def at' (y : Option Item) : Named X.R := (F.names y).getD {}
def move (j : p.Party) (b : Name) (s : Stage) : X.Front := { F with stage := update F.stage j (update (F.stage j) b s) }
/-- Party `j` has passed the run of the batch of the attempt, and the attempt lies in `K`. -/
def Audits (j : p.Party) (a : Name) : Prop := let b := X.batch (.attempt a); F.stage j b = .passed ∧ ∃ K ∈ F.chosen b, a ∈ K
/-- Kits and coins are held from `ready` on, and attempts outside `K` from the pass of the run. -/
def MayHold (j : p.Party) (y : Item) : Prop := let b := X.batch y
  match y with | .attempt a => F.stage j b = .passed ∧ ¬ F.Audits j a | _ => F.stage j b = .ready ∨ F.stage j b = .passed
/-- The moves that read and change this record alone, where `made` holds the items that were made. -/
def note (made : Set Item) : X.Move → X.Front
  | .name y m n => if F.names y = none ∧ ∀ z ∈ y, z ∈ made then
      { F with names := update F.names y (some m), points := fun a => if y = some (.attempt a) then n else F.points a } else F
  | .spoil b => if b ∈ F.live then F else { F with spoiled := insert b F.spoiled }
  | .ready j b => if F.stage j b = .locked ∧ b ∉ F.spoiled then { F.move j b .ready with live := insert b F.live } else F
  | .pass j b K => if F.stage j b = .ready ∧ K ⊆ (X.attempts b).toFinset ∧ ∀ K' ∈ F.chosen b, K' = K then
      { F.move j b .passed with chosen := update F.chosen b (some K) } else F
  | .dismiss j b => F.move j b .gone
  | .late (.call (.restart j) _) => { F with stage := update F.stage j fun b => if F.stage j b = .fresh then .fresh else .gone }
  | _ => F
/-- A preparer locks once, when all items of the batch are made and their points are named. -/
def MayLock (j : p.Party) (b : Name) : Prop := j ∈ X.crew b \ C ∧ F.stage j b = .fresh ∧ F.names none ≠ none ∧ ∀ y ∈ X.items b, F.names (some y) ≠ none
def tell (j : p.Party) (c : X.Fore) : X.Front := { F with told := update F.told j (insert c (F.told j)) }
end Front
def early (z : X.Early) : X.Whole z.Val := own (V := Ahead.Val) (.inl z)
def keysOf (a : Name) : X.Whole X.Keys := own (V := Ahead.Val) (.inr a)
/-- The true values of (A1) for a member. -/
def truth (F : X.Front) (V : Vault p) (a : Name) (j : p.Party) : X.Whole X.Claimed :=
  (claimed C' (F.at' (some (.attempt a))) a (V.nonces a).x (V.nonces a).mask · j) <$> keysOf a
/-- The true points of the sums of (A2). -/
def trueSums (F : X.Front) (V : Vault p) (a : Name) (K : Finset Name) (s : Salt) (j : p.Party) : X.Whole X.Sums := do
  pure (sums C' (F.at' (some (.attempt a))) (F.points a) a (V.nonces a).x (V.nonces a).mask (← keysOf a) (← early (.blend a K s)) j)
def Fore.holds (F : X.Front) (V : Vault p) (j : p.Party) : X.Fore → X.Whole Prop
  | .sums a K s y => (y = ·) <$> trueSums C' F V a K s j
  | .keys a y => (y = keyPoints C' (F.points a) a · j) <$> keysOf a
/-- One move under a key. A party takes an item by `hold` alone. -/
def move (key : Key) : (x : X.Move) → X.State → X.Whole (x.Reply × X.State)
  | .ask z, s => (·, s) <$> early z
  | .keys a, s => (fun k => (fun o => if o.Known C then k o else 0, s)) <$> keysOf a
  | .shown y, (F, W, V) => pure (if X.batch y ∈ F.spoiled ∧ y ∈ W.desk.book.made ∧ ∀ n, y ≠ .coin n then some (hidden V y) else none, F, W, V)
  -- The root. In this act a member forms its Commit for each attempt.
  | .lock j b, (F, W, V) => if F.MayLock C j b then do
      let rows ← (X.leaves b j).mapM fun a => do
        let m ← remake early key.1.2 a j (← truth C' F V a j); let s ← sample (unif Salt)
        pure ((a, s, m), (← early (.leaf a j s m) : Dig))
      let r : Dig ← early (.root b j (rows.map (·.2)))
      pure (some r, { F.move j b .locked with formed := update F.formed j (rows.foldl (fun g x => update g x.1.1 x.1.2) (F.formed j)) }, W, V)
    else pure (none, F, W, V)
  | .hold j y, (F, W, V) => if F.MayHold j y then (fun r => ((), F, r.2)) <$> lift (step C C' Q key (.call (.hold j y) F.at') (W, V)) else pure ((), F, W, V)
  -- The first Commit on an attempt counts against the cap.
  | .commit j a, (F, W, V) => if F.MayHold j (.attempt a) ∧ W.desk.Waits j a then do
      let ((_, B), _) ← lift (lift (booked C Q key C' (.commit a ((W.desk.at' (some (.attempt a))).split C' a)) (W.desk, V)))
      pure (if a ∈ B.committed then (some (if j ∈ members a then some (F.formed j a) else none), F,
        { W with desk := { W.desk with book := B, committed := insert (j, a) W.desk.committed } }, V) else (none, F, W, V))
    else pure (none, F, W, V)
  | .audit j a, (F, W, V) => if F.Audits j a ∧ j ∈ members a then (fun c => (some ((F.formed j a).1, c), F, W, V)) <$> truth C' F V a j
    else pure (none, F, W, V)
  | .sums j a s, (F, W, V) => if F.Audits j a ∧ (j, a) ∉ F.summed then let K := (F.chosen (X.batch (.attempt a))).getD ∅
      (fun y => (some y, { F.tell j (.sums a K s y) with summed := insert (j, a) F.summed }, W, V)) <$> trueSums C' F V a K s j
    else pure (none, F, W, V)
  | .single j a, (F, W, V) => if F.Audits j a then
      (fun k => let y := keyPoints C' (F.points a) a k j; (some y, F.tell j (.keys a y), W, V)) <$> keysOf a else pure (none, F, W, V)
  | .judge j c, (F, W, V) => (fun t => (t ∧ (j ∈ C ∨ c ∈ F.told j), F, W, V)) <$> c.holds C' F V j
  | .late (.call (.hold ..) _), s => pure (((), none), s)
  | .late x, (F, W, V) => (fun r => (r.1, F.note ∅ (.late x), r.2)) <$> lift (step C C' Q key x (W, V))
  | .name y m n, s => pure ((), s.1.note s.2.1.desk.book.made (.name y m n), s.2)
  | .spoil b, s => pure ((), s.1.note ∅ (.spoil b), s.2)
  | .ready j b, s => pure ((), s.1.note ∅ (.ready j b), s.2)
  | .pass j b K, s => pure ((), s.1.note ∅ (.pass j b K), s.2)
  | .dismiss j b, s => pure ((), s.1.note ∅ (.dismiss j b), s.2)

/-! ## The game -/
/-- A run under a key. -/
def played {α : Type} (key : Key) (A : X.Player α) : X.Whole (α × X.State) :=
  A.serve (fun | .inl z, s => (·, s) <$> lift (lift (call (R := Two (fun _ => Out) Table.Val) (.inl z))) | .inr x, s => move C C' Q key x s) ({}, {}, {})
/-- All oracles beside `H` are random functions, and members draw their noise by the sampler `ν`. -/
def closed {α : Type} (ν : Shares → PMF Pair) (x : X.Whole α) : P α := aside Table.law (aside After.law (aside (Ahead.law ν) x))
/-- The win: a signature that the stock verifier accepts under a key that passed its test, on a message that no complete list holds. -/
def forged (key : Key) (B : Book p) (y : Bytes × Sig) : P Prop := do pure ((← accepts call 55 key.pub.pk y.1 y.2) ∧ B.key ≠ none ∧ y.1 ∉ B.signed)
/-- The game, for a set `C' = C⁺` of `f` holders and at most `Q` attempts on which an honest party sends Commit. -/
def game (ν : Shares → PMF Pair) (A : KeyShown → X.Player (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let (y, s) ← closed ν (played C C' Q key (A w))
  forged key s.2.1.desk.book y
end Firm

end RobustTables
