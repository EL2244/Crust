import RobustTables.Statement.Sworn.Wires
import RobustTables.Statement.Claims

/-! # Robust Frazil with accounts, signatures and pair keys: the game and the claim

Three ideal tools of `Parties` become code. *Accounts* run by steps 1 to 4 of section 2 of proofs/exact-robust.md, with masks and veils from streams of the sets of `f` holders.
*Claims* are signed under a scheme, with one key for each holder. *Pads* after the message come from a random function under a pair key, and (D3) sends points of this key
and of the mask. All other moves are those of `Parties`, and batches and the run for `u` stay ideal.

**More for the adversary.** A summary holds its whole statement and message. A corrupt prover may sign any rows of degree two on the wires of `Wires`. It may add multiples
of the masks of other accounts, and in each ring a *free* wire, which shares any function of the key, the pair keys and the secrets of the sources, with points of `C⁺` that it
names. The answer to (D1) still holds the open elements. The adversary says when an account is given, also after a restart or a dismissal, and names the known streams of masks and veils
and the points of pair keys once. An end signs its sketch at each request. Each account runs in all four rings, and (D2) has a row modulo `P` also with no open element
there. Any prover may read a mask at either end. Coins of a summary are not tested against the chain, as in the protocol of proofs/frazil-robust.md.

**Departures.** A summary reads the wires of items that are made and named, and of up to `most` disputes. It reads no source inside a batch. A holder takes a summary that is
valid and of degree two, which stands for the refusals of step 4. Named points of residues modulo `P` are residues. Points of masks are named before the masks are drawn. For
masks from seeds, Lemma 3 of proofs/tables-forms-steps.md gives the step, at more moves: an adversary names zero and adds the known offsets to answers, if a
summary reads masks of listed disputes alone, in the three forms of `Wires`, and no free wire reads their named points. Among four holders with no cheater the
step costs terms for collisions and forged signatures. Pair keys are drawn, and a pad reads the pair key itself, where proofs/frazil-robust.md has a layer key
between. An end that is asked to sign a sketch is told the statement of its row, and does not form its sketch again, since no fault is modelled. The digest `st` hashes the
prover and the claim, which fix rows and constants. The keys for claims of corrupt holders are drawn honestly and shown on request, so these holders bring no keys of their own.

**Still ideal or not priced.** Key generation, the streams of hidden sets, noise keys, term keys and masks of sketches, digests of views and chain values, the layouts of
veils and masks, the other tags under the keys for claims, repeated set-ups and several keys. Honest provers give accounts on the four statements of `Wires`
alone (on (A2) and on single keys for one attempt each, where the specification joins all audited attempts of a batch in one account), so honest
accounts on the run for `u`, which read the key, and on batches that fail are outside. The scheme for claims is abstract: it is any scheme on fixed functions, apart from `H`.
The protocol of proofs/frazil-robust.md takes ML-DSA-87, which runs on SHAKE256 like `H`. The claims are on secrecy. `Blame` has blame and sound ends, and
`Foul` has the count of attempts that are not clean.

**Where the terms have content.** Running time is not counted. Summaries, parts and the test of degree in step 4 read functions: rows, parts on all numbers, and the free wire
on all worlds. So the game, `unsworn` and the forger against signatures decide equality of functions. A short adversary can use this as a free search. The free wire that
is 1 where a property holds and 0 elsewhere gives the digest of the zero wire just if the property holds nowhere, so one call for each bit finds a key for `t`,
on the property that the key fits `t` and begins with the bits found so far and then a zero.
For this adversary the bounds hold and say nothing, since `unsworn` makes the same search. All terms have content only for adversaries whose rows are lists of coefficients, whose parts are finite,
whose summaries hold the code of the free wire in one form, and whose streams are drawn as they are read. A multiple by zero in `more` changes no point and can carry this
code. This class of adversaries is not written here. `Coded/Sworn/Game` writes a narrower one, with no rule for points of masks or streams and no count of steps. As written here,
the game and the forger against signatures draw whole tables of streams. Beside the maps that `Claims` names,
`code`, `blocks`, `pair`, `node` and the test of the scheme must be cheap. `unsworn` keeps the flag `foul` in its log, and the forger on `tested` runs the final test, but
nothing reads the flag or the result. Step 4 has no cap on levels, so a fold must also skip its zero entries. Named points of masks are rules on all disputes, which a holder's hand
evaluates, so they too must be of small work. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits smoothFactor)
open RobustTools (Checks Accounting holding only veil)
open Adaptive.Records (Scheme)
namespace Firm
variable {p : Profile} {X : Firm p}
/-- The items and the disputes whose wires a summary reads. -/
structure Sources (X : Firm p) where (items : List Item) (disputes : List X.Dispute)
/-- A test on the result, the records and the vault. It may call oracles. -/
abbrev Look (X : Firm p) (α : Type) := α → X.Front → X.Core → Vault p → X.Whole Prop
/-- The oracles for pads after the message. -/
def Padded : ((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead → Bool | .inl (.inl (.inr (.pads _))) | .inl (.inr (.inl (.known _))) => true | _ => false
namespace Ledger
variable (Y : X.Ledger) (C : Finset p.Party)

/-! ## Oracles -/
/-- A summary: prover, sources, the digest `st`, statement and message, multiples of masks of other accounts, and the value and named points of a free wire. -/
structure Summary where
  (prover : p.Party) (sources : X.Sources) (st : Y.Dg) (claim : Y.Statement) (talk : (Y.accounting C).Talk)
  more : (c : Ring) → List (Y.carrier c × p.Party × Y.Dg × RobustTools.Mask)
  free : (c : Ring) → (X.World → Y.carrier c) × (p.Party → Y.carrier c)
/-- The digest of a statement, a step of its chain, the digest of a summary, the digest of a pair and a dispute, and a pad under a pair key. -/
inductive More
  | name (j : p.Party) (c : X.Fore ⊕ X.Aft) | step (r : ℕ) (g : Y.Dg) (e : (Y.accounting C).Part) | summary (s : Y.Summary C)
  | sketch (e : Sym2 p.Party) (d : X.Dispute) | pad (l : Label p) (e : Sym2 p.Party) (k : X.R.K)
variable {Y C} in
abbrev More.Val : Y.More C → Type
  | name .. | sketch .. => Y.Dg | step .. => Y.Dg × (Y.accounting C).Coins | summary _ => Y.Sm | pad l .. => l.Msg X.R
/-- These oracles, and the pair keys. -/
abbrev Extra := Y.More C ⊕ Unit
variable {Y C} in
abbrev Extra.Val : Y.Extra C → Type := Two More.Val fun _ => Sym2 p.Party → X.R.K
variable {Y C} in
def Extra.law : (z : Y.Extra C) → PMF z.Val
  | .inl (.name ..) | .inl (.step ..) | .inl (.summary _) | .inl (.sketch ..) | .inl (.pad (.commit _) ..) | .inl (.pad (.list _) ..)
  | .inl (.pad (.step _) ..) | .inr _ => unif _
/-- All oracles. -/
abbrev Oracle := (((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead) ⊕ Y.Extra C
variable {Y C} in
abbrev Oracle.Val : Y.Oracle C → Type := Two (Two (Two (Two (fun _ => Out) Table.Val) After.Val) Ahead.Val) Extra.Val
/-- Random functions, where `η` is the law of the values of `H`. A law with one value at each input stands for a fixed function. -/
def oraclesBy (η : Bytes → PMF Out) (ν : Shares → PMF Pair) : Env (Y.Oracle C) Oracle.Val := Env.random fun
  | .inl (.inl (.inl (.inl z))) => η z | .inl (.inl (.inl (.inr z))) => z.law | .inl (.inl (.inr z)) => z.law | .inl (.inr z) => z.law ν | .inr z => z.law
def oracles (ν : Shares → PMF Pair) : Env (Y.Oracle C) Oracle.Val := Y.oraclesBy C (fun _ => unif Out) ν
/-- Code over calls `Q`, the service for signatures and the steps of accounts. -/
abbrev Over (Q : Type) (A : Q → Type) := Prog ((Q ⊕ Y.Γ.Call p.N) ⊕ (Y.accounting C).Act) (Two (Two A (Scheme.Call.Reply Y.Γ p.N)) Accounting.Act.Ans)
/-- The known streams of masks and of veils. -/
abbrev Streams := (Y.accounting C).Masks × (Y.accounting C).veils.Table
/-- What the adversary has named, and the accounts that were given. -/
structure Oath where
  fixed : Option (X.Side × Y.Streams C) := none
  proved : p.Party → X.Fore ⊕ X.Aft → Option (Option ((Y.accounting C).Talk × Option Y.Γ.Sig)) := fun _ _ => none
/-- The moves: those of `Parties`, the further oracles, known pair keys, public keys and secret keys of corrupt holders, the naming of known streams, steps 1 to 3 and step 4 of
an account, and both halves of (D3). -/
inductive Deed
  | move (x : X.Move) | ask (z : Y.More C) | pairs | keys | secret (j : p.Party) | fix (side : X.Side) (known : Y.Streams C)
  | prove (j : p.Party) (c : X.Fore ⊕ X.Aft) | answer (l : p.Party) (s : Y.Summary C) (σ : Y.Γ.Sig)
  | sign (j l : p.Party) (d : X.Dispute) (mine : X.Opens) (ψ : p.Party → X.Both)
  | point (g j l : p.Party) (d : X.Dispute) (ψ ψ' : X.Both) (σ σ' : Y.Γ.Sig)
variable {Y C} in
abbrev Deed.Reply : Y.Deed C → Type
  | move x => Option x.Reply | ask z => z.Val | pairs => Sym2 p.Party → X.R.K | keys => p.Party → Y.Γ.PK | secret _ => Option Y.Γ.SK | fix .. => Unit
  | prove .. => Option ((Y.accounting C).Talk × Option Y.Γ.Sig) | answer .. => Option ((c : Ring) → Y.carrier c) | sign .. => Option Y.Γ.Sig
  | point .. => Option (X.R.K × X.Both)
abbrev Player := Prog (Bytes ⊕ Y.Deed C) (Two (fun _ => Out) Deed.Reply)

/-! ## What parties and simulator share -/
variable {Y C} (C' : Finset p.Party)
/-- The moves of `Parties` that stand for the ideal tools are gone. -/
def Gone : X.Move → Prop
  | .judge .. | .late (.judge ..) | .late (.sign ..) | .late (.pair ..) | .late (.pads ..) | .late (.ask (.known _)) => True | _ => False
/-- Named points of residues modulo `P` are residues. -/
def trimmed : X.Move → X.Move
  | .name y m n => let r (x : X.R.L) := X.R.up (X.R.pr x)
    .name y { m with gram := fun i j => r (m.gram i j), second := fun i j => r (m.second i j), mask := fun j => r (m.mask j) } n
  | x => x
/-- What the statement for a claim reads. -/
def sourcesOf : X.Fore ⊕ X.Aft → X.Sources
  | .inl (.sums a ..) | .inl (.keys a _) => ⟨[.attempt a], []⟩ | .inr (.lanes v i ..) => ⟨[.attempt (position v i).attempt], []⟩
  | .inr (.row d ..) => ⟨.coin d.view.list.coin :: d.view.list.items, [d]⟩
/-- The items are named, and the disputes are within the cap. -/
def Stands (Y : X.Ledger) (F : X.Front) (src : X.Sources) : Prop :=
  F.names none ≠ none ∧ (∀ y ∈ src.items, F.names (some y) ≠ none) ∧ src.disputes.length ≤ Y.most
/-- The named part of a world. -/
def named (F : X.Front) (src : X.Sources) (side : X.Side) : X.World where
  named y := if ∀ z ∈ y, z ∈ src.items then F.at' y else {}
  points a := if .attempt a ∈ src.items then F.points a else 0
  side := side
/-- The statement for a claim, with weights from the oracles. -/
def statement {Q : Type} {A : Q → Type} (early : (z : X.Early) → Prog Q A z.Val) (late : (z : X.Late) → Prog Q A z.Val) (F : X.Front) (j : p.Party) :
    X.Fore ⊕ X.Aft → Prog Q A Y.Statement
  | .inl (.sums a K s y) => (onSums a · y) <$> early (.blend a K s)
  | .inl (.keys a y) => pure (onKeys a y)
  | .inr (.lanes v i c s y) => (onLanes (position v i).attempt c · y) <$> late (.lanes v i s)
  | .inr (.row d mine ψ) => (onRow (fun κ => (F.at' (some (.kit κ))).slot) j d · mine ψ) <$> late (.weights d)
/-- The hand `h` of holder `l` with the known parts of the masks of `j` under `st`. -/
def withKnown (k : Y.Streams C) (j : p.Party) (st : Y.Dg) (S : Y.Statement) (l : p.Party) (h : (c : Ring) → X.WireOf c → Y.carrier c) :
    (Y.accounting C).Hand := Accounting.masked (G := Y.accountingOn C (holding p.f C)ᶜ) k.1 j st S l fun c => (h c, 0)
/-- The points of `Δ`, of the further wires and of the known part of the veil, from the hidden streams `w` of masks. -/
def Summary.points (s : Y.Summary C) (k : Y.Streams C) (W : X.World) (sm : Y.Sm) (w : (Y.accounting C).Masks) (g : p.Party) (c : Ring) : Y.carrier c :=
  let none' : Y.Statement := fun c => plain c []
  Checks.delta (G := (Y.accounting C).toChecks) s.claim s.talk c
      (Accounting.masked w s.prover s.st s.claim g (withKnown k s.prover s.st s.claim g (W.hand C' Y.away Y.toWords g)) c) +
    ((s.more c).map fun x => x.1 * (Accounting.masked w x.2.1 x.2.2.1 none' g (withKnown k x.2.1 x.2.2.1 none' g 0) c).2 x.2.2.2).sum +
    (Y.points c).fill (Y.base c) C' ((s.free c).1 W) (s.free c).2 g +
    veil (Y.points c) (Y.base c) s.prover (only (holding p.f C)ᶜ (k.2 s.prover sm c)) g
/-- How the new steps reach the oracles, the record of names and the wires. `told` tests whether a party has sent the values of a claim. -/
structure Ports (Y : X.Ledger) (C : Finset p.Party) (Q : Type) (A : Q → Type) where
  (early : (z : X.Early) → Prog Q A z.Val) (late : (z : X.Late) → Prog Q A z.Val) (extra : (z : Y.Extra C) → Prog Q A z.Val)
  (world : X.Sources → X.Side → Prog Q A X.World) (told : p.Party → X.Fore ⊕ X.Aft → Prog Q A Prop) (holds : p.Party → Name → p.Party → Prog Q A Prop)
section Steps
variable {Q : Type} {A : Q → Type} (E : Ports Y C Q A) (F : X.Front) (O : Y.Oath C)
def port {α : Type} (x : Prog Q A α) : Y.Over C Q A α := lift (lift x)
def service (x : Y.Γ.Call p.N) : Y.Over C Q A x.Reply := lift (own (V := Scheme.Call.Reply Y.Γ p.N) x)
def act (x : (Y.accounting C).Act) : Y.Over C Q A x.Ans := own (V := Accounting.Act.Ans) x
/-- Steps 1 to 3. A party sends one message for a statement, and the same again if it is asked again. -/
def proving (j : p.Party) (c : X.Fore ⊕ X.Aft) : Y.Over C Q A (Option ((Y.accounting C).Talk × Option Y.Γ.Sig) × Y.Oath C) :=
  O.fixed.elim (pure (none, O)) fun k => (O.proved j c).elim (if j ∈ C then pure (none, O) else do
    if ← port (E.told j c) then do
      let W ← port (E.world (sourcesOf c) k.1); let S ← port (statement E.early E.late F j c); let st : Y.Dg ← port (E.extra (.inl (.name j c)))
      let t : Option (Y.accounting C).Talk ← act (.prove j st S fun l => withKnown k.2 j st S l (W.hand C' Y.away Y.toWords l))
      let r ← t.elim (pure none) fun t => do
        let sm : Y.Sm ← port (E.extra (.inl (.summary ⟨j, sourcesOf c, st, S, t, fun _ => [], fun _ => (0, 0)⟩)))
        (fun σ : Option Y.Γ.Sig => some (t, σ)) <$> service (.sign j (Y.code (.summary j sm)))
      pure (r, { O with proved := update O.proved j (update (O.proved j) c (some r)) })
    else pure (none, O)) fun r => pure (r, O)
/-- Step 4. -/
def answering (l : p.Party) (s : Y.Summary C) (σ : Y.Γ.Sig) : Y.Over C Q A (Option ((c : Ring) → Y.carrier c)) := O.fixed.elim (pure none) fun k =>
  let G := (Y.accounting C).toChecks
  if l ∉ C ∧ Y.Stands F s.sources ∧ Checks.Valid (G := G) s.claim ∧ Checks.Straight (G := G) s.claim ∧ s.talk.length = Checks.depth (G := G) s.claim + 2 then do
    let sm : Y.Sm ← port (E.extra (.inl (.summary s)))
    if ← service (.check s.prover (Y.code (.summary s.prover sm)) σ) then do
      let W ← port (E.world s.sources k.1)
      some <$> act (.answer s.prover sm l (s.points C' k.2 W sm))
    else pure none
  else pure none
/-- An end signs the sketch that it has sent. -/
def signing (j l : p.Party) (d : X.Dispute) (mine : X.Opens) (ψ : p.Party → X.Both) : Y.Over C Q A (Option Y.Γ.Sig) := if j ∈ C then pure none else do
  if (← port (E.told j (.inr (.row d mine ψ)))) ∧ (← port (E.holds j d.view.list.coin l)) then do
    let D : Y.Dg ← port (E.extra (.inl (.sketch s(j, l) d))); service (.sign j (Y.code (.sketch j D (ψ l))))
  else pure none
/-- A holder sends its points of the pair key and of the mask on two valid signatures with different values. If `strict` holds, it refuses for an honest pair. -/
def pointing (strict : Prop) (g j l : p.Party) (d : X.Dispute) (ψ ψ' : X.Both) (σ σ' : Y.Γ.Sig) : Y.Over C Q A (Option (X.R.K × X.Both)) :=
  O.fixed.elim (pure none) fun k => if g ∉ C ∧ j ≠ l ∧ ψ ≠ ψ' then do
    let D : Y.Dg ← port (E.extra (.inl (.sketch s(j, l) d)))
    if (← service (.check j (Y.code (.sketch j D ψ)) σ)) ∧ (← service (.check l (Y.code (.sketch l D ψ')) σ')) ∧ (strict → Meets C s(j, l)) then
      (fun W => let h := W.hand C' Y.away Y.toWords g
        some (h .key (.pair s(j, l)), h .key (.mask d s(j, l) none), h .wide (.mask d s(j, l) none))) <$> port (E.world ⟨[], [d]⟩ k.1)
    else pure none
  else pure none
/-- The moves that read no state of `Parties` but the named points in `F` and what the ports give. -/
def deed (strict : Prop) : (x : Y.Deed C) → Y.Over C Q A (x.Reply × Y.Oath C)
  | .move _ => pure (none, O)
  | .ask z => (·, O) <$> port (E.extra (.inl z))
  | .pairs => (fun k : Sym2 p.Party → X.R.K => (fun e => if Meets C e then k e else 0, O)) <$> port (E.extra (.inr ()))
  | .keys => (·, O) <$> service .keys
  | .secret j => if j ∈ C then (fun k => (some k, O)) <$> service (.show j) else pure (none, O)
  | .fix side known => pure ((), { O with fixed := some (O.fixed.getD (side, known)) })
  | .prove j c => proving C' E F O j c
  | .answer l s σ => (·, O) <$> answering C' E F O l s σ
  | .sign j l d mine ψ => (·, O) <$> signing E j l d mine ψ
  | .point g j l d ψ ψ' σ σ' => (·, O) <$> pointing C' E O strict g j l d ψ ψ' σ σ'
end Steps

/-! ## The game -/
abbrev Code (Y : X.Ledger) (C : Finset p.Party) := Prog (Y.Oracle C) Oracle.Val
def extra (z : Y.Extra C) : Y.Code C z.Val := own (V := Extra.Val) z
/-- The pads of all pairs under a label, from their keys. -/
def keyed (l : Label p) : Y.Code C (Sym2 p.Party → l.Msg X.R) := do
  let k : Sym2 p.Party → X.R.K ← extra (.inr ())
  univ.toList.foldlM (fun g e => update g e <$> extra (.inl (.pad l e (k e)))) 0
/-- The code of `Parties`, with these pads. -/
def routed {α : Type} (x : X.Whole α) : Y.Code C α := x.via fun
  | .inl (.inl (.inr (.pads l))) => keyed l | .inl (.inr (.inl (.known l))) => keyed l
  | z => call (R := Oracle.Val) (.inl z)
/-- The true values of the wires of the sources. -/
def trueWorld (key : Key) (s : X.State) (src : X.Sources) (side : X.Side) : Y.Code C X.World := do
  let V := s.2.2; let o : Values X.R := values key V
  let W : X.World := { named s.1 src side with values := { s₁ := o.s₁, gram := o.gram }, pair := ← extra (.inr ()), key := some key }
  let W ← src.items.foldlM (fun (W : X.World) => fun
    | .attempt a => (fun k => { W with
        keys := update W.keys a k, nonce := update W.nonce a (V.nonces a).x, vault := { W.vault with nonces := update W.vault.nonces a (V.nonces a) }
        values := { W.values with μ := update W.values.μ a (o.μ a), second := update W.values.second a (o.second a) } }) <$> routed (keysOf a)
    | .kit κ => (fun k : KitKeys X.R => { W with
        kit := update W.kit κ k, vault := { W.vault with kits := update W.vault.kits κ (V.kits κ) }
        values := { W.values with mask := update W.values.mask κ (o.mask κ), bit := update W.values.bit κ (o.bit κ) } }) <$>
        routed (lift (lift (look (.kitKeys κ))))
    | .coin n => (fun k : CoinKeys X.R => { W with
        coin := update W.coin n k, vault := { W.vault with coins := update W.vault.coins n (V.coins n) }
        values := { W.values with toss := update W.values.toss n (o.toss n) } }) <$>
        routed (lift (lift (look (.coinKeys n))))) W
  src.disputes.foldlM (fun (W : X.World) d => (fun r => { W with masks := update W.masks d r }) <$> routed (lift (masksOf d))) W
/-- The ports of honest parties. -/
def truePorts (key : Key) (s : X.State) : Ports Y C (Y.Oracle C) Oracle.Val where
  early z := routed (early z)
  late z := routed (lift (asked z))
  extra := extra
  world := trueWorld key s
  told j c := pure (c.elim (· ∈ s.1.told j) (· ∈ s.2.1.told j))
  holds j n l := pure (∃ a ∈ s.2.1.answered j n, (j, n) ∈ s.2.1.holds ∧ l ∈ a.1.view.list.signers.erase j)
variable (Q : ℕ)
/-- One call of the adversary. -/
def host (key : Key) : (x : Bytes ⊕ Y.Deed C) → X.State × Y.Oath C → Y.Over C (Y.Oracle C) Oracle.Val (Two (fun _ => Out) Deed.Reply x × X.State × Y.Oath C)
  | .inl z, s => (·, s) <$> port (call (R := Oracle.Val) (.inl (.inl (.inl (.inl z)))))
  | .inr (.move x), (s, O) => if Gone x then pure (none, s, O) else match x with
      | .name y m n => (fun r => (some (), r.2, O)) <$> port (routed (move C C' Q key (trimmed (.name y m n)) s))
      | x => (fun r => (some r.1, r.2, O)) <$> port (routed (move C C' Q key x s))
  | .inr x, (s, O) => (fun r => (r.1, s, r.2)) <$> deed C' (truePorts key s) s.1 O False x
/-- The game, as a program over the oracles and the service for signatures. -/
def sworn (A : KeyShown → Y.Player C (Bytes × Sig)) : Prog (Y.Oracle C ⊕ Y.Γ.Call p.N) (Two Oracle.Val (Scheme.Call.Reply Y.Γ p.N)) Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); let t ← sample (unif (Y.Streams C))
  let (y, s, _) ← ((A w).serve (host C' Q key) (({}, {}, {}), {})).via
    (Accounting.real (fun r g e => lift (extra (.inl (.step r g e)))) t.1 t.2)
  (forged key s.2.1.desk.book y).via fun z => lift (call (R := Oracle.Val) (.inl (.inl (.inl (.inl z)))))
/-- A run under one key, and a test at its end. -/
def tested {α : Type} (key : Key) (A : Y.Player C α) (test : X.Look α) :
    Prog (Y.Oracle C ⊕ Y.Γ.Call p.N) (Two Oracle.Val (Scheme.Call.Reply Y.Γ p.N)) Prop := do
  let t ← sample (unif (Y.Streams C))
  let (y, s, _) ← (A.serve (host C' Q key) (({}, {}, {}), {})).via (Accounting.real (fun r g e => lift (extra (.inl (.step r g e)))) t.1 t.2)
  lift (routed (test y s.1 s.2.1.toCore s.2.2))
/-- The chance of a forgery. -/
def chance (ν : Shares → PMF Pair) (A : KeyShown → Y.Player C (Bytes × Sig)) : ℝ := (Y.Γ.beside p.N False (Y.oracles C ν)).Pr (sworn C' Q A)

/-! ## The simulator -/
/-- The calls of the simulator: `H`, the moves of `Parties`, and oracles of its own. -/
abbrev Inner (Y : X.Ledger) (C : Finset p.Party) := (Bytes ⊕ X.Move) ⊕ Y.Extra C
abbrev Inner.Val : Y.Inner C → Type := Two (Two (fun _ => Out) Move.Reply) Extra.Val
/-- A move of `Parties`. -/
def play (x : X.Move) : Prog (Y.Inner C) Inner.Val x.Reply := lift (call (R := Two (fun _ => Out) (Move.Reply (X := X))) (.inr x))
/-- It reads named points, and keys and masks with a corrupt end. A call under the key of a pair with a corrupt end gives the pad of the game below. -/
def falsePorts (F : X.Front) : Ports Y C (Y.Inner C) Inner.Val where
  early z := play (.ask z)
  late z := play (.late (.ask z))
  extra
    | .inl (.pad l e k) => do
      let t : Sym2 p.Party → X.R.K ← own (V := Extra.Val) (.inr ())
      if Meets C e ∧ k = t e then (fun π : Sym2 p.Party → l.Msg X.R => π e) <$> play (.late (.ask (.known l))) else own (V := Extra.Val) (.inl (.pad l e k))
    | z => own (V := Extra.Val) z
  world src side := do
    let t : Sym2 p.Party → X.R.K ← own (V := Extra.Val) (.inr ())
    src.disputes.foldlM (fun (W : X.World) d => (fun r => { W with masks := update W.masks d r }) <$> play (.late (.masks d)))
      { named F src side with pair := fun e => if Meets C e then t e else 0 }
  told j := Sum.elim (fun c => play (.judge j c)) fun c => play (.late (.judge j c))
  holds j n l := play (.late (.sign j n l))
/-- The items that are made, as the replies show, and whether a key stands. -/
def seenBy (made : Set Item × Prop) : (x : X.Move) → x.Reply → Set Item × Prop
  | .late (.call .key _), r => (made.1, made.2 ∨ r.1 ≠ none)
  | .late (.call (.coin n) _), _ => (if made.2 then insert (.coin n) made.1 else made.1, made.2)
  | .late (.call x _), r => (madeBy made.1 x r.1, made.2)
  | _, _ => made
/-- One call of the adversary, answered by the simulator. It keeps the named points and the made items. -/
def feigned' : (x : Bytes ⊕ Y.Deed C) → (X.Front × Set Item × Prop) × Y.Oath C →
    Y.Over C (Y.Inner C) Inner.Val (Two (fun _ => Out) Deed.Reply x × (X.Front × Set Item × Prop) × Y.Oath C)
  | .inl z, s => (·, s) <$> port (lift (call (R := Two (fun _ => Out) (Move.Reply (X := X))) (.inl z)))
  | .inr (.move x), ((F, made), O) => if Gone x then pure (none, (F, made), O) else match x with
      | .name y m n => (fun _ => (some (), (F.note made.1 (trimmed (.name y m n)), made), O)) <$> port (play (trimmed (.name y m n)))
      | x => (fun r => (some r, (F, seenBy made x r), O)) <$> port (play x)
  | .inr x, (s, O) => (fun r => (r.1, s, r.2)) <$> deed C' (falsePorts s.1) s.1 O True x
/-- The adversary against `Parties`. It makes the keys for claims, refuses forgeries, and answers accounts by the simulation of `RobustTools.Accounts`. -/
def unsworn {α : Type} (A : Y.Player C α) : X.Player α := aside Extra.law do
  let b ← sample (Y.Γ.start p.N)
  let r ← ((A.serve (feigned' C') (({}, ∅, False), {})).serve
      (Accounting.ideal fun r g e => lift (own (V := Extra.Val) (.inl (.step r g e)))) .start).serve (σ := Y.Γ.Book p.N)
    (fun | .inl z, b => (·, b) <$> call (R := Inner.Val) z | .inr x, b => Scheme.serve True x b) b
  pure r.1.1.1
/-- The counts: `h` calls of `H`, `h'` of the other oracles or tests on keys, and `m` other moves, calls of `H₊` and showings among them. -/
def Deed.Tries : Y.Deed C → Bool | .move x => x.Tries | .ask _ => true | _ => false
def Player.Calls {α : Type} (A : Y.Player C α) (h h' m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧
  Law.Calls (fun | .inr x => x.Tries | _ => false) A h' ∧ Law.Calls (fun | .inr x => !x.Tries | _ => false) A m
/-- The adversary makes at most `g` moves that ask any party for an account or for a signed sketch. -/
def Player.Signs {α : Type} (A : Y.Player C α) (g : ℕ) : Prop := Law.Calls (fun | .inr (.prove ..) | .inr (.sign ..) => true | _ => false) A g
/-- One term of EUF-CMA for each holder, guesses at pair keys, and collisions of digests. -/
def price (ε : ℝ) (ν : Shares → PMF Pair) (A : KeyShown → Y.Player C (Bytes × Sig)) (h' m : ℕ) : ℝ :=
  ∑ j, (Y.Γ.scheme Oracle.Val).euf (Y.oracles C ν) (Scheme.forger (sworn C' Q A) j) + h' * ε +
    (h' + m) ^ 2 / Fintype.card Y.Dg + (h' + m) ^ 2 / Fintype.card Y.Sm
end Ledger
/-- Named points of residues modulo `P` are residues. -/
def Residues (m : Named X.R) : Prop := (∀ i j, m.gram i j ∈ X.R.up.range) ∧ (∀ i j, m.second i j ∈ X.R.up.range) ∧ ∀ j, m.mask j ∈ X.R.up.range
/-- The replies up to each request hold one number for each released position, and at most 16 positions are masked. Honest parties send on such views alone. -/
def Regular (v : View p) : Prop := (∀ n, ((upTo v n).steps.flatMap (·.1)).length = done (upTo v n)) ∧ (v.steps.map (·.2)).sum ≤ 16
end Firm
open Firm Firm.Ledger

/-- **The rows say what the claims say,** on the points of each holder. -/
def RowsExact : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (ε : ℝ) (W : X.World) (j : p.Party), X.Fine C C' ε → Y.Ok C →
  let Z (S : Y.Statement) := Checks.Sound (G := (Y.accounting C).toChecks) S (fun c => (W.hand C' Y.away Y.toWords j c, 0)) 0
  let m (a : Name) := W.named (some (.attempt a))
  (∀ a w y, Z (onSums a w y) ↔ y = sums C' (m a) (W.points a) a (W.nonce a) (W.values.μ a) (W.keys a) w j) ∧
  (∀ a y, Z (onKeys a y) ↔ y = keyPoints C' (W.points a) a (W.keys a) j) ∧
  (∀ a c χ y, Z (onLanes a c χ y) ↔ y = laneSums χ (places C' (W.named none) (m a) W.values.s₁ (W.values.μ a) c j)) ∧
  ∀ (d : X.Dispute) ω mine ψ A, (∀ y, Residues (W.named y)) → Regular d.view → let v := d.view
    (Z (onRow (fun κ => (W.named (some (.kit κ))).slot) j d ω mine ψ) ↔ rowSum d ω j (gathered j v
      (term C' ⟨A, W.named none, fun y => W.named (some y), d.chals⟩ W.values 0 (W.coin v.list.coin, fun i => W.kit (position v i).kit) j)) mine ψ (W.masks d) = 0)

/-- **Accounts, signatures and pair keys show nothing more** (the hops on forgeries, on step 4 and on pair keys in the proof of Theorem 3, with the part of Lemma 2 on (D2)
and (D3), from Lemma A (b)). The hop on (P2′) stays ideal, and the stop at salts of tallies is outside. Each forger asks for at most `m` signatures, and `SwornSigns` counts them
apart from the other moves. The calls of these forgers to the oracles are not counted. -/
def SwornStep : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair)
  (A : KeyShown → Y.Player C (Bytes × Sig)) (h h' m : ℕ), X.Fine C C' ε → Y.Ok C → (∀ w, (A w).Calls h h' m) →
  chance C' Q ν A ≤ price C' Q ε ν A h' m + Pr (game C C' Q ν fun w => unsworn C' (A w)) ∧
  (∀ w, (unsworn C' (A w)).Calls h (h' + m) ((Y.most + 2) * m)) ∧ ∀ j k, Law.Calls Sum.isRight (Scheme.forger (sworn C' Q A) j k) m
/-- **The same for each key, each law of `H` and each test that calls no oracle for pads.** -/
def SwornSim : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (η : Bytes → PMF Out) (ν : Shares → PMF Pair) (key : Key)
  (α : Type) (A : Y.Player C α) (test : X.Look α) (h h' m : ℕ), X.Fine C C' ε → Y.Ok C → A.Calls h h' m → (∀ a F W V, Law.Calls Padded (test a F W V) 0) →
  let G := tested C' Q key A test; let E := Y.oraclesBy C η ν
  (Y.Γ.beside p.N False E).Pr G ≤ ∑ j, (Y.Γ.scheme Oracle.Val).euf E (Scheme.forger G j) + h' * ε + (h' + m) ^ 2 / Fintype.card Y.Dg + (h' + m) ^ 2 / Fintype.card Y.Sm +
    (Env.random η : Hashing).Pr (closed ν (do let r ← played C C' Q key (unsworn C' A); test r.1 r.2.1 r.2.2.1.toCore r.2.2.2)) ∧
  (unsworn C' A).Calls h (h' + m) ((Y.most + 2) * m) ∧ ∀ j k, Law.Calls Sum.isRight (Scheme.forger G j k) m
/-- **Signatures, counted apart from the other moves.** Each forger asks for at most `g` signatures if the adversary makes at most `g` moves `prove` or `sign`. No party
enforces a cap on `g`. -/
def SwornSigns : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Q g : ℕ),
  (∀ A : KeyShown → Y.Player C (Bytes × Sig), (∀ w, (A w).Signs g) → ∀ j k, Law.Calls Sum.isRight (Scheme.forger (sworn C' Q A) j k) g) ∧
  ∀ (key : Key) (α : Type) (A : Y.Player C α) (test : X.Look α), A.Signs g → ∀ j k, Law.Calls Sum.isRight (Scheme.forger (tested C' Q key A test) j k) g
/-- **Unforgeability with accounts, signatures and pair keys as code,** in numbers, with the noise from fitting chains. The end term is key-only forgery with all of `t` given,
at a written forger with `h + 36,992 (most + 2) m` calls of the hash (`SwornLattices`). Take one dispute a summary, `ε = 2^-256`, `h = h' = 2^128`, `m = 2^120` and at most 25
holders. Then the terms in `ε` are under `2^-125`, and with digests of 64 bytes, as in proofs/frazil-robust.md, both terms for collisions together are under
`2^-254`. But the floor is `2^-94`
at `2^65` attempts, and the forger makes up to `2^136.8` calls of the hash. -/
def SwornNumbers : Prop := (∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (d : MoulinTables.Chains) (C C' : Finset p.Party) (Q : ℕ) (ε a : ℝ)
  (A : KeyShown → Y.Player C (Bytes × Sig)) (h h' m : ℕ), X.Fine C C' ε → Y.Ok C → ChainsFit d → p.dev = devs 17 d → Q ≤ 2 ^ 65 →
  (∀ w, (A w).Calls h h' m) → let n := (Y.most + 2) * m
  chance C' Q (drawn 17 d) A ≤ price C' Q ε (drawn 17 d) A h' m + factors p.N * ((3 * (h' + m : ℕ) + 34 * n) * ε + floor Q (h + 1088 * n) (66 * n) +
    2 ^ (0.19 + a / 256) * max (endTerm C C' Q (reduce C C' Q (drawn 17 d) (roundings 17) fun w => unsworn C' (A w)) (h + 1088 * n) (66 * n)) (bits a))) ∧
  2 ^ 128 * bits 256 + 1.002 * ((3 * (2 ^ 128 + 2 ^ 120) + 34 * (3 * 2 ^ 120)) * bits 256) ≤ bits 125 ∧
  (2 ^ 128 + 2 ^ 120) ^ 2 / 2 ^ (8 * 64) + (2 ^ 128 + 2 ^ 120) ^ 2 / 2 ^ (8 * 64) ≤ bits 254 ∧
  (let y := floor (2 ^ 65) (2 ^ 128 + 1088 * (3 * 2 ^ 120)) (66 * (3 * 2 ^ 120)); bits 94 ≤ y ∧ y ≤ 1.001 * bits 94) ∧
  (2 ^ 128 + 36992 * (3 * 2 ^ 120) : ℝ) ≤ 2 ^ (136.8 : ℝ)
/-- **The bound ends in the lattice problems:** ML-DSA-65's MLWE and SelfTargetMSIS in the form with two calls, as in `ToLattices`. The forger calls the hash at most
`h + 36,992 (most + 2) m` times. -/
def SwornLattices : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (d : MoulinTables.Chains) (C C' : Finset p.Party) (Q : ℕ) (ε a : ℝ)
  (A : KeyShown → Y.Player C (Bytes × Sig)) (h h' m : ℕ), X.Fine C C' ε → Y.Ok C → ChainsFit d → p.dev = devs 17 d → Q ≤ 2 ^ 65 →
  (∀ w, (A w).Calls h h' m) → let n := (Y.most + 2) * m
  let B := forger C C' Q (reduce C C' Q (drawn 17 d) (roundings 17) fun w => unsworn C' (A w))
  chance C' Q (drawn 17 d) A ≤ price C' Q ε (drawn 17 d) A h' m + factors p.N * ((3 * (h' + m : ℕ) + 34 * n) * ε + floor Q (h + 1088 * n) (66 * n) +
    2 ^ (0.19 + a / 256) * max (latticeTerm B (h + 1088 * n) (66 * n)) (bits a)) ∧ ∀ k, Law.Calls (fun _ => true) (B k) (h + 36992 * n)

end RobustTables
