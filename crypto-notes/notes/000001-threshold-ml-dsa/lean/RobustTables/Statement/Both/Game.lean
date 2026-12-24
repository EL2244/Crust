import RobustTables.Statement.Both.Wires

/-! # Robust Frazil with accounts and the run for `u` together: the game and the claims

Accounts, signatures for claims, pair keys and the run for `u` are all messages. The moves are those of `Run/Game` and the deeds of `Sworn/Game`. A pass on a false `e_u` or on
another set `K` counts as a win. The short path is `host`, `proving`, `unsworn` and `price`. The deeds copy those of `Sworn/Game` with four changes. A party proves an `Admitted`
statement alone, accounts wait for the known streams of words, a summary lists the runs that it reads, and parties keep records of their runs.

**What stands.** All lists of `Sworn/Game` and `Run/Game` stand: more and less for the adversary, departures, what is ideal or not priced, and where the terms have content.
Batches, key generation, the streams of hidden sets and digests of views stay ideal. These lines fall: that the run is ideal and honest accounts on it are outside
(`Sworn/Game`), that accounts, signatures and pair keys are ideal and accounts after a failed check have no move (`Run/Game`), and that the key modulo `2^17`, `r`, words and
blinds have no wire and that words and blinds are out of reach of a free wire (`Sworn/Wires`). The assumption on step 4 for `r`, masks, blinds and words (`Run/Game`) falls in part.

**More for the adversary.** A preparer gives the account of its run at any time after its start, on all that it has sent so far, and goes on. In
proofs/frazil-robust.md, *the text* from here on, it gives it after a failed
check, and closes. A corrupt prover may read each wire of `Both/Wires`, words for any senders and slots among them, and a free wire may also read the hidden masks and streams of runs.

**Less for the adversary.** Four cases are not covered.
* *The honest account of a run is not the account of the text.* The text joins the products that share a place of the key, and this account does not. It has `256 · 2,816`
  products for each attempt, so 36 attempts have about `2^24.6` and need nine levels of 8 blocks. The joined account has at most 25,363 among 25 holders, and needs five. A party
  proves a statement only within the caps of the profile, where the text has the caps admit each honest summary, and the premises put no room for this account under the caps. Under
  a cap of six levels or fewer it is never given on a batch with an attempt, so at caps that fit the text the claims speak of no honest account of a run. The witnesses take caps
  of `2^16` rows, 9 inputs and 11 levels. `Joined/Game` has the cap on the joined account and its secrecy, for the second form of the check.
* *The points of `C⁺` on `û` are named before `e_u` shows, and a batch has one name for its run,* as in `Run/Game`. So from Mask on a run of the text is no case of this game.
  Here `û` also enters the honest accounts of (D2). `Sworn/Game` alone shows `e_u` before these points are named, so the join is narrower there.
* *Step 4 is still assumed in part,* by Lemma A (b). A holder refuses each summary until the points of `C⁺` on the key and the known streams of words are named, and it refuses
  one that lists a run whose values do not yet stand. Masks and blinds of a run that is not listed are zero. The text has no such refusal. A summary runs in the four rings of
  `Sworn/Wires`, and the text also admits one in the check ring of a batch, modulo `2^22`, which reads the wires of the run times `2^5`. This ring, with `Scaled` and the holder's
  test on powers of two, is not modelled. Pieces in other slots or at other offsets still have no wire.
* *The final test is narrower than in each part.* It reads the result, the public record and the vault, and calls `H` alone, under a law on single inputs. So pair keys, noise
  keys, term keys, words and blinds are outside it. `SwornSim` admits tests on named points and on further oracles, and `RunStep` admits any host of `H`.

**Other departures.** A party that is asked for the account of its run is told what it has sent. Each stage of a record is a new matter, with a digest and a signature of its own.

**Where the terms have content.** Running time is not counted, and the paragraphs of this name in `Sworn/Game` and `Run/Game` bind all terms here, the end term among them. The game
and `unsworn` decide equality of functions at further places. A free wire reads all worlds, which now hold the hidden masks and streams of runs. A record holds a first reply,
which is a function on all names. So two calls for the digest `name` on records, or the test of a record in `stated`, decide whether a property holds at some number. A short
adversary can use this as a free search, which `unsworn` and `unrun` then make too. All terms have content only for adversaries whose summaries, rows, parts, records and replies
are finite data in one form, whose free wires are programs with counted reads, whose named points are of small work, and whose streams are drawn as they are read. This class is not written here. As written, the game
and the forger against signatures draw whole tables of masks, veils, words and tallies.

**The work of `unsworn`,** as a remark. It runs the adversary once. One answer on an account of 36 attempts among 17 preparers of 25 holders forms 9,216 words at 8 holders, each
over up to 735,471 sets, and folds `2^24.6` products. By hand this is about `2^36` products in the ring, so up to `2^156` at `m = 2^120`.

**Not claimed.** `Both/Blame` has blame and progress against these holders, for this account alone, under caps with room and before the first Mask. This game keeps batches ideal, and `Whole/Game` joins it with the game on batches. `RunCleared` is a claim on values, for one whole view whose replies
an honest coordinator has formed. A false reply, split views, a fail by root or list and a stop at a node are outside it, and there a check may fail while all accounts are true. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (bits)
open RobustTools (Checks Accounting holding only veil)
open Adaptive.Records (Scheme)
namespace Firm.Joint
variable {p : Profile} {X : Firm p} (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party)

/-! ## Oracles and moves -/
/-- What a party may prove: a claim of `Parties`, or the account of its run on a batch. -/
abbrev Matter := (X.Fore ⊕ X.Aft) ⊕ Name × J.Record
/-- The values under all wires. -/
abbrev World := X.World × J.Stage C
/-- A summary, as in `Sworn/Game`, with the batches whose runs it reads. -/
structure Summary where
  (prover : p.Party) (sources : X.Sources) (runs : List Name) (st : J.Y.Dg) (claim : J.Statement) (talk : (J.accounting C).Talk)
  more : (c : Ring) → List (J.Y.carrier c × p.Party × J.Y.Dg × RobustTools.Mask)
  free : (c : Ring) → (J.World C → J.Y.carrier c) × (p.Party → J.Y.carrier c)
/-- The digest of a statement, a step of its chain, the digest of a summary, the digest of a pair and a dispute, and a pad under a pair key. -/
inductive More
  | name (j : p.Party) (c : J.Matter) | step (r : ℕ) (g : J.Y.Dg) (e : (J.accounting C).Part) | summary (s : J.Summary C)
  | sketch (e : Sym2 p.Party) (d : X.Dispute) | pad (l : Label p) (e : Sym2 p.Party) (k : X.R.K)
variable {J C} in
abbrev More.Val : J.More C → Type
  | name .. | sketch .. => J.Y.Dg | step .. => J.Y.Dg × (J.accounting C).Coins | summary _ => J.Y.Sm | pad l .. => l.Msg X.R
/-- These oracles, and the pair keys. -/
abbrev Extra := J.More C ⊕ Unit
variable {J C} in
abbrev Extra.Val : J.Extra C → Type := Two More.Val fun _ => Sym2 p.Party → X.R.K
variable {J C} in
def Extra.law : (z : J.Extra C) → PMF z.Val
  | .inl (.name ..) | .inl (.step ..) | .inl (.summary _) | .inl (.sketch ..) | .inl (.pad (.commit _) ..) | .inl (.pad (.list _) ..)
  | .inl (.pad (.step _) ..) | .inr _ => unif _
/-- All oracles: those of `Parties`, of the run and of accounts. -/
abbrev Oracle := (Course.Oracle X ⊕ J.R.Extra C) ⊕ J.Extra C
variable {J C} in
abbrev Oracle.Val : J.Oracle C → Type := Two (Two Course.Oracle.Val Course.Extra.Val) Extra.Val
def oracles (η : Bytes → PMF Out) (ν : Shares → PMF Pair) : Env (J.Oracle C) Oracle.Val := Env.random fun
  | .inl (.inl (.inl (.inl (.inl z)))) => η z | .inl (.inl (.inl (.inl (.inr z)))) => z.law | .inl (.inl (.inl (.inr z))) => z.law
  | .inl (.inl (.inr z)) => z.law ν | .inl (.inr z) => z.law | .inr z => z.law
/-- Code over calls `Q`, the service for signatures and the steps of accounts. -/
abbrev Over (Q : Type) (A : Q → Type) := Prog ((Q ⊕ J.Y.Γ.Call p.N) ⊕ (J.accounting C).Act) (Two (Two A (Scheme.Call.Reply J.Y.Γ p.N)) Accounting.Act.Ans)
/-- The known streams of masks and of veils. -/
abbrev Streams := (J.accounting C).Masks × (J.accounting C).veils.Table
/-- What the adversary has named for accounts, and the accounts that were given. -/
structure Oath where
  fixed : Option (X.Side × J.Streams C) := none
  proved : p.Party → J.Matter → Option (Option ((J.accounting C).Talk × Option J.Y.Γ.Sig)) := fun _ _ => none
/-- The moves: those of `Run/Game`, and the deeds of `Sworn/Game`. -/
inductive Deed
  | move (x : X.Move ⊕ J.R.Turn C) | ask (z : J.More C) | pairs | keys | secret (j : p.Party) | fix (side : X.Side) (known : J.Streams C)
  | prove (j : p.Party) (c : J.Matter) | answer (l : p.Party) (s : J.Summary C) (σ : J.Y.Γ.Sig)
  | sign (j l : p.Party) (d : X.Dispute) (mine : X.Opens) (ψ : p.Party → X.Both)
  | point (g j l : p.Party) (d : X.Dispute) (ψ ψ' : X.Both) (σ σ' : J.Y.Γ.Sig)
variable {J C} in
abbrev Deed.Reply : J.Deed C → Type
  | move x => Option (Course.Calls.Reply (.inr x)) | ask z => z.Val | pairs => Sym2 p.Party → X.R.K | keys => p.Party → J.Y.Γ.PK | secret _ => Option J.Y.Γ.SK
  | fix .. => Unit | prove .. => Option ((J.accounting C).Talk × Option J.Y.Γ.Sig) | answer .. => Option ((c : Ring) → J.Y.carrier c)
  | sign .. => Option J.Y.Γ.Sig | point .. => Option (X.R.K × X.Both)
abbrev Player := Prog (Bytes ⊕ J.Deed C) (Two (fun _ => Out) Deed.Reply)
/-- The public record that the deeds read: named points, what is named for runs, and what each party keeps of its runs. -/
structure Board where
  (front : X.Front := {}) (known : Option J.R.Known := none) (offers : Name → Option J.R.Offer := fun _ => none)
  records : p.Party → Name → Option J.Record := fun _ _ => none

/-! ## What parties and simulator share -/
variable {J C} (U : Sets p.Party p.f)
/-- The items and disputes, and the runs, that the statement for a matter reads. -/
def sourcesOf : J.Matter → X.Sources × List Name
  | .inl c => (Ledger.sourcesOf c, []) | .inr y => (⟨(X.attempts y.1).map .attempt, []⟩, [y.1])
/-- The items are named, the disputes are within the cap, and the values of the runs stand. -/
def Board.Stands (B : J.Board) (src : X.Sources) (runs : List Name) : Prop := J.Y.Stands B.front src ∧ B.known ≠ none ∧ ∀ b ∈ runs, B.offers b ≠ none
/-- The statement is valid, of degree two and within the caps. -/
def Admitted (C : Finset p.Party) (S : J.Statement) : Prop := let G := (J.accounting C).toChecks
  Checks.Valid (G := G) S ∧ Checks.Straight (G := G) S ∧ Checks.depth (G := G) S ≤ J.Y.deep ∧ ∀ c, (S c).inner.length ≤ J.Y.wide
/-- The hand `h` of holder `l` with the known parts of the masks of `j` under `st`. -/
def withKnown (k : J.Streams C) (j : p.Party) (st : J.Y.Dg) (S : J.Statement) (l : p.Party) (h : (c : Ring) → J.WireOf c → J.Y.carrier c) :
    (J.accounting C).Hand := Accounting.masked (G := J.accountingOn C (holding p.f C)ᶜ) k.1 j st S l fun c => (h c, 0)
/-- The points of `Δ`, of the further wires and of the known part of the veil, from the hidden streams `w` of masks. -/
def Summary.points (s : J.Summary C) (k : J.Streams C) (W : J.World C) (sm : J.Y.Sm) (w : (J.accounting C).Masks) (g : p.Party) (c : Ring) : J.Y.carrier c :=
  let none' : J.Statement := fun _ => ⟨[], 0, [], []⟩
  Checks.delta (G := (J.accounting C).toChecks) s.claim s.talk c
      (Accounting.masked w s.prover s.st s.claim g (withKnown k s.prover s.st s.claim g (hand U W g)) c) +
    ((s.more c).map fun x => x.1 * (Accounting.masked w x.2.1 x.2.2.1 none' g (withKnown k x.2.1 x.2.2.1 none' g 0) c).2 x.2.2.2).sum +
    (J.Y.points c).fill (J.Y.base c) U.1 ((s.free c).1 W) (s.free c).2 g +
    veil (J.Y.points c) (J.Y.base c) s.prover (only (holding p.f C)ᶜ (k.2 s.prover sm c)) g
/-- How the deeds reach the oracles and the wires. `told` tests whether a party has sent the values of a claim, and `chain` calls the oracles of the run. -/
structure Ports (J : X.Joint) (C : Finset p.Party) (Q : Type) (A : Q → Type) where
  (early : (z : X.Early) → Prog Q A z.Val) (late : (z : X.Late) → Prog Q A z.Val) (extra : (z : J.Extra C) → Prog Q A z.Val)
  (world : X.Sources → List Name → X.Side → Prog Q A (J.World C)) (told : p.Party → X.Fore ⊕ X.Aft → Prog Q A Prop)
  (holds : p.Party → Name → p.Party → Prog Q A Prop) (chain : (z : J.R.Extra C) → Prog Q A (Option z.Val))
section Steps
variable {Q : Type} {A : Q → Type} (E : Ports J C Q A) (B : J.Board) (O : J.Oath C)
def port {α : Type} (x : Prog Q A α) : J.Over C Q A α := lift (lift x)
def service (x : J.Y.Γ.Call p.N) : J.Over C Q A x.Reply := lift (own (V := Scheme.Call.Reply J.Y.Γ p.N) x)
def act (x : (J.accounting C).Act) : J.Over C Q A x.Ans := own (V := Accounting.Act.Ans) x
/-- The records after a step of a run that was answered. -/
def recorded : (x : J.R.Turn C) → x.Reply → Prog Q A (p.Party → Name → Option J.Record) :=
  let put (j : p.Party) (b : Name) (r : J.Record) := update B.records j (update (B.records j) b (some r))
  fun
  | .start j b x, some m => (fun g : Option J.R.Dg => g.elim B.records fun g => put j b ⟨⟨g, g, []⟩, [(⟨g, g, []⟩, m)], none⟩) <$> E.chain (.inl (.name (b, x)))
  | .reply j b y, some r => (B.records j b).elim (pure B.records) fun t =>
      (fun a : Option (J.R.Dg × J.R.Coins) => a.elim B.records fun a =>
        let u : J.R.Sight := { t.now with last := a.1, said := t.now.said ++ [(y, a.2)] }
        put j b ⟨u, t.said ++ r.elim (fun m => [(u, m)]) fun _ => [], none⟩) <$> E.chain (.inl (.step (t.now.said.length + 1) t.now.last y))
  | .root j b _, some e => pure ((B.records j b).elim B.records fun t => put j b { t with entry := some (e.1 ()) })
  | _, _ => pure B.records
/-- The statement for a matter, if the party has sent its values. -/
def stated (j : p.Party) : J.Matter → Prog Q A (Option J.Statement)
  | .inl c => do if ← E.told j c then (some <| wider ·) <$> Ledger.statement E.early E.late B.front j c else pure none
  | .inr y => pure (if B.records j y.1 = some y.2 then some (onRun y.1 j y.2) else none)
/-- Steps 1 to 3. A party sends one message for a matter, and the same again if it is asked again. -/
def proving (j : p.Party) (c : J.Matter) : J.Over C Q A (Option ((J.accounting C).Talk × Option J.Y.Γ.Sig) × J.Oath C) :=
  O.fixed.elim (pure (none, O)) fun k => (O.proved j c).elim (if j ∈ C ∨ B.known = none then pure (none, O) else do
    let S ← port (stated E B j c)
    (S.filter fun S => decide (Admitted C S)).elim (pure (none, O)) fun S => do
      let src := sourcesOf c; let W ← port (E.world src.1 src.2 k.1); let st : J.Y.Dg ← port (E.extra (.inl (.name j c)))
      let t : Option (J.accounting C).Talk ← act (.prove j st S fun l => withKnown k.2 j st S l (hand U W l))
      let r ← t.elim (pure none) fun t => do
        let sm : J.Y.Sm ← port (E.extra (.inl (.summary ⟨j, src.1, src.2, st, S, t, fun _ => [], fun _ => (0, 0)⟩)))
        (fun σ : Option J.Y.Γ.Sig => some (t, σ)) <$> service (.sign j (J.Y.code (.summary j sm)))
      pure (r, { O with proved := update O.proved j (update (O.proved j) c (some r)) })) fun r => pure (r, O)
/-- Step 4. -/
def answering (l : p.Party) (s : J.Summary C) (σ : J.Y.Γ.Sig) : J.Over C Q A (Option ((c : Ring) → J.Y.carrier c)) := O.fixed.elim (pure none) fun k =>
  let G := (J.accounting C).toChecks
  if l ∉ C ∧ B.Stands s.sources s.runs ∧ Checks.Valid (G := G) s.claim ∧ Checks.Straight (G := G) s.claim ∧ s.talk.length = Checks.depth (G := G) s.claim + 2 then do
    let sm : J.Y.Sm ← port (E.extra (.inl (.summary s)))
    if ← service (.check s.prover (J.Y.code (.summary s.prover sm)) σ) then do
      let W ← port (E.world s.sources s.runs k.1)
      some <$> act (.answer s.prover sm l (s.points U k.2 W sm))
    else pure none
  else pure none
/-- An end signs the sketch that it has sent. -/
def signing (j l : p.Party) (d : X.Dispute) (mine : X.Opens) (ψ : p.Party → X.Both) : J.Over C Q A (Option J.Y.Γ.Sig) := if j ∈ C then pure none else do
  if (← port (E.told j (.inr (.row d mine ψ)))) ∧ (← port (E.holds j d.view.list.coin l)) then do
    let D : J.Y.Dg ← port (E.extra (.inl (.sketch s(j, l) d))); service (.sign j (J.Y.code (.sketch j D (ψ l))))
  else pure none
/-- A holder sends its points of the pair key and of the mask on two valid signatures with different values. If `strict` holds, it refuses for an honest pair. -/
def pointing (strict : Prop) (g j l : p.Party) (d : X.Dispute) (ψ ψ' : X.Both) (σ σ' : J.Y.Γ.Sig) : J.Over C Q A (Option (X.R.K × X.Both)) :=
  O.fixed.elim (pure none) fun k => if g ∉ C ∧ j ≠ l ∧ ψ ≠ ψ' then do
    let D : J.Y.Dg ← port (E.extra (.inl (.sketch s(j, l) d)))
    if (← service (.check j (J.Y.code (.sketch j D ψ)) σ)) ∧ (← service (.check l (J.Y.code (.sketch l D ψ')) σ')) ∧ (strict → Meets C s(j, l)) then
      (fun W => let h := hand U W g
        some (h .key (.pair s(j, l)), h .key (.mask d s(j, l) none), h .wide (.mask d s(j, l) none))) <$> port (E.world ⟨[], [d]⟩ [] k.1)
    else pure none
  else pure none
/-- The deeds. -/
def deed (strict : Prop) : (x : J.Deed C) → J.Over C Q A (x.Reply × J.Oath C)
  | .move _ => pure (none, O)
  | .ask z => (·, O) <$> port (E.extra (.inl z))
  | .pairs => (fun k : Sym2 p.Party → X.R.K => (fun e => if Meets C e then k e else 0, O)) <$> port (E.extra (.inr ()))
  | .keys => (·, O) <$> service .keys
  | .secret j => if j ∈ C then (fun k => (some k, O)) <$> service (.show j) else pure (none, O)
  | .fix side known => pure ((), { O with fixed := some (O.fixed.getD (side, known)) })
  | .prove j c => proving U E B O j c
  | .answer l s σ => (·, O) <$> answering U E B O l s σ
  | .sign j l d mine ψ => (·, O) <$> signing E j l d mine ψ
  | .point g j l d ψ ψ' σ σ' => (·, O) <$> pointing U E O strict g j l d ψ ψ' σ σ'
/-- A move of `Run/Game` by the code `play`. The moves for ideal tools are gone, and named points of residues are residues. It also gives the records. -/
def moving {σ : Type} (play : (x : X.Move ⊕ J.R.Turn C) → Prog Q A (Course.Calls.Reply (.inr x) × σ)) (s : σ) :
    (x : X.Move ⊕ J.R.Turn C) → Prog Q A (Option (Course.Calls.Reply (.inr x)) × σ × (p.Party → Name → Option J.Record))
  | .inl (.name y m n) => (fun r => (some (), r.2, B.records)) <$> play (.inl (Ledger.trimmed (.name y m n)))
  | .inl x => if Ledger.Gone x then pure (none, s, B.records) else (fun r => (some r.1, r.2, B.records)) <$> play (.inl x)
  | .inr x => do let r ← play (.inr x); pure (some r.1, r.2, ← recorded E B x r.1)
end Steps

/-! ## The game -/
abbrev Code (J : X.Joint) (C : Finset p.Party) := Prog (J.Oracle C) Oracle.Val
def extra (z : J.Extra C) : J.Code C z.Val := own (V := Extra.Val) z
/-- The pads of all pairs under a label, from their keys. -/
def keyed (l : Label p) : J.Code C (Sym2 p.Party → l.Msg X.R) := do
  let k : Sym2 p.Party → X.R.K ← extra (.inr ())
  univ.toList.foldlM (fun g e => update g e <$> extra (.inl (.pad l e (k e)))) 0
/-- The code of `Run/Game`, with these pads. -/
def routed {α : Type} (x : J.R.Below C (Course.Oracle X) Course.Oracle.Val α) : J.Code C α := x.via fun
  | .inl (.inl (.inl (.inr (.pads l)))) => keyed l | .inl (.inl (.inr (.inl (.known l)))) => keyed l
  | z => call (R := Oracle.Val) (.inl z)
/-- The state of `Run/Game` with that of its tallies. -/
abbrev Inside (J : X.Joint) (C : Finset p.Party) := (X.State × J.R.Track × Prop) × (J.R.tallying C).commits.State × Unit
variable (w : (J.R.words C).Table) (t : (J.R.tallying C).Table) (Q : ℕ) (key : Key)
/-- One call of `Run/Game`, on the hidden streams `w` of words and `t` of tallies. -/
def inside (x : J.R.Calls C) (s : J.Inside C) : J.Code C (x.Reply × J.Inside C) := (fun r => (r.1.1, r.1.2, r.2)) <$> routed ((Course.host U Q key x s.1).serve
  (fun | .inl z, s => (·, s) <$> call (R := Two Course.Oracle.Val Course.Extra.Val) z | .inr z, s => Course.trueTools w t z s) s.2)
/-- The true values of the wires. The part of `Sworn/Game` reads the tables of `Parties` and the pair keys alone, so the last case is never reached. -/
def trueWorld (s : J.Inside C) (src : X.Sources) (runs : List Name) (side : X.Side) : J.Code C (J.World C) :=
  (fun W => (W, { under := Course.trueUnder key W.vault, known := s.1.2.1.known, offers := fun b => if b ∈ runs then s.1.2.1.offers b else none
                  words := w, tally := t })) <$>
    (Ledger.trueWorld (Y := J.Y) (C := C) key s.1.1 src side).via fun
      | .inl z => call (R := Oracle.Val) (.inl (.inl z)) | .inr (.inr _) => extra (.inr ()) | .inr (.inl z) => sample (Ledger.Extra.law (.inl z))
/-- The ports of honest parties. -/
def truePorts (s : J.Inside C) : Ports J C (J.Oracle C) Oracle.Val where
  early z := routed (lift (early z))
  late z := routed (lift (lift (asked z)))
  extra := extra
  world := trueWorld w t key s
  told j c := pure (c.elim (· ∈ s.1.1.1.told j) (· ∈ s.1.1.2.1.told j))
  holds j n l := pure (∃ a ∈ s.1.1.2.1.answered j n, (j, n) ∈ s.1.1.2.1.holds ∧ l ∈ a.1.view.list.signers.erase j)
  chain z := some <$> call (R := Oracle.Val) (.inl (.inr z))
/-- One call of the adversary. -/
def host : (x : Bytes ⊕ J.Deed C) → J.Inside C × (p.Party → Name → Option J.Record) × J.Oath C →
    J.Over C (J.Oracle C) Oracle.Val (Two (fun _ => Out) Deed.Reply x × J.Inside C × (p.Party → Name → Option J.Record) × J.Oath C) := fun x (s, K, O) =>
  let B : J.Board := ⟨s.1.1.1, s.1.2.1.known, fun b => (s.1.2.1.offers b).map (·.1), K⟩
  match x with
  | .inl z => (·, s, K, O) <$> port (call (R := Oracle.Val) (.inl (.inl (.inl (.inl (.inl z))))))
  | .inr (.move x) => (fun r => (r.1, r.2.1, r.2.2, O)) <$> port (moving (truePorts w t key s) B (fun x => inside U w t Q key (.inr x) s) s x)
  | .inr x => (fun r => (r.1, s, K, r.2)) <$> deed U (truePorts w t key s) B O False x
/-- A run under one key. The adversary wins if the test holds at the end, or the run is broken. -/
def tested {α : Type} (A : J.Player C α) (test : X.Test α) : Prog (J.Oracle C ⊕ J.Y.Γ.Call p.N) (Two Oracle.Val (Scheme.Call.Reply J.Y.Γ p.N)) Prop := do
  let w ← sample (wordStreams (J.R.words C)); let t ← sample (tallyStreams (J.R.tallying C)); let k ← sample (unif (J.Streams C))
  let (y, s, _) ← (A.serve (host U w t Q key) (((({}, {}, {}), {}, False), .start _, ()), fun _ _ => none, {})).via
    (Accounting.real (fun r g e => lift (extra (.inl (.step r g e)))) k.1 k.2)
  (· ∨ s.1.2.2) <$> (test y s.1.1.2.1.toCore s.1.1.2.2).via fun z => lift (call (R := Oracle.Val) (.inl (.inl (.inl (.inl (.inl z))))))
/-- The game. -/
def whole (A : KeyShown → J.Player C (Bytes × Sig)) : Prog (J.Oracle C ⊕ J.Y.Γ.Call p.N) (Two Oracle.Val (Scheme.Call.Reply J.Y.Γ p.N)) Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  tested U Q key (A w) fun y W _ => forged key W.desk.book y

/-! ## The simulator -/
/-- The calls of the simulator: those of `Run/Game`, and oracles of its own. -/
abbrev Inner (J : X.Joint) (C : Finset p.Party) := J.R.Calls C ⊕ J.Extra C
abbrev Inner.Val : J.Inner C → Type := Two Course.Calls.Reply Extra.Val
def play (x : X.Move ⊕ J.R.Turn C) : Prog (J.Inner C) Inner.Val (Course.Calls.Reply (.inr x)) := call (R := Inner.Val) (.inl (.inr x))
/-- It reads named points, known streams, and keys and masks with a corrupt end. All values, hidden masks and hidden streams are zero. -/
def falsePorts (B : J.Board) : Ports J C (J.Inner C) Inner.Val where
  early z := play (.inl (.ask z))
  late z := play (.inl (.late (.ask z)))
  extra
    | .inl (.pad l e k) => do
      let t : Sym2 p.Party → X.R.K ← own (V := Extra.Val) (.inr ())
      if Meets C e ∧ k = t e then (fun π : Sym2 p.Party → l.Msg X.R => π e) <$> play (.inl (.late (.ask (.known l)))) else own (V := Extra.Val) (.inl (.pad l e k))
    | z => own (V := Extra.Val) z
  world src runs side := do
    let t : Sym2 p.Party → X.R.K ← own (V := Extra.Val) (.inr ())
    (·, { known := B.known, offers := fun b => if b ∈ runs then (B.offers b).map (·, 0) else none }) <$>
      src.disputes.foldlM (fun (W : X.World) d => (fun r => { W with masks := update W.masks d r }) <$> play (.inl (.late (.masks d))))
        { Ledger.named B.front src side with pair := fun e => if Meets C e then t e else 0 }
  told j := Sum.elim (fun c => play (.inl (.judge j c))) fun c => play (.inl (.late (.judge j c)))
  holds j n l := play (.inl (.late (.sign j n l)))
  chain z := play (.inr (.ask z))
/-- The board and the made items after a move that was passed on. -/
def followed (s : J.Board × Set Item × Prop) : (x : X.Move ⊕ J.R.Turn C) → Course.Calls.Reply (.inr x) → J.Board × Set Item × Prop
  | .inl (.name (some (.attempt a)) m n), _ => ({ s.1 with front := s.1.front.note s.2.1 (.name (some (.attempt a)) { m with slot := J.R.slotOf a } n) }, s.2)
  | .inl (.name y m n), _ => ({ s.1 with front := s.1.front.note s.2.1 (.name y m n) }, s.2)
  | .inl x, r => (s.1, Ledger.seenBy s.2 x r)
  | .inr (.fix k), _ => ({ s.1 with known := some (s.1.known.getD k) }, s.2)
  | .inr (.offer b o), _ => (if s.1.known ≠ none ∧ s.1.offers b = none ∧ ∀ a ∈ X.attempts b, s.1.front.names (some (.attempt a)) ≠ none then
      { s.1 with offers := update s.1.offers b (some o) } else s.1, s.2)
  | .inr _, _ => s
/-- One call of the adversary, answered by the simulator. -/
def feigned : (x : Bytes ⊕ J.Deed C) → (J.Board × Set Item × Prop) × J.Oath C →
    J.Over C (J.Inner C) Inner.Val (Two (fun _ => Out) Deed.Reply x × (J.Board × Set Item × Prop) × J.Oath C)
  | .inl z, s => (·, s) <$> port (call (R := Inner.Val) (.inl (.inl z)))
  | .inr (.move x), (s, O) => (fun r => (r.1, ({ r.2.1.1 with records := r.2.2 }, r.2.1.2), O)) <$>
      port (moving (falsePorts s.1) s.1 (fun x => (fun r => (r, followed s x r)) <$> play x) s x)
  | .inr x, (s, O) => (fun r => (r.1, s, r.2)) <$> deed U (falsePorts s.1) s.1 O True x
/-- The adversary against `Run/Game`. It makes the keys for claims, refuses forgeries, and answers accounts by the simulation of `RobustTools.Accounts`. -/
def unsworn {α : Type} (A : J.Player C α) : J.R.Player C α := aside Extra.law do
  let b ← sample (J.Y.Γ.start p.N)
  let r ← ((A.serve (feigned U) (({}, ∅, False), {})).serve
      (Accounting.ideal fun r g e => lift (own (V := Extra.Val) (.inl (.step r g e)))) .start).serve (σ := J.Y.Γ.Book p.N)
    (fun | .inl z, b => (·, b) <$> call (R := Inner.Val) z | .inr x, b => Scheme.serve True x b) b
  pure r.1.1.1
/-- The counts: `h` calls of `H`, `h'` of the other oracles or tests on keys, and `m` other moves, calls of `H₊` and showings among them. -/
def Deed.Tries : J.Deed C → Bool | .move x => Course.Calls.Tries (.inr x) | .ask _ => true | _ => false
def Player.Calls {α : Type} (A : J.Player C α) (h h' m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧
  Law.Calls (fun | .inr x => x.Tries | _ => false) A h' ∧ Law.Calls (fun | .inr x => !x.Tries | _ => false) A m
/-- The adversary makes at most `g` moves that ask any party for an account or for a signed sketch. -/
def Player.Signs {α : Type} (A : J.Player C α) (g : ℕ) : Prop := Law.Calls (fun | .inr (.prove ..) | .inr (.sign ..) => true | _ => false) A g
/-- One term of EUF-CMA for each holder, at forgers that run the game `G` once, guesses at pair keys, and collisions of digests of accounts. -/
def price (E : Env (J.Oracle C) Oracle.Val) (G : Prog (J.Oracle C ⊕ J.Y.Γ.Call p.N) (Two Oracle.Val (Scheme.Call.Reply J.Y.Γ p.N)) Prop) (ε : ℝ) (h' m : ℕ) : ℝ :=
  ∑ j, (J.Y.Γ.scheme Oracle.Val).euf E (Scheme.forger G j) + h' * ε + (h' + m) ^ 2 / Fintype.card J.Y.Dg + (h' + m) ^ 2 / Fintype.card J.Y.Sm
/-- The world holds the values under the run on the batch `b`. -/
def Ties (W : J.World C) (G : J.R.Ground) (b : Name) : Prop := W.2.under = G.under ∧ W.2.known = some G.known ∧ W.2.offers b = some (G.offer, G.masks) ∧
  ∀ a ∈ X.attempts b, W.1.named (some (.attempt a)) = G.named a ∧ (G.named a).slot = J.R.slotOf a ∧ W.1.nonce a = G.under.x a
/-- The reply is what the messages `m` of the preparers decode or add to, as an honest coordinator forms it. It takes each decoded value down to the values modulo `2^17`. -/
def Adds (b : Name) (u : J.R.Sight) (m : p.Party → J.R.Msg) : J.R.Reply → Prop
  | .first e _ => ∀ a ∈ X.attempts b, ∀ c, e a c = X.R.pr₁ (J.R.slots₁.decode (X.crew b) (fun j => m j (.inl (J.R.group a, c))) (J.R.slotOf a))
  | .level g => ∀ i, (u.frame b (.inr (.inl i))).P ≠ ∅ → g i = ∑ j ∈ X.crew b, m j (.inr (.inl i))
  | .opened x => ∀ s ∈ J.R.zone b, x s = ∑ j ∈ X.crew b, m j (.inr (.inr s))
end Firm.Joint
open Firm Firm.Joint

/-- **The rows of the account of a run say what was sent.** On the points of `j`, and with true inputs, they are zero just if each element is the term of `Run/Forms` under its word, and a
revealed entry is the entry of the tally. -/
def RunRows : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (ε : ℝ) (W : J.World C)
  (G : J.R.Ground) (b : Name) (j : p.Party) (r : J.Record) (h : (J.accounting C).Hand), X.Fine C U.1 ε → J.Ok C → j ∈ X.crew b → Ties W G b →
  (∀ c, (h c).1 = hand U W j c) →
  let K := (J.accounting C).toChecks; let S := onRun b j r
  (Checks.Sound (G := K) S h (Checks.part (G := K) S [] h) ↔
    (∀ y ∈ r.said, ∀ x, j ∈ (y.1.frame b x).P → y.2 x = RobustTools.Wording.real W.2.words (y.1.sending C U.1 G b j) x) ∧
    ∀ e ∈ r.entry, e = RobustTools.Tallying.real W.2.tally (.enter r.now.last j ⟨X.crew b, univ, r.now.name⟩ (r.now.entering C G b j U)) ())
/-- **Under an honest coordinator, entries that do not sum to zero leave a false or missing account,** on values. Let all preparers hold one view with all rounds, whose replies have
the form that is due and are what their messages decode or add to, and let all reveal an entry. If the rows of all accounts are zero, on any inputs, the entries sum to zero. -/
def RunCleared : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (ε : ℝ) (W : J.World C)
  (G : J.R.Ground) (b : Name) (u : J.R.Sight) (d : ℕ → J.R.Dg) (m : ℕ → p.Party → J.R.Msg) (e : p.Party → J.R.Λ) (h : p.Party → (J.accounting C).Hand)
  (y : p.Party → (J.accounting C).Part), X.Fine C U.1 ε → J.Ok C → Ties W G b → (∀ j c, (h j c).1 = hand U W j c) → u.said.length = Course.Sight.rounds J.R b →
  let v (n : ℕ) : J.R.Sight := { u with last := d n, said := u.said.take n }
  (∀ n (hn : n < u.said.length), (v n).Takes b u.said[n].1 ∧ Adds b (v n) (m n) u.said[n].1) →
  (∀ j ∈ X.crew b, Checks.Sound (G := (J.accounting C).toChecks) (onRun b j ⟨u, (List.range u.said.length).map fun n => (v n, m n j), some (e j)⟩) (h j) (y j)) →
  ∑ j ∈ X.crew b, e j = 0
/-- **Honest statements are admitted within caps.** The account of a run has degree two, and it is within caps that hold its rows, its inputs and its folds. A statement of `Sworn/Wires` keeps
what it had. -/
def RunAdmitted : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party), J.Ok C →
  (∀ (b : Name) (j : p.Party) (r : J.Record), let S := onRun b j r; let n := (S .word).products.length
    (S .word).all.length ≤ J.Y.cap → Fintype.card X.R.Slot ≤ J.Y.wide →
    (0 < n → (∀ k ∈ J.Y.blocks n, 1 ≤ k ∧ k ≤ 8) ∧ n < (J.Y.blocks n).prod ∧ (J.Y.blocks n).length ≤ J.Y.deep) → Admitted C S) ∧
  ∀ S : J.Y.Statement, let G := (J.Y.accounting C).toChecks
    Checks.Valid (G := G) S → Checks.Straight (G := G) S → Checks.depth (G := G) S ≤ J.Y.deep → (∀ c, (S c).inner.length ≤ J.Y.wide) → Admitted C (wider S)
/-- **Accounts, signatures and pair keys show nothing more, also beside the run on messages and on its wires,** for each key, each law of `H` on single inputs and each final test on the
result, the public record and the vault. Each forger asks for at most `m` signatures, and `BothSigns` counts them apart from the other moves. The calls of these forgers to the
oracles are not counted. -/
def BothSim : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ) (ε : ℝ)
  (η : Bytes → PMF Out) (ν : Shares → PMF Pair) (key : Key) (α : Type) (A : J.Player C α) (test : X.Test α) (h h' m : ℕ), X.Fine C U.1 ε → J.Ok C → A.Calls h h' m →
  let G := tested U Q key A test; let E := J.oracles C η ν
  (J.Y.Γ.beside p.N False E).Pr G ≤ price E G ε h' m + (Env.random η : Firm.Hashing).Pr (do
    let r ← closed ν (Course.ran U Q key (unsworn U A)); pure ((← test r.1 r.2.1.2.1.toCore r.2.1.2.2) ∨ r.2.2.2)) ∧
  (unsworn U A).Calls h (h' + m) ((J.Y.most + 2) * m) ∧ ∀ j k, Law.Calls Sum.isRight (Scheme.forger G j k) m
/-- **Both steps in a row,** down to the game of `Parties`. -/
def BothStep : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ) (ε : ℝ)
  (η : Bytes → PMF Out) (ν : Shares → PMF Pair) (key : Key) (α : Type) (A : J.Player C α) (test : X.Test α) (h h' m : ℕ), X.Fine C U.1 ε → J.Ok C → A.Calls h h' m →
  let G := tested U Q key A test; let E := J.oracles C η ν; let n := (J.Y.most + 2) * m
  (J.Y.Γ.beside p.N False E).Pr G ≤ price E G ε h' m + J.R.price C (h' + m) n + (Env.random η : Firm.Hashing).Pr (do
    let r ← closed ν (played C U.1 Q key (Course.unrun U (unsworn U A))); test r.1 r.2.2.1.toCore r.2.2.2) ∧
  (Course.unrun U (unsworn U A)).Calls h (h' + m) n
/-- **A forger or a false pass in this game gives one in the game with the run alone on messages,** at the written adversary. -/
def BothReduces : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ) (ε : ℝ)
  (ν : Shares → PMF Pair) (A : KeyShown → J.Player C (Bytes × Sig)) (h h' m : ℕ), X.Fine C U.1 ε → J.Ok C → (∀ w, (A w).Calls h h' m) →
  let G := whole U Q A; let E := J.oracles C (fun _ => unif Out) ν
  (J.Y.Γ.beside p.N False E).Pr G ≤ price E G ε h' m + Pr (Course.runGame U Q ν fun w => unsworn U (A w)) ∧
  (∀ w, (unsworn U (A w)).Calls h (h' + m) ((J.Y.most + 2) * m)) ∧ ∀ j k, Law.Calls Sum.isRight (Scheme.forger G j k) m
/-- **Signatures, counted apart from the other moves.** Each forger asks for at most `g` signatures if the adversary makes at most `g` moves `prove` or `sign`. No party enforces
a cap on `g`. The scheme is abstract, and the security targets of ML-DSA are set for up to `2^64` signatures under a key. -/
def BothSigns : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q g : ℕ),
  (∀ A : KeyShown → J.Player C (Bytes × Sig), (∀ w, (A w).Signs g) → ∀ j k, Law.Calls Sum.isRight (Scheme.forger (whole U Q A) j k) g) ∧
  ∀ (key : Key) (α : Type) (A : J.Player C α) (test : X.Test α), A.Signs g → ∀ j k, Law.Calls Sum.isRight (Scheme.forger (tested U Q key A test) j k) g
/-- **Unforgeability over ideal batches,** with accounts, signatures, pair keys and the run for `u` on messages, in numbers, with the noise from fitting chains, and with the points on
`û` named before `e_u` shows. The end term is key-only forgery with all of `t` given (`BothLattices`). Take one dispute a summary, `ε = 2^-256`, `2^256` residues, digests of 64 bytes,
up to 25 holders, `h = h' = 2^128` and `m = 2^120`. By `SwornNumbers` the terms in `ε` are under `2^-125` and the collisions of accounts under `2^-254`, and with the price of the run
these are under `2^-123` together. But the floor is `2^-94` at `2^65` attempts, the forger makes up to `2^136.8` calls of the hash, and the terms for signatures get no figure. By hand
the run has `2^-124.0` and the sum `2^-123.7`. At `m = 2^128` the run has `2^-120.8`, the terms in `ε` have `2^-121.2` and the calls are `2^144.8`, which is no part of the claim. -/
def BothNumbers : Prop := (∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (d : MoulinTables.Chains) (C : Finset p.Party)
    (U : Sets p.Party p.f) (Q : ℕ) (ε a : ℝ) (A : KeyShown → J.Player C (Bytes × Sig)) (h h' m : ℕ), X.Fine C U.1 ε → J.Ok C → ChainsFit d → p.dev = devs 17 d →
    Q ≤ 2 ^ 65 → (∀ w, (A w).Calls h h' m) →
    let G := whole U Q A; let E := J.oracles C (fun _ => unif Out) (drawn 17 d); let n := (J.Y.most + 2) * m
    (J.Y.Γ.beside p.N False E).Pr G ≤ price E G ε h' m + J.R.price C (h' + m) n + factors p.N * ((3 * (h' + m : ℕ) + 34 * n) * ε + floor Q (h + 1088 * n) (66 * n) +
      2 ^ (0.19 + a / 256) * max (endTerm C U.1 Q (reduce C U.1 Q (drawn 17 d) (roundings 17) fun w => Course.unrun U (unsworn U (A w))) (h + 1088 * n) (66 * n)) (bits a))) ∧
  ∀ (p : Profile) (X : Firm p) (R : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party), p.N ≤ 25 → 2 ^ 256 ≤ R.least → 2 ^ 512 ≤ Fintype.card R.Dg →
    R.price C (2 ^ 128 + 2 ^ 120) (3 * 2 ^ 120) + bits 125 + bits 254 ≤ bits 123
/-- **The bound ends in the lattice problems:** ML-DSA-65's MLWE and SelfTargetMSIS in the form with two calls, as in `ToLattices`, beside the EUF-CMA terms in the price. The forger calls the hash at most
`h + 36,992 (most + 2) m` times. -/
def BothLattices : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (d : MoulinTables.Chains) (C : Finset p.Party)
  (U : Sets p.Party p.f) (Q : ℕ) (ε a : ℝ) (A : KeyShown → J.Player C (Bytes × Sig)) (h h' m : ℕ), X.Fine C U.1 ε → J.Ok C → ChainsFit d → p.dev = devs 17 d →
  Q ≤ 2 ^ 65 → (∀ w, (A w).Calls h h' m) →
  let G := whole U Q A; let E := J.oracles C (fun _ => unif Out) (drawn 17 d); let n := (J.Y.most + 2) * m
  let B := forger C U.1 Q (reduce C U.1 Q (drawn 17 d) (roundings 17) fun w => Course.unrun U (unsworn U (A w)))
  (J.Y.Γ.beside p.N False E).Pr G ≤ price E G ε h' m + J.R.price C (h' + m) n + factors p.N * ((3 * (h' + m : ℕ) + 34 * n) * ε + floor Q (h + 1088 * n) (66 * n) +
    2 ^ (0.19 + a / 256) * max (latticeTerm B (h + 1088 * n) (66 * n)) (bits a)) ∧ ∀ k, Law.Calls (fun _ => true) (B k) (h + 36992 * n)

end RobustTables
