import RobustTables.Statement.Joined.Run
import RobustTables.Statement.Chain.Shown

/-! # Robust Frazil with joined accounts and the run for `u`: the game and the claims

This is the game of `Both/Game` with three changes.
* *Accounts join their products* (`Joined/Forms`). A summary of any prover may group its products by shared factors, and the four statements of `Sworn/Wires` are the case with
  no shared factor. A preparer writes the account of its run by a rule of the profile, and the claims hold for each rule whose rows follow from those for the single elements
  that were sent. They have content for a cheap rule alone. `joinedRun` meets this premise for each list of bundles (`JoinedRule`), and it is cheap only if the map from the name of a batch
  to its bundles is. For bundles that cover round 1, share no element and have independent factors, it is the account of section 2 of proofs/frazil-robust.md,
  in the second form and with a pair of weights
  for each row. It has at most 25,363 folded products among up to 25 holders, under `8^5`, so a profile may fold it in five levels (`JoinedAdmitted`). A rule with no row meets the premise
  too, so the claims of this file say nothing on what an account proves. `JoinedRunRows` and `JoinedCleared` do, for `joinedRun` alone.
* *The making of a nonce shows `e_u`,* as in `Parties` and `Chain/Shown`. So the points of `C⁺` on `û` may read `e_u`, as those of proofs/frazil-robust.md do,
  also in (D2) after a Mask. The layout
  still fixes the slot of an attempt (`placed`), as in `Run/Game`. The second gift of `Chain/Shown` is not given: a run reads all attempts of its batch, and the move `pass` does
  nothing (`uncutHost`). The simulator answers this move itself (`unpassed`). This gift is the one by which requests name their counts (`Chain/Game`). Here the name of a batch fixes its
  attempts, as in `Run/Game` and `Both/Game`, and all batches of the witnesses have 36. The game on batches is free of this limit, by reading.
* *A holder refuses a summary over the caps* on rows, inputs and levels. This is less for the adversary than in `Both/Game`, whose holders cap rows alone. The
  protocol of proofs/frazil-robust.md caps rows,
  positions and bytes, and inputs and levels stand for positions of masks. The line of `Sworn/Game` on no cap on levels falls.

A pass on a false `e_u` or on another set `K` counts as a win. The short path is `host`, `proving`, `unsworn` and `price`. The code is that of `Both/Game` but for `Knit`, `Ok`, `withKnown`,
`points`, `stated`, `proving`, `answering`, `placed`, `moving`, `inside`, `followed`, `unsworn` and the steps of `Joined/Forms` in place of those for plain statements.

**What stands.** All other lists of `Both/Game`, `Sworn/Game` and `Run/Game` stand, but for the lines of `Both/Game` on products that are not joined. Batches, key generation, the
streams of hidden sets and digests of views stay ideal. A preparer gives the account of its run at any time after its start, on all that it has sent so far, and goes on. These cases are
still not covered.
* *The premises put no room for the account of a run under the caps.* A party proves an `Allowed` statement alone, so at caps that do not hold this account the claims speak of no
  honest account of a run. Four levels refuse `joinedRun` with a row from two slots on and three levels from one slot on, and the premises hold at two. `JoinedAdmitted` names caps that
  hold it, and the witnesses meet them at `2^16` rows, 9 inputs and 5 levels.
* *Parties send single elements,* where proofs/frazil-robust.md sends one element for a bundle (`Joined/Run`, and Lemma 1 (b) of proofs/tables-forms-steps.md).
  A batch has one name for its run, by definition, and the check has the second form of proofs/frazil-robust.md.
* *Step 4 is assumed in part,* by Lemma A (b). A holder refuses each summary until the points of `C⁺` on the key and the known streams of words are named, and one that lists a run
  whose values do not yet stand. The ring modulo `2^22`, the holder's test on powers of two, and pieces in other slots or at other offsets are not modelled.
* *The account of specs/frazil-robust.md* weighs the rows of round 1 by `ω_g ζ^i` and divides by `1 + ζ^256`. It joins the products of round 1 alone, and lists those of levels and, with
  no fold, those of the inner forms one by one. It is not covered. Such a list alone would fit a rule of this game, which is not written. By hand it has about 11,000 products on one
  slot and passes `8^5` from three or four slots on, where five levels would refuse it.
* *The final test* reads the result, the public record and the vault, and calls `H` alone.

**Where the terms have content.** Running time is not counted, and the paragraphs of this name in those files bind all terms here. There are four further free searches. A rule may decide
any property of a record, whose replies the coordinator picks, by the shape of its statement, and holders and `unsworn` run it. `joinedRun` itself does so for a property of the name of a
batch, if its bundles read one. The other factors of a row at numbers with no shared factor are read by the digest of a summary alone, so two calls decide whether a property holds at some
number. Shared factors in a ring with no row are tested for neither degree nor number, and the digest alone reads them, so two calls decide whether a property holds on some hand. Named
points, such as those on masks of sketches, are rules on all disputes, which the hand of a holder evaluates. So the terms have content only under these conditions. The rule `account` and
its bundles are cheap. Summaries, rows, parts, records and replies are finite data in one form, free wires are programs with counted reads, named points are of small counted work, and
streams are drawn as they are read. The statements of the rule and of the adversary have other factors of zero at numbers with no shared factor, and shared factors of degree one and of
capped number also in a ring with no row, as those of `joinedRun` have. This class is not written, so the bounds bind no adversary.

**The work of `unsworn`,** as a remark by hand. Joining cuts levels and bytes, and not the `256 · 2,816` terms for each attempt, from which holders and `unsworn` form the other factors. For
one answer on 36 attempts beside 8 corrupt holders, `besideKey` as it is written takes about `2^45` products. With one table of the left vector the work stays at about the `2^36` of `Both/Game`. A
corrupt summary at `2^16` rows and five levels may have up to `2^31` factors in use, and no cap binds factors beside no row. The digest reads the statement written out by places. With folds
the honest summary on 36 attempts then has about `2^34` coefficients in one form, where proofs/frazil-robust.md hashes a short summary. An adversary of that
file enters the class through this expansion alone.

**Not claimed.** `Joined/Blame` has blame and progress against these holders, and `Joined/Whole` has the game on batches.
`JoinedCleared` and `JoinedVerdict` are claims on values. `JoinedCleared` reads one whole view whose
replies an honest coordinator has formed. A false reply, split views, a fail by root or list and a stop at a node are outside it. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (bits)
open RobustTools (Checks Accounting holding only veil)
open Adaptive.Records (Scheme)
open Groups (Act Act.Ans)
namespace Firm
variable {p : Profile} (X : Firm p)
namespace Course
variable {X} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
/-- One call of `Chain/Shown` with no attempt left out. The record of such attempts starts empty and is dropped, so the move `pass` does nothing. -/
def uncutHost (U : Sets p.Party p.f) (N : ℕ) (key : Key) (x : Y.Calls C) (s : X.State × Y.Track × Prop) : Y.Over C (Oracle X) Oracle.Val (x.Reply × X.State × Y.Track × Prop) :=
  (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1)) <$> shownHost U N key x (s.1, s.2.1, s.2.2, fun _ => none)
/-- The move `pass` is answered at once, and all other calls are passed on. -/
def unpassed : (x : Y.Calls C) → Y.Player C x.Reply
  | .inr (.inl (.pass ..)) => pure ()
  | x => call (R := Calls.Reply) x
end Course
/-- The data of accounts and of the run, with the rule by which a party writes the account of its run on a batch from its record. -/
structure Knit extends X.Joint where account : Name → p.Party → toJoint.Record → toJoint.Grouping
namespace Knit
open Joint (Matter Board flat Allowed Follows hand wider onRun sourcesOf)
variable {X} (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party)
/-- The premises of `Both/Wires`, and each account of a run follows from the rows for the single elements that were sent. -/
structure Ok : Prop extends J.toJoint.Ok C where follows : ∀ b j r, Follows C (J.account b j r) (onRun b j r)
abbrev Statement (J : X.Knit) := J.Grouping

/-! ## Oracles and moves -/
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
abbrev Over (Q : Type) (A : Q → Type) := Prog ((Q ⊕ J.Y.Γ.Call p.N) ⊕ Act (J.accounting C)) (Two (Two A (Scheme.Call.Reply J.Y.Γ p.N)) Act.Ans)
/-- What the adversary has named for accounts, and the accounts that were given. -/
structure Oath where
  fixed : Option (X.Side × J.Streams C) := none
  proved : p.Party → J.Matter → Option (Option ((J.accounting C).Talk × Option J.Y.Γ.Sig)) := fun _ _ => none
/-- The moves: those of `Chain/Shown`, and the deeds of `Sworn/Game`. -/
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

/-! ## What parties and simulator share -/
variable {J C} (U : Sets p.Party p.f)
/-- The hand `h` of holder `l` with the known parts of the masks of `j` under `st`. -/
def withKnown (k : J.Streams C) (j : p.Party) (st : J.Y.Dg) (S : J.Statement) (l : p.Party) (h : (c : Ring) → J.WireOf c → J.Y.carrier c) :
    (J.accounting C).Hand := Accounting.masked (G := J.accountingOn C (holding p.f C)ᶜ) k.1 j st (flat C S) l fun c => (h c, 0)
/-- The points of `Δ`, of the further wires and of the known part of the veil, from the hidden streams `w` of masks. -/
def Summary.points (s : J.Summary C) (k : J.Streams C) (W : J.World C) (sm : J.Y.Sm) (w : (J.accounting C).Masks) (g : p.Party) (c : Ring) : J.Y.carrier c :=
  let none' : J.Statement := fun _ => ⟨[], [], 0, [], []⟩
  Groups.delta (G := (J.accounting C).toChecks) s.claim s.talk c
      (Accounting.masked w s.prover s.st (flat C s.claim) g (withKnown k s.prover s.st s.claim g (hand U W g)) c) +
    ((s.more c).map fun x => x.1 * (Accounting.masked w x.2.1 x.2.2.1 (flat C none') g (withKnown k x.2.1 x.2.2.1 none' g 0) c).2 x.2.2.2).sum +
    (J.Y.points c).fill (J.Y.base c) U.1 ((s.free c).1 W) (s.free c).2 g +
    veil (J.Y.points c) (J.Y.base c) s.prover (only (holding p.f C)ᶜ (k.2 s.prover sm c)) g
/-- How the deeds reach the oracles and the wires. `told` tests whether a party has sent the values of a claim, and `chain` calls the oracles of the run. -/
structure Ports (J : X.Knit) (C : Finset p.Party) (Q : Type) (A : Q → Type) where
  (early : (z : X.Early) → Prog Q A z.Val) (late : (z : X.Late) → Prog Q A z.Val) (extra : (z : J.Extra C) → Prog Q A z.Val)
  (world : X.Sources → List Name → X.Side → Prog Q A (J.World C)) (told : p.Party → X.Fore ⊕ X.Aft → Prog Q A Prop)
  (holds : p.Party → Name → p.Party → Prog Q A Prop) (chain : (z : J.R.Extra C) → Prog Q A (Option z.Val))
section Steps
variable {Q : Type} {A : Q → Type} (E : Ports J C Q A) (B : J.Board) (O : J.Oath C)
def port {α : Type} (x : Prog Q A α) : J.Over C Q A α := lift (lift x)
def service (x : J.Y.Γ.Call p.N) : J.Over C Q A x.Reply := lift (own (V := Scheme.Call.Reply J.Y.Γ p.N) x)
def act (x : Act (J.accounting C)) : J.Over C Q A x.Ans := own (V := Act.Ans) x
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
  | .inl c => do if ← E.told j c then (fun S => some fun r => Groups.lone (wider S r)) <$> Ledger.statement E.early E.late B.front j c else pure none
  | .inr y => pure (if B.records j y.1 = some y.2 then some (J.account y.1 j y.2) else none)
/-- Steps 1 to 3. A party sends one message for a matter, and the same again if it is asked again. -/
def proving (j : p.Party) (c : J.Matter) : J.Over C Q A (Option ((J.accounting C).Talk × Option J.Y.Γ.Sig) × J.Oath C) :=
  O.fixed.elim (pure (none, O)) fun k => (O.proved j c).elim (if j ∈ C ∨ B.known = none then pure (none, O) else do
    let S ← port (stated E B j c)
    (S.filter fun S => decide (Allowed C S)).elim (pure (none, O)) fun S => do
      let src := sourcesOf c; let W ← port (E.world src.1 src.2 k.1); let st : J.Y.Dg ← port (E.extra (.inl (.name j c)))
      let t : Option (J.accounting C).Talk ← act (.prove j st S fun l => withKnown k.2 j st S l (hand U W l))
      let r ← t.elim (pure none) fun t => do
        let sm : J.Y.Sm ← port (E.extra (.inl (.summary ⟨j, src.1, src.2, st, S, t, fun _ => [], fun _ => (0, 0)⟩)))
        (fun σ : Option J.Y.Γ.Sig => some (t, σ)) <$> service (.sign j (J.Y.code (.summary j sm)))
      pure (r, { O with proved := update O.proved j (update (O.proved j) c (some r)) })) fun r => pure (r, O)
/-- Step 4. A holder refuses a summary over the caps. -/
def answering (l : p.Party) (s : J.Summary C) (σ : J.Y.Γ.Sig) : J.Over C Q A (Option ((c : Ring) → J.Y.carrier c)) := O.fixed.elim (pure none) fun k =>
  if l ∉ C ∧ B.Stands s.sources s.runs ∧ Allowed C s.claim ∧ s.talk.length = Checks.depth (G := (J.accounting C).toChecks) (flat C s.claim) + 2 then do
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
/-- The layout fixes the slot of an attempt. -/
def placed (J : X.Knit) (y : Option Item) (m : Named X.R) : Named X.R := match y with | some (.attempt a) => { m with slot := J.R.slotOf a } | _ => m
/-- A move of `Chain/Shown` by the code `play`. The moves for ideal tools are gone, and named points of residues are residues. It also gives the records. -/
def moving {σ : Type} (play : (x : X.Move ⊕ J.R.Turn C) → Prog Q A (Course.Calls.Reply (.inr x) × σ)) (s : σ) :
    (x : X.Move ⊕ J.R.Turn C) → Prog Q A (Option (Course.Calls.Reply (.inr x)) × σ × (p.Party → Name → Option J.Record))
  | .inl (.name y m n) => (fun r => (some (), r.2, B.records)) <$> play (.inl (Ledger.trimmed (.name y (placed J y m) n)))
  | .inl x => if Ledger.Gone x then pure (none, s, B.records) else (fun r => (some r.1, r.2, B.records)) <$> play (.inl x)
  | .inr x => do let r ← play (.inr x); pure (some r.1, r.2, ← recorded E B x r.1)
end Steps

/-! ## The game -/
abbrev Code (J : X.Knit) (C : Finset p.Party) := Prog (J.Oracle C) Oracle.Val
def extra (z : J.Extra C) : J.Code C z.Val := own (V := Extra.Val) z
/-- The pads of all pairs under a label, from their keys. -/
def keyed (l : Label p) : J.Code C (Sym2 p.Party → l.Msg X.R) := do
  let k : Sym2 p.Party → X.R.K ← extra (.inr ())
  univ.toList.foldlM (fun g e => update g e <$> extra (.inl (.pad l e (k e)))) 0
/-- The code of `Chain/Shown`, with these pads. -/
def routed {α : Type} (x : J.R.Below C (Course.Oracle X) Course.Oracle.Val α) : J.Code C α := x.via fun
  | .inl (.inl (.inl (.inr (.pads l)))) => keyed l | .inl (.inl (.inr (.inl (.known l)))) => keyed l
  | z => call (R := Oracle.Val) (.inl z)
variable (w : (J.R.words C).Table) (t : (J.R.tallying C).Table) (Q : ℕ) (key : Key)
/-- One call of `Chain/Shown` with no attempt left out, on the hidden streams `w` of words and `t` of tallies. -/
def inside (x : J.R.Calls C) (s : J.Inside C) : J.Code C (x.Reply × J.Inside C) := (fun r => (r.1.1, r.1.2, r.2)) <$> routed ((Course.uncutHost U Q key x s.1).serve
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
    (Groups.real (fun r g e => lift (extra (.inl (.step r g e)))) k.1 k.2)
  (· ∨ s.1.2.2) <$> (test y s.1.1.2.1.toCore s.1.1.2.2).via fun z => lift (call (R := Oracle.Val) (.inl (.inl (.inl (.inl (.inl z))))))
/-- The game. -/
def whole (A : KeyShown → J.Player C (Bytes × Sig)) : Prog (J.Oracle C ⊕ J.Y.Γ.Call p.N) (Two Oracle.Val (Scheme.Call.Reply J.Y.Γ p.N)) Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  tested U Q key (A w) fun y W _ => forged key W.desk.book y

/-! ## The simulator -/
/-- The calls of the simulator: those of `Chain/Shown`, and oracles of its own. -/
abbrev Inner (J : X.Knit) (C : Finset p.Party) := J.R.Calls C ⊕ J.Extra C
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
/-- The adversary against `Chain/Shown`. It makes the keys for claims, refuses forgeries, answers accounts by the simulation of `Joined/Forms`, and leaves no attempt out. -/
def unsworn {α : Type} (A : J.Player C α) : J.R.Player C α := Prog.via Course.unpassed <| aside Extra.law do
  let b ← sample (J.Y.Γ.start p.N)
  let r ← ((A.serve (feigned U) (({}, ∅, False), {})).serve
      (Groups.ideal fun r g e => lift (own (V := Extra.Val) (.inl (.step r g e)))) .start).serve (σ := J.Y.Γ.Book p.N)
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
end Knit
end Firm
open Firm Firm.Knit

/-- **The joined account of a run meets the premise on the rule,** for all bundles, and so does the account of `Both/Wires`, with no shared factor. For
covering, independent bundles that share no element the first
is the account of proofs/frazil-robust.md in its second form. That either is cheap is no part of the claim. -/
def JoinedRule : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] (C : Finset p.Party) (ε : ℝ), X.Ok ε → J.Ok C →
  (∀ θ, Knit.Ok ⟨J, Joint.joinedRun θ⟩ C) ∧ Knit.Ok ⟨J, fun b j r c => Groups.lone (Joint.onRun b j r c)⟩ C
/-- **Joined accounts, signatures and pair keys show nothing more, also beside the run on messages and on its wires,** for each key, each law of `H` on single inputs and each final test on the
result, the public record and the vault. Each forger asks for at most `m` signatures, and `JoinedSigns` counts them apart from the other moves. The calls of these forgers to the
oracles are not counted. -/
def JoinedSim : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ) (ε : ℝ)
  (η : Bytes → PMF Out) (ν : Shares → PMF Pair) (key : Key) (α : Type) (A : J.Player C α) (test : X.Test α) (h h' m : ℕ), X.Fine C U.1 ε → J.Ok C → A.Calls h h' m →
  let G := tested U Q key A test; let E := J.oracles C η ν
  (J.Y.Γ.beside p.N False E).Pr G ≤ price E G ε h' m + (Env.random η : Firm.Hashing).Pr (do
    let r ← closed ν (Course.shownRan U Q key (unsworn U A)); pure ((← test r.1 r.2.1.2.1.toCore r.2.1.2.2) ∨ r.2.2.2.1)) ∧
  (unsworn U A).Calls h (h' + m) ((J.Y.most + 2) * m) ∧ ∀ j k, Law.Calls Sum.isRight (Scheme.forger G j k) m
/-- **Both steps in a row,** down to the game of `Parties`. -/
def JoinedStep : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ) (ε : ℝ)
  (η : Bytes → PMF Out) (ν : Shares → PMF Pair) (key : Key) (α : Type) (A : J.Player C α) (test : X.Test α) (h h' m : ℕ), X.Fine C U.1 ε → J.Ok C → A.Calls h h' m →
  let G := tested U Q key A test; let E := J.oracles C η ν; let n := (J.Y.most + 2) * m
  (J.Y.Γ.beside p.N False E).Pr G ≤ price E G ε h' m + J.R.price C (h' + m) n + (Env.random η : Firm.Hashing).Pr (do
    let r ← closed ν (played C U.1 Q key (Course.unshown U (unsworn U A))); test r.1 r.2.2.1.toCore r.2.2.2) ∧
  (Course.unshown U (unsworn U A)).Calls h (h' + m) n
/-- **A forger or a false pass in this game gives one in the game of `Chain/Shown`,** at the written adversary. -/
def JoinedReduces : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ) (ε : ℝ)
  (ν : Shares → PMF Pair) (A : KeyShown → J.Player C (Bytes × Sig)) (h h' m : ℕ), X.Fine C U.1 ε → J.Ok C → (∀ w, (A w).Calls h h' m) →
  let G := whole U Q A; let E := J.oracles C (fun _ => unif Out) ν
  (J.Y.Γ.beside p.N False E).Pr G ≤ price E G ε h' m + Pr (Course.shownGame U Q ν fun w => unsworn U (A w)) ∧
  (∀ w, (unsworn U (A w)).Calls h (h' + m) ((J.Y.most + 2) * m)) ∧ ∀ j k, Law.Calls Sum.isRight (Scheme.forger G j k) m
/-- **Signatures, counted apart from the other moves.** Each forger asks for at most `g` signatures if the adversary makes at most `g` moves `prove` or `sign`. No party enforces
a cap on `g`. The scheme is abstract, and the security targets of ML-DSA are set for up to `2^64` signatures under a key. -/
def JoinedSigns : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q g : ℕ),
  (∀ A : KeyShown → J.Player C (Bytes × Sig), (∀ w, (A w).Signs g) → ∀ j k, Law.Calls Sum.isRight (Scheme.forger (whole U Q A) j k) g) ∧
  ∀ (key : Key) (α : Type) (A : J.Player C α) (test : X.Test α), A.Signs g → ∀ j k, Law.Calls Sum.isRight (Scheme.forger (tested U Q key A test) j k) g
/-- **Unforgeability over ideal batches,** with accounts, signatures, pair keys and the run for `u` on messages, in numbers, with the noise from fitting chains.
The end term is key-only forgery with all of `t` given (`JoinedLattices`). Take one dispute a summary, `ε = 2^-256`, `2^256` residues, digests of 64 bytes,
up to 25 holders, `h = h' = 2^128` and `m = 2^120`. By `SwornNumbers` the terms in `ε` are under `2^-125` and the collisions of accounts under `2^-254`, and with the price of the run
these are under `2^-123` together. But the floor is `2^-94` at `2^65` attempts, the forger makes up to `2^136.8` calls of the hash, and the terms for signatures get no figure. By hand
the run has `2^-124.0` and the sum `2^-123.7`. At this count of calls the last term cannot be assumed under about `2^-91`, by the rate of guesses in `ChainNumbers`, so the bound is no smaller
than about `2^-90` beside 25 terms for signatures. At `m = 2^128` the run has `2^-120.8`, the terms in `ε` have `2^-121.2` and the calls are `2^144.8`, which is no part of the claim. -/
def JoinedNumbers : Prop := (∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (d : MoulinTables.Chains) (C : Finset p.Party)
    (U : Sets p.Party p.f) (Q : ℕ) (ε a : ℝ) (A : KeyShown → J.Player C (Bytes × Sig)) (h h' m : ℕ), X.Fine C U.1 ε → J.Ok C → ChainsFit d → p.dev = devs 17 d →
    Q ≤ 2 ^ 65 → (∀ w, (A w).Calls h h' m) →
    let G := whole U Q A; let E := J.oracles C (fun _ => unif Out) (drawn 17 d); let n := (J.Y.most + 2) * m
    (J.Y.Γ.beside p.N False E).Pr G ≤ price E G ε h' m + J.R.price C (h' + m) n + factors p.N * ((3 * (h' + m : ℕ) + 34 * n) * ε + floor Q (h + 1088 * n) (66 * n) +
      2 ^ (0.19 + a / 256) * max (endTerm C U.1 Q (reduce C U.1 Q (drawn 17 d) (roundings 17) fun w => Course.unshown U (unsworn U (A w))) (h + 1088 * n) (66 * n)) (bits a))) ∧
  ∀ (p : Profile) (X : Firm p) (R : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party), p.N ≤ 25 → 2 ^ 256 ≤ R.least → 2 ^ 512 ≤ Fintype.card R.Dg →
    R.price C (2 ^ 128 + 2 ^ 120) (3 * 2 ^ 120) + bits 125 + bits 254 ≤ bits 123
/-- **The bound ends in the lattice problems:** ML-DSA-65's MLWE and SelfTargetMSIS in the form with two calls, as in `ToLattices`, beside the EUF-CMA terms in the price. The forger calls the hash at most
`h + 36,992 (most + 2) m` times. At the counts in the remark of `JoinedNumbers` the last term cannot be assumed under about `2^-91`. -/
def JoinedLattices : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (d : MoulinTables.Chains) (C : Finset p.Party)
  (U : Sets p.Party p.f) (Q : ℕ) (ε a : ℝ) (A : KeyShown → J.Player C (Bytes × Sig)) (h h' m : ℕ), X.Fine C U.1 ε → J.Ok C → ChainsFit d → p.dev = devs 17 d →
  Q ≤ 2 ^ 65 → (∀ w, (A w).Calls h h' m) →
  let G := whole U Q A; let E := J.oracles C (fun _ => unif Out) (drawn 17 d); let n := (J.Y.most + 2) * m
  let B := forger C U.1 Q (reduce C U.1 Q (drawn 17 d) (roundings 17) fun w => Course.unshown U (unsworn U (A w)))
  (J.Y.Γ.beside p.N False E).Pr G ≤ price E G ε h' m + J.R.price C (h' + m) n + factors p.N * ((3 * (h' + m : ℕ) + 34 * n) * ε + floor Q (h + 1088 * n) (66 * n) +
    2 ^ (0.19 + a / 256) * max (latticeTerm B (h + 1088 * n) (66 * n)) (bits a)) ∧ ∀ k, Law.Calls (fun _ => true) (B k) (h + 36992 * n)

end RobustTables
