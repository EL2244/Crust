import RobustTables.Statement.Whole.Wires

/-! # Robust Frazil with batches, the run, accounts, signatures and pair keys on messages: the game and the claims

Batches, roots, the run for `u`, Commit, audits, signing, disputes, accounts after the lock, signatures for claims and pads after the message under pair keys are messages. The moves are
those of `Chain/Game` and the deeds of `Both/Game`. The claims are on secrecy alone. A short path reads `hand` in `Whole/Wires`, and then `answering`, `trueWorld`, `falsePorts` and `WholeStep`.

**What stands from below.** All lists of `Chain/Game`, `Chain/Translator` and `Both/Game` stand, *Less for the adversary* among them, but for these lines: batches, accounts, signatures and
pair keys are not ideal, a pass on a false `e_u` is no win, points on `û` read `e_u`, no rule gives a run one name, pieces of the streams of a batch program have a wire in other slots, and
the points of items come from streams and descriptions. The main limits that stand are these. Slots follow the index alone, and calls on the name of a run are refused until a first
party is ready. The honest account of a run is not the joined one of proofs/frazil-robust.md, and is given within the caps alone. It covers all indices of the
batch, also those with no nonce. With 128
indices it needs nine levels, where the joined one needs about five, and at six levels or fewer no preparer gives it. Step 4 reads a global record. It is
refused until the points of the key, the known streams and the values of each listed run are named,
where a holder of that file answers from summary, profile and store alone. Work is not counted, and some draws have no sampler.

In proofs/frazil-robust.md one key of a pair gives its pads in batches and, through the layer key, after the message, and it opens by (D3) or by the key dispute
of a dead batch. Here the two are
drawn apart, and the second way has no move and no price.

**More for the adversary.** A summary may list any name with any request that fits and any replies, also before the batch is ready, and any rule with any element as its slot.

**What stays ideal.** A dealer makes the key. Streams of hidden sets are uniform, with no PRF. The hidden piece of `r`, noise keys, term keys, masks of sketches, pair keys and the masks of
the run are drawn, and the points of `C⁺` on these keys and masks are named. Digests of views and chain values after the message are their inputs. The keys for covers and the pads inside a
batch are those of the engine. The terms of Theorem 3 for layouts have no price.

**Still assumed.** No honest party gives an account after a Join that fails or on a dead batch, and none signs under the tags *value*, *claim*, *point* or *ready*. These steps are taken to
show nothing. A summary reads the sources and masks of the program of a batch. The masks of levels and `x₀` of its check, the words and blinds of its tallies and the pieces of keys for
covers have no wire, and no free wire reads them. Noise keys, term keys, pair keys and masks of sketches have no pieces here, and only the free wire reaches the pieces of `r`, so step 4 on
their streams in other slots or at other offsets is assumed too. In a batch that folds with kits, proofs/frazil-robust.md reads the wires modulo powers of two
in the ring modulo `2^22` alone, but for the
nonce from *ready* on. The game reads them modulo `2^17`. Step 4 on all these, the factor `2^(R - m)` and the holder's test on it rest on Lemma A (b) with `Scaled`.

**Departures.** A summary lists at most `many` batches. The claims hold for each `many`, an honest row of (D2) lists up to 33, and no claim says that honest accounts are given. The digest `st`
does not hash descriptions. An honest party sends one message for a matter, so secrecy does not read them, and soundness would. The protocol of
proofs/frazil-robust.md admits only rules that the profile lists. The
forger against signatures also draws the streams of batches.

**Where the terms have content.** Summaries, parts, records, replies, free wires, seeded rules, named points and the test of degree read functions. One lookup of an oracle on a part decides whether two functions are
equal, also for an adversary that forms no summary. Honest holders and `unsworn` evaluate a seeded rule, and the answers give its value back, so a short rule that searches for the key
is run for the adversary. Named points, such as those on masks of sketches, are rules on all disputes, which the hand of a holder evaluates in the same way. All terms have content only for
adversaries whose summaries (with rows, free wires and seeded rules), parts, records and replies are finite data in one form, whose seeded rules, free wires and named points are of small
counted work, and whose streams are drawn as they are read. This class is not written, and the game and the forgers draw whole tables.

**The work of `unsworn`,** as a remark by hand, for 25 holders beside 8. The figure of `Both/Game` for an answer does not stand. Each point of an item, and each seeded rule, is evaluated on up
to 735,471 sets for each of 8 holders, which is about `2^44` products for the account of a run on 128 attempts. Each listed batch makes a read of the pieces under its name, which costs
the translator a batch on values, about `2^36` steps. At `g = 2^120` and 33 listed batches these sum to about `2^164` products and `2^161` steps. -/
noncomputable section
namespace RobustTables.Whole
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open MoulinCores (bits)
open RobustTools (Checks Accounting holding only veil)
open Adaptive.Records (Scheme)
open Firm Batch
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} (E : RobustTools.Extra (F.setting C C')) (J : Y.firm.Joint)
  [Fintype F.R.Slot] [Fintype F.R.R₁]

/-! ## Oracles and moves -/
/-- A summary. -/
structure Summary (C : Finset p.Party) where
  (prover : p.Party) (sources : Sources Y) (st : J.Y.Dg) (claim : Statement J) (talk : (accounting J C).Talk)
  more : (c : Ring) → List (J.Y.carrier c × p.Party × J.Y.Dg × RobustTools.Mask)
  free : (c : Ring) → (World J C → J.Y.carrier c) × (p.Party → J.Y.carrier c)
/-- The digest of a statement, a step of its chain, the digest of a summary, the digest of a pair and a dispute, and a pad under a pair key. -/
inductive More (C : Finset p.Party)
  | name (j : p.Party) (c : J.Matter) | step (r : ℕ) (g : J.Y.Dg) (e : (accounting J C).Part) | summary (s : Summary J C)
  | sketch (e : Sym2 p.Party) (d : Y.firm.Dispute) | pad (l : Label p) (e : Sym2 p.Party) (k : F.R.K)
variable {J} in
abbrev More.Val : More J C → Type
  | name .. | sketch .. => J.Y.Dg | step .. => J.Y.Dg × (accounting J C).Coins | summary _ => J.Y.Sm | pad l .. => l.Msg F.R
/-- These oracles, and the pair keys. -/
abbrev Added (C : Finset p.Party) := More J C ⊕ Unit
variable {J} in
abbrev Added.Val : Added J C → Type := Two More.Val fun _ => Sym2 p.Party → F.R.K
variable {J} in
def Added.law : (z : Added J C) → PMF z.Val
  | .inl (.name ..) | .inl (.step ..) | .inl (.summary _) | .inl (.sketch ..) | .inl (.pad (.commit _) ..) | .inl (.pad (.list _) ..)
  | .inl (.pad (.step _) ..) | .inr _ => unif _
/-- All oracles: the hashes of batches, those of the holders with `H`, those of the run, and those of accounts. -/
abbrev Oracle := ((((F.setting C C').Hash ⊕ E.Hash) ⊕ Inner Y) ⊕ J.R.Extra C) ⊕ Added J C
variable {E J} in
abbrev Oracle.Val : Oracle E J → Type :=
  Two (Two (Two (Two (Setting.Hash.Ans (F.setting C C')) fun _ => F.Dg) Inner.Val) Course.Extra.Val) Added.Val
def oracles (ν : Shares → PMF Pair) : Env (Oracle E J) Oracle.Val := Env.random fun
  | .inl (.inl (.inl (.inl z))) => Setting.Hash.law _ z | .inl (.inl (.inl (.inr _))) => unif F.Dg | .inl (.inl (.inr z)) => z.law ν
  | .inl (.inr z) => z.law | .inr z => z.law
/-- Code over calls `Q`, the service for signatures and the steps of accounts. -/
abbrev Over (C : Finset p.Party) (Q : Type) (A : Q → Type) :=
  Prog ((Q ⊕ J.Y.Γ.Call p.N) ⊕ (accounting J C).Act) (Two (Two A (Scheme.Call.Reply J.Y.Γ p.N)) Accounting.Act.Ans)
/-- The known streams of masks and of veils. -/
abbrev Streams (C : Finset p.Party) := (accounting J C).Masks × (accounting J C).veils.Table
/-- What the adversary has named for accounts, and the accounts that were given. -/
structure Oath (C : Finset p.Party) where
  fixed : Option (Y.firm.Side × Streams J C) := none
  proved : p.Party → J.Matter → Option (Option ((accounting J C).Talk × Option J.Y.Γ.Sig)) := fun _ _ => none
/-- The moves: those of `Chain/Game`, and the deeds of `Both/Game`. -/
inductive Deed
  | move (x : Chain.Act E J.R) | ask (z : More J C) | pairs | keys | secret (j : p.Party) | fix (side : Y.firm.Side) (known : Streams J C)
  | prove (j : p.Party) (c : J.Matter) | answer (l : p.Party) (s : Summary J C) (σ : J.Y.Γ.Sig)
  | sign (j l : p.Party) (d : Y.firm.Dispute) (mine : Y.firm.Opens) (ψ : p.Party → Y.firm.Both)
  | point (g j l : p.Party) (d : Y.firm.Dispute) (ψ ψ' : Y.firm.Both) (σ σ' : J.Y.Γ.Sig)
variable {E J} in
abbrev Deed.Reply : Deed E J → Type
  | move x => Option x.Reply | ask z => z.Val | pairs => Sym2 p.Party → F.R.K | keys => p.Party → J.Y.Γ.PK | secret _ => Option J.Y.Γ.SK
  | fix .. => Unit | prove .. => Option ((accounting J C).Talk × Option J.Y.Γ.Sig) | answer .. => Option ((c : Ring) → J.Y.carrier c)
  | sign .. => Option J.Y.Γ.Sig | point .. => Option (F.R.K × Y.firm.Both)
abbrev Player := Prog (Bytes ⊕ Deed E J) (Two (fun _ => Out) Deed.Reply)

/-! ## The public record -/
/-- What moves and answers show: the named points of the key, the known streams, the runs of batches with the strings that each party has taken, the description that it keeps of each
batch, what is named for the runs for `u`, and what each party keeps of these runs. -/
structure Log where
  (dealt : Option (Named F.R) := none) (fixed : Option ((F.setting C C').Table × Beside Y) := none)
  salts : p.Party → ℕ := 0
  runs : p.Party → ℕ → Option (Told F) := fun _ _ => none
  kept : p.Party → Name → Option (Told F) := fun _ _ => none
  (known : Option J.R.Known := none) (offers : Name → Option J.R.Offer := fun _ => none)
  records : p.Party → Name → Option J.Record := fun _ _ => none
variable {E J} (X : Rules F C C')
/-- The record after a move and its answer, but for what each party keeps of its runs for `u`. -/
def Log.after (L : Log (C := C) (C' := C') J) : (x : Chain.Act E J.R) → x.Reply → Log (C := C) (C' := C') J
  | .batch (.key named), some k => { L with dealt := some (L.dealt.getD (named (some k))) }
  | .batch (.fix k _ beside), _ => { L with fixed := some (L.fixed.getD (k, beside)) }
  | .batch (.draw j), .salt (some _) => { L with salts := update L.salts j (L.salts j + 1) }
  | .batch (.start j t), .started rid _ => { L with runs := update L.runs j (update (L.runs j) (L.salts j) ((X.request t).map (⟨rid, ·, []⟩))) }
  | .batch (.post j n (.reply e)), (.round .., _) | .batch (.post j n (.reply e)), (.commit _, _) =>
    { L with runs := update L.runs j (update (L.runs j) n ((L.runs j n).map fun d => { d with replies := d.replies ++ [e] })) }
  | .batch (.collect j n), r => if r then (L.runs j n).elim L fun d => { L with kept := update L.kept j (update (L.kept j) (Y.lot d.rid d.order.crew) (some d)) } else L
  | .run (.fix k), _ => { L with known := some (L.known.getD k) }
  | .run (.offer b o), _ => if L.known ≠ none ∧ L.offers b = none ∧ ∃ j, L.kept j b ≠ none then { L with offers := update L.offers b (some o) } else L
  | _, _ => L
/-- The statement on a run reads the mask `r` only at attempts that the request of `j` has made. -/
def Log.Reads (L : Log (C := C) (C' := C') J) (j : p.Party) (c : J.Matter) (a : Name) : Prop :=
  c.isLeft ∨ ∃ d ∈ L.kept j (Y.batch (.attempt a)), d.order.Makes Y d.rid (.attempt a)
/-- What the statement of `j` on a matter reads: the batches of its items, as `j` keeps them, and the replies of its runs. -/
def Log.sources (L : Log (C := C) (C' := C') J) (j : p.Party) (c : J.Matter) : Sources Y := let src := Joint.sourcesOf c
  { batches := ((src.1.items.map Y.batch).dedup).filterMap (L.kept j), disputes := src.1.disputes, runs := src.2
    attempts := src.1.items.filterMap fun
      | .attempt a => if L.Reads j c a then some (a, ((L.records j (Y.batch (.attempt a))).map (·.now.first.1 a)).getD 0) else none
      | _ => none }
/-- The key and the known streams are named, the requests fit, the lists are within their caps, and the values of the runs stand. -/
def Log.Stands (L : Log (C := C) (C' := C') J) (many : ℕ) (src : Sources Y) : Prop := L.dealt ≠ none ∧ L.fixed ≠ none ∧ L.known ≠ none ∧
  (∀ d ∈ src.batches, d.order.Fits) ∧ src.batches.length ≤ many ∧ src.disputes.length ≤ J.Y.most ∧ ∀ b ∈ src.runs, L.offers b ≠ none
/-- The slot of a kit follows from its index in the description that the party keeps. -/
def Log.slots (L : Log (C := C) (C' := C') J) (j : p.Party) : Y.firm.Front := { names := fun
  | some (.kit κ) => (L.kept j (Y.batch (.kit κ))).map fun d => { slot := if h : ∃ a, κ = Y.name d.rid d.order.crew a then F.kitSlot h.choose else default }
  | _ => none }

/-! ## What parties and simulator share -/
/-- The statement is valid, of degree two and within the caps. -/
def Admitted (C : Finset p.Party) (S : Statement J) : Prop := let G := (accounting J C).toChecks
  Checks.Valid (G := G) S ∧ Checks.Straight (G := G) S ∧ Checks.depth (G := G) S ≤ J.Y.deep ∧ ∀ c, (S c).inner.length ≤ J.Y.wide
/-- The hand `h` of holder `l` with the known parts of the masks of `j` under `st`. -/
def withKnown (k : Streams J C) (j : p.Party) (st : J.Y.Dg) (S : Statement J) (l : p.Party) (h : (c : Ring) → WireOf J c → J.Y.carrier c) :
    (accounting J C).Hand := Accounting.masked (G := accountingOn J C (holding p.f C)ᶜ) k.1 j st S l fun c => (h c, 0)
/-- The points of `Δ`, of the further wires and of the known part of the veil, from the hidden streams `w` of masks. -/
def Summary.points (s : Summary J C) (k : Streams J C) (W : World J C) (sm : J.Y.Sm) (w : (accounting J C).Masks) (g : p.Party) (c : Ring) : J.Y.carrier c :=
  let none' : Statement J := fun _ => ⟨[], 0, [], []⟩
  Checks.delta (G := (accounting J C).toChecks) s.claim s.talk c
      (Accounting.masked w s.prover s.st s.claim g (withKnown k s.prover s.st s.claim g (hand X s.sources W g)) c) +
    ((s.more c).map fun x => x.1 * (Accounting.masked w x.2.1 x.2.2.1 none' g (withKnown k x.2.1 x.2.2.1 none' g 0) c).2 x.2.2.2).sum +
    (J.Y.points c).fill (J.Y.base c) C'.1 ((s.free c).1 W) (s.free c).2 g +
    veil (J.Y.points c) (J.Y.base c) s.prover (only (holding p.f C)ᶜ (k.2 s.prover sm c)) g
/-- How the deeds reach the oracles and the wires. -/
structure Ports (J : Y.firm.Joint) (C : Finset p.Party) (Q : Type) (A : Q → Type) where
  (early : (z : Y.firm.Early) → Prog Q A z.Val) (late : (z : Y.firm.Late) → Prog Q A z.Val) (extra : (z : Added J C) → Prog Q A z.Val)
  (world : Sources Y → Y.firm.Side → Prog Q A (World J C)) (told : p.Party → Y.firm.Fore ⊕ Y.firm.Aft → Prog Q A Prop)
  (holds : p.Party → Name → p.Party → Prog Q A Prop) (chain : (z : J.R.Extra C) → Prog Q A (Option z.Val))
section Steps
variable {Q : Type} {A : Q → Type} (many : ℕ) (P : Ports J C Q A) (L : Log (C := C) (C' := C') J) (O : Oath J C)
def port {α : Type} (x : Prog Q A α) : Over J C Q A α := lift (lift x)
def service (x : J.Y.Γ.Call p.N) : Over J C Q A x.Reply := lift (own (V := Scheme.Call.Reply J.Y.Γ p.N) x)
def act (x : (accounting J C).Act) : Over J C Q A x.Ans := own (V := Accounting.Act.Ans) x
/-- The records after a step of a run that was answered, as in `Both/Game`. -/
def recorded : (x : J.R.Turn C) → x.Reply → Prog Q A (p.Party → Name → Option J.Record) :=
  let put (j : p.Party) (b : Name) (r : J.Record) := update L.records j (update (L.records j) b (some r))
  fun
  | .start j b x, some m => (fun g : Option J.R.Dg => g.elim L.records fun g => put j b ⟨⟨g, g, []⟩, [(⟨g, g, []⟩, m)], none⟩) <$> P.chain (.inl (.name (b, x)))
  | .reply j b y, some r => (L.records j b).elim (pure L.records) fun t =>
      (fun a : Option (J.R.Dg × J.R.Coins) => a.elim L.records fun a =>
        let u : J.R.Sight := { t.now with last := a.1, said := t.now.said ++ [(y, a.2)] }
        put j b ⟨u, t.said ++ r.elim (fun m => [(u, m)]) fun _ => [], none⟩) <$> P.chain (.inl (.step (t.now.said.length + 1) t.now.last y))
  | .root j b _, some e => pure ((L.records j b).elim L.records fun t => put j b { t with entry := some (e.1 ()) })
  | _, _ => pure L.records
/-- The statement for a matter, if the party has sent its values. -/
def stated (j : p.Party) : J.Matter → Prog Q A (Option (Statement J))
  | .inl c => do if ← P.told j c then (some <| wider <| Joint.wider ·) <$> Ledger.statement P.early P.late (L.slots j) j c else pure none
  | .inr y => pure (if L.records j y.1 = some y.2 then some (wider (Joint.onRun y.1 j y.2)) else none)
/-- Steps 1 to 3. -/
def proving (j : p.Party) (c : J.Matter) : Over J C Q A (Option ((accounting J C).Talk × Option J.Y.Γ.Sig) × Oath J C) :=
  O.fixed.elim (pure (none, O)) fun k => (O.proved j c).elim (if j ∈ C ∨ ¬ L.Stands many (L.sources j c) then pure (none, O) else do
    let S ← port (stated P L j c)
    (S.filter fun S => decide (Admitted C S)).elim (pure (none, O)) fun S => do
      let src := L.sources j c; let W ← port (P.world src k.1); let st : J.Y.Dg ← port (P.extra (.inl (.name j c)))
      let t : Option (accounting J C).Talk ← act (.prove j st S fun l => withKnown k.2 j st S l (hand X src W l))
      let r ← t.elim (pure none) fun t => do
        let sm : J.Y.Sm ← port (P.extra (.inl (.summary ⟨j, src, st, S, t, fun _ => [], fun _ => (0, 0)⟩)))
        (fun σ : Option J.Y.Γ.Sig => some (t, σ)) <$> service (.sign j (J.Y.code (.summary j sm)))
      pure (r, { O with proved := update O.proved j (update (O.proved j) c (some r)) })) fun r => pure (r, O)
/-- Step 4. -/
def answering (l : p.Party) (s : Summary J C) (σ : J.Y.Γ.Sig) : Over J C Q A (Option ((c : Ring) → J.Y.carrier c)) := O.fixed.elim (pure none) fun k =>
  let G := (accounting J C).toChecks
  if l ∉ C ∧ L.Stands many s.sources ∧ Checks.Valid (G := G) s.claim ∧ Checks.Straight (G := G) s.claim ∧ s.talk.length = Checks.depth (G := G) s.claim + 2 then do
    let sm : J.Y.Sm ← port (P.extra (.inl (.summary s)))
    if ← service (.check s.prover (J.Y.code (.summary s.prover sm)) σ) then do
      let W ← port (P.world s.sources k.1)
      some <$> act (.answer s.prover sm l (s.points X k.2 W sm))
    else pure none
  else pure none
/-- An end signs the sketch that it has sent. -/
def signing (j l : p.Party) (d : Y.firm.Dispute) (mine : Y.firm.Opens) (ψ : p.Party → Y.firm.Both) : Over J C Q A (Option J.Y.Γ.Sig) := if j ∈ C then pure none else do
  if (← port (P.told j (.inr (.row d mine ψ)))) ∧ (← port (P.holds j d.view.list.coin l)) then do
    let D : J.Y.Dg ← port (P.extra (.inl (.sketch s(j, l) d))); service (.sign j (J.Y.code (.sketch j D (ψ l))))
  else pure none
/-- A holder sends its points of the pair key and of the mask on two valid signatures with different values. If `strict` holds, it refuses for an honest pair. -/
def pointing (strict : Prop) (g j l : p.Party) (d : Y.firm.Dispute) (ψ ψ' : Y.firm.Both) (σ σ' : J.Y.Γ.Sig) : Over J C Q A (Option (F.R.K × Y.firm.Both)) :=
  O.fixed.elim (pure none) fun k => if g ∉ C ∧ j ≠ l ∧ ψ ≠ ψ' then do
    let D : J.Y.Dg ← port (P.extra (.inl (.sketch s(j, l) d)))
    if (← service (.check j (J.Y.code (.sketch j D ψ)) σ)) ∧ (← service (.check l (J.Y.code (.sketch l D ψ')) σ')) ∧ (strict → Meets C s(j, l)) then
      (fun W => let h := Joint.hand C' W.rest g
        some (h .key (.pair s(j, l)), h .key (.mask d s(j, l) none), h .wide (.mask d s(j, l) none))) <$> port (P.world ⟨[], [], [d], []⟩ k.1)
    else pure none
  else pure none
/-- The deeds. -/
def deed (strict : Prop) : (x : Deed E J) → Over J C Q A (x.Reply × Oath J C)
  | .move _ => pure (none, O)
  | .ask z => (·, O) <$> port (P.extra (.inl z))
  | .pairs => (fun k : Sym2 p.Party → F.R.K => (fun e => if Meets C e then k e else 0, O)) <$> port (P.extra (.inr ()))
  | .keys => (·, O) <$> service .keys
  | .secret j => if j ∈ C then (fun k => (some k, O)) <$> service (.show j) else pure (none, O)
  | .fix side known => pure ((), { O with fixed := some (O.fixed.getD (side, known)) })
  | .prove j c => proving X many P L O j c
  | .answer l s σ => (·, O) <$> answering X many P L O l s σ
  | .sign j l d mine ψ => (·, O) <$> signing P j l d mine ψ
  | .point g j l d ψ ψ' σ σ' => (·, O) <$> pointing (C' := C') P O strict g j l d ψ ψ' σ σ'
/-- A move of `Chain/Game` by the code `play`. The moves for ideal tools are gone, and named points of the key modulo `P` are residues. It also gives the record. -/
def moving {σ : Type} (play : (x : Chain.Act E J.R) → Prog Q A (x.Reply × σ)) (s : σ) : (x : Chain.Act E J.R) → Prog Q A (Option x.Reply × σ × Log (C := C) (C' := C') J)
  | .told .. => pure (none, s, L)
  | .batch (.key named) => let named' (k : Option Public) := { named k with gram := fun i j => F.R.up (F.R.pr ((named k).gram i j)) }
    (fun r => (some r.1, r.2, L.after X (.batch (.key named') : Chain.Act E J.R) r.1)) <$> play (.batch (.key named'))
  | .batch (.move x) => if Ledger.Gone x then pure (none, s, L) else (fun r => (some r.1, r.2, L)) <$> play (.batch (.move x))
  | .batch x => (fun r => (some r.1, r.2, L.after X (.batch x) r.1)) <$> play (.batch x)
  | .run x => do let r ← play (.run x); pure (some r.1, r.2, { L.after X (.run x : Chain.Act E J.R) r.1 with records := ← recorded P L x r.1 })
/-- The part of a world that the record gives. -/
def named (src : Sources Y) (side : Y.firm.Side) : Y.firm.World :=
  { named := fun | none => L.dealt.getD {} | _ => {}, points := fun a => if a ∈ src.attempts.map (·.1) then ((L.fixed.map fun y : _ × Beside Y => y.2.2).getD 0) a else 0, side := side }
end Steps

/-! ## The game -/
abbrev Code (E : RobustTools.Extra (F.setting C C')) (J : Y.firm.Joint) := Prog (Oracle E J) Oracle.Val
def extra (z : Added J C) : Code E J z.Val := own (V := Added.Val) z
/-- The pads of all pairs under a label, from their keys. -/
def keyed (l : Label p) : Code E J (Sym2 p.Party → l.Msg F.R) := do
  let k : Sym2 p.Party → F.R.K ← extra (.inr ())
  univ.toList.foldlM (fun g e => update g e <$> extra (.inl (.pad l e (k e)))) 0
/-- A call of the holders, with these pads. -/
def routed : (z : Inner Y) → Code E J z.Val
  | .inl (.inl (.inl (.inr (.pads l)))) => keyed l | .inl (.inl (.inr (.inl (.known l)))) => keyed l
  | z => call (R := Oracle.Val) (.inl (.inl (.inr z)))
def holder {α : Type} (x : Y.firm.Whole α) : Code E J α := x.via fun z => routed (.inl z)
/-- The state of `Chain/Game`, of the tallies of the runs, and of the parties of batches. -/
abbrev Inside (E : RobustTools.Extra (F.setting C C')) (J : Y.firm.Joint) := (Chain.Hall J.R × (J.R.tallying C).commits.State × Unit) × E.Mem × E.Held
variable (N many : ℕ) (code : F.Dg → Bytes) (key : Key) (υ : F.Dg → Finset p.Party → F.Rounds) (w : (J.R.words C).Table) (t : (J.R.tallying C).Table)
/-- One move of `Chain/Game`, with the parties of batches and the true tools of the run. -/
def inside (x : Chain.Act E J.R) (s : Inside E J) : Code E J (x.Reply × Inside E J) :=
  let hash (z : (F.setting C C').Hash) : Code E J _ := call (R := Oracle.Val) (.inl (.inl (.inl (.inl z))))
  let A := Two (RobustTools.Extra.Call.Ans E) fun _ : p.Party × ℕ => Option (F.setting C C').Result
  (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$>
    ((Chain.act X N false ⟨fun c => lift (call c), fun j n => own (V := fun _ => Option (F.setting C C').Result) (j, n)⟩ code key υ x s.1.1).serve
      (fun | .inl z, s => (·, s) <$> call (R := Two (Two A Inner.Val) Course.Extra.Val) z | .inr z, s => Course.trueTools w t z s) s.1.2).serve (fun
      | .inl (.inl (.inl c)), e => RobustTools.Extra.front X.profile hash (fun z => call (R := Oracle.Val) (.inl (.inl (.inl (.inr z)))))
          (RobustTools.Extra.parties X.profile hash) False c e
      | .inl (.inl (.inr (j, n))), e => pure ((e.2.runs j n).map fun L => L.result (e.2.table L.req.prog) j, e)
      | .inl (.inr z), e => (·, e) <$> routed z
      | .inr z, e => (·, e) <$> call (R := Oracle.Val) (.inl (.inr z))) s.2
/-- The true values under the wires. -/
def trueWorld (s : Inside E J) (L : Log (C := C) (C' := C') J) (src : Sources Y) (side : Y.firm.Side) : Code E J (World J C) := do
  let o : Values F.R := values key {}
  let W : Y.firm.World := { named L src side with values := { s₁ := o.s₁, gram := o.gram }, pair := ← extra (.inr ()), key := some key }
  let (W, r) ← src.attempts.foldlM (fun (y : Y.firm.World × (Name → Sets p.Party p.f → Fin 256 → Short)) a => do
    let k ← holder (keysOf a.1); let h : Fin 256 → Short ← routed (.inr a.1)
    pure ({ y.1 with keys := update y.1.keys a.1 k }, update y.2 a.1 (update (((L.fixed.map fun y : _ × Beside Y => y.2.1).getD 0) a.1) C' h))) (W, 0)
  let W ← src.disputes.foldlM (fun (W : Y.firm.World) d => (fun m => { W with masks := update W.masks d m }) <$> holder (lift (masksOf d))) W
  let T := s.1.1.track
  pure { rest := (W, { under := ⟨0, key.2, 0⟩, known := T.known, offers := fun b => if b ∈ src.runs then T.offers b else none, words := w, tally := t })
         pieces := r, streams := fun n => (src.batches[n]?).elim (fun _ => (default, 0)) fun d => (s.2.2.table (d.order.program (X.layout d.order))).src d.rid }
/-- The ports of honest parties. -/
def truePorts (s : Inside E J) (L : Log (C := C) (C' := C') J) : Ports J C (Oracle E J) Oracle.Val where
  early z := holder (early z)
  late z := holder (lift (asked z))
  extra := extra
  world := trueWorld X key w t s L
  told j c := pure (j ∉ C ∧ c.elim (· ∈ s.1.1.said j) (· ∈ s.1.1.home.held.told j))
  holds j n l := pure (∃ a ∈ s.1.1.home.held.answered j n, (j, n) ∈ s.1.1.home.held.holds ∧ l ∈ a.1.view.list.signers.erase j)
  chain z := some <$> call (R := Oracle.Val) (.inl (.inr z))
/-- One call of the adversary. -/
def host : (x : Bytes ⊕ Deed E J) → Inside E J × Log (C := C) (C' := C') J × Oath J C →
    Over J C (Oracle E J) Oracle.Val (Two (fun _ => Out) Deed.Reply x × Inside E J × Log (C := C) (C' := C') J × Oath J C)
  | .inl z, s => (·, s) <$> port (routed (.inl (.inl (.inl (.inl z)))))
  | .inr (.move x), (s, L, O) => (fun r => (r.1, r.2.1, r.2.2, O)) <$> port (moving X (truePorts X key w t s L) L (fun x => inside X N code key υ w t x s) s x)
  | .inr x, (s, L, O) => (fun r => (r.1, s, L, r.2)) <$> deed X many (truePorts X key w t s L) L O False x
/-- Uniform hidden streams of batches. -/
def batchStreams {G : SeedEngine.Setting} [G.Chosen] (E : RobustTools.Extra G) : PMF (G.Table × E.Marks) := unif _
/-- The game. The adversary wins by a forgery, or if two parties pass a run with different sets. -/
def whole (A : KeyShown → Player E J (Bytes × Sig)) : Prog (Oracle E J ⊕ J.Y.Γ.Call p.N) (Two Oracle.Val (Scheme.Call.Reply J.Y.Γ p.N)) Prop := do
  let key ← sample (ideal Stock.key); let v ← sample (maskedKey key.2); let υ ← sample (unif (F.Dg → Finset p.Party → F.Rounds))
  let w ← sample (wordStreams (J.R.words C)); let t ← sample (tallyStreams (J.R.tallying C))
  let e ← sample (batchStreams E); let k ← sample (unif (Streams J C))
  let (y, s, _) ← ((A v).serve (host X N many code key υ w t)
    ((({}, .start _, ()), .start, ⟨e, none, 0, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ _ _ => none⟩), {}, {})).via
    (Accounting.real (fun r g e => lift (extra (.inl (.step r g e)))) k.1 k.2)
  (· ∨ s.1.1.split) <$> (forged key s.1.1.home.held.desk.book y).via fun z => lift (routed (.inl (.inl (.inl (.inl z)))))

/-! ## The simulator -/
abbrev Lower (E : RobustTools.Extra (F.setting C C')) (J : Y.firm.Joint) := (Bytes ⊕ Chain.Act E J.R) ⊕ Added J C
abbrev Lower.Val : Lower E J → Type := Two (Two (fun _ => Out) Chain.Act.Reply) Added.Val
def play (x : Chain.Act E J.R) : Prog (Lower E J) Lower.Val x.Reply := call (R := Lower.Val) (.inl (.inr x))
/-- A move of `Parties`, with an answer `no` for a refusal. -/
def asking (x : Y.firm.Move) (no : x.Reply) : Prog (Lower E J) Lower.Val x.Reply := (fun r : Option x.Reply => r.getD no) <$> play (.batch (.move x))
/-- It reads known streams, with the pieces `υ_U` under each listed batch, named points, and keys and masks with a corrupt end. All values, hidden masks and
hidden streams of runs are zero, and the known streams of batches and the known pieces of `r` also stand at `C⁺`. -/
def falsePorts (L : Log (C := C) (C' := C') J) : Ports J C (Lower E J) Lower.Val where
  early z := asking (.ask z) (Ahead.law (X := Y.firm) (fun _ => pure 0) (.inl z)).support_nonempty.some
  late z := asking (.late (.ask z)) (After.law (X := Y.firm) (.inl z)).support_nonempty.some
  extra
    | .inl (.pad l e k) => do
      let t : Sym2 p.Party → F.R.K ← own (V := Added.Val) (.inr ())
      if Meets C e ∧ k = t e then (fun π : Sym2 p.Party → l.Msg F.R => π e) <$> asking (.late (.ask (.known l))) 0 else own (V := Added.Val) (.inl (.pad l e k))
    | z => own (V := Added.Val) z
  world src side := do
    let t : Sym2 p.Party → F.R.K ← own (V := Added.Val) (.inr ())
    let W ← src.disputes.foldlM (fun (W : Y.firm.World) d => (fun r => { W with masks := update W.masks d r }) <$> asking (.late (.masks d)) 0)
      { named L src side with pair := fun e => if Meets C e then t e else 0 }
    let u ← src.batches.mapM fun d => (fun υ : Option F.Rounds =>
      withRounds (((L.fixed.map (·.1.src d.rid)).getD fun _ => (default, 0))) (υ.getD 0)) <$> play (.batch (.read d.rid d.order.crew))
    pure { rest := (W, { known := L.known, offers := fun b => if b ∈ src.runs then (L.offers b).map (·, 0) else none })
           pieces := fun a => if a ∈ src.attempts.map (·.1) then ((L.fixed.map fun y : _ × Beside Y => y.2.1).getD 0) a else 0, streams := fun n => u.getD n fun _ => (default, 0) }
  told j c := play (.told j c)
  holds j n l := asking (.late (.sign j n l)) False
  chain z := play (.run (.ask z))
/-- One call of the adversary, answered by the simulator. -/
def feigned : (x : Bytes ⊕ Deed E J) → Log (C := C) (C' := C') J × Oath J C →
    Over J C (Lower E J) Lower.Val (Two (fun _ => Out) Deed.Reply x × Log (C := C) (C' := C') J × Oath J C)
  | .inl z, s => (·, s) <$> port (call (R := Lower.Val) (.inl (.inl z)))
  | .inr (.move x), (L, O) => (fun r => (r.1, r.2.2, O)) <$> port (moving X (falsePorts L) L (fun x => (·, ()) <$> play x) () x)
  | .inr x, (L, O) => (fun r => (r.1, L, r.2)) <$> deed X many (falsePorts L) L O True x
/-- The adversary against `Chain/Game`. It makes the keys for claims, refuses forgeries, and answers accounts by the simulation of `RobustTools.Accounts`. -/
def unsworn {α : Type} (A : Player E J α) : Chain.Player E J.R α := aside Added.law do
  let b ← sample (J.Y.Γ.start p.N)
  let r ← ((A.serve (feigned X many) ({}, {})).serve
      (Accounting.ideal fun r g e => lift (own (V := Added.Val) (.inl (.step r g e)))) .start).serve (σ := J.Y.Γ.Book p.N)
    (fun | .inl z, b => (·, b) <$> call (R := Lower.Val) z | .inr x, b => Scheme.serve True x b) b
  pure r.1.1.1
def Deed.Tries : Deed E J → Bool | .move x => x.Tries | .ask _ => true | _ => false
/-- The counts of `Chain/Translator`, and at most `g` moves that ask for an account, an answer or a signature. -/
def Player.Calls {α : Type} (A : Player E J α) (h h' h'' m b a g : ℕ) : Prop :=
  Prog.Calls Sum.isLeft A h ∧ Prog.Calls (fun | .inr x => x.Tries | _ => false) A h' ∧ Prog.Calls (fun | .inr (.move (.batch (.hash _))) => true | _ => false) A h'' ∧
  Prog.Calls (fun | .inl _ | .inr (.move (.batch (.hash _))) => false | .inr x => !x.Tries) A m ∧
  Prog.Calls (fun | .inr (.move (.batch (.read ..))) | .inr (.move (.batch (.start ..))) | .inr (.move (.batch (.collect ..))) => true | _ => false) A b ∧
  Prog.Calls (fun | .inr (.move (.batch (.move (.audit ..)))) => true | _ => false) A a ∧
  Prog.Calls (fun | .inr (.prove ..) | .inr (.answer ..) | .inr (.sign ..) => true | _ => false) A g
/-- One term of EUF-CMA for each holder, guesses at pair keys, and collisions of digests of accounts. -/
def price (ν : Shares → PMF Pair) (ε : ℝ) (A : KeyShown → Player E J (Bytes × Sig)) (h' m : ℕ) : ℝ :=
  ∑ j, (J.Y.Γ.scheme Oracle.Val).euf (oracles E J ν) (Scheme.forger (whole X N many code A) j) + h' * ε +
    (h' + m) ^ 2 / Fintype.card J.Y.Dg + (h' + m) ^ 2 / Fintype.card J.Y.Sm
/-- The chance of a win. -/
def chance (ν : Shares → PMF Pair) (A : KeyShown → Player E J (Bytes × Sig)) : ℝ := (J.Y.Γ.beside p.N False (oracles E J ν)).Pr (whole X N many code A)
/-- A claim for all settings that meet the premises of `Chain` and of `Both`. -/
def Always (S : ∀ {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} (E : RobustTools.Extra (F.setting C C')) (J : Y.firm.Joint)
    [Fintype F.R.Slot] [Fintype F.R.R₁], Rules F C C' → (F.Dg → Bytes) → ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : RobustTools.Extra (F.setting C C')) (J : Y.firm.Joint)
    [Fintype F.R.Slot] [Fintype F.R.R₁] (X : Rules F C C') (code : F.Dg → Bytes) (N many : ℕ) (ε : ℝ), Chain.Tied E J.R X ε → J.Ok C → S E J X code N many ε

/-- **A description gives the outputs of a batch,** on values. Once a run has taken the strings of all rounds of its program, the outputs from the streams are those of its result, but for
addresses. The points of `û` are no part of this. That the descriptions which parties keep meet these premises, and that a point reads only streams of sets without its holder, is used in
the proof of `WholeStep` and is no claim. -/
def Described : Prop := Always fun {_ F _ C C'} _ _ _ _ X _ _ _ _ => ∀ (d : Told F) (L : (F.setting C C').Live) (t : (F.setting C C').Table) j,
  L.req.prog = d.order.program (X.layout d.order) → L.view.rid = d.rid → L.view.len = d.replies.length →
  (∀ r (h : r < d.replies.length), (X.read L.req.prog (r + 1) d.replies[r]).map (L.req.prog.keep (r + 1)) = some (L.view.seen.step (r + 1)).e) →
  L.req.prog.depth ≤ L.view.len → ∀ a y, owned (d.result X (t.src d.rid) j) a y = owned (L.result t j) a y
/-- **Accounts, signatures and pair keys add this price to the chance of a win,** also on descriptions over the streams of batches. Each forger asks for at most `g` signatures, where `g`
also counts answers, which sign nothing. So a term of EUF-CMA is read at more signatures than are made. `BothSigns` keeps these counts apart, and no claim does so here. -/
def WholeStep : Prop := Always fun E J _ _ X code N many ε => ∀ ν (A : KeyShown → Player E J (Bytes × Sig)) (h h' h'' m b a g : ℕ), (∀ w, (A w).Calls h h' h'' m b a g) →
  chance X N many code ν A ≤ price X N many code ν ε A h' m + Chain.onMessages X N code ν (fun w => unsworn X many (A w)) ∧
  (∀ w, (unsworn X many (A w)).Calls h (h' + m) h'' ((J.Y.most + 2) * m + many * g) (b + many * g) a) ∧
  ∀ j k, Law.Calls Sum.isRight (Scheme.forger (whole X N many code A) j k) g
/-- **Unforgeability in this game,** for a key from a dealer and the noise from fitting chains, down to key-only forgery with all of `t` given, and to ML-DSA-65's MLWE and
SelfTargetMSIS in the form with two calls. A summary reads up to `J.Y.most` disputes and `many` batches, and a batch has `F.most` indices. `ChainNumbers` applies where `h' + m ≤ 2^128`,
`m₁ ≤ 2^120` and `F.most (b + many g) ≤ 2^120`, which fails from `g = 2^108` on at `many = 33` and batches of 128. Each account or answer adds about `36,992 many (2 + 3 F.most)` calls of the forger, and no party caps
`g`. As a remark, take 25 holders, `ε = 2^-256`, digests of 64 bytes, salts and strings of 32, residue fields of `2^256` elements, `2^65` attempts, `many = 33`,
one dispute for a summary, batches of 128, `2^128` for `h`, `h'` and `h''`, `b = 2^113` and `2^120` for `m`, `a` and `g`. The terms for signatures
get no figure, and they are read at `2^120` signatures, where the targets of ML-DSA are set for `2^64`. The added terms are under
`2^-116`, the floor is `2^-94`, and the forger makes `2^148.8` calls. At this count the last term cannot be assumed under about `2^-80`, and the step to the published form of SelfTargetMSIS
would add about `2^-86.4`. At `g = 2^64` these are `2^138.3` calls and `2^-107.3`. So this claim does not give the figures that Theorem 3 of proofs/frazil-robust.md prints. -/
def OnWhole : Prop := Always fun {p F _ C C'} E J _ _ X code N many ε => ∀ (d : MoulinTables.Chains) (A : KeyShown → Player E J (Bytes × Sig)) (h h' h'' m b a g : ℕ) (x : ℝ),
  ChainsFit d → p.dev = devs 17 d → N ≤ 2 ^ 65 → (∀ w, (A w).Calls h h' h'' m b a g) →
  let m₁ := (J.Y.most + 2) * m + many * g; let n' := h' + m + (p.N + 1) * a; let n := 2 * m₁ + 3 * F.most * (b + many * g)
  let B := reduce C C'.1 N (drawn 17 d) (roundings 17) fun w => Course.unshown C' (Chain.translate X code (unsworn X many (A w)))
  let bound (last : ℝ) := price X N many code (drawn 17 d) ε A h' m + (h' + m : ℕ) * bits 256 + error X E h'' m₁ + J.R.price C n' n +
    factors p.N * ((3 * n' + 34 * n) * ε + floor N (h + 1088 * n) (66 * n) + 2 ^ (0.19 + x / 256) * max last (bits x))
  chance X N many code (drawn 17 d) A ≤ bound (endTerm C C'.1 N B (h + 1088 * n) (66 * n)) ∧
  chance X N many code (drawn 17 d) A ≤ bound (latticeTerm (forger C C'.1 N B) (h + 1088 * n) (66 * n)) ∧
  ∀ k, Law.Calls (fun _ => true) (forger C C'.1 N B k) (h + 36992 * n)

end RobustTables.Whole
