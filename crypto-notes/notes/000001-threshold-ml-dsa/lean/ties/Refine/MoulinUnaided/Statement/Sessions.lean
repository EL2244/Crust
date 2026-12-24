import Refine.MoulinUnaided.Statement.Stored
/-! # Batches, key generation and resharing of the code

src/batch.rs, src/keygen.rs, src/reshare.rs and src/reshare/join.rs compute the sessions of Batching and Making on any
incoming bytes, for any engine and programs that meet Boxes. Batches are claimed for the key set 0, and key
generation for the sets 0, 5 and 6, which share their parameters. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {E ε ω β T : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat}

/-! ## Parts of a session's state -/
def CoinsIs (c : coins.Coins) (C : Coins) : Prop := (∀ st ∈ C.st, bytes c.secret.val = C.hk ∧ bytes c.string.val = st) ∧
  bytes c.early.val = (C.key .early).getD [] ∧ bytes c.dither.val = (C.key .dither).getD [] ∧
  bytes c.check.val = (C.key .check).getD [] ∧ ∀ k, ∀ y ∈ C.key k, y.length = 64
/-- A reply to the fields fs that ch has read. -/
def Heard (ch : Chan) (fs : List Field) (L : channel.Landed) (l : Landed) : Prop := LandedIs L l ∧ l.Formed ch ∧ l.fields = fs
/-- The tosses from number a on, n of them, with this party's openings and the reply that lists the commitments. -/
def TossesIs (ch : Chan) (t : toss.Tosses) (a n : ℕ) (rnds : List Bytes) (listed : Option (Landed × ℕ)) : Prop :=
  t.first.val = a ∧ t.count.val = n ∧ owned t.openings.val = rnds ∧ (∀ y ∈ rnds, y.length = 64) ∧ ∀ x ∈ listed, ∃ src dst,
    x.1.fields[x.2]? = some (commitments n src dst) ∧ x.1.parties = ch.parties ∧ bytes t.listed.val = x.1.common.getD x.2 [] ∧
    t.listed.val.length = 128 * n * t.places.val ∧ List.range' t.start.val t.places.val = ch.parties.places src
def CheckIs (ch : Chan) (m : check.MacCheck) (k : Checking) (commits : Option Landed) : Prop :=
  titleOf m.open = ascii k.title ∧ (∀ n, m.open ≠ .Toss n) ∧ bytes m.opening.val = k.rnd.getD [] ∧ k.rnd.isSome = ch.party ∧
    (∀ y ∈ k.rnd, y.length = 64) ∧ ∃ s, Option.Rel (Heard ch [echo s [.bytes 81] .signers .signers]) m.commitments commits
def PointsIs (p : deal.Points) (x : Points) : Prop := Below P p.mod_p.val x.1 ∧ Below q p.mod_q.val x.2
def SealedIs (ch : Chan) (e : deal.Encapsulated) (mine : List (Bytes × Bytes)) : Prop :=
  bytes e.ciphertexts.val = mine.flatMap (·.1) ∧ bytes e.secrets.val = mine.flatMap (·.2) ∧
    mine.length = (ch.parties.keyed ch.place).length ∧ ∀ x ∈ mine, x.1.length = 1568 ∧ x.2.length = 32
/-- Preprocessing after call number k of the engine, or after its last test if k is 7. -/
def PrepIs {L} (B : Box I L En σ) (ch : Chan) (k : ℕ) (p : prep.Prep E) (s : Prep ε) : Prop :=
  p.layout = L ∧ TossesIs ch p.tosses 1 L.tosses.val s.rnds s.listed ∧ bytes p.next_seed.val = s.seed ∧
    Holding p.products.val s.products ∧ Option.Rel (Heard ch (En.fields .commit σ.signers.length)) p.first s.first ∧
    (2 ≤ k → s.listed ≠ none) ∧ (k ≠ 3 ∨ ¬ ch.party → s.products = []) ∧
    if ch.party then (if k = 0 then s.rnds = [] else s.rnds.length = L.tosses.val ∧ s.fresh.length = B.nf) ∧
      (k = 3 → s.products.length = B.np) ∧ (1 ≤ k ∧ k ≤ 6 → ∃ e x, p.engine = some e ∧ s.engine = some x ∧ B.Is k e x)
    else True
/-- The signers made the commitments to the tosses. -/
def Ours (s : Prep ε) : Prop := ∀ x ∈ s.listed, ∀ f ∈ x.1.fields[x.2]?, f.src = .signers
/-- Preprocessing that awaits the reply to round r of the final check. -/
def FinalIs {L} (B : Box I L En σ) (ch : Chan) (r : ℕ) (w : ω) (p : prep.Prep E) (s : Prep ε) (fs : List Field) : Prop :=
  r ≤ 4 ∧ PrepIs B ch ([4, 5, 5, 6, 7].getD r 0) p s ∧ Ours s ∧ (r = 0 → B.Weighed p.program w) ∧ (ch.party ∧ r = 2 → s.first ≠ none) ∧
    fs = Prep.checkFields En σ.signers.length r
/-- The program awaits n values. -/
def Pends (stage : T → program.Program → Result (core.result.Result Bool Abort × T × program.Program))
    (Keeps : T → program.Program → β → Prop) (next : List Fp → Steps β) (n : ℕ) (s : Option T) (p : program.Program) : Prop :=
  n ≤ 2 ^ 24 ∧ ∃ t ∈ s, ∀ (y : Slice U64) v, Holding y.val v → v.length = n →
    program.Program.receive p y ⦃ p' => Walks stage Keeps (next v) t p' ⦄
def roleOf (ch : Chan) : Bool × Bool := (ch.party, ch.party ∧ ch.place = 0)
def begun (ch : Chan) (s : Prep ε) : Option (List Fp × Bool) := if ch.party then some (s.fresh, decide (ch.place = 0)) else none
/-- The signers rise from 1, and this party is one of them. -/
def Seated (ch : Chan) (σ : Seat) : Prop := ch.seat = σ ∧ σ.place < σ.signers.length ∧ σ.signers.IsChain (· < ·) ∧
  ∀ i ∈ σ.signers, 1 ≤ i ∧ i ≤ 128

/-! ## A batch -/
/-- The code's batch s reads as st on the channel ch, and awaits the reply to the fields fs. -/
def BatchIs (pl : placement.Placement) (B : Box I pl.layout En σ) (n : ℕ) (k : Size) (s : batch.Batch E) (ch : Chan)
    (st : Batching ε ω) (fs : List Field) : Prop :=
  let m := σ.signers.length; let early := ch.party → Below P s.mod_p.val (authValues st.sh) ∧ Below q s.mod_q.val st.sq
  Seated ch σ ∧ ¬ ch.parties.reshare ∧ s.placement = pl ∧ s.prep.layout = pl.layout ∧ st.n = n ∧ n ≤ 32 ∧ st.k = k ∧ ParamsAre s.params k ∧
  KeyIs s.public.key st.pk ∧ FileIs s.key_file st.keyFile ∧ CoinsIs s.coins st.coins ∧ match st.phase with
  | .nonces => s.phase = .Nonces ∧ early ∧ s.lifted.val = [] ∧ PrepIs B ch 0 s.prep st.prep ∧ st.prep.listed = none ∧ Began pl.layout s.prep.program none ∧
      (ch.party → st.coins.st ≠ none) ∧ fs = nonces .signers
  | ph => ch.task = none ∧ match ph with
  | .upload => s.phase = .Upload ∧ early ∧ s.lifted.val = [] ∧ PrepIs B ch 1 s.prep st.prep ∧
      Began pl.layout s.prep.program (begun ch st.prep) ∧ fs = commitments 3 .signers .signers :: En.fields .upload m
  | .key => s.phase = .Key ∧ early ∧ s.lifted.val = [] ∧ PrepIs B ch 2 s.prep st.prep ∧ Ours st.prep ∧
      Began pl.layout s.prep.program (begun ch st.prep) ∧ fs = tossing' 1 .signers .signers :: En.fields .jointKey m
  | .products => s.phase = .Products ∧ early ∧ s.lifted.val = [] ∧ PrepIs B ch 3 s.prep st.prep ∧ Ours st.prep ∧
      Began pl.layout s.prep.program (begun ch st.prep) ∧ fs = En.fields .multiply m
  | .program next => s.phase = .Program ∧ early ∧ s.lifted.val = [] ∧ PrepIs B ch 4 s.prep st.prep ∧ Ours st.prep ∧ ∃ c, fs = [.values c] ∧
      Pends batch.program.BatchProgram.stage (fun s p x => B.Weighed p x.2 ∧
        batch.program.BatchProgram.keep s p ⦃ y => BatchKeeps n k (roleOf ch) y x.1 ⦄) next c s.stages s.prep.program
  | .final r x w => (∃ i, s.phase = .FinalCheck i ∧ i.val = r) ∧ early ∧ s.lifted.val = [] ∧ FinalIs B ch r w s.prep st.prep fs ∧
      ∃ y ∈ s.kept, BatchKeeps n k (roleOf ch) y x
  | .load x => s.phase = .Load ∧ (∃ y ∈ s.kept, BatchKeeps n k (roleOf ch) y x) ∧ fs = [.values (5895 + 768 * x.2.length)] ∧
      if ch.party then Below q s.mod_q.val (ch.parties.weight Fq ch.place • st.sq + x.1.pads.2) ∧ List.Forall₂
        (fun (y : alloc.vec.Vec U32) a => Below q y.val (x.1.lifted (roleOf ch).2 k a).1) s.lifted.val x.2 else s.lifted.val = []
  | .commit c b => s.phase = .Commit ∧ CheckIs ch s.check c none ∧ (∃ p ∈ s.prepared, PreparedIs p b) ∧ b.ch.party = ch.party ∧
      fs = [echo "load-commit" [.bytes 81] .signers .signers]
  | .open c l b => s.phase = .Open ∧ CheckIs ch s.check c (some l) ∧ (∃ p ∈ s.prepared, PreparedIs p b) ∧ b.ch.party = ch.party ∧
      fs = [echo c.title [.bytes 64] .signers .signers]
  | .nonces => False
abbrev batchCode (I : engine.Engine E) := batch.Batch.Insts.Moulin_mpcSessionSessionCrsPreparedPrepared I
def Placed (n : ℕ) (pl : placement.Placement) : Prop := ∃ m : Usize, m.val = n ∧ placement.Placement.batch m = ok pl
/-- The rounds of a batch and its two starts, for an engine and a program that meet the premises at the task's seat. The
rounds of a party ask that a reference string c that passes the test is ready for the engine, which Met.Boxed gives for an expanded string alone, and a party waits if c fails the test. -/
def Batches : Prop := ∀ (E ε ω : Type) (I : engine.Engine E) (En : Engine ε ω) σ pl (B : Box I pl.layout En σ) n k run,
  BatchRuns pl B n k run → let O := calls; let Is := BatchIs pl B n k
  (∀ c, let ready := Stocks c pl.layout σ.crs σ.signers; let S := batching O En run
    (ready → B.Ready c → PartyMeets (·.channel) Is (batchCode I) O S c PreparedIs) ∧ (¬ ready → PartyWaits (·.channel) Is (batchCode I) c) ∧
    CoordinatorMeets (·.channel) Is (batchCode I) O S c PreparedIs) ∧
  (∀ c id d s S (y : Slice U8) fresh, IdentityIs id d → ShareIs s S → S.com.set = 0 →
    (∀ j i, Job.admit (bytes y.val) = .ok j → j.Batches O S.com S.group → j.place S.index = .ok i →
      σ = ⟨j.signers, i, S.group.seed⟩ ∧ n = j.attempts ∧ k = sizeFor j.signers.length ∧ Placed n pl) →
    batch.Batch.party I c id s y fresh ⦃ r => Ends (fun x z => PartyIs (·.channel) Is x.1 (some z.1) ∧ bytes x.2.val = z.2) r
      (Batching.party O (Serves c pl.layout S.group.seed) d S (bytes y.val) (bytes fresh.val)) ⦄) ∧
  ∀ c C g G (S : Slice U8) (a : U8), ComIs c C → GroupIs g G → C.set = 0 →
    (Job.Batches O ⟨2, a.val, G.committee, nats S.val, G.title, []⟩ C G →
      σ = ⟨nats S.val, 0, G.seed⟩ ∧ n = a.val ∧ k = sizeFor S.val.length ∧ Placed n pl) →
    batch.Batch.coordinator I c g S a ⦃ r => Ends (fun x z => CoordinatorIs (·.channel) Is x.1 z.1 ∧ bytes x.2.val = z.2) r
      (Batching.coordinator O C G (nats S.val) a.val) ⦄

/-! ## Key generation -/
variable (expand : Rho → Mat)
def SeedOpens (first : Bool) (x : KeyKept) (o : mac.Opening) : Prop := OpensAs o first (.refl _) x.1.2.2.2.1 (fun _ => bare 0) 0
def SumsOpen (first : Bool) (x : KeyKept) (g : Weights) (u : Sums) (o : mac.Opening) : Prop :=
  OpensAs o first (.refl _) x.1.2.2.1 (convClaim g 0) fun ι => group (shift g u.D u.db) ι
/-- The same for key generation. -/
def KeygenIs (pl : placement.Placement) (B : Box I pl.layout En σ) (k : Size) (R : KeyRun ω) (s : keygen.Keygen E) (ch : Chan)
    (st : Making ε ω) (fs : List Field) : Prop :=
  let m := σ.signers.length; let first := (roleOf ch).2; let g := weightsOf calls ch.sid
  let wide := ch.party → IntsAre s.wide.val st.wide ∧ size st.wide ≤ 2 ^ 61
  let Keeps := fun s p (x : KeyKept × ω) => B.Weighed p x.2 ∧ keygen.program.KeygenProgram.keep s p ⦃ y => MadeKeeps first y x.1 ⦄
  let Late (x : KeyKept) (u : Sums) := Below P s.delta.val (authValues x.2) ∧ Below P s.sums.val (wideValues (u.a, u.db)) ∧ u.D = 0
  let Seeded (x : KeyKept) (sd : LateSeed) := (∃ a ∈ s.after_seed, AfterSeedIs a first x.1) ∧ Below P s.revealed.val sd ∧
    WeightsAre s.weights (g sd)
  let Told (sd : LateSeed) (y : Landed) := WeightsAre s.weights (g sd) ∧ (∃ a ∈ s.matrix, MatrixIs a sd.rho (expand sd.rho)) ∧
    Holding s.revealed.val (y.values P 0) ∧ s.revealed.val.length = 1560 ∧ Holding s.listed.val (y.listed q 1) ∧ s.listed.val.length = 21 * m
  Seated ch σ ∧ ch.parties = ⟨false, st.new.indices, 0⟩ ∧ ch.crs = none ∧ st.old = none ∧ ComIs s.committee st.new ∧ st.ctx = st.new.hash calls ∧
  s.placement = pl ∧ s.prep.layout = pl.layout ∧ ParamsAre s.params k ∧ CoinsIs s.coins st.coins ∧ PointsIs s.points st.points ∧ match st.phase with
  | .nonces => s.phase = .Nonces ∧ PrepIs B ch 0 s.prep st.prep ∧ st.prep.listed = none ∧ Began pl.layout s.prep.program none ∧
      (ch.party → st.coins.st ≠ none ∧ Seeds s.kem_seed st.kem) ∧ fs = nonces .signers
  | ph => ch.task = none ∧ match ph with
  | .upload mine => s.phase = .Upload ∧ PrepIs B ch 1 s.prep st.prep ∧ Began pl.layout s.prep.program (begun ch st.prep) ∧
      (ch.party → SealedIs ch s.encapsulated mine ∧ Seeds s.kem_seed st.kem) ∧ fs = keyFields En true m 1
  | .key => s.phase = .Key ∧ wide ∧ PrepIs B ch 2 s.prep st.prep ∧ Ours st.prep ∧ st.fourth = st.prep.listed ∧
      KeygenGoes pl B R s.params (begun ch st.prep) s.prep.program ∧ fs = keyFields En true m 2
  | .products => s.phase = .Products ∧ wide ∧ PrepIs B ch 3 s.prep st.prep ∧ Ours st.prep ∧ st.fourth = st.prep.listed ∧
      KeygenGoes pl B R s.params (begun ch st.prep) s.prep.program ∧ fs = keyFields En true m 3
  | .dealTest next => s.phase = .DealTest ∧ wide ∧ PrepIs B ch 4 s.prep st.prep ∧ Ours st.prep ∧ ∃ t ∈ s.fourth, ∃ c, fs = dealFields .signers c ∧
      Pends (keygen.program.KeygenProgram.stage · · t) Keeps next (6 + c) s.stages s.prep.program
  | .program next => s.phase = .Program ∧ wide ∧ PrepIs B ch 4 s.prep st.prep ∧ Ours st.prep ∧ ∃ t ∈ s.fourth, ∃ c, fs = [.values c] ∧
      Pends (keygen.program.KeygenProgram.stage · · t) Keeps next c s.stages s.prep.program
  | .final r x w => (∃ i, s.phase = .FinalCheck i ∧ i.val = r) ∧ wide ∧ FinalIs B ch r w s.prep st.prep fs ∧
      ∃ y ∈ s.kept, MadeKeeps first y x
  | ph => bytes s.prep.next_seed.val = st.prep.seed ∧ match ph with
  | .convert x => s.phase = .Convert ∧ (∃ y ∈ s.kept, MadeKeeps first y x) ∧ fs = [toAll 1301]
  | .seed x u => s.phase = .Seed ∧ Late x u ∧ (∃ a ∈ s.after_seed, AfterSeedIs a first x.1) ∧
      (∃ o, s.claims.val = [o] ∧ SeedOpens first x o) ∧ fs = [toAll 12]
  | .seedCommit x u sd c => s.phase = .SeedCommit ∧ Late x u ∧ Seeded x sd ∧ CheckIs ch s.check c none ∧
      fs = [echo "seed-commit" [.bytes 81] .signers .signers]
  | .seedOpen x u sd c l => s.phase = .SeedOpen ∧ Late x u ∧ Seeded x sd ∧ CheckIs ch s.check c (some l) ∧
      fs = [echo c.title [.bytes 64] .signers .signers]
  | .claims x u sd => s.phase = .Claims ∧ Late x u ∧ WeightsAre s.weights (g sd) ∧ (∃ a ∈ s.matrix, MatrixIs a sd.rho (expand sd.rho)) ∧
      (∃ o₀ o₁ o₂, s.claims.val = [o₀, o₁, o₂] ∧ OpensAs o₀ first (.refl (Fin 1)) (fun _ => x.1.2.2.2.2.1) (fun _ => bitsClaim 0) 0 ∧
        SumsOpen first x (g sd) u o₁ ∧ OpensAs o₂ first finProdFinEquiv x.1.2.2.2.2.2 (tildeClaim (expand sd.rho) 0) 0) ∧
      fs = [toAll 1560, listedQ .signers]
  | .claimsCommit x u sd y c => s.phase = .ClaimsCommit ∧ Late x u ∧ Told sd y ∧ CheckIs ch s.check c none ∧
      fs = [echo "key-commit" [.bytes 81] .signers .signers]
  | .claimsOpen x u sd y c l => s.phase = .ClaimsOpen ∧ Late x u ∧ Told sd y ∧ CheckIs ch s.check c (some l) ∧
      fs = [echo c.title [.bytes 64] .signers .signers]
  | .stored G z => s.phase = .Stored ∧ (∃ p ∈ s.public, GroupIs p G) ∧ (ch.party → Option.Rel ShareIs s.share z) ∧
      fs = (stored .signers).fields
  | _ => False
abbrev keygenCode (I : engine.Engine E) := keygen.Keygen.Insts.Moulin_mpcSessionSessionCrsShareGroupKey I
/-- The rounds of key generation and its two starts. -/
def Keygens : Prop := ∀ (E ε ω : Type) (I : engine.Engine E) (En : Engine ε ω) σ pl (B : Box I pl.layout En σ) k R K (expand : Rho → Mat),
  KeygenRuns pl B k R → placement.Placement.keygen .Fips204 = ok pl → Encapsulates K → (∀ rho, Expands rho (expand rho)) →
  let O := calls; let Is := KeygenIs expand pl B k R
  (∀ c, let ready := Stocks c pl.layout σ.crs σ.signers; let S := making O expand K En R
    (ready → B.Ready c → PartyMeets (·.channel) Is (keygenCode I) O S c ShareIs) ∧ (¬ ready → PartyWaits (·.channel) Is (keygenCode I) c) ∧
    CoordinatorMeets (·.channel) Is (keygenCode I) O S c GroupIs) ∧
  ∀ c C, ComIs c C → C.set ∈ [0, 5, 6] → k = sizeFor C.T →
    (∀ r id d (y : Slice U8) fresh, IdentityIs id d → (∀ i, C.place d.pub = .ok i → σ = ⟨C.indices, i, none⟩) →
      keygen.Keygen.party I r id c y fresh ⦃ x => Ends (fun x z => PartyIs (·.channel) Is x.1 (some z.1) ∧ bytes x.2.val = z.2) x
        (keygenParty O (Serves r pl.layout none) d C (bytes y.val) (bytes fresh.val)) ⦄) ∧
    (σ = ⟨C.indices, 0, none⟩ → keygen.Keygen.coordinator I c ⦃ x => Ends (fun x z =>
      CoordinatorIs (·.channel) Is x.1 z.1 ∧ bytes x.2.val = z.2) x (keygenCoordinator O C) ⦄)

/-! ## Resharing -/
/-- The sums of loading and conversion in a row. -/
def SumsAre (v : List U64) (u : Sums) : Prop := Holding v (List.ofFn (authValues u.D) ++ List.ofFn (wideValues (u.a, u.db)))
/-- The same for an old signer and the coordinator of a resharing. -/
def ReshareIs (pl : placement.Placement) (B : Box I pl.layout En σ) (R : KeyRun ω) (s : reshare.Reshare E) (ch : Chan)
    (st : Making ε ω) (fs : List Field) : Prop :=
  let m := σ.signers.length; let first := (roleOf ch).2; let g := weightsOf calls ch.sid
  let Keeps := fun s p (x : KeyKept × ω) => B.Weighed p x.2 ∧ reshare.program.ReshareProgram.keep s p ⦃ y => MovedKeeps first y x.1 ⦄
  let Rows (x : KeyKept) := ∃ c ∈ s.conversion, ConversionIs c first x.1
  ∃ old G sh, st.old = some (old, G, sh) ∧
  let own := ch.party → Below P s.mod_p.val (authValues sh)
  let wide := ch.party → Below P s.mod_p.val (authValues sh) ∧ IntsAre s.wide.val st.wide ∧ size st.wide ≤ 2 ^ 61
  Seated ch σ ∧ ch.parties = ⟨true, σ.signers, st.new.N⟩ ∧ ComIs s.old old ∧ old.Quorum σ.signers ∧ ComIs s.new st.new ∧ bytes s.task_hash.val = st.ctx ∧
  s.placement = pl ∧ s.prep.layout = pl.layout ∧ CoinsIs s.coins st.coins ∧ match st.phase with
  | .stored G' z => ch.task = none ∧ s.phase = .Stored ∧ GroupIs s.public G' ∧ z = none ∧ fs = (stored .new).fields
  | ph => GroupIs s.public G ∧ match ph with
  | .nonces => s.phase = .Nonces ∧ own ∧ PrepIs B ch 0 s.prep st.prep ∧ st.prep.listed = none ∧ Began pl.layout s.prep.program none ∧
      TossesIs ch s.tosses 4 1 [] none ∧ (ch.party → st.coins.st ≠ none ∧ Seeds s.kem_seed st.kem) ∧ fs = nonces .all
  | ph => ch.task = none ∧ match ph with
  | .upload mine => s.phase = .Upload ∧ own ∧ PrepIs B ch 1 s.prep st.prep ∧ Began pl.layout s.prep.program (begun ch st.prep) ∧
      TossesIs ch s.tosses 4 1 [] none ∧ (ch.party → SealedIs ch s.encapsulated mine ∧ Seeds s.kem_seed st.kem) ∧
      fs = keyFields En false m 1
  | .key => s.phase = .Key ∧ wide ∧ PrepIs B ch 2 s.prep st.prep ∧ Ours st.prep ∧ TossesIs ch s.tosses 4 1 [] st.fourth ∧
      (∃ l, st.fourth = some (l, 0) ∧ l.fields[0]? = some (commitments 1 .new .all)) ∧
      (∃ t ∈ s.stages, ReshareGoes pl B R (begun ch st.prep) t s.prep.program) ∧ fs = keyFields En false m 2
  | .products => s.phase = .Products ∧ wide ∧ PrepIs B ch 3 s.prep st.prep ∧ Ours st.prep ∧ TossesIs ch s.tosses 4 1 [] st.fourth ∧
      (∃ l, st.fourth = some (l, 0) ∧ l.fields[0]? = some (commitments 1 .new .all)) ∧
      (∃ t ∈ s.stages, ReshareGoes pl B R (begun ch st.prep) t s.prep.program) ∧ fs = keyFields En false m 3
  | .dealTest next => s.phase = .DealTest ∧ wide ∧ PrepIs B ch 4 s.prep st.prep ∧ Ours st.prep ∧ ∃ t ∈ s.fourth, ∃ c, fs = dealFields .new c ∧
      Pends (reshare.program.ReshareProgram.stage · · t) Keeps next (6 + c) s.stages s.prep.program
  | .program next => s.phase = .Program ∧ wide ∧ PrepIs B ch 4 s.prep st.prep ∧ Ours st.prep ∧ ∃ t ∈ s.fourth, ∃ c, fs = [.values c] ∧
      Pends (reshare.program.ReshareProgram.stage · · t) Keeps next c s.stages s.prep.program
  | .final r x w => (∃ i, s.phase = .FinalCheck i ∧ i.val = r) ∧ wide ∧ FinalIs B ch r w s.prep st.prep fs ∧
      ∃ y ∈ s.kept, MovedKeeps first y x
  | ph => bytes s.prep.next_seed.val = st.prep.seed ∧ match ph with
  | .convert x => s.phase = .Load ∧ Rows x ∧ (∃ o ∈ s.claim, SeedOpens first x o) ∧
      (∃ y ∈ s.loaded, KeptIs y first x.1.1 x.1.2.1) ∧ fs = [toAll 7196]
  | .seed x u => s.phase = .Seed ∧ Rows x ∧ SumsAre s.sums.val u ∧ (∃ o ∈ s.claim, SeedOpens first x o) ∧
      (∃ y ∈ s.loaded, KeptIs y first x.1.1 x.1.2.1) ∧ fs = [toAll 12]
  | .seedCommit x u sd c => s.phase = .SeedCommit ∧ Rows x ∧ SumsAre s.sums.val u ∧ WeightsAre s.weights (g sd) ∧
      CheckIs ch s.check c none ∧ fs = [echo "seed-commit" [.bytes 81] .signers .signers]
  | .seedOpen x u sd c l => s.phase = .SeedOpen ∧ Rows x ∧ SumsAre s.sums.val u ∧ WeightsAre s.weights (g sd) ∧
      CheckIs ch s.check c (some l) ∧ fs = [echo c.title [.bytes 64] .signers .signers]
  | .claims x u sd => s.phase = .Sums ∧ SumsAre s.sums.val u ∧ WeightsAre s.weights (g sd) ∧
      (∃ o ∈ s.claim, SumsOpen first x (g sd) u o) ∧ fs = [toAll 21, echo "weights" [] .signers .new]
  | .claimsCommit _ u sd y c => s.phase = .SumsCommit ∧ SumsAre s.sums.val u ∧ WeightsAre s.weights (g sd) ∧
      Below P s.tested.val (chunk 21 (y.values P 0) 0) ∧ CheckIs ch s.check c none ∧
      fs = [echo "convert-commit" [.bytes 81] .signers .signers]
  | .claimsOpen _ u sd y c l => s.phase = .SumsOpen ∧ SumsAre s.sums.val u ∧ WeightsAre s.weights (g sd) ∧
      Below P s.tested.val (chunk 21 (y.values P 0) 0) ∧ CheckIs ch s.check c (some l) ∧
      fs = [echo c.title [.bytes 64] .signers .signers, listedQ .new]
  | .handed => s.phase = .Handed ∧ ¬ ch.party ∧ fs = [handed]
  | _ => False
/-- A new party. The seat σ is that of any signer, since a new party takes from the engine only the list of its fields. -/
def JoinIs (En : Engine ε ω) (σ : Seat) (pl : placement.Placement) (s : reshare.join.Join E) (ch : Chan) (st : Joining)
    (fs : List Field) : Prop :=
  let m := σ.signers.length; let Late (u : Sums) (g : Weights) := SumsAre s.sums.val u ∧ WeightsAre s.weights g
  ch.party ∧ ch.parties = ⟨true, σ.signers, st.new.N⟩ ∧ ch.parties.IsNew ch.place ∧ st.old.Quorum σ.signers ∧ ComIs s.old st.old ∧
  ComIs s.new st.new ∧ GroupIs s.public st.group ∧ bytes s.task_hash.val = st.ctx ∧ s.placement = pl ∧ PointsIs s.points st.points ∧
  match st.phase with
  | .nonces => s.phase = .Nonces ∧ CoinsIs s.coins st.coins ∧ st.coins.st ≠ none ∧ Seeds s.kem_seed st.kem ∧
      TossesIs ch s.fourth 4 1 [] none ∧ fs = nonces .all
  | ph => ch.task = none ∧ match ph with
  | .upload mine rnd => s.phase = .Upload ∧ SealedIs ch s.encapsulated mine ∧ Seeds s.kem_seed st.kem ∧
      TossesIs ch s.fourth 4 1 [rnd] none ∧ fs = keyFields En false m 1
  | .key l rnd => s.phase = .Key ∧ TossesIs ch s.fourth 4 1 [rnd] (some (l, 0)) ∧ l.fields[0]? = some (commitments 1 .new .all) ∧
      fs = keyFields En false m 2
  | .products l => s.phase = .Products ∧ (∃ r, TossesIs ch s.fourth 4 1 r (some (l, 0))) ∧
      l.fields[0]? = some (commitments 1 .new .all) ∧ fs = keyFields En false m 3
  | .dealTest => s.phase = .DealTest ∧ fs = dealFields .new 0
  | .program => s.phase = .Program ∧ fs = [.values 0]
  | .final r => (∃ i, s.phase = .FinalCheck i ∧ i.val = r) ∧ r ≤ 4 ∧ fs = Prep.checkFields En m r
  | .load => s.phase = .Load ∧ fs = [toAll 7196]
  | .seed u => s.phase = .Seed ∧ SumsAre s.sums.val u ∧ fs = [toAll 12]
  | .seedCommit u g => s.phase = .SeedCommit ∧ Late u g ∧ fs = [echo "seed-commit" [.bytes 81] .signers .signers]
  | .seedOpen u g => s.phase = .SeedOpen ∧ Late u g ∧ fs = [echo "seed-open" [.bytes 64] .signers .signers]
  | .sums u g => s.phase = .Sums ∧ Late u g ∧ fs = [toAll 21, echo "weights" [] .signers .new]
  | .sumsCommit u g Xi => s.phase = .SumsCommit ∧ Late u g ∧ Below P s.tested.val Xi ∧
      fs = [echo "convert-commit" [.bytes 81] .signers .signers]
  | .sumsOpen u g Xi => s.phase = .SumsOpen ∧ Late u g ∧ Below P s.tested.val Xi ∧
      fs = [echo "convert-open" [.bytes 64] .signers .signers, listedQ .new]
  | .handed u => s.phase = .Handed ∧ SumsAre s.sums.val u ∧ fs = [handed]
  | .stored z => s.phase = .Stored ∧ (∃ y ∈ s.share, ShareIs y z) ∧ fs = (stored .new).fields
  | .nonces => False
abbrev reshareCode (I : engine.Engine E) := reshare.Reshare.Insts.Moulin_mpcSessionSessionCrsTupleGroupKey I
abbrev joinCode (I : engine.Engine E) := reshare.join.Join.Insts.Moulin_mpcSessionSessionTupleShareTuple I
/-- The rounds of a resharing on both sides, and its three starts. An old party starts only on a consent that names the key file of its
sharing, its index and the hash of the new committee. These values are public, no claim says who gave the consent or that it serves
once, and no game reads it. -/
def Reshares : Prop := ∀ (E ε ω : Type) (I : engine.Engine E) (En : Engine ε ω) σ pl (B : Box I pl.layout En σ) R K (expand : Rho → Mat),
  ReshareRuns pl B R → placement.Placement.reshare = ok pl → Encapsulates K → let O := calls; let Is := ReshareIs pl B R
  (∀ c, let ready := Stocks c pl.layout σ.crs σ.signers; let S := making O expand K En R
    (ready → B.Ready c → PartyMeets (·.channel) Is (reshareCode I) O S c fun _ _ => False) ∧ (¬ ready → PartyWaits (·.channel) Is (reshareCode I) c) ∧
    CoordinatorMeets (·.channel) Is (reshareCode I) O S c GroupIs) ∧
  PartyMeets (·.channel) (JoinIs En σ pl) (joinCode I) O (joining O K En) () ShareIs ∧
  ∀ c C, ComIs c C →
    (∀ r id d s S (a : share.Consent) (y : Slice U8) fresh, IdentityIs id d → ShareIs s S →
      (∀ j i, admitMove O S.com S.group C (bytes y.val) = .ok j → j.place S.index = .ok i → σ = ⟨j.signers, i, S.group.seed⟩) →
      reshare.Reshare.party I r id s c a y fresh ⦃ x => Ends (fun x z => PartyIs (·.channel) Is x.1 (some z.1) ∧ bytes x.2.val = z.2)
        x (do check .Task (bytes a.sharing.val = S.group.keyFile O S.com.order ∧ a.index.val = S.index ∧ bytes a.target.val = C.hash O)
              reshareParty O (Serves r pl.layout S.group.seed) d S C (bytes y.val) (bytes fresh.val)) ⦄) ∧
    ∀ o old g G, ComIs o old → GroupIs g G →
      (∀ S : Slice U8, (old.Quorum (nats S.val) → σ = ⟨nats S.val, 0, G.seed⟩) → reshare.Reshare.coordinator I o g S c ⦃ x =>
        Ends (fun x z => CoordinatorIs (·.channel) Is x.1 z.1 ∧ bytes x.2.val = z.2) x (reshareCoordinator O old G (nats S.val) C) ⦄) ∧
      ∀ id d (y : Slice U8) fresh, IdentityIs id d → (∀ j, admitMove O old G C (bytes y.val) = .ok j → σ.signers = j.signers) →
        reshare.join.Join.party I id o g c y fresh ⦃ x => Ends (fun x z => PartyIs (·.channel) (JoinIs En σ pl) x.1 (some z.1) ∧
          bytes x.2.val = z.2) x (joinParty O d old G C (bytes y.val) (bytes fresh.val)) ⦄
/-- All claims on these sessions and on stored values, on a machine with words of 64 bits. -/
def Prepares : Prop := Wide → Names ∧ Stores' ∧ Batches ∧ Keygens ∧ Reshares
end Refine.MoulinUnaided.Wire
