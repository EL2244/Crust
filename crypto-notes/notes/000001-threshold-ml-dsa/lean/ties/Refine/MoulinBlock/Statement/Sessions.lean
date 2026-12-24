import Refine.MoulinBlock.Statement.Blocking
import Refine.MoulinBlock.Statement.Sign
import Refine.MoulinUnaided.Statement.Sessions
import Refine.MoulinUnaided.Statement.Engine
/-! # The block of the code

src/block.rs, src/task.rs, src/suite.rs and src/tables.rs compute the session of Blocking on any incoming bytes, for any
engine and program that meet Box and BlockRuns. The tables t give the placement and the mixer, and each call may get them with
any reference string c. -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Classical
open Refine.MoulinUnaided (authValues KeptIs RowsAre KeyIs)
open Refine.MoulinUnaided.Wire hiding PreparedIs signing
variable [X : moulin_unaided.Ext] [set : Grade] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat}

abbrev Tables := tables.Tables suite.Eighteen
abbrev eighteen := suite.Eighteen.Insts.Moulin_blockSuiteSuite
omit X in
/-- What the program keeps: the key rows, and the rows of each attempt that is not void. -/
def BlockKeeps (r : Bool × Bool) (y : moulin_unaided.batch.program.Kept) (x : BlockKept) : Prop :=
  KeptIs y.loaded r.2 x.1.batch.1 x.1.batch.2.1 ∧ x.2.IsChain (· < ·) ∧
    ∀ pk, List.Forall₂ (fun z a => z.1.val = a.val ∧ RowsAre (settingOf x.1 r.1 r.2 pk 0 0 a) (x.1.pub a) z.2) y.attempts.val x.2
/-- The program on the tables t walks as run, on any toss. -/
def BlockRuns (t : Tables) (B : Box I t.placement.layout En σ) (run : BlockRun ω) : Prop :=
  Begins t.placement.layout B.nf ∧ t.placement.layout.tosses.val = 3 ∧
  ∀ params toss mine p y z o, ParamsAre params set.size → Began t.placement.layout p (started mine) →
    Holds B.nf B.np En.shown.length mine y z o → program.Program.take_products p y z ⦃ p =>
      program.BlockProgram.new p t.placement t.mixer toss params ⦃ r => match r.1 with
        | .Err a => run (coinOf toss) mine o = .done (.error a)
        | .Ok s => Walks program.BlockProgram.stage (fun s p x => B.Weighed p x.2 ∧
            program.BlockProgram.keep s p ⦃ y => BlockKeeps (role mine) y x.1 ⦄) (run (coinOf toss) mine o) s r.2 ⦄ ⦄

/-- The code's block s reads as st on the channel ch, and awaits the reply to the fields fs. -/
def BlockIs {L} (B : Box I L En σ) (s : block.Block E suite.Eighteen) (ch : Chan) (st : Blocking ε ω) (fs : List MoulinUnaided.Wire.Field) : Prop :=
  let m := σ.signers.length; let first := (roleOf ch).2
  let early := (ch.party → Below P s.mod_p.val (authValues st.sh) ∧ Below q s.mod_q.val st.sq) ∧ s.lifted.val = []
  Seated ch σ ∧ ¬ ch.parties.reshare ∧ s.prep.layout = L ∧ ParamsAre s.params set.size ∧ KeyIs s.public.key st.pk ∧
  FileIs s.key_file st.keyFile ∧ CoinsIs s.coins st.coins ∧ match st.phase with
  | .nonces => s.phase = .Nonces ∧ early ∧ (partsOf s.task).set 1 [5] = st.task ∧ s.task.signers.val.length ≤ 128 ∧
      PrepIs B ch 0 s.prep st.prep ∧ st.prep.listed = none ∧ Began L s.prep.program none ∧
      (ch.party → st.coins.st ≠ none) ∧ fs = nonces .signers
  | ph => ch.task = none ∧ match ph with
  | .upload => s.phase = .Upload ∧ early ∧ PrepIs B ch 1 s.prep st.prep ∧
      Began L s.prep.program (begun ch st.prep) ∧ fs = commitments 3 .signers .signers :: En.fields .upload m
  | .key => s.phase = .Key ∧ early ∧ PrepIs B ch 2 s.prep st.prep ∧ Ours st.prep ∧
      Began L s.prep.program (begun ch st.prep) ∧ fs = tossing' 1 .signers .signers :: En.fields .jointKey m
  | .products t => s.phase = .Products ∧ early ∧ PrepIs B ch 3 s.prep st.prep ∧ Ours st.prep ∧
      Began L s.prep.program (begun ch st.prep) ∧ s.toss.map coinOf = some t ∧ fs = En.fields .multiply m
  | .program next => s.phase = .Program ∧ early ∧ PrepIs B ch 4 s.prep st.prep ∧ Ours st.prep ∧ ∃ c, fs = [.values c] ∧
      Pends program.BlockProgram.stage (fun s p x => B.Weighed p x.2 ∧
        program.BlockProgram.keep s p ⦃ y => BlockKeeps (roleOf ch) y x.1 ⦄) next c s.stages s.prep.program
  | .final r x w => (∃ i, s.phase = .FinalCheck i ∧ i.val = r) ∧ early ∧ FinalIs B ch r w s.prep st.prep fs ∧
      ∃ y ∈ s.kept, BlockKeeps (roleOf ch) y x
  | .load x => s.phase = .Load ∧ (∃ y ∈ s.kept, BlockKeeps (roleOf ch) y x) ∧ fs = [.values (5895 + 768 * x.2.length)] ∧
      if ch.party then Below q s.mod_q.val (ch.parties.weight Fq ch.place • st.sq + x.1.pads.2) ∧ List.Forall₂
        (fun (y : alloc.vec.Vec U32) a => Below q y.val (x.1.lifted first a).1) s.lifted.val x.2 else s.lifted.val = []
  | .commit c b => s.phase = .Commit ∧ CheckIs ch s.check c none ∧ (∃ p ∈ s.prepared, PreparedIs p b) ∧ b.ch.party = ch.party ∧
      fs = [echo "load-commit" [.bytes 81] .signers .signers]
  | .open c l b => s.phase = .Open ∧ CheckIs ch s.check c (some l) ∧ (∃ p ∈ s.prepared, PreparedIs p b) ∧ b.ch.party = ch.party ∧
      fs = [echo c.title [.bytes 64] .signers .signers]
  | .nonces => False
abbrev blockCode (J : engine.long.Serves E) := block.Block.Insts.Moulin_mpcSessionSessionTablesPreparedPrepared J eighteen
omit set in
/-- **The rounds of a block and its two starts**, for an engine and a program that meet the premises at the task's seat and
at the parameter set of the committee's key set. The rounds of a party ask that the reference string c is ready for the engine if it passes the
test, and a party waits if it does not. -/
def Blocks : Prop := Wide → ∀ [set : Grade] (E ε ω : Type) (J : engine.long.Serves E) (En : Engine ε ω) σ (t : Tables)
  (B : Box J.EngineInst t.placement.layout En σ) run, BlockRuns t B run → ∀ c, let O := calls; let t' := { t with crs := c }
  (let ready := Stocks c t.placement.layout σ.crs σ.signers; let S := blocking O En run
    (ready → B.Ready c → PartyMeets (·.channel) (BlockIs B) (blockCode J) O S t' PreparedIs) ∧
    (¬ ready → PartyWaits (·.channel) (BlockIs B) (blockCode J) t') ∧
    CoordinatorMeets (·.channel) (BlockIs B) (blockCode J) O S t' PreparedIs) ∧
  (∀ id d s S (y : Slice U8) fresh, IdentityIs id d → ShareIs s S →
    (∀ j i, admit (bytes y.val) = .ok j → Admits O j S.com S.group → j.place S.index = .ok i →
      σ = ⟨j.signers, i, S.group.seed⟩ ∧ set.size = sizeOf S.com) →
    block.Block.party J eighteen t' id s y fresh ⦃ r => Ends (fun x z => PartyIs (·.channel) (BlockIs B) x.1 (some z.1) ∧ bytes x.2.val = z.2) r
      (Blocking.party O (Serves c t.placement.layout S.group.seed) d S (bytes y.val) (bytes fresh.val)) ⦄) ∧
  ∀ m C g G (S : Slice U8), ComIs m C → GroupIs g G →
    (Serving O C G (nats S.val) → σ = ⟨nats S.val, 0, G.seed⟩ ∧ set.size = sizeOf C) →
    block.Block.coordinator J eighteen t' m g S ⦃ r => Ends (fun x z => CoordinatorIs (·.channel) (BlockIs B) x.1 z.1 ∧ bytes x.2.val = z.2) r
      (Blocking.coordinator O C G (nats S.val)) ⦄
omit set in
/-- The reader of a task gives the batch that the bytes write. -/
def ReadsTask : Prop := Wide → ∀ y : Slice U8, task.admit y ⦃ r => Ends (fun t j => partsOf t = j.parts) r (admit (bytes y.val)) ⦄
omit set in
/-- From an expanded string with at most 2^32 keys, on a layout of at most 656 ciphertexts, prepare gives an expanded string that passes the test of the rounds. It
changes nothing else, and it refuses and changes nothing unless the key is the committee's and the signers are a quorum that its key set, 5 or 6, serves. -/
def Lends : Prop := Wide → ∀ (t : Tables) m C g G (S : Slice U8), ComIs m C → GroupIs g G → MoulinUnaided.Engine.Expanded calls t.crs →
  t.crs.keys.val.length ≤ 2 ^ 32 → t.placement.layout.ciphertexts.val ≤ 656 →
  tables.Tables.prepare eighteen t m g S ⦃ r => if Serving calls C G (nats S.val) then r.1 = .Ok () ∧ ∃ c, r.2 = { t with crs := c } ∧
    MoulinUnaided.Engine.Expanded calls c ∧ Stocks c t.placement.layout G.seed (nats S.val) else r = (.Err .Task, t) ⦄
omit set in
/-- **No key set serves both blocks and the batch of four rounds.** That batch refuses the key sets 5 and 6 in both roles, and
the specification, which Blocks holds the code to, admits a block for these sets alone. In a resharing admitMove of Refine.MoulinUnaided keeps the key set. No
claim here covers another form of batch. -/
def Apart : Prop := (Wide → ∀ (E : Type) (I : engine.Engine E),
    (∀ c id d s S (y : Slice U8) fresh, IdentityIs id d → ShareIs s S → S.com.set ∈ [5, 6] →
      moulin_unaided.batch.Batch.party I c id s y fresh ⦃ r => r = .Err .Task ⦄) ∧
    ∀ m C g G (S : Slice U8) a, ComIs m C → GroupIs g G → C.set ∈ [5, 6] →
      moulin_unaided.batch.Batch.coordinator I m g S a ⦃ r => r = .Err .Task ⦄) ∧
  ∀ j C G, Admits calls j C G → C.set ∈ [5, 6]
end Refine.MoulinBlock
