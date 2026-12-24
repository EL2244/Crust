import Refine.GraupelKeygen.Statement.Early
import Refine.GraupelKeygen.Statement.Calls
import Refine.GraupelReshare.Statement.Party
/-! # How the code's states read as those of the specification, and the claims on the public calls -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided.Wire
open Refine.GraupelFhe (Limbs)
open moulin_mpc (gather.Gather gather.Sum channel.Channel engine.Engine crs.Crs)

/-! ## Values -/
def ComIs (c : graupel_reshare.Committee) (C : Committee) : Prop :=
  c.threshold.val = C.T ∧ c.order.val = C.order ∧ owned c.keys.val = C.keys
def names (standing : Slice (Array U8 129#usize)) : List Bytes := standing.val.map fun n => bytes n.val
def MasksAre (m : draws.Masks) (f : Lines) : Prop :=
  ints m.secrets.val.val = upTo At.bits (secretMask f) ∧ ints m.gamma_noise.val.val = upTo 128 (gammaNoise f) ∧
  ints m.projections.val.val = upTo 28672 (projectionMask f) ∧ ints m.m2.val.val = upTo 512 (secondMask f) ∧
  ints m.m3.val.val = upTo 512 (thirdMask f) ∧ ints m.digits.val.val = upTo 4364 fun d => drawnDigit f (ofDigit d).1 (ofDigit d).2
def OwnIs (o : late.Own) (f : Lines) : Prop :=
  ints o.secrets.val.val = upTo At.bits (own f) ∧ ints o.bare.val.val = upTo (At.long - At.m) fun k => own f (At.m + k)
/-- The matrix holds its rows as drawn, and for each four rows the four codes of each column in one byte. -/
def MatrixIs (m : projection.Projection) (row : ℕ → Stream) : Prop :=
  bytes m.rows.val = (List.range 512).flatMap (fun k => (row k).first 15360) ∧ nats m.columns.val = (List.range 128).flatMap fun a =>
    upTo 61440 fun i => ∑ k ∈ Finset.range 4, (row (4 * a + k) (i / 4)).val / 4 ^ (i % 4) % 4 * 4 ^ k
/-- The stored values, with no mark and no origin. The share and the tags have the forms that signing and the mark ask,
and agree in handle, party and size. -/
def StoredIs (z : late.Stored) (Z : Stored) : Prop :=
  bytes z.table.val = Z.table ∧ Refine.Graupel.groupBytes z.share.group = Z.group ∧ z.share.party.val = Z.party ∧
  Limbs 15360 z.share.share.val.val Z.share ∧ bytes z.share.pair_keys.val.val = Z.pairKeys ∧ bytes z.share.coin_key.val.val = Z.coinKey ∧
  z.share.order.val = Z.order ∧ bytes z.share.committee.val = Z.committee ∧ bytes z.share.origin.val = List.replicate 64 0 ∧
  z.share.mark = false ∧ (bytes z.tags.handle.val = Z.handle ∧ z.tags.party = z.share.party ∧
    z.tags.handle = z.share.group.handle ∧ z.tags.expected.val.length = 32 * (z.share.group.parties.val - 1)) ∧
  bytes z.tags.sent.val.val = Z.sent ∧
  bytes z.tags.expected.val.val = Z.expected ∧ bytes z.t0.val = Z.t0 ∧ Refine.Graupel.ShareOk z.share ∧ Refine.GraupelReshare.KeptOk z.tags
def MoveIs : late.Step → Move → Prop
  | .Send y, .send z => bytes y.val = z | .Listen, .listen => True | .Store y, .store z => StoredIs y z | _, _ => False
/-- Both give related values, or both give the same abort. -/
def Gives {α β : Type} (R : α → β → Prop) : core.result.Result α Stop → Except Stop β → Prop
  | .Ok a, .ok b => R a b | .Err e, .error e' => e = e' | _, _ => False

/-! ## A party -/
variable [X : Ext] (U : Outside)
/-- A party that awaits the reply to one of the rounds 23 to 31. -/
structure LateIs (s : late.Late) (st : Late) : Prop where
  channel : ChannelIs s.channel st.ch ∧ st.ch.party ∧ st.ch.parties = first st.com.N ∧ st.ch.task = none
  held : CoinsIs s.coins st.coins ∧ ComIs s.committee st.com ∧ st.com.Valid U ∧ bytes s.lasting.val.val = st.hk ∧
    s.trial = some upload.TRIAL_BOUND
  round : s.round.val = st.round ∧ 23 ≤ st.round ∧ st.round ≤ 31
  waits : st.round ≠ 24 → st.round ≠ 26 → Awaits s.channel st.ch st.waiting ∧ st.waiting.fields = ofAll st.round
  rows : st.round < 30 → ∃ y ∈ s.rows, Keeps st.least y st.rows
  own : Option.Rel (fun o f => OwnIs o f ∧ (24 ≤ st.round → ints o.errors.val.val = upTo (54 * 61440) (error st.errors))) s.own st.masks
  uploads : st.masks.isSome ↔ st.round < 26 ∧ st.ch.place < st.com.T
  coins : bytes s.public.sid.val = st.pub.sid ∧ st.pub.sid = st.ch.sid ∧ Holding s.public.omega.val st.pub.omega ∧
    st.pub.omega.length = 12 * ((st.round - 22) / 2)
  forms : Holding s.forms.val st.forms ∧
    st.forms.length = if st.round < 24 then 0 else if st.round < 27 then 2 else if st.round < 29 then 1026 else 5390
  points : Limbs 15420 s.points.val.val st.points
  opened : if st.round = 23 then s.opened.val = [] ∧ s.shift.val = [] else ints s.opened.val = upTo At.bits st.pub.opened ∧
    Holding s.shift.val (upTo (At.long - At.m) fun k => st.pub.shift (At.m + k)) ∧ fixed 32 s.public.rho.val = st.pub.rho
  table : (st.round = 24 → bytes s.public.table.val = st.pub.seed) ∧ (25 ≤ st.round → bytes s.public.table.val = st.pub.table ∧
    List.Forall₂ (fun f v => v.length = f.count ∧ ∀ x ∈ v, x < f.modulus) limbForms st.pub.limbs ∧
    Below q s.public.t.val st.pub.t ∧ bytes s.table_hash.val = st.hash)
  matrix : 26 ≤ st.round → st.round < 30 → ∃ m ∈ s.projection, MatrixIs m (U.projection st.pub.sid (st.pub.coin 1))
  shown : if st.round < 27 then s.public.projected.val = [] else
    IntsAre s.public.projected.val (MoulinUnaided.flat st.pub.shown) ∧ ∀ b r, |st.pub.shown b r| < 2 ^ 50
  totals : (st.round < 28 → s.totals.val = []) ∧
    (st.round = 28 → nats s.totals.val = upTo 248 fun c => (st.pub.weigh U c (target c)).2.val)
  check : (st.round = 30 → CheckIs st.ch s.check st.check none) ∧ (30 ≤ st.round → st.check.title = "key-open") ∧
    (st.round = 31 → st.commits ≠ none ∧ CheckIs st.ch s.check st.check st.commits)

variable {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} (pl : placement.Placement) (B : Box I pl.layout En σ)
/-- A party or the coordinator on the committee C, which awaits the reply to the fields fs of one of the rounds 0 to 22. -/
def EarlyIs (C : Committee) (s : early.Early E) (ch : Chan) (st : Early ε ω) (fs : List Field) : Prop :=
  let began := Began pl.layout s.prep.program (begun ch st.prep)
  Seated ch σ ∧ ch.parties = first C.N ∧ ch.crs = none ∧ st.com = C ∧ ComIs s.committee C ∧ C.Valid U ∧ s.placement = pl ∧
  s.prep.layout = pl.layout ∧ CoinsIs s.coins st.coins ∧ match st.phase with
  | .nonces => s.phase = .Nonces ∧ s.masks = none ∧ PrepIs B ch 0 s.prep st.prep ∧ st.prep.listed = none ∧
      Began pl.layout s.prep.program none ∧ s.capsules.val = [] ∧ s.secrets.val = [] ∧
      (ch.party → st.coins.st ≠ none ∧ bytes s.kem_seed.val.val = st.kem) ∧ fs = nonces .signers
  | ph => ch.task = none ∧ match ph with
  | .upload mine => s.phase = .Upload ∧ s.masks = none ∧ PrepIs B ch 1 s.prep st.prep ∧ began ∧
      (ch.party → bytes s.capsules.val = mine.flatMap (·.1) ∧ bytes s.secrets.val = mine.flatMap (·.2) ∧ mine.length = C.N - 1 ∧
        (∀ x ∈ mine, x.1.length = 1568 ∧ x.2.length = 32) ∧ bytes s.kem_seed.val.val = st.kem) ∧ fs = engineFields En C.N 1
  | .key => s.phase = .Key ∧ s.masks = none ∧ PrepIs B ch 2 s.prep st.prep ∧ Ours st.prep ∧ began ∧ fs = engineFields En C.N 2
  | .products => s.phase = .Products ∧ s.masks = none ∧ PrepIs B ch 3 s.prep st.prep ∧ Ours st.prep ∧ began ∧ fs = engineFields En C.N 3
  | .program next => s.phase = .Program ∧ s.masks = none ∧ PrepIs B ch 4 s.prep st.prep ∧ Ours st.prep ∧ ∃ c, fs = [.values c] ∧
      Pends program.Secrets.stage (fun s p x => B.Weighed p x.2 ∧
        (ch.party → program.Secrets.keep s p ⦃ y => Keeps (roleOf ch).2 y x.1 ⦄)) next c s.program s.prep.program
  | .final r rows masks w => (∃ i, s.phase = .FinalCheck i ∧ i.val = r) ∧ FinalIs B ch r w s.prep st.prep fs ∧
      (ch.party → ∃ y ∈ s.rows, Keeps (roleOf ch).2 y rows) ∧ Option.Rel MasksAre s.masks masks ∧
      (masks.isSome ↔ ch.party ∧ ch.place < C.T)
  | _ => False
/-- A party. From round 23 on the secret hk has left its first place. -/
def StageIs (p : party.Party E) : Stage ε ω → Prop
  | .early c hk st => ComIs p.committee c ∧ bytes p.lasting.val.val = hk ∧ p.trial = some upload.TRIAL_BOUND ∧ p.late = none ∧
      ∃ e ∈ p.early, PartyIs (·.channel) (EarlyIs U pl B c) e (some st)
  | .late st => bytes p.lasting.val.val = List.replicate 64 0 ∧ p.early = none ∧ ∃ s ∈ p.late, LateIs U s st
  | .over => bytes p.lasting.val.val = List.replicate 64 0 ∧ p.early = none ∧ p.late = none

/-! ## The coordinator -/
/-- G sums one field of the forms fs, as g does. -/
def Summing (G : gather.Gather) (g : Gather) (fs : List Form) : Prop :=
  G.fields.val.map fieldOf = g.fields ∧ partiesOf G.parties = g.parties ∧
  G.taken.val = (g.parties.places .all).map (fun j => decide (j ∉ g.owing)) ∧ G.entries.val.map (·.val) = [[]] ∧
  ∃ S, G.sums.val = [S] ∧ List.Forall₂ (fun (s : gather.Sum) (v : Form × ℕ) =>
    nats s.narrow.val = g.sum 0 (plain .summed fs .signers .signers) v.2 v.1 ∧ s.wide.val = []) S.val fs.zipIdx
structure OpenIs (l : coordinator.Late) (g : Open) : Prop where
  round : l.round.val = g.round ∧ 23 ≤ g.round ∧ g.round ≤ 32
  came : ∀ j y, g.came j = some y → j < (if g.round = 24 then g.com.T else g.com.N) ∧ Fits (g.own j ++ g.middle j ++ [.bytes g.points]) y
  taken : l.taken.val = upTo g.com.N fun j => decide (j ∉ g.owing)
  all : GatherIs l.all g.all
  uploads : if g.round = 24 ∨ g.round = 26 then ∃ G ∈ l.uploads, Summing G g.uploads (ofUploaders g.round) else l.uploads = none
  points : owned l.points.val = upTo g.com.T fun j => ((g.came j).getD []).drop (len (g.own j) + len (g.middle j))
def DeskIs (d : coordinator.Coordinator E) : Desk ε ω → Prop
  | .early c st => d.threshold.val = c.T ∧ d.parties.val = c.N ∧ c.Valid U ∧ d.late = none ∧
      ∃ e ∈ d.early, CoordinatorIs (·.channel) (EarlyIs U pl B c) e st
  | .late g => d.threshold.val = g.com.T ∧ d.parties.val = g.com.N ∧ g.com.Valid U ∧ d.early = none ∧ ∃ l ∈ d.late, OpenIs l g
  | .over => d.early = none ∧ d.late = none
def RepliesAre (r : coordinator.Replies) (R : Replies) : Prop := r.private.val.length = R.N ∧ r.last = R.last ∧
  ∀ j : Usize, j.val < R.N → coordinator.Replies.to r j ⦃ y => bytes y.val = R.reply j.val ⦄

/-! ## The claims -/
variable (run : Run ω)
/-- **A party.** It starts on any committee, names and task, at the seat σ that these give, and takes any bytes in each round.
The reference string c passes the test if it has entries for the layout and the parties. That it is then ready for the engine is a premise. -/
def PartyCalls : Prop := ∀ c : crs.Crs, let ready := Stocks c pl.layout none σ.signers
  (∀ (id : party.Identity) com C standing (y : Slice U8) fresh, ComIs com C → let kem := bytes id.kem_seed.val.val
    (C.Valid U → U.pub kem ∈ C.keys → σ = ⟨List.range' 1 C.N, C.keys.idxOf (U.pub kem), none⟩) →
    party.Party.start I c id com standing y fresh ⦃ r => Gives (fun x z => StageIs U pl B x.1 z.1 ∧ bytes x.2.val = z.2) r
      (Stage.start calls U ready kem (bytes id.lasting.val.val) C (names standing) (bytes y.val) (bytes fresh.val)) ⦄) ∧
  ∀ p st (y : Slice U8), (ready → B.Ready c) → StageIs U pl B p st → party.Party.round I p c y ⦃ r =>
    let z := st.round calls U En run ready (bytes y.val); Gives MoveIs r.1 z.1 ∧ StageIs U pl B r.2 z.2 ⦄
/-- **The coordinator**, on any committee, any place and any bytes. Replies::to is claimed at places below N alone, and it panics at others. -/
def DeskCalls : Prop :=
  (∀ com C, ComIs com C → (C.Valid U → σ = ⟨List.range' 1 C.N, 0, none⟩) → coordinator.Coordinator.start I com ⦃ r =>
    Gives (fun x z => DeskIs U pl B x.1 z.1 ∧ bytes x.2.val = z.2) r (Desk.start U C) ⦄) ∧
  ∀ d st, DeskIs U pl B d st → coordinator.Coordinator.owing I d ⦃ l => nats l.val = st.owing ⦄ ∧
    (∀ j (y : Slice U8), coordinator.Coordinator.take I d j y ⦃ r => let z := st.take j.val (bytes y.val)
      Gives (fun _ _ => True) r.1 z.1 ∧ DeskIs U pl B r.2 z.2 ⦄) ∧
    ∀ c, coordinator.Coordinator.close I d c ⦃ r => let z := st.close calls U En run (Stocks c pl.layout none σ.signers)
      Gives RepliesAre r.1 z.1 ∧ DeskIs U pl B r.2 z.2 ⦄
/-- The calls of a run, for any engine and program that meet Box and Runs on the crate's placement. -/
def Sessions : Prop := ∀ U, Lawful U → ∀ (E ε ω : Type) (I : engine.Engine E) (En : Engine ε ω) σ pl (B : Box I pl.layout En σ) run,
  layout.placement = ok pl → Runs pl B run → PartyCalls U pl B run ∧ DeskCalls U pl B run
/-- The inner call late::Late::round on the replies to rounds 23 to 31, which needs neither the engine nor the program. -/
def Rounds : Prop := ∀ U, Lawful U → ∀ s st (y : Slice U8), LateIs U s st → late.Late.impl.round s y ⦃ r =>
  Gives (fun x z => MoveIs x.2 z.1 ∧ Option.Rel (LateIs U) x.1 z.2) r (st.step calls U (bytes y.val)) ⦄
/-- The aborts that by_chance names: those of the engine that it names, and all others but Committee and FalseShares. -/
def ByChance : Prop := ∀ a, error.Abort.by_chance a ⦃ b => match a with
  | .Engine e => moulin_mpc.error.Abort.by_chance e = ok b
  | .Committee | .FalseShares => b = false
  | _ => b = true ⦄
/-- The end of a run. The table and the hash that the group key names can be read first. Share and tags leave only if no name
has their committee and number. -/
def Admits : Prop := ∀ (z : late.Stored) standing, late.Stored.impl.table z ⦃ y => y.val = z.table.val ⦄ ∧
  late.Stored.table_hash z = ok z.share.group.table ∧ late.Stored.admit z standing ⦃ r => r = if Taken (names standing) (bytes z.share.committee.val) z.share.party.val
    then .Err .Committee else .Ok ⟨z.table, z.share, z.tags, z.t0⟩ ⦄
end Refine.GraupelKeygen
