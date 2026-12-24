import Refine.MoulinUnaided.Statement.Forms
import Refine.MoulinUnaided.Statement.Tools
/-! # How the code's channels, replies and drivers read as those of the specification -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical

/-! ## Plain data -/
def sideOf : parties.Side → Side | .Signers => .signers | .New => .new | .All => .all
def partiesOf (p : parties.Parties) : Parties := ⟨p.kind = .Reshare, nats p.signers.val, p.new.val⟩
def titleOf : labels.Echo → Bytes
  | .Toss n => tossName n.val | .FinalCheck => ascii "final" | .SeedCommit => ascii "seed-commit"
  | .SeedOpen => ascii "seed-open" | .KeyCommit => ascii "key-commit" | .KeyOpen => ascii "key-open"
  | .ConvertCommit => ascii "convert-commit" | .ConvertOpen => ascii "convert-open" | .LoadCommit => ascii "load-commit"
  | .LoadOpen => ascii "load-open" | .Weights => ascii "weights" | .Handed => ascii "crs-seed" | .Stored => ascii "stored"
def fieldOf (f : wire.Field) : Field :=
  ⟨match f.route with
    | .Listed => .listed | .Summed => .summed | .Echo e => .echo (titleOf e) | .Handed => .handed
    | .Products => .products f.opened.val (nats f.held.val),
   formsOf f.entry.val, formsOf f.new_entry.val, sideOf f.from, sideOf f.to⟩
/-- The parts of a task: the protocol's name, kind, attempts, committee, S, the name of the stored share and a resharing's two hashes. -/
def partsOf (t : task.Task) : List Bytes :=
  [bytes t.design.val, le 1 (match t.kind with | .KeyGen => 1 | .Batch => 2 | .Reshare => 3), le 1 t.attempts.val, bytes t.committee.val,
    le 1 t.signers.val.length ++ (nats t.signers.val).flatMap (le 2), (t.name.map (bytes ·.val)).getD []] ++ (t.resharing.map (·.val.map (bytes ·.val))).getD []

/-! ## Sizes that the protocol keeps -/
def Parties.Fine (ps : Parties) : Prop := ps.signers.length ≤ 128 ∧ ps.new ≤ 128 ∧ (¬ ps.reshare → ps.new = 0)
/-- Forms are sane. Only lists and echoes have another form for new parties. Products go to S, and their sums fit a word. -/
def Field.Fine (f : Field) (ps : Parties) : Prop :=
  f.entry.length ≤ 256 ∧ f.newEntry.length ≤ 256 ∧ (∀ v ∈ f.entry ++ f.newEntry, v.Sane) ∧ (¬ f.Lists → f.newEntry = f.entry) ∧
  ∀ opened held, f.route = .products opened held → f.dst = .signers ∧ held.length = ps.signers.length ∧
    (∀ n ∈ opened :: held, n ≤ 2 ^ 28) ∧ ∃ v, f.entry = [v] ∧ (v.summed (ps.places f.src).length).bits < 64
/-- The vector fs holds these fields. A toss has one digit. -/
structure FieldsAre (fs : List wire.Field) (ps : Parties) (l : List Field) : Prop where
  (eq : fs.map fieldOf = l) (few : l.length ≤ 1024) (fine : ∀ f ∈ l, f.Fine ps) (digit : ∀ f ∈ fs, ∀ n, f.route = .Echo (.Toss n) → n.val ≤ 9)
/-- The entry x has the length that the field f names at place j, without the tags of an echo. -/
def Sized (ch : Chan) (f : Field) (x : Bytes) : Prop := ch.party → ch.place ∈ ch.parties.places f.src →
  x.length = len (match f.route with | .echo _ => f.entryOf ch.parties ch.place | _ => f.sent ch.parties ch.place)
structure RoundIs (R : channel.Round) (ch : Chan) (r : Round) : Prop where
  (fields : FieldsAre R.fields.val ch.parties r.fields) (data : owned R.data.val = r.data)
  (sized : List.Forall₂ (Sized ch) r.fields r.data)

/-! ## Channels and replies -/
structure ChannelIs (c : channel.Channel) (ch : Chan) : Prop where
  (parties : partiesOf c.parties = ch.parties) (fine : ch.parties.Fine) (place : c.place.val = ch.place)
  (sid : bytes c.sid.val = ch.sid) (dg : bytes c.digest.val = ch.dg) (party : c.is_party = ch.party)
  (next : c.next.val = ch.next) (task : c.task.map partsOf = ch.task)
  (listed : ∀ t ∈ c.task, t.signers = c.parties.signers) (crs : c.crs_seed.map (bytes ·.val) = ch.crs)
  kind : ch.crs = none → c.parties.kind ≠ .Batch
  keys : ch.party → ch.place ∈ ch.parties.places .all ∧ c.keys.val.length = 32 * (ch.parties.places .all).length ∧
    ∀ j ∈ ch.parties.others .all ch.place, ch.key j = ((bytes c.keys.val).drop (32 * j)).take 32
/-- The channel awaits the reply to r, and keeps its own entries of the fields that are listed. -/
def Awaits (c : channel.Channel) (ch : Chan) (r : Round) : Prop :=
  ∃ fs, c.waiting = some fs ∧ FieldsAre fs.val ch.parties r.fields ∧
    owned c.own.val = List.zipWith (fun f x => if f.Lists then x else []) r.fields r.data ∧ r.data.length = r.fields.length
def starts (l : List Bytes) : List ℕ := (l.map List.length).scanl (· + ·) 0
structure LandedIs (L : channel.Landed) (l : Landed) : Prop where
  (fields : FieldsAre L.fields.val l.parties l.fields) (parties : partiesOf L.parties = l.parties) (fine : l.parties.Fine)
  (common : bytes L.common.val = l.common.flatten ++ l.rest.getD []) (own : bytes L.private.val = l.own.flatten)
  (common_at : nats L.common_at.val = starts l.common) (own_at : nats L.private_at.val = starts l.own)
  (counts : l.common.length = l.fields.length ∧ l.own.length = l.fields.length)
  (thin : L.thin = l.rest.isSome) (rest : ∀ y ∈ l.rest, y.length = 64) (short : l.common.flatten.length ≤ 2 ^ 60)
/-- Each field that ch reads has its form. -/
def Landed.Formed (l : Landed) (ch : Chan) : Prop := l.parties = ch.parties ∧ ∀ i f, l.fields[i]? = some f →
  ((ch.party → f.ReadBy ch.parties ch.place) → Fits (f.common ch.parties) (l.common.getD i [])) ∧
  (ch.party → Fits (f.own ch.parties ch.place) (l.own.getD i []))
structure GatherIs (G : gather.Gather) (g : Gather) : Prop where
  (fields : FieldsAre G.fields.val g.parties g.fields) (parties : partiesOf G.parties = g.parties) (fine : g.parties.Fine)
  (taken : G.taken.val = (g.parties.places .all).map fun j => decide (j ∉ g.owing)) (none : G.none.val = [])
  came : ∀ j y, g.came j = some y → j ∈ g.parties.places (senders g.fields) ∧ Fits (g.fields.flatMap (·.sent g.parties j)) y
  kept : List.Forall₂ (fun (x : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec gather.Sum) (y : Field × ℕ) =>
      match y.1.route with
      | .summed | .products .. => x.1.val = [] ∧ List.Forall₂ (fun (s : gather.Sum) (v : Form × ℕ) =>
          (nats s.narrow.val, nats s.wide.val) = if (v.1.summed (g.parties.places y.1.src).length).bits < 64
            then (g.sum y.2 y.1 v.2 v.1, []) else ([], g.sum y.2 y.1 v.2 v.1)) x.2.val y.1.entry.zipIdx
      | _ => x.2.val = [] ∧ owned x.1.val = (g.parties.places .all).map (g.piece y.2))
    (G.entries.val.zip G.sums.val) g.fields.zipIdx
  lengths : G.entries.val.length = G.sums.val.length

/-! ## Results and drivers -/
/-- Both give related values, or both give the same abort. -/
def Ends {α β : Type} (R : α → β → Prop) : core.result.Result α Abort → Except Abort β → Prop
  | .Ok a, .ok b => R a b | .Err e, .error e' => e = e' | _, _ => False
def StepIs {A A' : Type} (R : A → A' → Prop) : session.Step A → Step A' → Prop
  | .Send y, .send z | .Last y, .last z => bytes y.val = z
  | .Store x y, .store w z => bytes (alloc.vec.Vec.val x) = w ∧ bytes y.val = z
  | .Listen, .listen => True | .Done a, .done b => R a b | _, _ => False
variable {S σ : Type} (chan : S → channel.Channel) (Is : S → Chan → σ → List Field → Prop)
/-- A party of the code, where Is relates its session to the state σ that awaits these fields. -/
def PartyIs (p : session.Party S) (st : Option (Party σ)) : Prop := Option.Rel (fun s st =>
  ChannelIs (chan s) st.ch ∧ st.ch.party ∧ Awaits (chan s) st.ch st.waiting ∧ Is s st.ch st.state st.waiting.fields) p.session st
def CoordinatorIs (c : session.Coordinator S) (st : Coordinator σ) : Prop := match c.gather, st.gather with
  | none, none => True
  | some G, some g => GatherIs G g ∧ g.parties = st.ch.parties ∧ ChannelIs (chan c.session) st.ch ∧ ¬ st.ch.party ∧
      c.last = st.last ∧ Is c.session st.ch st.state g.fields
  | _, _ => False

variable [X : Ext]
def TurnIs {B B' : Type} (R : B → B' → Prop) (t : session.Turn B) (T : Turn B') : Prop :=
  nats t.readers.val = T.readers ∧ Option.Rel R t.done T.done ∧
    ∀ j, session.Replies.to t.replies j ⦃ y => bytes y.val = T.reply j.val ⦄
/-- Hash, G and PRF under their labels, on the encoded parts, from the functions that the class Ext holds. -/
def calls : Calls where
  hash s ps := X.hash (encode ((ascii "moulin-" ++ s) :: ps))
  g s ps := X.g (ascii "moulin-" ++ s) (encode ps)
  prf k s ps := X.prf k (ascii "moulin-" ++ s) (encode ps)
variable {C A B A' B' : Type} (I : session.Session S C A B) (O : Calls) (spec : Session σ A' B') (ctx : C)
/-- On any bytes, a party's call returns the step or the abort of the specification, and the state after it. -/
def PartyMeets (R : A → A' → Prop) : Prop := ∀ p st (y : Slice U8), PartyIs chan Is p st →
  session.Party.round I p ctx y ⦃ r => Ends (StepIs R) r.1 (Party.round O spec st (bytes y.val)).1 ∧
    PartyIs chan Is r.2 (Party.round O spec st (bytes y.val)).2 ⦄
/-- On any bytes, a party whose context does not serve its session refuses the call and stays as it was. -/
def PartyWaits : Prop := ∀ p st (y : Slice U8), PartyIs chan Is p st →
  session.Party.round I p ctx y ⦃ r => r.1 = .Err (if st.isSome then .Task else .OutOfTurn) ∧ r.2 = p ⦄
/-- The same as PartyMeets for the coordinator's calls, on any place and any bytes. -/
def CoordinatorMeets (R : B → B' → Prop) : Prop := ∀ c st, CoordinatorIs chan Is c st →
  session.Coordinator.owing I c ⦃ l => nats l.val = st.owing ⦄ ∧
  (∀ j (y : Slice U8), session.Coordinator.take I c j y ⦃ r => Ends (fun _ _ => True) r.1 (st.take j.val (bytes y.val)).1 ∧
    CoordinatorIs chan Is r.2 (st.take j.val (bytes y.val)).2 ⦄) ∧
  session.Coordinator.close I c ctx ⦃ r => Ends (TurnIs R) r.1 (st.close O spec).1 ∧ CoordinatorIs chan Is r.2 (st.close O spec).2 ⦄
/-- What the products decode to has the lengths that each field of products names. -/
def Hands (g : Gather) (handed : List (List Fp)) : Prop :=
  ∀ f ∈ g.fields, ∀ opened held, f.route = .products opened held → handed.map List.length = opened :: held
/-- The calls that all sessions share, for up to 128 signers and 128 new parties and for rounds whose fields meet FieldsAre, with at least one field in the
round that fixes sid: a party's message, its checks on any reply, its
zero-shares, and the coordinator's reply. -/
def Channels : Prop := Wide → let O := calls
  (∀ c ch, ChannelIs c ch → ch.party →
    (∀ R r, RoundIs R ch r → channel.Channel.send c R ⦃ x => ChannelIs x.2 ch.sent ∧ Awaits x.2 ch.sent r ∧
      x.1.map (bytes ·.val) = if ch.place ∈ ch.parties.places (senders r.fields) then some (ch.message O r) else none ⦄) ∧
    ∀ r (y : Slice U8), Awaits c ch r → (ch.task ≠ none → r.fields ≠ []) → channel.Channel.receive c y ⦃ x =>
      Ends (fun L l => LandedIs L l.1 ∧ ChannelIs x.2 l.2) x.1 (ch.receive O r (bytes y.val)) ⦄) ∧
  (∀ c ch s (label : Str) (input : Slice _), ChannelIs c ch → bytes label.val = purpose s → input.val.length = 1 ∨ input.val.length = 2 →
    (∀ (x : Slice U64) (v : List Fp), Holding x.val v → v.length ≤ 2 ^ 32 → channel.Channel.add_zero
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar c label input x ⦃ z => Holding z.val (ch.pad O s (owned input.val) v) ⦄) ∧
    ∀ (x : Slice U32) (v : List Fq), Holding x.val v → v.length ≤ 2 ^ 32 → channel.Channel.add_zero
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar c label input x ⦃ z => Holding z.val (ch.pad O s (owned input.val) v) ⦄) ∧
  ∀ G g (v : alloc.vec.Vec (alloc.vec.Vec U64)) handed, GatherIs G g → g.owing = [] → Hands g handed →
    List.Forall₂ (fun x y => Holding x.val y) v.val handed → gather.Gather.close G v ⦃ r => LandedIs r.1 (g.landed handed) ∧
      session.Replies.of r.1 r.2 ⦃ t => ∀ j, session.Replies.to t j ⦃ y => bytes y.val = g.reply handed O j.val ⦄ ⦄ ⦄
end Refine.MoulinUnaided.Wire
