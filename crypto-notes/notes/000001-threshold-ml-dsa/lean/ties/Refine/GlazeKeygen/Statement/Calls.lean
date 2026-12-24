import Refine.GlazeKeygen.Statement.Store
import Refine.GlazeDealer.Statement.Keys
import Rust.GlazeKeygen.Funs
/-! # The calls of the crate glaze-keygen compute the text

The translation reads the jobs of the workers in turn on whole blocks, for any count that the workers name, and an allocator that never
refuses. The shipped each and keep_all, which start the jobs and cut the blocks among them, are not translated. -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_keygen Finset
open Common (Bytes Fq)
open Refine.Glaze (Runs Words64 ip strs text keyOf setting MadeListed)
open Refine.Glaze.Dealer (KeyIs Tables Installed)
open Refine.Glaze.Play (Start Keeps)
open Refine.Pingo (P Crypto Obeys Res lex)
open Glaze.Start (reciprocal root)
open List (Forall₂)

/-- The call x gives the value or the refusal of p on the bytes b. It fails to end only where p does. -/
def Does {α β : Type} (x : Result (core.result.Result α pingo.Abort)) (p : P β) (b : Bytes) (R : α → β → Prop) : Prop :=
  Runs x (p b).run (Res fun r y => R r y.1)
/-- The call count of the workers returns. It may name any number, the same at each call. -/
def Returns {W : Type} (I : Workers W) (w : W) : Prop := I.count w ⦃ _ => True ⦄

/-! ## Shares and rests -/

structure IsClass (x : class.Class) (c : Class) : Prop where
  listed : classOf (nats x.list.rows.val) (nats x.list.sets.val) = some c
  rows : x.rows.val = c.rows.map (·.1) ∧ nats x.sizes.val = c.sizes
  levels : x.levels.val.map (nats ·.val) = (List.range' 1 c.m).map fun s => [(c.level s).1, (c.level s).2]
  centre : x.centre.map (nats ·.val) = if c.Recentred then some [c.own.1, c.own.2] else none
/-- The sums over all draws: the dealt pieces, f modulo q, and Sum(i, j) for the other parties and then for i, modulo 2^32. -/
def IsTotals (t : rests.Totals) (k : Held) : Prop :=
  t.carried.val.val.map ip = polysOf k.c.polys k.dealt ++ polysOf k.c.polys (fun e => (k.weighed e).val) ∧
  t.common.val.val.flatMap (ints ·.val) = (k.others ++ [k.i]).flatMap fun j => (List.range (256 * k.c.polys)).map fun e => (k.common j e).bmod (2 ^ 32)
/-- **Both programs give ShareAndRest** (Lemma D (c)), on all seeds, or refuse if a draw fails. The second gives the
rests of all sets of each listed size, in the order of their idle parties. -/
def Programs : Prop := ∀ [pingo.Keys] (x : class.Class) (k : Held) sid salt (i : Usize) (seeds : Slice U8) W (I : Workers W) w,
  Words64 → IsClass x k.c → bytes sid.val = k.sid → bytes salt.val = k.salt → i.val = k.i → k.i < k.c.N → bytes seeds.val = k.seeds →
  (∀ H ∈ k.held, (k.seed H).length = 32) → Returns I w → draws.Source.new x sid salt i ⦃ source =>
    (∀ (asked : Slice U32) (sets : List (Finset ℕ)), nats asked.val = sets.map word → sets.length ≤ 2 ^ 30 →
      (∀ S ∈ sets, S ⊆ range k.c.N ∧ k.i ∈ S ∧ #S ∈ k.c.sizes) → rests.direct I source seeds asked w ⦃ r => if k.Good then
        ∃ d, r = .Ok d ∧ IsTotals d.totals k ∧ ∀ (n : Usize), ∀ S ∈ sets[n.val]?,
          d.share n ⦃ y => y.val.map ip = polysOf k.c.polys (k.share S) ⦄ ∧ d.rest n ⦃ y => y.val.map ip = polysOf k.c.polys (k.rest S) ⦄
        else r = .Err .Own ⦄) ∧
    rests.all I source seeds w ⦃ r => if k.Good then ∃ a, r = .Ok a ∧ IsTotals a.totals k ∧
        ∀ (n h : Usize) (out : Slice Glaze.Ints), ∀ size ∈ k.c.sizes[n.val]?, ∀ idle ∈ (lex k.others (k.c.N - size))[h.val]?,
          out.length = k.c.polys → a.rest n h out ⦃ y => y.val.map ip = polysOf k.c.polys (k.rest {u ∈ range k.c.N | ¬ idle.testBit u}) ⦄
      else r = .Err .Own ⦄ ⦄
/-- **The bounds of Lemma D (b)** hold on each class, whatever the seeds. -/
def Bounds : Prop := ∀ rows sets (k : Held), classOf rows sets = some k.c → k.i < k.c.N → (∀ G ∈ k.groups, ∀ e, |k.value G e| < 2 ^ 13) ∧
  (∀ s e, ∑ G ∈ k.groups with #G = s, |k.value G e| < 2 ^ 29) ∧
  ∀ S ⊆ range k.c.N, k.i ∈ S → #S ∈ k.c.sizes → ∀ e,
    |k.share S e| < 2 ^ 41 ∧ |k.rest S e| < 2 ^ 24 ∧ |2 ^ 30 * k.share S e - k.c.D * k.acc S e| < 2 ^ 54

/-! ## The rounds -/

/-- **start and reply compute the five rounds**, on any bytes, with no panic. They fail to end only where a mask does. -/
def Generates : Prop := ∀ [pingo.Keys] C, Obeys C → Words64 → ∃ Stands : run.KeyGen → Run → Prop,
  (∀ seed (i : Usize) (desc : Slice U8) (count : U32) fresh, Does (run.KeyGen.start seed i desc count fresh)
    (begin C (bytes seed.val) i.val (bytes desc.val) count.val (bytes fresh.val)) [] fun r y => Stands r.1 y.1 ∧ bytes r.2.val = y.2) ∧
  ∀ x r (msg : Slice U8) W (I : Workers W) w, Stands x r → Returns I w → Does (run.KeyGen.reply I x msg w) (r.reply C) (bytes msg.val) fun
    | .Send x' out, .inl y => Stands x' y.1 ∧ bytes out.val = y.2
    | .Certify record stored sig, .inr y => bytes record.val = y.1 ∧ bytes stored.val.val = y.2.1 ∧ bytes sig.val = y.2.2
    | _, _ => False
/-- **The relay computes its rounds and the record**, on any messages. A refusal changes nothing. -/
def Relays : Prop := ∀ [pingo.Keys] C, Obeys C → Words64 → ∃ Stands : run.Relay → Setup → List Bytes → Prop,
  (∀ desc : Slice U8, Does (run.Relay.new desc) (setup C (bytes desc.val)) [] fun r s => Stands r s []) ∧
  ∀ x s seen, Stands x s seen → Does x.record (s.relayed seen) [] (fun r y => bytes r.val = y) ∧
    ∀ messages : Slice (Glaze.Vec U8), Runs (x.round messages) (s.relay seen (messages.val.map text) []).run fun r y =>
      Res (fun a b => a.val.map text = b.1.2 ∧ Stands r.2 s (seen ++ [b.1.1])) r.1 y ∧ (¬ y.isOk → r.2 = x)

/-! ## Records, stores and keys -/

/-- The public part of a record. -/
def IsPublic (p : glaze.fips.Public) (x : Record) : Prop := p.format = x.s.c.first.format ∧ KeyIs _ p (x.s.c.matrix x.rho) ∧
  bytes p.rho.val = x.rho ∧ text p.pk = x.pk ∧ p.t0.val.map ip = x.t0
/-- The group of a record at the row r, with the tables of a file if the row is centred. -/
structure IsGroup [glaze.Ext] (g : glaze.session.Group) (x : Record) (r : glaze.params.Row) (tables : Option glaze.centred.Installed) : Prop where
  parts : g.row = r ∧ IsPublic g.public x ∧ g.centre.map (·.val.map ip) = x.centre ∧ g.proof.lambda.val = x.s.level ∧ g.per_block = r.per_block
  derived : glaze.params.derive r = .ok g.derived ∧ glaze.nonce.Samplers.new g.derived = .ok g.samplers
  steering : g.«name» = tables.map (·.«name») ∧ ∀ t ∈ tables, g.steering = t.table
  made : ∀ file, Installed r g.public file tables → ∃ A L, HEq A (x.s.c.matrix x.rho) ∧ MadeListed g A L file
/-- The key holds the values y, the pair keys, the list and the name of the public key, and what key::shape forms. -/
structure IsKey (reciprocal root : Start) (st : Store) (K : glaze.session.Key) (y : Key) : Prop where
  names : K.id.val = st.i ∧ nats K.set.val = y.set ∧ bytes K.group.val = st.x.«name» ∧ (keyOf K).list = some (st.c.numbers, st.c.sets)
  values : (keyOf K).share = polysOf st.c.polys y.share ∧ K.tested.rest.x.val.map ip = polysOf st.c.polys y.rest ∧
    K.scale.val = st.c.D ∧ K.tested.rest.scale = K.scale ∧ strs K.pairs.val = (List.range st.c.N).map st.pair
  tested : (keyOf K).kappa = y.kappa ∧ Keeps reciprocal root y.row.1 y.row.2 K.tested.rest K.tested.kappa K.tested
def asks (a : List (U8 × Slice Usize)) : List (ℕ × List ℕ) := a.map fun x => (x.1.val, nats x.2.val)

/-- **enrol, Class::new, describe, kid and name compute their texts.** The list is one that List::new gives. -/
def Describes : Prop := ∀ [pingo.Keys] C, Obeys C → Words64 → (∀ seed, store.enrol seed ⦃ r => text r = enrolled C (bytes seed.val) ⦄) ∧
  (∀ (l : glaze.list.List) c, Glaze.Listed.CheckList c (nats l.rows.val) (nats l.sets.val) →
    class.Class.new l ⦃ o => Option.Rel IsClass o (classOf (nats l.rows.val) (nats l.sets.val)) ⦄ ∧
    ∀ (level : U8) (keys : Slice (Glaze.Vec U8)), keys.length ≤ 2 ^ 32 → Does (store.describe l level keys)
      (described C (nats l.rows.val) (nats l.sets.val) level.val (keys.val.map text)) [] fun r y => text r = y) ∧
  (∀ record : Slice U8, store.kid record ⦃ r => bytes r.val = kidOf (bytes record.val) ⦄) ∧
  ∀ desc record : Slice U8, Does (store.«name» desc record) (named C (bytes desc.val) (bytes record.val)) [] fun r y => bytes r.val = y
/-- **verify and load compute (G8) and Load on any bytes. A record gives its names, its public part and its groups, and a store
gives the keys of the text**. If the memory of a store
changes so that (G9) fails, keys refuses each request that (G10) admits. -/
def Loads : Prop := ∀ [pingo.Keys] C, Obeys C → Words64 →
  ∃ (IsRecord : store.Record → Record → Prop) (IsStore : store.Store → Store → Prop),
  (∀ (desc record cert : Slice U8) kid, Does (store.verify desc kid record cert)
    (verified C (bytes desc.val) (bytes kid.val) (bytes record.val) (bytes cert.val)) [] IsRecord) ∧
  (∀ (desc stored cert : Slice U8) kid (i : Usize), Does (store.load desc (kid, i) stored cert)
    (loaded C (bytes desc.val) (bytes kid.val) i.val (bytes cert.val)) (bytes stored.val) IsStore) ∧
  (∀ r x, IsRecord r x → store.Record.impl.kid r ⦃ y => bytes y.val = x.kid ⦄ ∧
    r.list ⦃ l => nats l.rows.val = x.s.c.numbers ∧ nats l.sets.val = x.s.c.sets ⦄ ∧
    r.public ⦃ p => IsPublic p x ∧ ∀ n tables, r.group n tables ⦃ y =>
      if ∃ ρ ∈ x.s.c.rows, ρ.1.number = n ∧ Tables ρ.1 p tables then
        ∃ g, y = .Ok ⟨g⟩ ∧ g.public = p ∧ ∃ ρ ∈ x.s.c.rows, ρ.1.number = n ∧ IsGroup g x ρ.1 tables
      else y = .Err .Refused ⦄ ⦄) ∧
  ∀ s st, IsStore s st → store.Store.impl.record s ⦃ r => IsRecord r st.x ⦄ ∧
    ∀ (asked : Slice (U8 × Slice Usize)) W (I : Workers W) w, asked.length ≤ 2 ^ 30 → Returns I w →
      Does (s.keys I asked w) (st.keys (asks asked.val)) [] (fun K y => Forall₂ (IsKey reciprocal root st) K.val y) ∧
      ∀ record body tag rows, ∀ b : Glaze.Vec U8, text b = record ++ body ++ tag → record.length = st.x.bytes.length → body.length = st.body.length →
        tag.length = 32 → ¬ (kidOf record = st.x.kid ∧ tag = tagOf st.x.kid st.i body) →
        ((asks asked.val).mapM st.admit []).run = some (.ok rows) → store.Store.keys I { s with kept := ⟨b⟩ } asked w = .ok (.Err .Test)
/-- **take moves a key out**, and leaves a key of zeros that fits no group. -/
def Takes : Prop := ∀ [pingo.Keys] (K : store.Keys) (n : Usize), K.take n ⦃ r => r.1 = K.val[n.val]? ∧ (r.1 = none → r.2 = K) ∧
  ∀ k ∈ r.1, ∃ e, r.2.val = K.val.set n.val e ∧ e.share.val = [] ∧ e.pairs.val = [] ∧ e.tested.rest.x.val = [] ∧ ip e.tested.kappa = 0 ∧
    Glaze.Nonce.wideOf e.tested.inverse = 0 ∧ Glaze.Nonce.wideOf e.tested.phi = 0 ∧ ∀ O g, ¬ (keyOf e).Fits O (setting g) ⦄
/-- **Each key of a loaded store meets what Refine.Glaze asks of a key**, in the group that its record gives at its row. The tag has
no key, so this ties neither share nor pair keys to the public key. -/
def Feeds : Prop := ∀ [pingo.Keys] C desc filed stored cert s asked W (I : Workers W) w K n tables g file, Obeys C →
  Words64 → asked.length ≤ 2 ^ 30 → Returns I w →
  store.load desc filed stored cert = .ok (.Ok s) → s.keys I asked w = .ok (.Ok K) → s.record.group n tables = .ok (.Ok ⟨g⟩) →
  Installed g.row g.public file tables → ∃ A L, MadeListed g A L file ∧ ∀ k ∈ K.val, k.tested.row = n → (keyOf k).Ok ∧
    Glaze.Nonce.KeyIn (setting g).l (setting g).k (Glaze.Nonce.restOf k.tested) ∧
    (∀ O : Glaze.Outside, O.H = Glaze.cshake → (keyOf k).Fits O (setting g)) ∧ ((keyOf k).apart = true → (keyOf k).Sound (setting g))

end Refine.GlazeKeygen
