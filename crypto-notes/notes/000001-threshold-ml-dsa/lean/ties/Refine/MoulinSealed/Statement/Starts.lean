import Refine.MoulinSealed.Statement.Party
/-! # The claims on the first calls, and on the layer when it is off -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_majority
variable {G : Setup} (R : Reading G) (i : Party G) (keys : Party G → Dig) (hedge : Dig)

/-- The committee has the form of this crate. -/
def Own (c : committee.Committee) : Prop := c.form.version.val = suite.VERSION.val
/-- The committee lists n keys after three bytes, of which the second is n. -/
def KeysIn (c : committee.Committee) (n : ℕ) : Prop :=
  c.form.header.val = 3 ∧ 3 + 1568 * n ≤ c.bytes.val.length ∧ ((bytes c.bytes.val).getD 1 0).val = n
def keyOf (c : committee.Committee) (index : ℕ) : Bytes := ((bytes c.bytes.val).drop (3 + 1568 * (index - 1))).take 1568
/-- The bytes of the model's draw: the nonce and then the secret. -/
def drawnBytes (s : Sealed.Source) : Bytes := List.ofFn (R.asks i keys hedge (.nonce s)) ++ List.ofFn (R.point (.secret (R.point (.draw hedge s)) i s.1))
/-- The channel before the first message. -/
def Fresh (ch : channel.Channel) (g : group.Group) (me : ℕ) (pairKeys : Bytes) : Prop :=
  ch.group = g ∧ ch.me.val = me ∧ ch.round.val = 1 ∧ bytes (show Octets from ch.pair_keys).val = pairKeys ∧ ch.tail.val = [] ∧ ch.fields.val = []
section
variable (g : group.Group) (old new : committee.Committee)
def placeCount : ℕ := g.old.val.length + g.new.val
def indexAt (p : ℕ) : ℕ := (nats (g.old.val ++ g.joining.val)).getD p 0
def keyAt (p : ℕ) : Bytes := keyOf (if p < g.old.val.length then old else new) (indexAt g p)
def numberAt (p : ℕ) : Bytes := le 2 (indexAt g p + if p < g.old.val.length then 0 else 128)
/-- The places of the group hold indices of their committees. -/
def Indexed : Prop := ∃ n n', KeysIn old n ∧ KeysIn new n' ∧ g.new.val = g.joining.val.length ∧ placeCount g ≤ 256 ∧
  (∀ x ∈ nats g.old.val, 1 ≤ x ∧ x ≤ n) ∧ ∀ x ∈ nats g.joining.val, 1 ≤ x ∧ x ≤ n'
/-- The last old or new place whose key is own, and the places that it greets. -/
def placeWith (joins : Bool) (own : Bytes) : Option ℕ :=
  ((List.range (placeCount g)).filter fun p => decide (g.old.val.length ≤ p) = joins ∧ keyAt g old new p = own).getLast?
def greets (me : ℕ) : List ℕ :=
  if 0 < g.new.val ∧ me < g.old.val.length then List.range' g.old.val.length g.new.val else (List.range (placeCount g)).filter (· ≠ me)
end

structure StartClaim : Prop where
  /-- The channel and the first entries of key generation and resharing, or a refusal if no place has the own key or a key fails its test. The coins for each receiver follow from the secret, the task, both numbers
  and its key, and the nonce is the first entry. -/
  greet : letI := R.X.ext; ∀ (t : committee.Task) old new joins kem (held : Octets) (draw : Slice U8) (w : Octets), Sized R.X.K → Indexed t.group old new →
    t.write = .ok w → 64 ≤ draw.val.length → (∀ a b, ∃ q, pairs.Greeting.fields t.group a b = .ok q) →
    pairs.Greeting.sealed t old new joins kem held draw ⦃ r => match placeWith t.group old new joins (R.X.K.gen (digest kem)).1 with
      | none => r = .Err .Task
      | some me => let key := keyAt t.group old new
        let made (p : ℕ) := R.X.K.enc (key p) (first 32 (R.X.prfOf ((bytes draw.val).drop 64) "sealed coins" [bytes w.val, numberAt t.group me, numberAt t.group p, key p]))
        if ∀ p ∈ greets t.group me, R.X.K.key (key p) then ∃ ch h fields nonce, r = .Ok (ch, h, fields) ∧
          Fresh ch t.group me (if held.val = [] then List.replicate (64 * placeCount t.group) 0 else bytes held.val) ∧ h.kem_seed = kem ∧
          bytes h.sent.val = (greets t.group me).flatMap (fun p => (made p).1) ∧
          bytes (show Octets from h.secrets).val = (greets t.group me).flatMap (fun p => List.ofFn (made p).2) ∧
          bytes nonce.val = (bytes draw.val).take 64 ∧ pairs.Greeting.fields t.group nonce h.sent.deref = .ok fields ∧ fields.2.val.head? = some nonce
        else r = .Err .Task ⦄
  /-- Key generation takes its own sealed task alone, draws as an old party, and keeps the secret for the wide masks. -/
  key : letI := R.X.ext; ∀ c kem (task : Slice U8) x s t t' (w : Octets), (¬ Own c → sealed.party.KeyGen.start c kem task x ⦃ r => r = .Err .Task ⦄) ∧
    (Own c → committee.Task.keygen c = .ok t → sealed.sealed_task t = .ok t' → t'.write = .ok w →
      (w.val ≠ task.val → sealed.party.KeyGen.start c kem task x ⦃ r => r = .Err .Task ⦄) ∧
      ∀ (drawn : Octets) q, w.val = task.val → Sized R.X.K → SourceIs x hedge s → R.key i = (R.X.K.gen (digest kem)).1 → R.purpose = [kindByte t'.group.kind, 0] →
        bytes drawn.val = drawnBytes R i keys hedge s → pairs.Greeting.sealed t' c c false kem (alloc.vec.Vec.new U8) drawn.deref = .ok q →
        match q with
        | .Err a => sealed.party.KeyGen.start c kem task x ⦃ r => r = .Err a ⦄
        | .Ok (ch, h, fields) => ∀ p m, keygen.KeyGen.new c ch h fields = .ok (p, m) →
          sealed.party.KeyGen.start c kem task x ⦃ r => ∃ z, r = .Ok (z, m) ∧ z.inner = { p with task := t' } ∧ Waits z.layer none ∧
            bytes (show Octets from z.layer.secret).val = (bytes drawn.val).drop 64 ⦄)
  /-- A batch takes a committee of this form and a task with the part sealed, and reads the rest as the inner task. -/
  batch : letI := R.X.ext; ∀ share (task : Slice U8) x,
    (¬ Own share.public.committee ∨ ¬ encode [text "sealed"] <:+ bytes task.val → sealed.party.PrepareEither.start share task x ⦃ r => r = .Err .Task ⦄) ∧
    ∀ (inner : Slice U8) o, Own share.public.committee → bytes task.val = bytes inner.val ++ encode [text "sealed"] →
      committee.Task.read_batch inner share.public = .ok o → sealed.party.PrepareEither.start share task x =
        o.elim (.ok (.Err .Task)) fun t => sealed.party.Prepare.start_on prepare.Either.Insts.Moulin_majorityPrepareProgram share t x
  /-- The inner batch tests the place and the task, gives the nonce to the call new, and keeps the draw for its seeds. -/
  inner : letI := R.X.ext; ∀ {P : Type} (I : prepare.Program P) share (t : committee.Task) (draw : Octets) me n b, prepare.place_of t.group share.index = .ok me →
    t.group.size = .ok n → t.suits share.public = .ok b → (¬ (me < n ∧ b) → prepare.Prepare.start_sealed I share t draw ⦃ r => r = .Err .Task ⦄) ∧
    ∀ held ch (nonce : Slice U8) p m, me < n → b → prepare.placed share t.group = .ok held → channel.Channel.new t.group me held = .ok ch →
      nonce.val = draw.val.take 64 → 64 ≤ draw.val.length → prepare.Prepare.new I t ch share.public.key nonce (alloc.vec.Vec.new U8) = .ok (p, m) →
      2944 ≤ (show alloc.vec.Vec _ from share.mod_p).val.length → 1280 ≤ (show alloc.vec.Vec _ from share.mod_q).val.length →
      prepare.Prepare.start_sealed I share t draw ⦃ r => ∃ (a : alloc.vec.Vec _) (c : alloc.vec.Vec _), r = .Ok ({ p with share := a, share_q := c, draw := draw }, m) ∧
        a.val = (show alloc.vec.Vec _ from share.mod_p).val.take 2944 ∧ c.val = (show alloc.vec.Vec _ from share.mod_q).val.take 1280 ⦄
  /-- A resharing takes two committees of this form with no key in common, and a task with the part sealed. -/
  move : letI := R.X.ext; ∀ (task : Slice U8) (old : committee.Shared) new n n', KeysIn old.committee n → KeysIn new n' →
    let apart := Own old.committee ∧ Own new ∧ ∀ a ∈ Finset.Icc 1 n', ∀ b ∈ Finset.Icc 1 n, keyOf new a ≠ keyOf old.committee b
    (¬ apart ∨ ¬ encode [text "sealed"] <:+ bytes task.val → sealed.party.Reshare.task task old new ⦃ r => r = .Err .Task ⦄) ∧
    ∀ (inner : Slice U8) o, apart → bytes task.val = bytes inner.val ++ encode [text "sealed"] → committee.Task.read_reshare inner old new = .ok o →
      sealed.party.Reshare.task task old new = o.elim (.ok (.Err .Task)) fun t => .Ok <$> sealed.sealed_task t
  /-- An old party draws as such, must stand at the place of its share, and hands the share to the inner session. -/
  give : letI := R.X.ext; ∀ share new kem task x s o, sealed.party.Reshare.task task share.public new = .ok o → match o with
    | .Err a => sealed.party.Reshare.give share new kem task x ⦃ r => r = .Err a ⦄
    | .Ok t => ∀ held (drawn : Octets) q, Sized R.X.K → SourceIs x hedge s → R.key i = (R.X.K.gen (digest kem)).1 → R.purpose = [kindByte t.group.kind, 0] →
      bytes drawn.val = drawnBytes R i keys hedge s → prepare.placed share t.group = .ok held →
      pairs.Greeting.sealed t share.public.committee new false kem held drawn.deref = .ok q → match q with
      | .Err a => sealed.party.Reshare.give share new kem task x ⦃ r => r = .Err a ⦄
      | .Ok z => ∀ b, t.group.point z.1.me = .ok b → (b ≠ share.index → sealed.party.Reshare.give share new kem task x ⦃ r => r = .Err .Task ⦄) ∧
        ∀ p m, b = share.index → reshare.Reshare.new t share.public new z = .ok (p, m) → sealed.party.Reshare.give share new kem task x ⦃ r =>
          ∃ y, r = .Ok (⟨{ p with held := (share.mod_p, share.mod_q) }, y⟩, m) ∧ Waits y none ⦄
  /-- A new party draws under the other purpose. -/
  take : letI := R.X.ext; ∀ old new kem task x s o, sealed.party.Reshare.task task old new = .ok o → match o with
    | .Err a => sealed.party.Reshare.take old new kem task x ⦃ r => r = .Err a ⦄
    | .Ok t => ∀ (drawn : Octets) q, Sized R.X.K → SourceIs x hedge s → R.key i = (R.X.K.gen (digest kem)).1 → R.purpose = [kindByte t.group.kind, 1] →
      bytes drawn.val = drawnBytes R i keys hedge s → pairs.Greeting.sealed t old.committee new true kem (alloc.vec.Vec.new U8) drawn.deref = .ok q → match q with
      | .Err a => sealed.party.Reshare.take old new kem task x ⦃ r => r = .Err a ⦄
      | .Ok z => ∀ p m, reshare.Reshare.new t old new z = .ok (p, m) → sealed.party.Reshare.take old new kem task x ⦃ r => ∃ y, r = .Ok (⟨p, y⟩, m) ∧ Waits y none ⦄

/-- With the layer off, each wrapper answers as its inner call does on the same bytes. The last message of an old party in a resharing also empties the pair keys of the run. -/
structure OffClaim : Prop where
  made : letI := R.X.ext; (∀ {P : Type} (I : prepare.Program P) p, sealed.party.Prepare.unsealed I p ⦃ s => s.inner = p ∧ s.layer.on = false ∧ s.failed = false ⦄) ∧
    (∀ p seed, sealed.party.KeyGen.unsealed p seed ⦃ s => s.inner = p ∧ s.layer.on = false ∧ (show Octets from s.layer.secret).val = seed.val ⦄) ∧
    ∀ p, sealed.party.Reshare.unsealed p ⦃ s => s.inner = p ∧ s.layer.on = false ⦄
  batch : letI := R.X.ext; ∀ {P : Type} (I : prepare.Program P) s incoming, s.layer.on = false →
    (∀ q, s.failed = false → prepare.Prepare.round I s.inner incoming = .ok q → sealed.party.Prepare.round I s incoming ⦃ r =>
      r = (q.1, ⟨q.2, s.layer, !(q.1 matches .Ok (.Send _))⟩) ⦄) ∧ sealed.party.Prepare.disclose I s = prepare.Prepare.disclose I s.inner ∧
    ∀ ch m, sealed.party.Prepare.last I s ch m = .ok (m, s)
  /-- Key generation hands on its seed in round 23, and zeros in each other round. -/
  key : letI := R.X.ext; ∀ (s : sealed.party.KeyGen) incoming, s.layer.on = false → s.confirm incoming = s.inner.confirm incoming ∧
    ∀ (seed : Array U8 64#usize) q, let due := s.inner.ch.round.val = 23 ∧ (show Octets from s.layer.secret).val.length = 64
      seed.val = (if due then (show Octets from s.layer.secret).val else List.replicate 64 0#u8) → s.inner.round incoming seed = .ok q →
      s.round incoming ⦃ r => r = (q.1, ⟨q.2, if due then { s.layer with secret := alloc.vec.Vec.new U8 } else s.layer⟩) ⦄
  move : letI := R.X.ext; ∀ (s : sealed.party.Reshare) incoming, s.layer.on = false → s.confirm incoming = s.inner.confirm incoming ∧
    ∀ q, s.inner.round incoming = .ok q → s.round incoming ⦃ r => r = (q.1, match q.1 with | .Ok (.Done none _) => left q.2 s.layer | _ => ⟨q.2, s.layer⟩) ⦄
  /-- The inner call round is step, and with the last message of an old party it also empties the pair keys of the run. -/
  erases : letI := R.X.ext; ∀ (p : reshare.Reshare) incoming, p.round incoming = (do
    let q ← p.step incoming
    .ok (match q.1 with | .Ok (.Done none _) => (q.1, { q.2 with ch := { q.2.ch with pair_keys := alloc.vec.Vec.new U8 } }) | _ => q))
end Refine.MoulinSealed
