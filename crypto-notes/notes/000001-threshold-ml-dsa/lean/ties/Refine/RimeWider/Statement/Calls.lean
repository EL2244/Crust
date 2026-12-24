import Refine.RimeWider.Statement.Named
import Rust.RimeWider.Funs
/-! # The claims on the calls

Each claim says that the call returns on all incoming bytes, so it neither panics nor overflows, and it fixes the whole result: the
bytes of the reply, the next state and the kind of a refusal. Rows are read by IsRow. The other values have private fields, so a
caller knows them by their calls alone, and the claims say that relations exist which the first calls set up and each step
keeps. A call that reads a row asks that its drawn sets are full, and lists of sets have under 2^31 entries. -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Result Rust rime_wider
open Common hiding fixed
open AllLive.Tie (IsMat first)

/-! ## Rows -/
def variances (a : Array (U64 × U64) 2#usize) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((a.val[0]!.1.val, a.val[0]!.2.val), (a.val[1]!.1.val, a.val[1]!.2.val))
/-- The code's row x is the row ρ of the specification. The field proved, which cover reads, is a constant of the table. -/
structure IsRow (x : params.Row) (ρ : Row) : Prop where
  listed : ρ ∈ rows
  sizes : x.form.val = ρ.tag ∧ x.t.val = ρ.T ∧ x.n.val = ρ.N ∧ x.f.val = ρ.f ∧ x.family.val = ρ.family ∧ x.grid.val = ρ.grid
  widths : variances x.piece = ρ.piece ∧ variances x.noise = ρ.noise
  session : x.variance.val = ρ.V ∧ x.bits.val = ρ.bits ∧ x.hidden.val = ρ.hid ∧ x.attempts.val = ρ.K ∧ x.proved = true
  estimates : match x.estimates, ρ.estimates with
    | .Every s β, .weighed β₀ β₁ β₂ => s.val = ρ.s ∧ ints β.val = [(β₀ : ℤ), β₁, β₂]
    | .Family l fixed, .family count => fixed.val = 24 ∧
        ∃ y, l.val = [y] ∧ y.size.val = ρ.s ∧ y.count.val = count ∧ variances y.noise = ρ.noise
    | _, _ => False
  test : match x.test, ρ.test with
    | .Matched b d m tab, .matched b' d' m' tab' => b.val = b' ∧ d.val = d' ∧ m.val = m' ∧ nats tab.val = tab'
    | .Own z nom tilt off nb, .own z' nom' tilt' off' nb' => z.val = z' ∧ nom.val = nom' ∧ tilt.val = tilt' ∧ off.val = off' ∧ nb.val = nb'
    | _, _ => False

/-! ## Outside calls -/
def Same (v : alloc.vec.Vec U8) (b : Bytes) : Prop := bytes v.val = b
section
variable (φ : Fns)
/-- The call gives H in an array, in a vector of n bytes, or in n blocks. -/
def InArray {N : Usize} (r : Result (Array U8 N)) (label : String) (parts : List Bytes) : Prop :=
  r ⦃ a => bytes a.val = φ.H label parts N.val ⦄
def InBytes (r : Result (alloc.vec.Vec U8)) (n : Usize) (label : String) (parts : List Bytes) : Prop :=
  n.val ≤ 2 ^ 30 → r ⦃ (Same · (φ.H label parts n.val)) ⦄
def InBlocks (r : Result (alloc.vec.Vec (Array U8 136#usize))) (n : Usize) (label : String) (parts : List Bytes) : Prop :=
  n.val ≤ 2 ^ 16 → r ⦃ v => v.val.map (bytes ·.val) = AllLive.Tie.blocks (φ.flow label parts) n.val ⦄
end
/-- The calls of hash.rs, labels.rs and ext.rs, the call of H in all-live's steering and posterior::of return and compute the
functions φ. ML-KEM does so on keys that passed their check and on ciphertexts of their length, the draw of a family on streams
that fill its sets, and posterior::of on the sets of a party of a row with a family of groups, where it
reads no mark. -/
structure Computes [rime_wider.Ext] (φ : Fns) : Prop where
  steering : ∀ a b : Slice U8, all_live.hash.h a b ⦃ v => fixed 256 v.val = φ.fips (bytes a.val ++ bytes b.val) ⦄
  h : ∀ a b, labels.h a b ⦃ v => bytes v.val = take 64 (φ.fips (bytes a.val ++ bytes b.val)) ⦄
  matrix : ∀ rho, labels.matrix rho ⦃ m good => IsMat m (φ.mat (bytes rho.val)) ∧ good = φ.whole (bytes rho.val) ⦄
  sets : ∀ head (n g : U16) (m : Usize), 1 ≤ n.val → n.val ≤ 64 → m.val ≤ 2 ^ 20 →
    let l := drawSets (φ.shake (bytes head.val)) n.val g.val m.val
    (∀ S ∈ l, S.card = g.val) → labels.sets head n g m ⦃ v => nats v.val = l.map bitset ⦄
  weights : ∀ x ρ i count (held groups : Slice U64) fixed, IsRow x ρ → ρ.estimates = .family count → i ∈ ρ.parties → fixed.val = 24 →
    nats held.val = (ρ.held φ i).map (bitset (ρ.holders φ)[·]!) → nats groups.val = (ρ.own φ i).map (bitset (ρ.groups φ)[·]!) →
    posterior.of x held groups fixed ⦃ v => ints v.val = (ρ.held φ i).flatMap fun m => (ρ.own φ i).map (φ.weights ρ.plain.title i m) ⦄
  identity : ∀ k, ext.identity k ⦃ r => r.length ≤ 2592 ∧ Same r (φ.identity (bytes k.val)) ⦄
  sign : ∀ k ctx msg rnd, ctx.length < 256 → ext.sign k ctx msg rnd ⦃ r => (∀ s ∈ r, s.length = 4627) ∧
    r.map (bytes ·.val) = φ.sign (bytes k.val) (bytes ctx.val) (bytes msg.val) (bytes rnd.val) ⦄
  verify : ∀ vk ctx msg sig, ext.verify vk ctx msg sig ⦃ r => r = φ.verify (bytes vk.val) (bytes ctx.val) (bytes msg.val) (bytes sig.val) ⦄
  ek : ∀ dz, ext.kem_public dz ⦃ r => r.length = 1568 ∧ Same r (φ.ek (bytes dz.val)) ⦄
  valid : ∀ ek, ek.length = 1568 → ext.kem_valid ek ⦃ r => r = φ.valid (bytes ek.val) ⦄
  enc : ∀ ek coins, ek.length = 1568 → φ.valid (bytes ek.val) → ext.encaps ek coins
    ⦃ ct k => ct.length = 1568 ∧ (bytes ct.val, bytes k.val) = φ.enc (bytes ek.val) (bytes coins.val) ⦄
  dec : ∀ dz ct, ct.length = 1568 → ext.decaps dz ct ⦃ k => bytes k.val = φ.dec (bytes dz.val) (bytes ct.val) ⦄
  row : ∀ x, InArray φ (labels.row x) "row" [bytes x.val]
  head : ∀ x, InArray φ (hash.head x) "head" [bytes x.val]
  group : ∀ x, InArray φ (hash.group x) "group" [bytes x.val]
  piece : ∀ x salt m n, InBlocks φ (hash.piece x salt m n) n "piece" [bytes x.val, bytes salt.val, le 8 m.val]
  groupKey : ∀ G x, InArray φ (hash.group_key G x) "group-key" [le 8 G.val, bytes x.val]
  noise : ∀ k salt m n, InBlocks φ (hash.noise k salt m n) n "noise" [bytes k.val, bytes salt.val, le 8 m.val]
  ownKey : ∀ i x, InArray φ (hash.own_key i x) "own-key" [le 2 i.val, bytes x.val]
  token : ∀ gid i k fresh, InArray φ (hash.token gid i k fresh) "token" [bytes gid.val, le 2 i.val, bytes k.val, bytes fresh.val]
  nonce : ∀ tk k n, InBlocks φ (hash.nonce tk k n) n "nonce" [bytes tk.val, le 2 k.val]
  seed : ∀ tk, InArray φ (hash.seed tk) "seed" [bytes tk.val]
  commit : ∀ gid i sd, InArray φ (hash.commit gid i sd) "commit" [bytes gid.val, le 2 i.val, bytes sd.val]
  commitPad : ∀ gid i sd (a n len : Usize), a.val + n.val ≤ 2 ^ 16 → len.val ≤ 2 ^ 12 → hash.commit_pad gid i sd a n len ⦃ (Same ·
    ((List.range' a.val n.val).flatMap fun k => φ.H "commit-pad" [bytes gid.val, le 2 i.val, bytes sd.val, le 2 k] len.val)) ⦄
  session : ∀ gid mu S digests sum, InArray φ (hash.session gid mu S digests sum) "session"
    [bytes gid.val, bytes mu.val, le 8 S.val, bytes digests.val, bytes sum.val]
  label : ∀ ssid x, InArray φ (hash.label ssid x) "label" [bytes ssid.val, bytes x.val]
  pad : ∀ tk lb d n, InBlocks φ (hash.pad tk lb d n) n "score-pad" [bytes tk.val, bytes lb.val, le 2 d.val]
  coins : ∀ tk lb n, InBytes φ (hash.coins tk lb n) n "coin" [bytes tk.val, bytes lb.val]
  mask : ∀ key lb k n, InBytes φ (hash.mask key lb k n) n "mask" [bytes key.val, bytes lb.val, le 2 k.val]
  subSeed : ∀ s x, InArray φ (hash.sub_seed s x) "sub-seed" [bytes s.val, bytes x.val]
  subSeed64 : ∀ s x, InArray φ (hash.sub_seed64 s x) "sub-seed-64" [bytes s.val, bytes x.val]
  description : ∀ x, InArray φ (labels.description x) "description-for-pads" [bytes x.val]
  run : ∀ s did fresh, InArray φ (hash.run s did fresh) "run" [bytes s.val, bytes did.val, bytes fresh.val]
  draw : ∀ run title x n, InBytes φ (hash.draw run title x n) n "draw" [bytes run.val, bytes title.val, le 8 x.val]
  entry : ∀ did vw r j x, InArray φ (labels.entry did vw r j x) "entry" [bytes did.val, bytes vw.val, le 1 r.val, le 2 j.val, bytes x.val]
  view : ∀ vw r x, InArray φ (labels.view vw r x) "view" [bytes vw.val, le 1 r.val, bytes x.val]
  coin : ∀ did j cts x, InArray φ (hash.coin_commitment did j cts x) "coin-commitment"
    [bytes did.val, le 2 j.val, bytes cts.val, bytes x.val]
  pair : ∀ did vw i j low high, InArray φ (labels.pair did vw i j low high) "pair"
    [bytes did.val, bytes vw.val, le 2 i.val, le 2 j.val, bytes low.val, bytes high.val]
  sealing : ∀ k m, InArray φ (hash.seal k m) "seal" [bytes k.val, le 8 m.val]
  seedDigest : ∀ did vw m x, InArray φ (labels.seed_digest did vw m x) "seed-digest" [bytes did.val, bytes vw.val, le 8 m.val, bytes x.val]
  salt : ∀ did vw x, labels.salt did vw x
    ⦃ salt rho => bytes salt.val ++ bytes rho.val = φ.H "salt" [bytes did.val, bytes vw.val, bytes x.val] 96 ⦄
  keygenMask : ∀ k salt n, InBytes φ (hash.keygen_mask k salt n) n "keygen-mask" [bytes k.val, bytes salt.val]
  contribution : ∀ did vw j x, InArray φ (hash.contribution did vw j x) "contribution"
    [bytes did.val, bytes vw.val, le 2 j.val, bytes x.val]
  opening : ∀ x, InArray φ (labels.opening x) "opening" [bytes x.val]
  kid : ∀ did vw rho gid, InArray φ (labels.key_identifier did vw rho gid) "key-identifier"
    [bytes did.val, bytes vw.val, bytes rho.val, bytes gid.val]
  enrolments : ∀ x, InArray φ (labels.enrolments x) "enrolments" [bytes x.val]
  dealKey : ∀ s row origin, InArray φ (hash.deal_key s row origin) "deal-key" [bytes s.val, bytes row.val, bytes origin.val]
  deal : ∀ dk purpose x n, InBytes φ (hash.deal dk purpose x n) n "deal" [bytes dk.val, le 1 purpose.val, le 8 x.val]
  seedsTag : ∀ head i x, InArray φ (hash.seeds_tag head i x) "seeds" [bytes head.val, le 2 i.val, bytes x.val]
  parcelPad : ∀ ss n, InBytes φ (hash.parcel_pad ss n) n "parcel-pad" [bytes ss.val]
  parcel : ∀ x, InArray φ (hash.parcel_digest x) "parcel" [bytes x.val]
  recordTag : ∀ k i gid, InArray φ (labels.record_tag k i gid) "record-tag" [bytes k.val, le 2 i.val, bytes gid.val]
  drawOn : ∀ run title x, InArray φ (labels.draw_on run title x) "draw" [bytes run.val, bytes title.val, bytes x.val]
  contributionPad : ∀ did vw j sd n, InBytes φ (labels.contribution_pad did vw j sd n) n "contribution-pad"
    [bytes did.val, bytes vw.val, le 2 j.val, bytes sd.val]

/-! ## Results -/
def why : Abort → Why
  | .Malformed => .malformed | .Coordinator => .coordinator | .Party j => .party j.val | .Nobody => .nobody | .Check => .check
  | .Refused => .refused
abbrev Res (α : Type) := core.result.Result α Abort
/-- The call gives a value that stands for the specification's, or refuses for the same reason. -/
def Gives {α β : Type} (P : α → β → Prop) : Res α → Except Why β → Prop
  | .Ok a, .ok b => P a b
  | .Err e, .error w => why e = w
  | _, _ => False
/-- A state and a message. -/
def Sends {σ τ : Type} (P : σ → τ → Prop) (x : σ × alloc.vec.Vec U8) (y : τ × Bytes) : Prop := P x.1 y.1 ∧ Same x.2 y.2
/-- A call on the state x, which stands for d, gives r and leaves x'. A refusal leaves the state as it was. -/
def Moves {α β σ τ : Type} (P : α → β → Prop) (R : σ → τ → Prop) (d : τ) (s : Except Why (β × τ)) (r : Res α) (x' : σ) : Prop :=
  Gives (fun a z => P a z.1 ∧ R x' z.2) r s ∧ ∀ e, r = .Err e → R x' d
/-- n polynomials with the coefficients f, counted from 0 through all of them. -/
def Longs (n : ℕ) (v : List (Array I64 256#usize)) (f : ℕ → ℤ) : Prop :=
  v.length = n ∧ ∀ p < 256 * n, ((v[p / 256]!).val[p % 256]!).val = f p
abbrev Values := Slice (alloc.vec.Vec U8)

/-- The relations between the code's values and the specification's. -/
structure Links where
  (group : group.Group → Group → Prop) (signer : party.Signer → Signer → Prop)
  (committed : party.Committed → Committed → Prop) (revealed : party.Revealed → Revealed → Prop)
  (flagged : party.Flagged → Flagged → Prop) (desk : coordinator.Session → Desk → Prop)
  (run : keygen.KeyGen → Run → Prop) (relay : keygen.Relay → Relay → Prop)
  (limited : List Parties → party.Signer → Signer → Prop)
def Links.next (R : Links) : keygen.Next → Next → Prop
  | .Send x m, .send u b => R.run x u ∧ Same m b
  | .Done x r c, .done a r' c' => R.signer x a ∧ Same r r' ∧ Same c c'
  | _, _ => False
variable [rime_wider.Ext] (φ : Fns) (R : Links)

/-! ## Rows, records and keys -/
structure KeyClaims : Prop where
  find : ∀ form t n family matched, params.Row.find_form form t n family matched ⦃ (Option.Rel IsRow · (nine.find? fun ρ =>
    ρ.form = form.val ∧ ρ.T = t.val ∧ ρ.N = n.val ∧ ρ.family = family.val ∧ (form.val = 2 ∨ matched))) ⦄
  ramp : ∀ t n family, params.Row.find t n family
    ⦃ (Option.Rel IsRow · (nine.find? fun ρ => ρ.form = 1 ∧ ρ.T = t.val ∧ ρ.N = n.val ∧ ρ.family = family.val)) ⦄
  row : ∀ x ρ, IsRow x ρ → x.parties ⦃ (·.val = ρ.N) ⦄ ∧ x.signers ⦃ (·.val = ρ.T) ⦄ ∧ x.corrupt ⦃ (·.val = ρ.f) ⦄ ∧
    params.Row.impl.attempts x ⦃ (·.val = ρ.K) ⦄ ∧ params.Row.impl.family x ⦃ (·.val = ρ.family) ⦄ ∧
    x.cover ⦃ (· = if ρ.tag = 1 then .Theorem else .Groups) ⦄ ∧ params.Row.Insts.CoreCloneClone.clone x ⦃ (· = x) ⦄
  read : ∀ b : Slice U8, Served φ (bytes b.val) → group.Group.read b ⦃ (Gives R.group · (Group.read φ (bytes b.val))) ⦄
  group : ∀ x g, R.group x g → x.public_key ⦃ (bytes ·.val = g.pk) ⦄ ∧ group.Group.impl.row x ⦃ (IsRow · g.ρ) ⦄ ∧
    group.Group.impl.origin x ⦃ (bytes ·.val = g.origin) ⦄ ∧ parts.key x ⦃ rho t1 t0 => bytes rho.val = g.pk.take 32 ∧
      Longs 6 t1.val (AllLive.Tie.unpackAt g.pk 32 10 ·) ∧ Longs 6 t0.val fun p => g.t0 (.ofNat _ p) ⦄
  enrol : ∀ s, keygen.enrol s ⦃ (Same · (enrol φ (bytes s.val))) ⦄
  describe : ∀ x ρ (e : Values), IsRow x ρ → ρ ∈ nine → Fills φ ρ →
    keygen.describe x e ⦃ (Gives Same · (describe φ ρ (owned e.val))) ⦄
  deal : ∀ x ρ (e : Values) s, IsRow x ρ → Fills φ ρ → dealer.deal x e s
    ⦃ (Gives (fun r z => Same r.1 z.1 ∧ owned r.2.val = z.2) · (deal φ ρ (owned e.val) (bytes s.val))) ⦄
  load : ∀ x ρ s i (record : Slice U8) (e : Values) (parcel : Slice U8), IsRow x ρ → Fills φ ρ → party.Signer.load x s i record e parcel
    ⦃ (Gives R.signer · (load φ ρ (bytes s.val) i.val (bytes record.val) (owned e.val) (bytes parcel.val))) ⦄
  /-- Signer::load and parts::load_checking refuse each row with no key check, which IsRow does not read. -/
  untested : ∀ (x : params.Row) s i (record : Slice U8) (e : Values) (parcel : Slice U8), x.test = .None →
    party.Signer.load x s i record e parcel = ok (.Err .Refused) ∧ ∀ l, parts.load_checking x s i record e parcel l = ok (.Err .Refused)
  /-- Load by the call of parts. It also takes rows with no key check, on which nothing is claimed. -/
  loadOn : ∀ x ρ s i (record : Slice U8) (e : Values) (parcel : Slice U8), IsRow x ρ → Fills φ ρ → parts.load x s i record e parcel
    ⦃ (Gives R.signer · (RimeWider.load φ ρ (bytes s.val) i.val (bytes record.val) (owned e.val) (bytes parcel.val))) ⦄
  check : ∀ d record certificate : Slice U8, Served φ (bytes d.val) → keygen.check_record d record certificate
    ⦃ (Gives R.group · (checkRecord φ (bytes d.val) (bytes record.val) (bytes certificate.val))) ⦄
  /-- A signer has passed the key check in each signer set that holds it, and shows its share and its rest there. -/
  signer : ∀ x a, R.signer x a → a.Checked φ ∧ x.group ⦃ (R.group · a.g) ⦄ ∧ x.party ⦃ (·.val = a.i) ⦄ ∧ x.cached ⦃ (· = false) ⦄ ∧
    x.sets ⦃ (nats ·.val = ((allSets a.g.ρ.N a.g.ρ.T).filter (a.i ∈ ·)).map bitset) ⦄ ∧
    (∀ l : Slice U64, l.length < 2 ^ 31 → x.checked_in l ⦃ b => b = true ↔ ∀ s ∈ l.val, a.g.ρ.Quorum (setOf s.val) ∧ a.i ∈ setOf s.val ⦄) ∧
    (∀ j, parts.pair_key x j ⦃ (Gives (Same ·.val) · (do need (j.val ∈ a.g.ρ.parties.erase a.i) .refused; pure (a.key j.val))) ⦄) ∧
    ∀ s, parts.share x s ⦃ (Gives (fun r (S : Parties) => Longs 11 r.1.val.val (AllLive.coef (a.share φ S)) ∧
      Longs 11 r.2.1.val.val (AllLive.coef (a.rest φ S)) ∧ r.2.2.val = (a.g.ρ.D : ℤ)) ·
      (do need (a.g.ρ.Quorum (setOf s.val) ∧ a.i ∈ setOf s.val) .refused; pure (setOf s.val))) ⦄

/-! ## Key generation -/
structure RunClaims : Prop where
  start : ∀ s i (d : Slice U8) fresh, Served φ (bytes d.val) → keygen.KeyGen.start s i d fresh
    ⦃ (Gives (Sends R.run) · (Run.start φ (bytes s.val) i.val (bytes d.val) (bytes fresh.val))) ⦄
  /-- A run for bound sessions takes the reply of round 7 by a call of its own. -/
  reply : ∀ x u (b : Slice U8), R.run x u → (u.d.bound → u.round ≠ 7) →
    x.reply b ⦃ (Gives R.next · (u.reply φ (bytes b.val))) ⦄
  new : ∀ d : Slice U8, Served φ (bytes d.val) →
    keygen.Relay.new d ⦃ (Gives R.relay · ((⟨·, []⟩) <$> Description.read φ (bytes d.val))) ⦄
  takes : ∀ x t j (e : Slice U8), R.relay x t → x.takes j e ⦃ b => b = true ↔ t.Takes φ j.val (bytes e.val) ⦄
  round : ∀ x t (v : Values), R.relay x t →
    keygen.Relay.impl.round x v ⦃ r x' => Moves Same R.relay t (t.step φ (owned v.val)) r x' ⦄

/-! ## A party in a session -/
/-- A state with the name of the signer's key was made under its row. Another row under one name takes a collision of the hash. -/
def Fit (a : Signer) (o : Owner) : Prop := o.gid = a.g.gid φ → o.ρ = a.g.ρ
structure PartyClaims (x : party.Signer) (a : Signer) : Prop where
  commit : ∀ fresh, x.commit fresh ⦃ (Gives (Sends R.committed) · (a.commit φ (bytes fresh.val))) ⦄
  reveal : ∀ u c (b ctx msg : Slice U8), R.committed u c → Fit φ a c.owner → x.reveal u b ctx msg
    ⦃ (Gives (Sends R.revealed) · (a.reveal φ c (bytes b.val) (bytes ctx.val) (bytes msg.val))) ⦄
  flag : ∀ u r (b : Slice U8), R.revealed u r → Fit φ a r.c.owner → x.flag u b ⦃ (Gives (Sends R.flagged) · (a.flag φ r (bytes b.val))) ⦄
  respond : ∀ u f (b : Slice U8), R.flagged u f → Fit φ a f.owner → x.respond u b ⦃ (Gives Same · (a.respond φ f (bytes b.val))) ⦄

/-! ## A party loaded for measurements -/
/-- It has passed the key check in each listed set and shows its share and its rest there. It refuses other sets at Reveal, Flag and
share, while the inner respond and sets read no list, and checked_in is bound to it only when the party is cached. -/
structure LimitedClaims (Λ : List Parties) (x : party.Signer) (a : Signer) : Prop where
  checked : Holding Λ a.g.ρ a.i ∧ ∀ S ∈ Λ, KeyCheck a.g.ρ (a.rest φ S)
  shows : x.group ⦃ (R.group · a.g) ⦄ ∧ x.party ⦃ (·.val = a.i) ⦄ ∧ x.cached ⦃ b => b = true ↔ Cached Λ a.g.ρ ⦄ ∧
    x.sets ⦃ (nats ·.val = ((allSets a.g.ρ.N a.g.ρ.T).filter (a.i ∈ ·)).map bitset) ⦄
  checkedIn : ∀ l : Slice U64, l.length < 2 ^ 31 → x.checked_in l ⦃ b => b = true ↔ ∀ s ∈ l.val,
    (a.g.ρ.Quorum (setOf s.val) ∧ a.i ∈ setOf s.val) ∧ KeyCheck a.g.ρ (a.rest φ (setOf s.val)) ∧
      (Cached Λ a.g.ρ → setOf s.val ∈ Λ) ⦄
  key : ∀ j, parts.pair_key x j
    ⦃ (Gives (Same ·.val) · (do need (j.val ∈ a.g.ρ.parties.erase a.i) .refused; pure (a.key j.val))) ⦄
  share : ∀ s, parts.share x s ⦃ (Gives (fun r (S : Parties) => Longs 11 r.1.val.val (AllLive.coef (a.share φ S)) ∧
    Longs 11 r.2.1.val.val (AllLive.coef (a.rest φ S)) ∧ r.2.2.val = (a.g.ρ.D : ℤ)) ·
    (do need (setOf s.val ∈ Λ) .refused; pure (setOf s.val))) ⦄
  commit : ∀ fresh, x.commit fresh ⦃ (Gives (Sends R.committed) · (a.commit φ (bytes fresh.val))) ⦄
  reveal : ∀ u c (b ctx msg : Slice U8), R.committed u c → Fit φ a c.owner → x.reveal u b ctx msg
    ⦃ (Gives (Sends R.revealed) · (a.revealIn φ Λ c (bytes b.val) (bytes ctx.val) (bytes msg.val))) ⦄
  flag : ∀ u r (b : Slice U8), R.revealed u r → Fit φ a r.c.owner →
    x.flag u b ⦃ (Gives (Sends R.flagged) · (a.flagIn φ Λ r (bytes b.val))) ⦄
  respond : ∀ u f (b : Slice U8), R.flagged u f → Fit φ a f.owner → x.respond u b ⦃ (Gives Same · (a.respond φ f (bytes b.val))) ⦄
structure MeasuredClaims : Prop where
  load : ∀ x ρ s i (record : Slice U8) (e : Values) (parcel : Slice U8) (l : Slice U64), IsRow x ρ → Fills φ ρ →
    l.length < 2 ^ 31 → let Λ := l.val.map (setOf ·.val)
    parts.load_checking x s i record e parcel l ⦃ (Gives (R.limited Λ) ·
      (loadChecking φ Λ ρ (bytes s.val) i.val (bytes record.val) (owned e.val) (bytes parcel.val))) ⦄
  signer : ∀ Λ x a, R.limited Λ x a → LimitedClaims φ R Λ x a

/-! ## The coordinator -/
structure DeskClaims (y : group.Group) (g : Group) : Prop where
  committed : ∀ s (v : Values), coordinator.Session.committed y s v
    ⦃ (Gives R.desk · (Desk.committed φ g (setOf s.val) (owned v.val))) ⦄
  steps : ∀ x d, R.desk x d → (d.gid = g.gid φ → d.ρ = g.ρ) →
    (∀ ctx msg : Slice U8, x.reveal y ctx msg ⦃ r x' => Moves Same R.desk d (d.reveal φ g (bytes ctx.val) (bytes msg.val)) r x' ⦄) ∧
    ∀ v : Values, x.revealed y v ⦃ r x' => Moves Same R.desk d (d.revealed φ g (owned v.val)) r x' ⦄ ∧
      x.flagged y v ⦃ r x' => Moves (Option.Rel Same) R.desk d (d.flagged φ g (owned v.val)) r x' ⦄ ∧
      x.responded y v ⦃ r x' => Moves (Option.Rel Same) R.desk d (d.responded φ g (owned v.val)) r x' ⦄
  shows : ∀ x d, R.desk x d → coordinator.Session.impl.passed x ⦃ (·.val = d.passed) ⦄ ∧
    coordinator.Session.impl.tried x ⦃ (·.val = d.tried) ⦄ ∧ coordinator.Session.impl.signers x ⦃ (nats ·.val = members d.S) ⦄

/-! ## The calls that a host makes -/
/-- The step gives a value that stands for the specification's, or the state x comes back as it was, for the same reason. -/
def Hears {σ α β : Type} (x : σ) (P : α → β → Prop) : named.Heard σ α → Heard β → Prop
  | .Done a, .done b => P a b
  | .Back x' e, .back w => x' = x ∧ why e = w
  | _, _ => False
namespace Links
def asked (x : named.Committed) (c : Committed × Bytes) : Prop := R.committed x.inner c.1 ∧ bytes x.«name».val = c.2
def shown (x : named.Revealed) (r : Revealed) : Prop := R.revealed x.inner r
def voted (x : named.Flagged) (f : Flagged × Bytes) : Prop :=
  R.flagged x.inner f.1 ∧ bytes x.session.val = f.2 ∧ setOf x.set.val = f.1.S
def front (x : named.Session) (n : Front) : Prop := R.desk x.inner n.d ∧ bytes x.«name».val = n.nm ∧ bytes x.session.val = n.ssid
end Links
/-- A party with the given steps of Reveal and Flag, which answers Respond in the sets that it serves. -/
structure HeadClaims (x : party.Signer) (a : Signer) (reveal : Committed → Bytes → Bytes → Bytes → Except Why (Revealed × Bytes))
    (flag : Revealed → Bytes → Except Why (Flagged × Bytes)) (serves : Parties → Prop) : Prop where
  onCommit : ∀ (b : Slice U8) fresh, named.Signer.on_commit x b fresh
    ⦃ (Gives (Sends R.asked) · (a.onCommit φ (bytes b.val) (bytes fresh.val))) ⦄
  onReveal : ∀ u c (b ctx msg : Slice U8), R.asked u c → Fit φ a c.1.owner → u.awaits ⦃ (Same · (head 2 0 c.2)) ⦄ ∧
    named.Signer.on_reveal x u b ctx msg ⦃ (Gives (Hears u (Sends R.shown)) ·
      (a.onReveal φ (reveal c.1 · (bytes ctx.val) (bytes msg.val)) c (bytes b.val))) ⦄
  onFlag : ∀ u r (b : Slice U8), R.shown u r → Fit φ a r.c.owner → u.awaits ⦃ (Same · (head 3 0 r.ssid)) ⦄ ∧
    named.Signer.on_flag x u b ⦃ (Gives (Hears u (Sends R.voted)) · (a.onFlag φ (flag r) r (bytes b.val))) ⦄
  onRespond : ∀ u f (b : Slice U8), R.voted u f → Fit φ a f.1.owner → u.awaits ⦃ (Same · (head 4 0 f.2)) ⦄ ∧
    named.Signer.on_respond x u b ⦃ (Gives (Hears u Same) · (a.onRespond φ serves f (bytes b.val))) ⦄
structure FrontClaims (y : group.Group) (g : Group) : Prop where
  id : y.id ⦃ (bytes ·.val = g.gid φ) ⦄
  ask : ∀ nm, named.Session.ask y nm ⦃ (Same · (Front.ask φ g (bytes nm.val))) ⦄
  committed : ∀ s nm (v : Values), named.Session.committed y s nm v
    ⦃ (Gives R.front · (Front.committed φ g (setOf s.val) (bytes nm.val) (owned v.val))) ⦄
  steps : ∀ x n, R.front x n → (n.d.gid = g.gid φ → n.d.ρ = g.ρ) →
    (∀ ctx msg : Slice U8, x.reveal y ctx msg ⦃ r x' => Moves Same R.front n (n.reveal φ g (bytes ctx.val) (bytes msg.val)) r x' ⦄) ∧
    ∀ v : Values, x.revealed y v ⦃ r x' => Moves Same R.front n (n.revealed φ g (owned v.val)) r x' ⦄ ∧
      x.flagged y v ⦃ r x' => Moves (Option.Rel Same) R.front n (n.flagged φ g (owned v.val)) r x' ⦄ ∧
      x.responded y v ⦃ r x' => Moves (Option.Rel Same) R.front n (n.responded φ g (owned v.val)) r x' ⦄
  shows : ∀ x n, R.front x n → x.passed ⦃ (·.val = n.d.passed) ⦄ ∧ x.tried ⦃ (·.val = n.d.tried) ⦄ ∧
    x.signers ⦃ (nats ·.val = members n.d.S) ⦄
structure NamedClaims : Prop where
  signer : ∀ x a, R.signer x a → HeadClaims φ R x a (a.reveal φ) (a.flag φ) fun _ => True
  limited : ∀ Λ x a, R.limited Λ x a → HeadClaims φ R x a (a.revealIn φ Λ) (a.flagIn φ Λ) (· ∈ Λ)
  run : ∀ x u (b : Slice U8), R.run x u → (u.d.bound → u.round ≠ 7) →
    named.KeyGen.on_reply x b ⦃ (Gives (Hears x R.next) · (u.onReply φ (bytes b.val))) ⦄
  front : ∀ y g, R.group y g → FrontClaims φ R y g
end Refine.RimeWider
