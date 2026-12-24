import Refine.RimeEarned.Statement.Fixed
import Refine.RimeEarned.Statement.Signer
import Rust.RimeEarnedFixed.Funs
/-! # The claims on the keys of a fixed set

Each claim says that the call returns on all incoming bytes, and it fixes the whole result, where a signer is read by
IsSigner. A description that is named has
under 2^31 bytes. Runs have private fields, so the
claims say that relations exist which the first calls set up and each step keeps. -/
noncomputable section
open Classical Aeneas Aeneas.Std Result Rust rime_earned rime_earned.fixed_set
namespace Refine.RimeEarned.FixedSet
section
variable [rime_earned.Ext] (φ : Fns)
/-- y holds the group of m, sid and the listed identifiers. -/
structure IsMade (y : record.Made) (m : Made) : Prop where
  (group : IsGroup y.g m.g) (fixed : m.g.ρ.kind = .fixed) (sid : bytes y.sid.val = m.sid)
  (ids : owned y.ids.val = m.ids ∧ m.ids.map List.length = (List.range m.g.ρ.T).map fun l => 64 * (m.g.ρ.T - l))
/-- Descriptions, Check and Recover. The last two lines bind the inner calls of Recover and of a certification on any box and
secret of the stated lengths, since a run that the crate made passes the tests on its own values. For the same reason no claim shows that a certification opens its box or hands on the faults of these calls. -/
structure RecordClaims : Prop where
  identity : ∀ s, describe.identity_key s ⦃ (Gives Same · (identityKey φ (bytes s.val))) ⦄
  written : ∀ x ρ (title : Slice U8) (keys : Slice (alloc.vec.Vec U8)), IsRow x ρ →
    describe.describe x title keys ⦃ (Same · (if title.length < 256 ∧ keys.length < 256 ∧ ∀ k ∈ owned keys.val, k.length = 2592
      then written φ ρ (bytes title.val) (owned keys.val) else [])) ⦄
  named : ∀ d : Slice U8, d.length < 2 ^ 31 → describe.description_id d ⦃ (bytes ·.val = φ.HK "description" [bytes d.val]) ⦄
  check : ∀ d b : Slice U8, record.group d b ⦃ (Gives IsGroup · ((·.2.1.g) <$> check φ (bytes d.val) (bytes b.val))) ⦄
  recover : ∀ s (d b : Slice U8),
    recover.recover s d b ⦃ (Gives IsSigner · (recover φ (bytes s.val) (bytes d.val) (bytes b.val))) ⦄
  opens : ∀ s gid (i : U16) (box : Slice U8), 64 ≤ box.length ∧ box.length ≤ 2 ^ 21 → fixed_set.recover.open_box s gid i box
    ⦃ (Gives (fun v z => Same v z ∧ v.length = box.length - 64) · (openBox φ (bytes s.val) (bytes gid.val) i.val (bytes box.val))) ⦄
  loads : ∀ y m (i : U16) (secret : Slice U8), IsMade y m → 1 ≤ i.val ∧ i.val ≤ m.g.ρ.T → secret.length = 32 * (m.g.ρ.T + 1) + 1 →
    fixed_set.recover.load y i secret ⦃ (Gives IsSigner · (load φ m i.val (bytes secret.val))) ⦄
structure Runs where
  (run : keygen.KeyGen → Run → Prop) (search : keygen.Search → Search → Prop) (tally : check.Tally → Tally → Prop)
  (relay : keygen.Relay → Board → Prop)
/-- A held message shows its mark, and its release gives the run and the message. -/
def Runs.pending (R : Runs) (x : keygen.Pending) (p : Pending) : Prop := keygen.Pending.impl.mark x ⦃ (bytes ·.val = p.mark) ⦄ ∧
  keygen.Pending.release x ⦃ (Sends R.run · (p.u, p.message)) ⦄
def Runs.next (R : Runs) : keygen.Next → Next → Prop
  | .Round x, .round p => R.pending x p
  | .Check x, .check s => R.search x s
  | .Certified x, .certified mark b => keygen.Certified.impl.mark x ⦃ (bytes ·.val = mark) ⦄ ∧ keygen.Certified.release x ⦃ (Same · b) ⦄
  | _, _ => False
/-- The parts of the guard of a run, with the record r of its row: the seed, the number, the round, run, role, the seed of ML-KEM, the
pair keys, the number of the draw, the message of round 1, did with rho, sid and the views, the row and the last entry. -/
def guardParts (x : keygen.KeyGen) (r : Fips204.Bytes) : List Fips204.Bytes := open RimeCapped in
  [bytes x.seed.val, le 2 x.i.val, le 2 x.run.round.val, bytes x.root.val, bytes x.role.val, bytes x.dz.val, bytes x.lower.val,
    bytes x.upper.val, le 1 x.kept.val, bytes x.first.val,
    bytes x.run.d.pid.val ++ bytes x.run.rho.val ++ bytes x.run.sid.val ++ x.run.views.val.flatMap (bytes ·.val), r, bytes x.mine.val]
/-- Key generation. A tally with the label of the search was counted under its row. The label reads sid, the set and the number of
the draw alone, so the verdict is that of the key check where the tallies are the search's own parts. The guard passes on what calls
made, so the last three claims read it on any values in memory, where its digest returns, which is shown for short lists. It reads no
entry of a closed round but the run's copies of the own first and last entry, no key of the description and no value of a search beside its run. -/
structure RunClaims (R : Runs) : Prop where
  start : ∀ s (d : Slice U8) fresh,
    keygen.KeyGen.start s d fresh ⦃ (Gives R.pending · (Run.start φ (bytes s.val) (bytes d.val) (bytes fresh.val))) ⦄
  reply : ∀ x u (b : Slice U8), R.run x u → keygen.KeyGen.reply x b ⦃ (Gives R.next · (u.reply φ (bytes b.val))) ⦄
  samples : ∀ x s, R.search x s → keygen.Search.samples x ⦃ (·.val = s.u.t.d.ρ.nc) ⦄
  part : ∀ x s (a e : U64), R.search x s → keygen.Search.part x a e ⦃ (R.tally · (s.part φ a.val e.val)) ⦄
  finish : ∀ x s (v : alloc.vec.Vec check.Tally) l, R.search x s → List.Forall₂ R.tally v.val l →
    (∀ t ∈ l, t.label = s.label φ → t.ρ = s.u.t.d.ρ) → keygen.Search.finish x v ⦃ (Gives R.next · (s.finish φ l)) ⦄
  /-- In the specification, the parts that tile the samples count the hits of the whole key check. -/
  tiled : ∀ (s : Search) (l : List (ℕ × ℕ)), s.Tiles φ 0 (l.map fun x => s.part φ x.1 x.2) → ∀ z,
    (l.map fun x => (s.part φ x.1 x.2).hits z).sum = (s.part φ 0 s.u.t.d.ρ.nc).hits z
  new : ∀ d : Slice U8, keygen.Relay.new d ⦃ (Gives R.relay · (Board.start φ <$> describe φ (bytes d.val))) ⦄
  takes : ∀ x t (j : U16) (b : Slice U8), R.relay x t → keygen.Relay.takes x j b ⦃ r => r = true ↔ t.Takes φ j.val (bytes b.val) ⦄
  /-- A refusal leaves the relay as it was. -/
  round : ∀ x t (v : Slice (alloc.vec.Vec U8)), R.relay x t → keygen.Relay.round x v ⦃ r x' =>
    Gives (fun out z => owned out.val = z.1 ∧ R.relay x' z.2) r (t.relay φ (owned v.val)) ∧ ∀ e, r = .Err e → R.relay x' t ⦄
  data : ∀ x t (v : Slice (alloc.vec.Vec U8)), R.relay x t → keygen.Relay.finish x v ⦃ (Gives Same · (t.finish φ (owned v.val))) ⦄
  guardRefuses : ∀ (x : keygen.KeyGen) b k, x.waiting = ok k → k ≠ x.guard → x.reply b = ok (.Err .Fault)
  searchRefuses : ∀ (x : keygen.Search) v k, x.run.waiting = ok k → k ≠ x.run.guard → x.finish v = ok (.Err .Fault)
  guardReads : ∀ (x : keygen.KeyGen) r, x.lower.length ≤ 2 ^ 20 → x.upper.length ≤ 2 ^ 20 → x.first.length ≤ 2 ^ 20 →
    x.mine.length ≤ 2 ^ 20 → x.run.views.length ≤ 2 ^ 10 → x.run.d.row.record = ok r → r.length ≤ 2 ^ 10 →
    x.waiting ⦃ (bytes ·.val = φ.H "guard" (guardParts x (bytes r.val)) 32) ⦄
end
/-- Descriptions, Check and Recover, whose signers a session can read. -/
def Recovers : Prop := ∀ [rime_earned.Ext] φ, Computes φ → RecordClaims φ
/-- Key generation with the key check, for a party and for the relay. -/
def Generates : Prop := ∀ [rime_earned.Ext] φ, Computes φ → ∃ R, RunClaims φ R
end Refine.RimeEarned.FixedSet
