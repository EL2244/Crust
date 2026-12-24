import Pingo.Game.Wire.Events

/-! # Pingo: the invariant of the mirror, on tables and names

What holds of the mirror's state and record on a table `g` as long as no flaw has occurred and no guess was right. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- The masked leaf of the secrets `a`. -/
def maskedLeaf (T : Tapes Γ) (Y : Layout Γ) (pid : Dig) (b : Serial) (j : Place Γ) (a : Secret Γ) (e : Leaf) : ℤ :=
  a.leaf e - e.centre + value (without j (piecesAt T Y (.leaf pid b (Y.S j) e)))
/-- FIPS 204's hash on the table. -/
def hashOn (g : Table Γ) (y : Bytes) : Out := g (.other (.fips y))

namespace Mir
variable (C : Finset (Party Γ)) (s : Mir Γ)
/-- The key of the keeper at `p` was released under the view. -/
def Released (vw : Dig) (p : Place Γ) : Prop := ∃ x ∈ s.ledger.scene vw, ∃ y ∈ s.ledger.place x.ct,
  x.Clears s.truth.tapes y.2.2 C ∧ ∃ a, Γ.seat p y.2.1 a = p ∧ ∀ j, y.2.2.S j ∉ C → s.ledger.Has (.part vw j a)
/-- A guess at this input would be right, and would count. -/
def Hit : Other Γ → Prop
  | .digest (.leaf pid b k i salt _) => ∃ Y ∈ s.ledger.layout pid, ∃ j, Y.S j = i ∧ (∃ a ∈ s.truth.att pid b k j, a.salt = salt) ∧
      ¬ ∃ ct y, s.ledger.place ct = some (pid, b, Y) ∧ s.ledger.proved ct j = some (k, y)
  | .digest (.commit pid b i sd) | .pad pid b i sd _ => ∃ Y ∈ s.ledger.layout pid, ∃ j, Y.S j = i ∧
      s.ledger.Has (.commit pid b j) ∧ s.truth.sd pid b j = sd ∧ ¬ s.ledger.Opened pid b j
  | .digest (.turn lst _ _ a) => ¬ s.ledger.Tossed C lst ∧ ∃ Y ∈ (s.ledger.listed lst).bind s.ledger.layout,
      a = Seeds.coeffs Γ.places (cellsAt s.truth.tapes Y (.elem (.toss lst)))
  | .cover ct j i x => ∃ y ∈ s.ledger.place ct, ∃ p p', y.2.2.S p = j ∧ y.2.2.S p' = i ∧ j ∉ C ∧ i ∉ C ∧
      ¬ Γ.Active y.2.1 p ∧ p' ∈ Γ.keepers y.2.1 ∧ s.truth.tapes {j, i} (.gate ct j i) = x ∧ ¬ s.ledger.Has (.gate ct p p')
  | .lock vw i x => ∃ y ∈ s.ledger.scene vw, ∃ z ∈ s.ledger.place y.ct, ∃ p, z.2.2.S p = i ∧ i ∉ C ∧ p ∈ Γ.keepers z.2.1 ∧
      keyAt s.truth.tapes z.2.2 vw p = x ∧ ¬ s.Released C vw p
  | _ => False
/-- The lock of a released key, which the next call at this input gets. -/
def Waits : Other Γ → Prop
  | .lock vw i x => ∃ y ∈ s.ledger.scene vw, ∃ z ∈ s.ledger.place y.ct, ∃ p, z.2.2.S p = i ∧ i ∉ C ∧ p ∈ Γ.keepers z.2.1 ∧
      keyAt s.truth.tapes z.2.2 vw p = x ∧ s.Released C vw p ∧ s.truth.lock vw p ≠ none
  | _ => False
/-- The secret that the input names exists, so an earlier call on it was passed on as a guess. -/
def Made : Other Γ → Prop
  | .digest (.leaf pid b k i ..) => ∃ Y ∈ s.ledger.layout pid, ∃ j, Y.S j = i ∧ s.ledger.Has (.leaf pid b k j)
  | .digest (.commit pid b i _) | .pad pid b i .. => ∃ Y ∈ s.ledger.layout pid, ∃ j, Y.S j = i ∧ s.ledger.Has (.commit pid b j)
  | .digest (.turn lst ..) => s.ledger.listed lst ≠ none
  | .cover ct .. => s.ledger.place ct ≠ none
  | .lock vw .. => s.ledger.scene vw ≠ none
  | _ => True
end Mir

variable (g : Table Γ) (C : Finset (Party Γ)) (key : KeyOnly.Public) (s : Mir Γ) (L : Rec Γ)
/-- The tables: the record agrees with `g`, the visible table is the record less the hidden inputs, and the hidden values are those
of the record. -/
structure Tabs : Prop where
  mints : ∀ z a, L.Has z a → a = g z
  hashes : ∀ y a, ⟨.fips y, a⟩ ∈ L → a = hashOn g y
  once : L.Once
  table : ∀ z a, s.book.table z = some a → L.Has z a
  covered : ∀ z a, L.Has z a → s.book.table z = some a ∨ ∃ y, z = .other y ∧ (s.Hit C y ∨ s.Waits C y)
  missed : ∀ y, s.Hit C y → s.book.table (.other y) = none
  calls : ∀ y, s.book.table (.other y) ≠ none → y ∈ s.book.calls ∨ s.Made y
  att : ∀ pid b k j, s.truth.att pid b k j ≠ none ↔ s.ledger.Has (.leaf pid b k j)
  leaf : ∀ pid b k j, ∀ Y ∈ s.ledger.layout pid, ∀ a ∈ s.truth.att pid b k j,
    L.Gave (.leaf pid b k (Y.S j) a.salt (maskedLeaf s.truth.tapes Y pid b j a)) (s.book.leaf pid b k j)
  /-- A minted leaf with the salt of a hidden leaf is that leaf. -/
  leafOnly : ∀ pid b k i salt v d, L.Gave (.leaf pid b k i salt v) d → s.Hit C (.digest (.leaf pid b k i salt v)) →
    ∃ Y ∈ s.ledger.layout pid, ∃ j, Y.S j = i ∧ ∃ a ∈ s.truth.att pid b k j, v = maskedLeaf s.truth.tapes Y pid b j a
  cm : ∀ pid b j, ∀ Y ∈ s.ledger.layout pid, s.ledger.Has (.commit pid b j) →
    L.Gave (.commit pid b (Y.S j) (s.truth.sd pid b j)) (s.book.cm pid b j)
  pad : ∀ pid b k j, ∀ Y ∈ s.ledger.layout pid, s.ledger.twist pid b k j ≠ none →
    L.Has (.other (.pad pid b (Y.S j) (s.truth.sd pid b j) k)) (s.truth.pad pid b j k) ∧ ∀ a ∈ s.truth.att pid b k j,
      s.book.padded pid b j k = JointTest.cells (image key.1.2 (JointTest.parts a.nonce)) + s.truth.pad pid b j k
  padOnly : ∀ pid b k i sd u, L.Has (.other (.pad pid b i sd k)) u → s.Hit C (.pad pid b i sd k) →
    ∃ Y ∈ s.ledger.layout pid, ∃ j, Y.S j = i ∧ s.ledger.twist pid b k j ≠ none
  cover : ∀ ct j i u, s.truth.cover ct j i = some u → ∃ y ∈ s.ledger.place ct,
    L.Has (.other (.cover ct (y.2.2.S j) (y.2.2.S i) (s.truth.tapes {y.2.2.S j, y.2.2.S i} (.gate ct (y.2.2.S j) (y.2.2.S i))))) u
  coverOnly : ∀ ct j i x u, L.Has (.other (.cover ct j i x)) u → s.Hit C (.cover ct j i x) →
    ∃ y ∈ s.ledger.place ct, ∃ p p', y.2.2.S p = j ∧ y.2.2.S p' = i ∧ s.truth.cover ct p p' ≠ none
  /-- A gate that was sent has its cover. -/
  gate : ∀ ct j i, s.ledger.Has (.gate ct j i) → s.truth.cover ct j i ≠ none
  lock : ∀ vw j u, s.truth.lock vw j = some u → s.ledger.Has (.respond vw j) ∧ ∃ x ∈ s.ledger.scene vw, ∃ y ∈ s.ledger.place x.ct,
    j ∈ Γ.keepers y.2.1 → L.Has (.other (.lock vw (y.2.2.S j) (keyAt s.truth.tapes y.2.2 vw j))) u
  lockOnly : ∀ vw i x u, L.Has (.other (.lock vw i x)) u → s.Hit C (.lock vw i x) →
    ∃ y ∈ s.ledger.scene vw, ∃ z ∈ s.ledger.place y.ct, ∃ p, z.2.2.S p = i ∧ s.truth.lock vw p ≠ none
  turnOnly : ∀ lst x d a tr, L.Gave (.turn lst x d a) tr → ¬ s.Hit C (.digest (.turn lst x d a))

/-- The record holds the calls that give `μ` for the formatted message. -/
def Rec.Digests (msg mu : Bytes) : Prop :=
  ∃ o o', ⟨.fips key.pk.encode, o⟩ ∈ L ∧ ⟨.fips (take 64 o ++ msg), o'⟩ ∈ L ∧ mu = take 64 o'
/-- The record holds the calls of a climb from the value `x` at the position `p` to the value `r`. -/
def Rec.Climbs (pid : Dig) (b : Serial) (i : Party Γ) : ℕ → Dig → List Dig → Dig → Prop
  | _, x, [], r => x = r
  | p, x, y :: l, r => ∃ d, L.Gave (if p % 2 = 0 then .node pid b i (p / 2) x y else .node pid b i (p / 2) y x) d ∧
      Rec.Climbs pid b i (p / 2) d l r
/-- The leaf `v` of place `p` opens to its root in the list `m`. -/
def Rec.Opens (Y : Layout Γ) (m : Place Γ → Roots Γ) (pid : Dig) (b k : Serial) (p : Place Γ) (v : Leaf → ℤ) : Prop :=
  ∃ salt d path r, L.Gave (.leaf pid b k (Y.S p) salt v) d ∧ path.length = Y.depth ∧ (m p).root b = some r ∧
    L.Climbs pid b (Y.S p) (2 ^ Y.depth + k) d path r
/-- What holds in each later record with no clash and no input minted twice. -/
def Rec.Later (P : Rec Γ → Prop) : Prop := ∀ L' : Rec Γ, L <:+ L' → ¬ L'.Clash → L'.Once → P L'
/-- The pick that steering gives on the table. -/
def pickOn (mu : Bytes) (x : Pad 10) : Option Pick :=
  let y j := hashOn g (mu ++ w1Encode (Γ.rules.high key x j))
  let c j := sampleInBall (hashOn g (List.ofFn (JointTest.seedOf (y j))))
  (Γ.rules.pick key x c).map fun j => ⟨JointTest.seedOf (y j), c j⟩
/-- The opened sum of attempt `k`, for a place `j` of the set. -/
def openedOn (Y : Layout Γ) (j : Place Γ) (pid : Dig) (b k : Serial) (sd : Slot Γ → Sd) (sum : Cells) : Pad 10 :=
  sum k - ∑ a, show Pad 10 from g (.other (.pad pid b (Y.S (Γ.seat j b a)) (sd a) k))

/-- What the proof remembers of honest signers: the run that started on a name, the digest and coins that it took from the
engine, and its `tr`. -/
structure Ghost (Γ : Family) where
  (owner : Dig → Place Γ → Option ℕ) (held : Dig → Place Γ → Option (Dig × Coins)) (ready : Dig → Place Γ → Option Dig)
variable (h : Ghost Γ)
/-- The pool and place that a call for an honest signer names. -/
def Ledger.about (l : Ledger Γ) : Inner Γ → Option (Dig × Place Γ)
  | .kappa pid _ j | .leaf pid _ _ j | .commit pid _ j | .cells pid _ _ j _ | .score pid _ _ j _ => some (pid, j)
  | .point lst j => (l.listed lst).map (·, j)
  | .bind ct j | .gate ct j _ | .reply ct j _ | .prove ct _ j | .weights ct j _ | .coin ct j _ => (l.place ct).map (·.1, j)
  | .part vw j _ | .respond vw j => ((l.scene vw).bind (l.place ·.ct)).map (·.1, j)
  | _ => none
/-- The true point and coefficients of a toss. -/
def tossAt (T : Tapes Γ) (Y : Layout Γ) (lst : Dig) := cellsAt T Y (.elem (.toss lst))
/-- The names: each registered digest has its input in the record, and the book mirrors the ledger. -/
structure Names : Prop where
  clean : ¬ s.foul
  started : ∀ pid Y i, s.book.started pid Y i → s.ledger.layout pid = some Y ∧ i ∉ C ∧ ∃ j, Y.S j = i ∧ h.owner pid j ≠ none
  layout : ∀ pid, ∀ Y ∈ s.ledger.layout pid, (∃ i, s.book.started pid Y i) ∧ (∃ list, L.Gave (.pool Y list) pid) ∧
    0 < Y.blocks.val * Y.size
  owner : ∀ pid j n, h.owner pid j = some n → ∃ Y ∈ s.ledger.layout pid, s.book.started pid Y (Y.S j) ∧
    ∃ list, L.Gave (.pool Y list) pid ∧ ⟨.bytes, list j⟩ ∈ L ∧ ∀ i n' r, (s.book.desk i).pool n' = some r → r.stage ≠ .named (list j)
  about : ∀ e ∈ s.ledger, ∀ y ∈ Ledger.about s.ledger e.1, h.owner y.1 y.2 ≠ none
  passed : ∀ pid Y i, s.book.passed pid Y i ≠ none → s.ledger.layout pid = some Y
  coins : ∀ pid d, ⟨.coins pid, d⟩ ∈ s.ledger → ∃ Y ∈ s.ledger.layout pid,
    d = Ideal.coins ⟨s.truth.tapes, s.truth.fair, fun _ _ _ => False, fun _ _ _ => none⟩ pid Y
  held : ∀ pid j y, h.held pid j = some y → s.ledger.got (.coins pid) = some y.2
  listed : ∀ lst, (s.book.listed lst ↔ s.ledger.listed lst ≠ none) ∧ ∀ pid ∈ s.ledger.listed lst, s.ledger.layout pid ≠ none ∧
    ∃ m, L.Gave (.list pid m) lst
  point : ∀ lst j, s.ledger.Has (.point lst j) → ∃ pid ∈ s.ledger.listed lst, h.held pid j ≠ none ∧
    (∀ x, s.ledger.listed x = some pid → s.ledger.Has (.point x j) → x = lst) ∧ ∀ Y ∈ s.ledger.layout pid, j ∉ Y.star C → s.book.late pid
  ready : ∀ pid j tr, h.ready pid j = some tr → s.book.late pid ∧ ∃ lst a y, ∃ Y ∈ s.ledger.layout pid, h.held pid j = some y ∧
    s.ledger.listed lst = some pid ∧ s.ledger.Has (.point lst j) ∧ L.Gave (.turn lst y.1 y.2 a) tr ∧
    Seeds.Passes Γ.places a j (Γ.places.point (tossAt s.truth.tapes Y lst) j)
  /-- A name is live, or some honest signer was ready on false coefficients. -/
  late : ∀ pid, s.book.late pid → s.book.live pid ≠ none ∨ ∃ j tr lst x d a, ∃ Y ∈ s.ledger.layout pid, h.ready pid j = some tr ∧
    L.Gave (.turn lst x d a) tr ∧ a ≠ Seeds.coeffs Γ.places (tossAt s.truth.tapes Y lst)
  live : ∀ pid tr, s.book.live pid = some tr → s.book.late pid ∧ ∃ lst j y, ∃ Y ∈ s.ledger.layout pid, j ∉ Y.star C ∧
    h.held pid j = some y ∧ s.ledger.listed lst = some pid ∧ s.ledger.Has (.point lst j) ∧
    L.Gave (.turn lst y.1 y.2 (Seeds.coeffs Γ.places (tossAt s.truth.tapes Y lst))) tr ∧
    ∀ b < Y.blocks, ∀ k < Y.size, s.ledger.tossed pid b k ≠ none
  tossed : ∀ pid b k y, s.ledger.tossed pid b k = some y → ∃ tr m, ∃ Y ∈ s.ledger.layout pid, s.book.live pid = some tr ∧
    L.Turned tr pid Y m ∧ ∀ p, Y.S p ∈ C → L.Has (.other (.twist tr b k (Y.S p))) (y.2 (Y.S p)) ∧
      ∀ κ v, (m p).kappa (turnOf p b) = some κ → L.Later fun L' => L'.Opens Y m pid b k p v → y.1 p = some (κ, v)
  /-- Before a first opening and before any honest signer is ready, no block has begun. -/
  quiet : ∀ pid b j, s.ledger.Has (.commit pid b j) → h.ready pid j ≠ none
  content : ∀ ct, (s.book.entered ct ↔ s.ledger.place ct ≠ none) ∧ ∀ y ∈ s.ledger.place ct, y.2.1 < y.2.2.blocks ∧
    ∃ tr m mu cm x, L.Turned tr y.1 y.2.2 m ∧ L.Gave (.content tr y.2.1 mu cm x) ct ∧ ⟨.note (List.ofFn cm), ()⟩ ∈ L
  bound : ∀ ct j, (s.book.bound ct j ↔ s.ledger.Has (.bind ct j)) ∧ (s.ledger.Has (.bind ct j) → ∃ y ∈ s.ledger.place ct,
    (∀ x, s.ledger.place x = some y → s.ledger.Has (.bind x j) → x = ct) ∧ ∃ tr mu cm x n r, h.ready y.1 j = some tr ∧
      L.Gave (.content tr y.2.1 mu cm x) ct ∧ (s.book.desk (y.2.2.S j)).approved n = some (univ.map y.2.2.S.toEmbedding, r) ∧
      L.Digests key (format r) mu)
  gated : ∀ ct j i, s.book.gated ct j i ↔ s.ledger.Has (.gate ct j i)
  replied : ∀ ct j, (s.book.replied ct j ↔ ∃ x, s.ledger.Has (.reply ct j x)) ∧ (s.book.replied ct j → s.ledger.Has (.bind ct j) ∧
    ∃ y ∈ s.ledger.place ct, Γ.Active y.2.1 j ∧ ∃ tr mu cm x sum, L.Gave (.content tr y.2.1 mu cm x) ct ∧
      L.Gave (.sum y.1 y.2.1 sum) x ∧ ∀ a, Γ.seat j y.2.1 a = j → cm a = s.book.cm y.1 y.2.1 j)
  opened : ∀ ct j, (s.book.opened ct j ↔ ∃ x, s.ledger.Has (.opens ct j x)) ∧ (s.book.opened ct j → s.book.replied ct j ∧
    ∀ y ∈ s.ledger.place ct, j ∈ Γ.keepers y.2.1 → ∀ p, y.2.2.S p ∉ C → ¬ Γ.Active y.2.1 p → s.ledger.Has (.bind ct p))
  /-- When all honest active signers have opened on a content, it was closed, or some commitment never opens. -/
  closed : ∀ ct, ∀ y ∈ s.ledger.place ct, (∀ p, y.2.2.S p ∉ C → Γ.Active y.2.1 p → s.book.opened ct p) →
    (∃ j x, s.ledger.Has (.opens ct j (some x))) ∨ ∃ tr mu cm x j a, L.Gave (.content tr y.2.1 mu cm x) ct ∧
      L.Later fun L' => ¬ ∃ sd, L'.Gave (.commit y.1 y.2.1 (y.2.2.S (Γ.seat j y.2.1 a)) sd) (cm a)
  picks : ∀ ct j z, s.ledger.Has (.opens ct j (some z)) → ∃ y ∈ s.ledger.place ct,
    (∀ p, y.2.2.S p ∉ C → Γ.Active y.2.1 p → s.book.opened ct p) ∧ ∃ tr mu cm x sum sd, L.Gave (.content tr y.2.1 mu cm x) ct ∧
      L.Gave (.sum y.1 y.2.1 sum) x ∧ (∀ a, L.Gave (.commit y.1 y.2.1 (y.2.2.S (Γ.seat j y.2.1 a)) (sd a)) (cm a)) ∧
      s.book.live y.1 = some tr ∧ ∀ k < y.2.2.size, s.truth.pick y.1 y.2.1 k = (pickOn g key mu (openedOn g y.2.2 j y.1 y.2.1 k sd sum)).map (·.c)
  msgs : ∀ msg ∈ s.truth.msgs, ∃ Y : Layout Γ, ∀ j, Y.S j ∉ C → ∃ n r,
    (s.book.desk (Y.S j)).approved n = some (univ.map Y.S.toEmbedding, r) ∧ format r = msg
  /-- A score stands on the content to which its signer is bound. -/
  scored : ∀ pid b k j c o, s.ledger.scored pid b k j = some (c, o) → ∃ ct tr mu cm x sum sd, ∃ Y ∈ s.ledger.layout pid,
    s.ledger.place ct = some (pid, b, Y) ∧ s.book.opened ct j ∧ L.Gave (.content tr b mu cm x) ct ∧ L.Gave (.sum pid b sum) x ∧
    (∀ a, L.Gave (.commit pid b (Y.S (Γ.seat j b a)) (sd a)) (cm a)) ∧
    (pickOn g key mu (openedOn g Y j pid b k sd sum)).map (·.c) = some c
  viewed : ∀ vw, (s.book.viewed vw ↔ s.ledger.scene vw ≠ none) ∧ ∀ x ∈ s.ledger.scene vw, ∃ y ∈ s.ledger.place x.ct, ∃ v tr m,
    L.Has (.view v) (vw, x.γ) ∧ v.ct = x.ct ∧ v.k = x.k ∧ x.k < y.2.2.size ∧ L.Turned tr y.1 y.2.2 m ∧
    (∃ mu cm d, L.Gave (.content tr y.2.1 mu cm d) x.ct) ∧
    (∃ d ∈ s.ledger.got (.coins y.1), Γ.row.InWindow (Coin.total (d y.2.1 x.k) univ v.o)) ∧ ∀ p, let z := x.item p
      L.Reads y.2.2 v p z ∧ (⟨z.κ, z.π.leaf, z.π.later⟩ : Sent).Lengths Γ.row ∧ L.Opens y.2.2 m y.1 y.2.1 x.k z.p z.π.leaf ∧
      (m z.p).kappa (turnOf z.p y.2.1) = some z.κ ∧ ∃ w, L.Has (.other (.twist tr y.2.1 x.k (y.2.2.S z.p))) w ∧ ¬ Γ.tw.void w
  respond : ∀ vw j, s.ledger.Has (.respond vw j) → ∃ x ∈ s.ledger.scene vw, ∃ y ∈ s.ledger.place x.ct, ∃ p, (x.item p).p = j ∧
    s.ledger.Own y.1 y.2.1 x.ct x.k j (x.item p)
  part : ∀ vw j p, s.ledger.Has (.part vw j p) → ∃ x ∈ s.ledger.scene vw, s.ledger.Has (.bind x.ct j) ∧
    ∃ y ∈ s.ledger.place x.ct, Γ.Active y.2.1 j → s.ledger.Has (.respond vw j)
  /-- Each call in the ledger was allowed when it was made. -/
  lawful : ∀ e l, e :: l <:+ s.ledger → ∃ pick, Ledger.Allows C s.truth.tapes l pick e.1
  /-- The claim that an honest prover folded. -/
  vals : ∀ ct j k y, s.ledger.proved ct j = some (k, y) → ∀ z ∈ s.ledger.place ct, ∃ a ∈ s.truth.att z.1 z.2.1 k j,
    a.salt = y.1 ∧ y.2.1 = maskedLeaf s.truth.tapes z.2.2 z.1 z.2.1 j a

section Desks
variable (Y : Layout Γ) (j : Place Γ) (pid tr : Dig) (b : Serial)
def Unbound : Prop := ∀ ct, s.ledger.place ct = some (pid, b, Y) → ¬ s.ledger.Has (.bind ct j)
def Leaves (x : Serial → Dig) : Prop := Γ.Active b j ∧ ∀ k < Y.size, s.ledger.Has (.leaf pid b k j) ∧ x k = s.book.leaf pid b k j
def Twisted : Prop := s.ledger.Has (.commit pid b j) ∧ ∀ k < Y.size, ∃ w, s.ledger.twist pid b k j = some w ∧
  L.Has (.other (.twist tr b k (Y.S j))) w
def Bound (ct : Dig) : Prop := s.ledger.place ct = some (pid, b, Y) ∧ s.ledger.Has (.bind ct j)
def Mute (ct : Dig) : Prop := ∀ vw, ∀ x ∈ s.ledger.scene vw, x.ct = ct → ¬ s.ledger.Has (.respond vw j) ∧ ∀ p, ¬ s.ledger.Has (.part vw j p)
/-- What the state of a block says of the ledger. -/
def BlockOk : Block Γ → Prop
  | .idle => ¬ Γ.Active b j ∧ Unbound s Y j pid b
  | .approved ct => ¬ Γ.Active b j ∧ Bound s Y j pid b ct ∧ Mute s j ct
  | .rooted x => Leaves s Y j pid b x ∧ ¬ s.ledger.Has (.commit pid b j) ∧ Unbound s Y j pid b
  | .committed x cm => Leaves s Y j pid b x ∧ Twisted s L Y j pid tr b ∧ cm = s.book.cm pid b j ∧ Unbound s Y j pid b
  | .bound x ct mu cm sum => Leaves s Y j pid b x ∧ Twisted s L Y j pid tr b ∧ Bound s Y j pid b ct ∧ s.book.replied ct j ∧
      (∃ d, L.Gave (.content tr b mu cm d) ct ∧ L.Gave (.sum pid b sum) d) ∧ ∀ k, s.ledger.scored pid b k j = none
  | .scored x ct r => Leaves s Y j pid b x ∧ Twisted s L Y j pid tr b ∧ Bound s Y j pid b ct ∧
      (∀ k, ¬ s.ledger.Has (.prove ct k j)) ∧ ∀ k c o, r k = some (c, o) → k < Y.size ∧ s.ledger.scored pid b k j = some (c.c, o) ∧
        c.c = sampleInBall (hashOn g (List.ofFn c.ct))
  | .proved ct k c o π => Γ.Active b j ∧ Twisted s L Y j pid tr b ∧ Bound s Y j pid b ct ∧ Mute s j ct ∧ k < Y.size ∧
      s.ledger.scored pid b k j = some (c.c, o) ∧ c.c = sampleInBall (hashOn g (List.ofFn c.ct)) ∧
      s.ledger.proved ct j = some (k, π.salt, π.leaf, π.later) ∧ ∃ (d : Fin 10 → Dig) (w : Fin 37 → F) (u : Fin 9 → F),
        L.Has (.first ⟨⟨pid, b, Y.S j, ct, k, c.ct⟩, o, π.leaf, π.later⟩) (d 0, w) ∧
        (∀ n : Fin 9, L.Has (.level n (d n.castSucc) (π.pairs n)) (d n.succ, u n)) ∧ s.ledger.weighed ct j = some (w, π.pairs 0) ∧
        s.ledger.folded ct j = List.ofFn fun n : Fin 9 => (u n, if e : n.val + 1 < 9 then .inl (π.pairs ⟨_, e⟩) else .inr π.last)
  | .used => True
end Desks

/-- The masked `κ` of the own message are those of the ledger. -/
def Kappas (pid : Dig) (j : Place Γ) (m : Roots Γ) : Prop := ∀ n κ, m.kappa n = some κ → s.ledger.got (.kappa pid n j) = some κ
/-- What the stage of run `n` says. -/
def StageOk (n : ℕ) (Y : Layout Γ) (j : Place Γ) : Stage Γ → Prop
  | .named x => ⟨.bytes, x⟩ ∈ L ∧ ∀ i n' r, (s.book.desk i).pool n' = some r → r.stage = .named x → i = Y.S j ∧ n' = n
  | .started pid => h.owner pid j = some n ∧ s.ledger.layout pid = some Y ∧ h.held pid j = none ∧ h.ready pid j = none ∧
      ∀ e ∈ s.ledger, Ledger.about s.ledger e.1 ≠ some (pid, j)
  | .rooted x own => h.owner x.pid j = some n ∧ s.ledger.layout x.pid = some Y ∧ h.held x.pid j = some (x.dig, x.coins) ∧
      h.ready x.pid j = none ∧ Kappas s x.pid j own ∧ (∀ lst, s.ledger.listed lst = some x.pid → ¬ s.ledger.Has (.point lst j)) ∧
      ∀ b < Y.blocks, BlockOk g s L Y j x.pid 0 b (x.block b) ∧ (x.block b = .idle ∨ ∃ y, x.block b = .rooted y)
  | .tossed x m lst y => h.owner x.pid j = some n ∧ s.ledger.layout x.pid = some Y ∧ h.held x.pid j = some (x.dig, x.coins) ∧
      h.ready x.pid j = none ∧ Kappas s x.pid j (m j) ∧ (∀ p, (m p).Shaped Y p) ∧ L.Gave (.list x.pid m) lst ∧
      s.ledger.listed lst = some x.pid ∧ s.ledger.Has (.point lst j) ∧ y = Γ.places.point (tossAt s.truth.tapes Y lst) j ∧
      ∀ b < Y.blocks, BlockOk g s L Y j x.pid 0 b (x.block b) ∧ (x.block b = .idle ∨ ∃ y, x.block b = .rooted y)
  | .ready x m tr => h.owner x.pid j = some n ∧ s.ledger.layout x.pid = some Y ∧ h.held x.pid j = some (x.dig, x.coins) ∧
      h.ready x.pid j = some tr ∧ Kappas s x.pid j (m j) ∧ (∀ p, (m p).Shaped Y p) ∧ L.Turned tr x.pid Y m ∧
      ∀ b < Y.blocks, BlockOk g s L Y j x.pid tr b (x.block b)
  | .ended => True
/-- The desks of honest parties. -/
structure Desks : Prop where
  pool : ∀ i n r, (s.book.desk i).pool n = some r → i ∉ C ∧ r.L.S r.j = i ∧ s.book.begun i n ∧ 0 < r.L.blocks.val * r.L.size ∧
    StageOk g s L h n r.L r.j r.stage
  approved : ∀ i n r, (s.book.desk i).approved n = some r → s.book.begun i n ∧ r.2.1.length < 256
/-- The name that a stage holds. -/
def pidOf : Stage Γ → Option Dig
  | .started pid => some pid | .rooted x _ | .tossed x .. | .ready x .. => some x.pid | _ => none
/-- The vault of a run holds the secrets of the true game. -/
def VaultOk (r : Option (Run Γ)) (v : Vault Γ) : Prop := match r with
  | none | some ⟨_, _, .named _⟩ => ∀ b k, v.att b k = none
  | some r => ∀ pid ∈ pidOf r.stage, (∀ b k, v.att b k = s.truth.att pid b k r.j) ∧
      ∀ b, s.ledger.Has (.commit pid b r.j) → v.sd b = s.truth.sd pid b r.j
/-- The state of the real game is that of the mirror. -/
structure Match (p : Public Γ.X) (part : Party Γ → Finset (Party Γ) → Part) (c : Config (scheme Γ)) : Prop where
  pub : c.log.pub = p
  state : ∀ i ∉ C, (c.state i).pub = p ∧ (c.state i).part = part i ∧ (c.state i).desk = s.book.desk i ∧
    ∀ n, VaultOk s ((s.book.desk i).pool n) ((c.state i).vault n)
  shared : c.shared = ⟨s.truth.tapes, s.truth.fair, s.book.started, s.book.passed⟩
  corrupt : ∀ i, c.log.Corrupt i ↔ i ∈ C
  begun : ∀ i n, s.book.begun i n ↔ ∃ t, c.log.Started i n t
  approved : ∀ i n r, (s.book.desk i).approved n = some r → c.log.Started i n (.sign ⟨holding p, r.1, r.2, none⟩)
  quiet : ∀ i n y, ¬ c.log.Noted i n y
/-- A state that can open has opened. This holds between steps, and fails only inside Reveal. -/
def Shut : Prop := ∀ ct j, s.book.replied ct j → (∀ y ∈ s.ledger.place ct, j ∈ Γ.keepers y.2.1 → ∀ p, y.2.2.S p ∉ C →
  ¬ Γ.Active y.2.1 p → s.book.gated ct p j) → s.book.opened ct j
/-- All together, with no right guess so far. -/
structure Good (p : Public Γ.X) (part : Party Γ → Finset (Party Γ) → Part) (c : Config (scheme Γ)) : Prop where
  fine : ¬ s.truth.bad
  tabs : Tabs g C p.key s L
  shut : Shut C s
  rest : ∃ h, Names g C p.key s L h ∧ Desks g C s L h
  same : Match C s p part c
/-- The likeness has ended: a flaw, or a right guess with no input minted twice. -/
def Broken : Prop := L.Flaw C s.truth.tapes ∨ L.Once ∧ s.truth.bad
end Pingo.Game
