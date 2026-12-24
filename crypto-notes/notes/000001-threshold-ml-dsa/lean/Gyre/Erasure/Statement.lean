import Gyre.Party.Statement.Newcomer
/-! # Erasure never loses the key

A history lists what honest parties do with their disks and identity keys: store a share after key generation, give in a resharing,
store a share as a newcomer, and erase a share. The rules for receiving and erasing are those of `Gyre.Party`, on bytes, which the
code follows. For giving, `Joined` and `Gives` tie the event to a member's first and last step. That all runs of members give such
histories, and that an honest key signs gifts and receipts in these events alone, is read and not proved. The adversary is the
coordinator with all corrupt parties. It chooses every task, every byte and the order of steps.

The claims speak of one key, given by its *root*, and of the tree of names that resharings make from it. `Keeps` says that a
share on this tree is still on its disk, or else all honest parties of some fit committee hold true shares of the key. It holds
after each step of any history, so at every later time too. *True* means points of a sharing of the root's secret, which is a
parameter: nothing here ties it to `t`.

The premises are these. The set of honest identity keys is fixed, also for committees that have retired or were given up, since the
committee that `Keeps` names may be one of the latter. The root's committee is fit, and an honest party that has stored under a name of the
tree gives from it only to a fit committee. Nothing is asked of the tasks of newcomers or of those on which a share is erased, or of the
order in which labels are chosen. In the history key generation stores true shares, no signature of an honest key is forged, no two inputs
share a digest, no record has the digest zero, links decapsulate, and honest givers at one transcript hold values of degree `f`. No claim
bounds the chances of these events on bytes, and none links a history to the game of `Ideal.lean`. A party stores before its receipt
leaves, a store removes nothing, a share leaves a disk by the two rules alone, and an erasure takes the one share that was tested, also where another has its name. So crashes, restored
disks and hosts that erase by name are outside. A giver uses the link seed of its share. The caller's approval of the task on which an abandoned share goes, a guard
against stolen keys of retired committees, has no claim here. No claim says that old shares ever go, or that the
holders can sign or move the key, which needs `T` of them and an honest coordinator: at `N = T` one corrupt party blocks both. -/
noncomputable section
namespace Gyre.Erasure
open Common Classical Polynomial Gyre.Party

inductive Event
  /-- Key generation under the record `c` stores `s`. -/
  | made (vk : Bytes) (s : Share) (c : Committee)
  /-- The holder of `s` signs its gifts for the task `x`, the batch `sid` and the view `V`, from its tape `τ`. -/
  | gave (vk : Bytes) (s : Share) (x : Task) (sid V : Bytes) (τ : ℕ → Fq)
  /-- Newcomer `j` takes the gifts `b`, stores `s` and signs its receipt. -/
  | took (me : Identity) (x : Task) (j : ℕ) (link b : Bytes) (s : Share)
  /-- The share `s` goes on the proof `b`: as an old share, or as an abandoned one whose record is `c`. -/
  | erased (vk : Bytes) (s : Share) (c : Option Committee) (x : Task) (b : Bytes)
/-- Newest first. -/
abbrev History := List Event
def Event.Stores : Event → Bytes → Share → Prop
  | .made vk s _, v, t => vk = v ∧ s = t
  | .took me _ _ _ _ s, v, t => me.vk = v ∧ s = t
  | _, _, _ => False
def Event.Erases : Event → Bytes → Share → Prop
  | .erased vk s .., v, t => vk = v ∧ s = t
  | _, _, _ => False
def Stored (h : History) (vk : Bytes) (s : Share) : Prop := ∃ e ∈ h, e.Stores vk s
def Holds : History → Bytes → Share → Prop
  | [], _, _ => False
  | e :: h, vk, s => e.Stores vk s ∨ Holds h vk s ∧ ¬ e.Erases vk s

variable (O : Oracles) (honest : Bytes → Prop)
def key (c : Committee) (j : ℕ) : Bytes := c.keys.getD (j - 1) []
/-- At most `f` of the listed identity keys are not honest. -/
def Fit (c : Committee) : Prop := (c.keys.filter fun k => ¬ honest k).length ≤ c.f
/-- The lengths that the code's types fix. -/
def Sized (c : Committee) : Prop := c.label.length = 32 ∧ c.origin.length = 64 ∧ c.parent.length = 64
def TaskSized (x : Task) : Prop := Sized x.who ∧ ∀ c ∈ x.target, Sized c
/-- The parcels of a giver, as `Member.give` makes them. -/
def parcels (s : Share) (x : Task) (sid V : Bytes) (τ : ℕ → Fq) : List Bytes :=
  x.target.elim [] fun c => c.all.map fun j => (linkTo O s.link (c.linkKey j)).elim [] fun (ct, secret) =>
    ct ++ pack ((List.range 1280).map fun i =>
      O.givePad secret sid s.party j V ct i + (c.all.flatMap (gift c.f s.s1 τ)).getD (1280 * (j - 1) + i) 0)
def digests (s : Share) (x : Task) (sid V : Bytes) (τ : ℕ → Fq) : Bytes := (parcels O s x sid V τ).flatMap (O.digest 23)
/-- The bytes under the digest that a giver signs, and under the digest that a newcomer signs. -/
def given (x : Task) (head digests : Bytes) : Bytes := x.name O ++ head ++ digests
def receipt (name : Bytes) (c : Committee) : Bytes := name ++ c.name O
def count (x : Task) : ℕ := x.target.elim 0 (·.keys.length)
/-- The place of the `k`-th of `n` givers' records of `size` bytes. -/
def place (n k size : ℕ) : ℕ := 129 + n + k * size
def giftSize (x : Task) : ℕ := 64 * count x + sigBytes + kemBytes + packedLen 1280
def proofSize (x : Task) : ℕ := 64 * count x + sigBytes

/-- Each signature of an honest giver that verifies in `b` was made before. -/
def GaveBefore (h : History) (x : Task) (b : Bytes) (size : ℕ) : Prop :=
  ∀ l ∈ parties b 128 x.who.all, ∀ k < l.length, let i := place l.length k size; let vk := key x.who (l.getD k 0)
    honest vk → Gave O x (l.getD k 0) b i (count x) → ∃ s y sid V τ, .gave vk s y sid V τ ∈ h ∧
      O.digest 22 (given O y (sid ++ V) (digests O s y sid V τ)) = O.digest 22 (given O x (b.take 128) (cut b i (64 * count x)))
/-- Each receipt of an honest party that verifies was made before. -/
def TookBefore (h : History) (x : Task) (b : Bytes) : Prop :=
  ∀ c ∈ x.target, ∀ old ∈ x.sharing, ∀ j ∈ c.all, ∀ i,
    let m := O.digest 25 (receipt O (made O (b.take 64) (cut b 64 64) old.rho old.t).name c)
    honest (key c j) → c.signed O j "gyre/stored" m (cut b i sigBytes) →
    ∃ me y j' link b' s, .took me y j' link b' s ∈ h ∧ me.vk = key c j ∧ ∀ c' ∈ y.target, O.digest 25 (receipt O s.sharing.name c') = m
/-- The step that an honest party may take after the history `h`, with the premise that no signature which it reads is forged. A giver has joined with its share as `join` asks, and may have erased it since. The rule for
abandoned names is a parameter, so that a control can weaken it. -/
def Allowed (abandoned : Share → Committee → Task → Bytes → Prop) (h : History) : Event → Prop
  | .made vk s c => honest vk ∧ c.Valid O ∧ Sized c ∧ c.parent = zeros 64 ∧ s.committee = c.name O
  | .gave vk s x sid V _ => honest vk ∧ Stored h vk s ∧ x.Valid O ∧ TaskSized x ∧ x.kind = .reshare ∧ sid.length = 64 ∧ V.length = 64 ∧
      s.party ∈ x.who.all ∧ key x.who s.party = vk ∧ x.sharing = some s.sharing ∧ s.committee = x.who.name O ∧ s.wide = x.wide
  | .took me x j link b s => honest me.vk ∧ TaskSized x ∧ (∃ r, Receives O me x j link none b (.ok (s, r))) ∧
      GaveBefore O honest h x b (giftSize x)
  | .erased vk s c x b => honest vk ∧ Holds h vk s ∧ TaskSized x ∧ (∀ c' ∈ c, Sized c') ∧
      c.elim (MayErase O s x b) (abandoned s · x b) ∧ GaveBefore O honest h x b (proofSize x) ∧ TookBefore O honest h x b
def Run (abandoned : Share → Committee → Task → Bytes → Prop) : History → Prop
  | [] => True
  | e :: h => Run abandoned h ∧ Allowed O honest abandoned h e

/-! ## The inputs of digests -/
def recordCalls (c : Committee) : List (ℕ × Bytes) :=
  [(1, c.label ++ c.origin ++ c.parent ++ [byte c.f, byte c.T, byte c.keys.length] ++ c.keys.flatten),
    (2, c.purpose O ++ c.all.flatMap c.linkKey)]
def taskCalls (x : Task) : List (ℕ × Bytes) :=
  recordCalls O x.who ++ x.target.elim [] (recordCalls O) ++
  x.sharing.elim [] (fun s => [(4, List.ofFn s.rho ++ pack (List.ofFn s.t))]) ++
  [(7, [byte (match x.kind with | .keygen => 0 | .sign => 1 | .reshare => 2), byte x.attempts, byte x.atOnce, byte x.wide.toNat] ++
    x.who.name O ++ x.sharing.elim [] (fun s => s.name ++ keyName O s.rho s.t) ++ x.target.elim [] (·.name O))]
/-- The name that the bytes `b` give the new sharing, its receipt, and the text and parcel of each listed giver. -/
def bodyCalls (x : Task) (b : Bytes) (size : ℕ) : List (ℕ × Bytes) :=
  (x.sharing.elim [] fun old => (5, b.take 64 ++ cut b 64 64 ++ keyName O old.rho old.t) ::
    x.target.elim [] fun c => [(25, receipt O (made O (b.take 64) (cut b 64 64) old.rho old.t).name c)]) ++
  (parties b 128 x.who.all).elim [] fun l => (List.range l.length).flatMap fun k => let i := place l.length k size
    [(22, given O x (b.take 128) (cut b i (64 * count x))), (23, cut b (i + proofSize x) (size - proofSize x))]
def Event.calls : Event → List (ℕ × Bytes)
  | .made _ _ c => recordCalls O c
  | .gave _ s x sid V τ => taskCalls O x ++ (22, given O x (sid ++ V) (digests O s x sid V τ)) :: (parcels O s x sid V τ).map (23, ·)
  | .took _ x _ _ b _ => taskCalls O x ++ bodyCalls O x b (giftSize x)
  | .erased _ _ c x b => c.elim [] (recordCalls O) ++ taskCalls O x ++ (bodyCalls O x b (proofSize x)).filter (·.1 ≠ 23)

/-! ## The key and its tree -/
/-- A key generation: its record, the key with its name, the form of the masks, and one polynomial for each coefficient of `s₁`. -/
structure Root where (record : Committee) (sharing : Sharing) (wide : Bool) (poly : Fin (5 * 256) → Fq[X])
variable (root : Root)
/-- The names, each with the digest of its record, that resharings have made from the root. -/
inductive Tree (h : History) : Bytes → Bytes → Prop
  | root : Tree h root.sharing.name (root.record.name O)
  | moved {me x j link b s old} : .took me x j link b s ∈ h → old ∈ x.sharing → Tree h old.name (x.who.name O) →
      Tree h s.sharing.name s.committee
/-- `s` is the share of the party with the key `vk` in the record `c`: it has the root's key and form, its link seed, and the points of `P`. -/
def Good (c : Committee) (P : Fin (5 * 256) → Fq[X]) (vk : Bytes) (s : Share) : Prop :=
  s.sharing.rho = root.sharing.rho ∧ s.sharing.t = root.sharing.t ∧ s.wide = root.wide ∧ s.committee = c.name O ∧
  s.party ∈ c.all ∧ key c s.party = vk ∧ O.kemKey (O.linkKemSeed s.link) = c.linkKey s.party ∧ ∀ i, s.s1 i = (P i).eval (s.party : Fq)
/-- A valid and fit record, with polynomials of degree `f` whose values at 0 are the root's secret. -/
def Shares (c : Committee) (P : Fin (5 * 256) → Fq[X]) : Prop :=
  c.Valid O ∧ Fit honest c ∧ ∀ i, (P i).natDegree ≤ c.f ∧ (P i).eval 0 = (root.poly i).eval 0

/-- The inputs of digests in the history, and a record whose digests are among them. -/
def calls (h : History) : List (ℕ × Bytes) := recordCalls O root.record ++ h.flatMap (·.calls O)
def Listed (h : History) (c : Committee) : Prop := Sized c ∧ recordCalls O c ⊆ calls O root h
/-- `same` says what two inputs of one kind with one digest have in common. The claims take equality. -/
structure Premises (same : ℕ → Bytes → Bytes → Prop) (h : History) : Prop where
  generated : Shares O honest root root.record root.poly ∧ Sized root.record ∧ root.record.parent = zeros 64 ∧
    ∀ vk s c, .made vk s c ∈ h → s.sharing.name = root.sharing.name → s.committee = root.record.name O →
      Good O root root.record root.poly vk s
  careful : ∀ vk s x sid V τ, .gave vk s x sid V τ ∈ h → Tree O root h s.sharing.name s.committee → ∀ c ∈ x.target, Fit honest c
  shared : ∃ Q : Bytes → Bytes → ℕ → Fq[X], ∀ vk s x sid V τ, .gave vk s x sid V τ ∈ h → Tree O root h s.sharing.name s.committee →
    ∀ m < x.values, (Q sid V m).natDegree ≤ x.who.f ∧ τ m = (Q sid V m).eval (s.party : Fq)
  opens : ∀ vk s x sid V τ me y j link b t, .gave vk s x sid V τ ∈ h → .took me y j link b t ∈ h →
    ∀ c ∈ x.target, c.linkKey j = O.kemKey (O.linkKemSeed link) → ∀ r ∈ linkTo O s.link (O.kemKey (O.linkKemSeed link)), r.1.length = kemBytes ∧ O.decapsulate (O.linkKemSeed link) r.1 = some r.2
  long : ∀ k a, (O.digest k a).length = 64
  binds : ∀ k a, (k, a) ∈ calls O root h →
    (k = 2 → O.digest k a ≠ zeros 64) ∧ ∀ a', (k, a') ∈ calls O root h → O.digest k a = O.digest k a' → same k a a'

/-- All honest parties of the record `c` hold true shares under this name. -/
def Whole (h : History) (name : Bytes) (c : Committee) : Prop := Listed O root h c ∧ ∃ P, Shares O honest root c P ∧
  ∀ j ∈ c.all, honest (key c j) → ∃ s, Holds h (key c j) s ∧ s.sharing.name = name ∧ s.party = j ∧ Good O root c P (key c j) s
/-- Each share on the tree is still held, or the key is held whole under some name of the tree. -/
def Safe (h : History) : Prop := ∀ vk s, Stored h vk s → Tree O root h s.sharing.name s.committee →
  Holds h vk s ∨ ∃ name c, Tree O root h name (c.name O) ∧ Whole O honest root h name c

/-! ## The claims -/
/-- **Erasure never loses the key.** -/
def Keeps : Prop := ∀ O honest root h, Run O honest (MayEraseAbandoned O) h → Premises O honest root (fun _ => Eq) h → Safe O honest root h
/-- All shares that honest parties ever stored under one name of the tree are points of one sharing of the root's secret. -/
def Stays : Prop := ∀ O honest root h, Run O honest (MayEraseAbandoned O) h → Premises O honest root (fun _ => Eq) h →
  ∀ name r, Tree O root h name r → ∃ c P, Listed O root h c ∧ c.name O = r ∧ Shares O honest root c P ∧
    ∀ vk s, Stored h vk s → s.sharing.name = name → s.committee = r → Good O root c P vk s
/-- A valid and fit record has `N - f ≥ f + 1` honest parties or more, so `T` of them where `T + f ≤ N`. -/
def Enough : Prop := ∀ O honest (c : Committee), c.Valid O → Fit honest c →
  c.keys.length - c.f ≤ (c.all.filter fun j => honest (key c j)).length ∧ c.f + 1 ≤ c.keys.length - c.f
/-- A true share joins each valid task on its name, key, record and form. -/
def Joins : Prop := ∀ O root c P (me : Identity) (s : Share) (x : Task) fresh, Good O root c P me.vk s → x.Valid O → x.who = c →
  x.sharing = some ⟨root.sharing.rho, root.sharing.t, s.sharing.name⟩ → x.wide = root.wide → (join O me x s.party s.link (some s) fresh).isSome
/-- A party that joins a resharing has made the tests on task and share that the event `gave` asks. -/
def Joined : Prop := ∀ O (me : Identity) (x : Task) i link (s : Share) fresh, (join O me x i link (some s) fresh).isSome → x.kind = .reshare →
  x.Valid O ∧ s.party ∈ x.who.all ∧ key x.who s.party = me.vk ∧ x.sharing = some s.sharing ∧ s.committee = x.who.name O ∧ s.wide = x.wide
/-- A member of `Gyre.Party` signs the text of the event `gave`, and sends its parcels. -/
def Gives : Prop := ∀ O (x : Member) (me : Identity) (r : Party.Run) (s : Share) (c : Committee) τ, x.task.target = some c →
  x.link = s.link → x.me = s.party →
  let d := digests O s x.task x.batch.sid r.view τ
  x.give O me r (c.all.flatMap (gift c.f s.s1 τ)) = 8 :: d ++ me.sign O "gyre/given" (O.digest 22 (given O x.task (x.batch.sid ++ r.view) d)) ++
    (parcels O s x.task x.batch.sid r.view τ).flatten
end Gyre.Erasure
