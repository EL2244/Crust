import Graupel.Adaptive.Whole.Proof.MemoryGood
import Graupel.Resets.Statement.Requests
/-! # The steps of the rules' memory, what they keep, and the invariants -/
noncomputable section
namespace Graupel.Resets.Wide
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
variable {E : Evaluator} (P : Setting E)

/-- The memory after one request. The list of released messages may grow. -/
inductive Step (m : Memory E) : Memory E → Prop
  | same : Step m m
  | spoil : Step m m.spoil
  | coin {x : Start} {h : Handle} (c) : x.party ∈ P.honest x.task.signers → P.n ≤ #x.task.signers → m.slot x = none →
      handle none m.starts = some h → (¬ ∃ t ∈ m.tasks, t ≠ x.task ∧ P.tid t = P.tid x.task) →
      Step m { m with starts := m.starts + 1, slot := update m.slot x (some ⟨m.starts, c⟩), tasks := x.task :: m.tasks }
  | keep {x : Start} {y L} {h : Handle} : m.slot x = some y → handle none y.no = some h → On (· ∈ x.task.signers) L →
      L x.party = some y.c → m.kept (x, L) = none → m.next + x.task.extra < caps.blocks → m.opened h → Step m (m.keep x L)
  | reveal {x : Start} {y L} {h : Handle} (o) : m.slot x = some y → handle none y.no = some h → On (· ∈ x.task.signers) L →
      L x.party = some y.c → m.kept (x, L) = none → m.next + x.task.extra < caps.blocks → ¬ m.opened h →
      Step m { (m.keep x L).opens h o with listed := (x.task, L) :: m.listed }
  | toss {x : Start} {L y} (coin blocks) : m.kept (x, L) = some y → blocks.length = x.task.extra.val + 1 →
      ¬ m.Twice P x y ⟨x.task, L, coin, blocks⟩ → Step m (m.toss x y ⟨x.task, L, coin, blocks⟩)
  | fix {j B} {a : Attempt} {b block} {h : Handle} (c) : m.fixed (j, B, a) = none → m.bound (j, B) = some b →
      B.blocks[a.val / 7]? = some block → handle (some a.position) (b.2 + a / 7) = some h →
      Step m { m with fixed := update m.fixed (j, B, a) (some (block, c)) }
  | ask {j} {W : Content E} (msg) : W.I.Nonempty → (∀ a ∈ W.I, On (· ∈ W.t.signers) (W.x a).2 ∧
      ∃ u ∈ m.at' j W.toFixed a, (W.x a).2 j = some u.2.2) → (¬ ∃ W' ∈ m.views, W' ≠ W ∧ W'.view P = W.view P) →
      Step m { m with asked := update m.asked (j, W) (some ((m.asked (j, W)).getD msg)), views := W :: m.views }
  | settle {W : Content E} {a} : a ∈ W.I → (P.honest W.t.signers).Nonempty → (∀ k ∈ P.honest W.t.signers, (m.asked (k, W)).isSome) →
      m.settled (W.toFixed, a) = none → W.toFixed ∈ m.born → m.count < caps.tries → ¬ m.Clashes P (.w W.toFixed a) →
      Step m { m with
        settled := update m.settled (W.toFixed, a) (some W), count := m.count + 1
        book := m.book.all (Falls.Wide.Input.name P) P.among (.w W.toFixed a), mus := W.μ :: m.mus }
  | «unseal» {j} {W : Content E} {a u h c} (o) : m.at' j W.toFixed a = some (u, h, c) → ¬ m.opened h →
      m.settled (W.toFixed, a) = some W → (∀ o' ∈ m.opener h, o = o') → Step m (m.opens h o)
  | emit {j} {W : Content E} (y) : m.sent (j, W) = none → (m.bound (j, W.toFixed)).isSome → (m.asked (j, W)).isSome →
      ((∀ k ∈ (P.honest W.t.signers).erase j, (m.sent (k, W)).isSome) → m.Shown P W) →
      Step m { m with sent := update m.sent (j, W) (some y) }
  | fetch {z : Spot E} {u h c} (r) : m.at' z.j z.W.toFixed z.a = some (u, h, c) → (∀ o' ∈ m.opener h, r = o') →
      Step m { m with opener := update m.opener h (some r) }
  | steer {z : Spot E} {u h c} (r p) : m.steered z = none → m.at' z.j z.W.toFixed z.a = some (u, h, c) → (m.sent (z.j, z.W)).isSome →
      z.a ∈ z.W.I → (∀ o' ∈ m.opener h, r = o') → z.o z.a z.j = some r →
      Step m { m with opener := update m.opener h (some r), steered := update m.steered z (some p) }
  | tell {z : Spot E} {y} (v) : m.told z = none → m.live z = some y → ¬ m.Bars P (y.onValue P) z.j →
      Step m { m.send P (y.onValue P) z.j with told := update m.told z (some v) }
  | close {z : Spot E} {v' y l'} (v f) : m.closed (z, v') = none → m.live z = some y → v' z.a = some l' → (m.told z).isSome →
      ¬ m.Bars P (y.onResponse P v') z.j → ¬ m.Bars P (y.onLock P v' l') z.j → m.freed ⊆ f →
      Step m { (m.send P (y.onResponse P v') z.j).send P (y.onLock P v' l') z.j with
        closed := update m.closed (z, v') (some v), freed := f }

/-- Each entry of the table f stands in the table f'. -/
abbrev Stands {α β : Type} (f f' : α → Option β) : Prop := ∀ z, ∀ v ∈ f z, v ∈ f' z
/-- The memory keeps what it holds. -/
structure Grows (m m' : Memory E) : Prop where
  (slot : Stands m.slot m'.slot) (kept : ∀ z, ∀ y ∈ m.kept z, ∃ y' ∈ m'.kept z, y'.no = y.no ∧ ∀ B ∈ y.B, B ∈ y'.B)
  (bound : Stands m.bound m'.bound) (fixed : Stands m.fixed m'.fixed) (asked : Stands m.asked m'.asked) (sent : Stands m.sent m'.sent)
  (steered : Stands m.steered m'.steered) (told : Stands m.told m'.told) (closed : Stands m.closed m'.closed)
  (settled : Stands m.settled m'.settled) (opener : Stands m.opener m'.opener) (opened : ∀ h, m.opened h → m'.opened h)
  (book : m.book.Grows m'.book) (tasks : m.tasks ⊆ m'.tasks) (listed : m.listed ⊆ m'.listed) (born : m.born ⊆ m'.born)
  (views : m.views ⊆ m'.views) (mus : m.mus ⊆ m'.mus) (freed : m.freed ⊆ m'.freed) (bad : m.bad → m'.bad)
  (starts : m.starts ≤ m'.starts) (next : m.next ≤ m'.next) (count : m.count ≤ m'.count)

/-! ## The invariants -/
structure Slots (m : Memory E) : Prop where
  fit : ∀ {x y}, m.slot x = some y → x.party ∈ P.honest x.task.signers ∧ P.n ≤ #x.task.signers ∧ y.no < m.starts ∧ x.task ∈ m.tasks
  few : m.starts ≤ caps.blocks
  one : ∀ {x y x' y'}, m.slot x = some y → m.slot x' = some y' → y.no = y'.no → x = x'
  tasks : ∀ t ∈ m.tasks, ∀ t' ∈ m.tasks, P.tid t = P.tid t' → t = t'
  kept : ∀ {x L k}, m.kept (x, L) = some k → On (· ∈ x.task.signers) L ∧ k.no + x.task.extra < m.next ∧
    ∃ y, ∃ h : Handle, m.slot x = some y ∧ handle none y.no = some h ∧ m.opened h ∧ L x.party = some y.c
  cap : m.next ≤ caps.blocks
  apart : ∀ {z k z' k'}, m.kept z = some k → m.kept z' = some k' →
    z = z' ∨ k.no + z.1.task.extra < k'.no ∨ k'.no + z'.1.task.extra < k.no
  toss : ∀ {x L k B}, m.kept (x, L) = some k → k.B = some B → B.t = x.task ∧ B.L = L ∧ B.blocks.length = x.task.extra.val + 1
  bound : ∀ {j B b}, m.bound (j, B) = some b → m.kept (⟨j, b.1, B.t⟩, B.L) = some ⟨b.2, some B⟩ ∧ ∀ block ∈ B.blocks, E.passes block
  rid : ∀ {j B k B'}, (m.bound (j, B)).isSome → (m.bound (k, B')).isSome → B.rid P = B'.rid P → B = B'
  listed : ∀ y ∈ m.listed, ∃ j s, (m.kept (⟨j, s, y.1⟩, y.2)).isSome
  budget : (m.listed.map (·.1.extra.val + 1)).sum ≤ m.next
  born : ∀ B ∈ m.born, (B.t, B.L) ∈ m.listed ∧ ∃ x k, m.kept (x, B.L) = some k ∧ k.B = some B
  first : ∀ {x y} {h : Handle}, m.slot x = some y → handle none y.no = some h → m.opened h →
    ∃ L, (x.task, L) ∈ m.listed ∧ (m.kept (x, L)).isSome
structure Chain (m : Memory E) : Prop where
  fixed : ∀ {j B a f}, m.fixed (j, B, a) = some f → (m.bound (j, B)).isSome ∧ B.blocks[a.val / 7]? = some f.1
  asked : ∀ {j W}, (m.asked (j, W)).isSome → W ∈ m.views ∧ W.I.Nonempty ∧ ∀ a ∈ W.I, On (· ∈ W.t.signers) (W.x a).2 ∧
    ∃ u, m.at' j W.toFixed a = some u ∧ (W.x a).2 j = some u.2.2
  views : ∀ W ∈ m.views, ∀ W' ∈ m.views, W.view P = W'.view P → W = W'
  viewed : ∀ W ∈ m.views, ∃ j, (m.asked (j, W)).isSome
  sent : ∀ {z}, (m.sent z).isSome → (m.asked z).isSome
  steered : ∀ {z}, (m.steered z).isSome → (m.sent (z.j, z.W)).isSome ∧ z.a ∈ z.W.I
  told : ∀ {z}, (m.told z).isSome → (m.live z).isSome
  closed : ∀ {z v'}, (m.closed (z, v')).isSome → (m.told z).isSome ∧ (v' z.a).isSome
/-- Party j sent on the input x. -/
def Memory.Sent (m : Memory E) (j : Party) : Input E → Prop
  | .w B a => (m.settled (B, a)).isSome
  | .value W o a ct => ∃ y ∈ m.live ⟨j, W, o, a⟩, y.onValue P = .value W o a ct ∧ (m.told ⟨j, W, o, a⟩).isSome
  | .lock W o v' a ct halves => ∃ y ∈ m.live ⟨j, W, o, a⟩, ∃ l' ∈ v' a, y.onLock P v' l' = .lock W o v' a ct halves ∧
      (m.closed (⟨j, W, o, a⟩, v')).isSome
  | .response W o v' a ct => ∃ y ∈ m.live ⟨j, W, o, a⟩, y.onResponse P v' = .response W o v' a ct ∧
      (m.closed (⟨j, W, o, a⟩, v')).isSome
/-- All honest signers have sent on the input. -/
def Memory.Closed (m : Memory E) (x : Input E) : Prop := x ∈ m.book.seen ∧ P.among x ⊆ m.book.sent x
structure Padded (m : Memory E) : Prop where
  (calm : ¬ m.book.bad) (marked : m.book.marked = ∅) (out : ∀ x, m.book.out x = ∅)
  unseen : ∀ x ∉ m.book.seen, m.book.sent x = ∅
  sent : ∀ x, ∀ j ∈ m.book.sent x, j ∈ P.among x ∧ m.Sent P j x
  used : ∀ x ∈ m.book.seen, (m.book.sent x).Nonempty
  told : ∀ {z y}, (m.told z).isSome → m.live z = some y → z.j ∈ m.book.sent (y.onValue P)
  closed : ∀ {z v' y l'}, (m.closed (z, v')).isSome → m.live z = some y → v' z.a = some l' →
    z.j ∈ m.book.sent (y.onLock P v' l') ∧ z.j ∈ m.book.sent (y.onResponse P v')
  settled : ∀ {B a W}, m.settled (B, a) = some W → W.toFixed = B ∧ a ∈ W.I ∧ B ∈ m.born ∧ (P.honest B.t.signers).Nonempty ∧
    (∀ k ∈ P.honest B.t.signers, (m.asked (k, W)).isSome) ∧ m.book.sent (.w B a) = P.honest B.t.signers
  names : ∀ x ∈ m.book.seen, ∀ y ∈ m.book.seen, x.name P = y.name P → x = y
  once : ∀ x y, m.Closed P x → m.Closed P y → x.batch = y.batch → x.attempt = y.attempt → x.masked = y.masked → x = y
  count : m.count ≤ caps.tries ∧ ∃ l : List (Fixed E × Attempt), l.Nodup ∧ l.length = m.count ∧ ∀ z, z ∈ l ↔ (m.settled z).isSome
/-- The handle belongs to a commitment that was made. -/
def Memory.Owns (m : Memory E) (h : Handle) : Prop :=
  (∃ x y, m.slot x = some y ∧ handle none y.no = some h) ∨ ∃ j B a u, m.at' j B a = some u ∧ u.2.1 = h
structure Opened (m : Memory E) : Prop where
  opened : ∀ h, m.opened h → (m.opener h).isSome
  owns : ∀ h, (m.opener h).isSome → m.Owns h
  coin : ∀ h : Handle, h.1 = none → (m.opener h).isSome → m.opened h
  w : ∀ {j B a u}, m.at' j B a = some u → m.opened u.2.1 → (m.settled (B, a)).isSome
structure Good (m : Memory E) : Prop where (slots : Slots P m) (chain : Chain P m) (pads : Padded P m) (seals : Opened m)

variable {P} {m m' : Memory E}
theorem Memory.at'_eq {j B a u} : m.at' j B a = some u ↔ ∃ b f h, m.bound (j, B) = some b ∧ m.fixed (j, B, a) = some f ∧
    handle (some a.position) (b.2 + a / 7) = some h ∧ u = (⟨j, b.1, B, a, f.1⟩, h, f.2.1) := by
  simp only [Memory.at', Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  exact ⟨fun ⟨b, e, f, c, h, d, q⟩ => ⟨b, f, h, e, c, d, q.symm⟩, fun ⟨b, f, h, e, c, d, q⟩ => ⟨b, e, f, c, h, d, q.symm⟩⟩
theorem Memory.live_eq {z y} : m.live z = some y ↔ ∃ u p, m.at' z.j z.W.toFixed z.a = some u ∧ m.steered z = some (some p) ∧
    y = ⟨u.1, z.W, z.o, p⟩ := by
  simp only [Memory.live, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  exact ⟨fun ⟨u, a, _, c, p, d, e⟩ => ⟨u, p, a, d ▸ c, e.symm⟩, fun ⟨u, p, a, c, e⟩ => ⟨u, a, _, c, p, rfl, e.symm⟩⟩
theorem Grows.at' (g : Grows m m') {j B a u} (h : m.at' j B a = some u) : m'.at' j B a = some u := by
  obtain ⟨b, f, k, e1, e2, e3, rfl⟩ := Memory.at'_eq.1 h
  exact Memory.at'_eq.2 ⟨b, f, k, g.bound _ _ e1, g.fixed _ _ e2, e3, rfl⟩
theorem Grows.live (g : Grows m m') {z y} (h : m.live z = some y) : m'.live z = some y := by
  obtain ⟨u, p, e1, e2, rfl⟩ := Memory.live_eq.1 h
  exact Memory.live_eq.2 ⟨u, p, g.at' e1, g.steered _ _ e2, rfl⟩
theorem at'_data {j B a u} (e : m.at' j B a = some u) : u.1.j = j ∧ u.1.B = B ∧ u.1.a = a ∧
    (∃ n, m.bound (j, B) = some (u.1.s, n)) ∧ ∃ body, m.fixed (j, B, a) = some (u.1.b, u.2.2, body) := by
  obtain ⟨b, f, h, e1, e2, -, rfl⟩ := Memory.at'_eq.1 e; exact ⟨rfl, rfl, rfl, ⟨b.2, e1⟩, f.2.2, e2⟩
end Graupel.Resets.Wide
