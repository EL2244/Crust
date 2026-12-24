import Common.Hops.Proof.Basic
import Graupel.Adaptive.Whole.Statement.Requests
/-! # The steps of the rules' memory, for each code -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {Z σ : Type} {R : Z → Type} {E : Evaluator} (P : Setting E)

namespace Memory
variable (m : Memory E)
def setSlot (j : Party) (s : Seed) (y : Slot E) : Memory E := { m with slot := update m.slot j (update (m.slot j) s (some y)) }
/-- The records of the attempts I of one batch at one party change by f. -/
def many (j : Party) (B : Fixed E) (I : Finset Attempt) (f : Try E → Try E) : Memory E :=
  { m with tries := update m.tries j (update (m.tries j) B fun a => if a ∈ I then f (m.tries j B a) else m.tries j B a) }
def opens (h : Handle) (o : Opener) : Memory E := { m with opener := update m.opener h (some o), opened := update m.opened h true }
/-- The record on pads after the pads of j on w were read. -/
def reads (j : Party) (B : Fixed E) (a : Attempt) : Book (Input E) := (B.t.signers.erase j).sort.foldl
  (fun b k => b.edge (Input.name P) Input.set (.w, ⟨B.rid P, a, 0⟩) (min j k) (max j k)) m.book
end Memory
/-- The memory after one request. The list of released messages may grow. -/
inductive Step (m : Memory E) : Memory E → Prop
  | same : Step m m
  | edge (n i k) : Step m { m with book := m.book.edge (Input.name P) Input.set n i k }
  | coin {j s t h} (c) : handle none m.next = some (h : Handle) → m.Free j → m.slot j s = none → j ∈ t.signers → P.n ≤ #t.signers →
      m.next + t.extra < caps.blocks → Step m { m.setSlot j s ⟨t, m.next, c, none, none⟩ with
        next := m.next + t.extra + 1, tasks := t :: m.tasks, bad := m.bad || decide (∃ t' ∈ m.tasks, t' ≠ t ∧ P.tid t' = P.tid t) }
  | reveal {j s y h L} (o) : m.slot j s = some y → handle none y.no = some h → m.Free j → y.L = none → ¬ m.opened h →
      On (· ∈ y.t.signers) L → L j = some y.c →
      Step m { (m.setSlot j s { y with L := some L }).opens h o with listed := (y.t, L) :: m.listed }
  | toss {j s t no own L} (coin blocks) : m.slot j s = some ⟨t, no, own, some L, none⟩ → m.Free j → blocks.length = t.extra.val + 1 →
      Step m (m.setSlot j s ⟨t, no, own, some L, some ⟨t, L, coin, blocks⟩⟩)
  | bind {j s B} : (m.slot j s).bind (·.B) = some B → m.Free j → (∀ b ∈ B.blocks, E.passes b) →
      (∀ B', (m.bound j B').isSome → B'.rid P ≠ B.rid P) → Step m { m with bound := update m.bound j (update (m.bound j) B (some s)) }
  | fix {j B a s y b h} (c) : m.bound j B = some s → m.slot j s = some y → B.blocks[a.val / 7]? = some b →
      handle (some (Attempt.position a)) (y.no + a / 7) = some (h : Handle) → m.Free j → (m.tries j B a).fixed = none →
      Step m (m.put j B a { m.tries j B a with fixed := some (b, c) })
  | ask {j B} {x : Bodies} {I : Finset Attempt} (msg μ) : m.Free j → I.Nonempty → (∀ a ∈ I, (m.tries j B a).asked = none ∧ On (· ∈ B.t.signers) (x a).2 ∧
      ∃ u ∈ m.at' j B a, (x a).2 j = some u.2.2) → Step m (m.many j B I fun y => { y with asked := some (⟨B, x, I, μ⟩, msg) })
  | settle {W : Content E} {a} : a ∈ W.I → m.settled W.toFixed a = none → (W.t.signers \ m.book.marked).Nonempty →
      (∀ k ∈ W.t.signers \ m.book.marked, (m.tries k W.toFixed a).asked.map (·.1) = some W) → (∀ i ∈ m.falling, m.Bare i) →
      m.count < caps.tries → Step m { m with
        settled := update m.settled W.toFixed (update (m.settled W.toFixed) a (some (W.t.signers \ m.book.marked)))
        count := m.count + 1, book := m.book.all (Input.name P) Input.set (.w W.toFixed a), mus := W.μ :: m.mus }
  | bare {j s y h} (o) : m.slot j s = some y → handle none y.no = some h → m.falling = some j → ¬ m.opened h → Step m (m.opens h o)
  | «unseal» {j B a u h c} (o) : m.at' j B a = some (u, h, c) → ¬ m.opened h → (j ∈ (m.settled B a).getD ∅ ∨ m.falling = some j) →
      (∀ o' ∈ m.opener h, o = o') →
      Step m { m.opens h o with book := if j ∈ (m.settled B a).getD ∅ then m.book else m.reads P j B a }
  | emit {j} {W : Content E} : m.Free j → W.I.Nonempty →
      (∀ a ∈ W.I, (m.tries j W.toFixed a).asked.map (·.1) = some W ∧ ¬ (m.tries j W.toFixed a).sent) →
      Step m (m.many j W.toFixed W.I fun y => { y with sent := true })
  | fetch {j B a u h c} (r) : m.at' j B a = some (u, h, c) → m.Free j → (∀ o' ∈ m.opener h, r = o') →
      Step m { m with opener := update m.opener h (some r) }
  | steer {j B a u h c} (r o p) : m.at' j B a = some (u, h, c) → m.Free j → (∀ o' ∈ m.opener h, r = o') → (m.tries j B a).sent →
      (m.tries j B a).steered = none →
      Step m (Memory.put { m with opener := update m.opener h (some r) } j B a { m.tries j B a with steered := some (o, p) })
  | tell {j B a y} : m.live j B a = some y → m.Free j → ¬ (m.tries j B a).told →
      Step m { m.put j B a { m.tries j B a with told := true } with book := m.book.send (Input.name P) Input.set (y.onValue P) j }
  | close {j B a y v' l'} (f) : m.live j B a = some y → v' a = some l' → m.Free j → (m.tries j B a).told →
      (m.tries j B a).closed = none → m.freed ⊆ f → Step m { m.put j B a { m.tries j B a with closed := some (v', l') } with
        book := (m.book.send (Input.name P) Input.set (y.onResponse P v') j).send (Input.name P) Input.set (y.onLock P v' l') j
        freed := f }
  | mark {i} : m.Free i → #m.book.marked + 1 < P.n → Step m { m with book := m.book.mark i, falling := some i }
  | sync {i x} (f) : m.falling = some i → x ∈ m.book.seen → i ∈ m.book.honest Input.set x →
      ((m.book.honest Input.set x).erase i).Nonempty → m.freed ⊆ f → Step m { m with book := m.book.drop Input.set x i, freed := f }
  | finish {i} (K : Party → Key) : m.falling = some i → m.Bare i → (∀ x ∈ m.book.seen, i ∉ m.book.honest Input.set x) →
      (∀ j, ∀ k ∈ m.keys (min i j, max i j), K j = k) → Step m { m with
        falling := none, keys := fun p => if p.1 = i ∧ i ≤ p.2 then some (K p.2) else if p.2 = i ∧ p.1 ≤ i then some (K p.1) else m.keys p }

variable (c : Code R E σ)
theorem leaves_weak {α : Type} {p q : α → Prop} {x : Prog Z R α} (l : Leaves p x) (h : ∀ a, p a → q a) : Leaves q x := by
  induction x with
  | ret a => exact h a l
  | draw d k ih => exact fun b => ih b (l b)
  | ask z k ih => exact fun b => ih b (l b)
theorem leaves_each {α : Type} : ∀ {n : ℕ} {f : Fin n → Prog Z R α} {q : Fin n → α → Prop},
    (∀ i, Leaves (q i) (f i)) → Leaves (fun v => ∀ i, q i (v i)) (each n f)
  | 0, _, _, _ => fun i => i.elim0
  | _ + 1, _, _, h => leaves_bind (h 0) fun _ a => leaves_bind (leaves_each fun i => h i.succ) fun _ b =>
      Fin.forall_fin_succ.2 ⟨a, b⟩
theorem note_eq (m : Memory E) (B a H μ l') : ∃ f, m.freed ⊆ f ∧ c.note m B a H μ l' = { m with freed := f } := by
  unfold Code.note; split_ifs
  exacts [⟨_, List.subset_cons_self .., rfl⟩, ⟨_, List.Subset.refl _, rfl⟩]
theorem leaves_elim {o : Option Opener} (p : Prog Z R (Opener × σ)) (s : σ) :
    Leaves (fun r => ∀ o' ∈ o, r.1 = o') (o.elim p fun o => pure (o, s)) := by
  cases o
  · exact leaves_weak (leaves_true _) fun _ _ _ h => nomatch h
  · rintro _ ⟨⟩; rfl
theorem serve_step (x : Call E) (m : Memory E) (s : σ) : Leaves (fun r => Step P m r.2.1) (c.serve P x (m, s)) := by
  have same {ρ : Type} (r : ρ) (s : σ) : Leaves (fun r : ρ × Memory E × σ => Step P m r.2.1) (pure (r, m, s) : Prog Z R _) := Step.same
  have any {α β : Type} {p : Prog Z R α} {f : α → Prog Z R β} {q : β → Prop} (h : ∀ a, Leaves q (f a)) : Leaves q (p >>= f) :=
    leaves_bind (leaves_true _) fun a _ => h a
  cases x with
  | ora z =>
    rcases z with z | ⟨k, x⟩
    · cases z <;> exact leaves_map _ fun _ => .same
    · simp only [Code.serve, Code.oracle]; split_ifs
      · rcases x with _ | _ | ⟨_, _, u, _⟩
        · exact leaves_map _ fun _ => .edge ..
        · exact leaves_map _ fun _ => .same
        · cases u <;> exact leaves_map _ fun _ => .same
      · exact leaves_map _ fun _ => .same
  | coin j s t =>
    simp only [Code.serve]; split
    · split_ifs with g
      exacts [leaves_map _ fun r => .coin r.1 ‹_› g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2, same ..]
    · exact same ..
  | reveal j s L =>
    simp only [Code.serve]; split
    · split
      · split_ifs with g
        exacts [any fun _ => any fun r => .reveal r.1 ‹_› ‹_› g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2, same ..]
      · exact same ..
    · exact same ..
  | toss j s o =>
    simp only [Code.serve]; split
    · split_ifs with g
      · refine any fun r => ?_
        split_ifs
        exacts [any fun _ => any fun _ => .toss _ _ ‹_› g (List.length_ofFn ..), same ..]
      · exact same ..
    · exact same ..
  | bind j s =>
    show Step P m (Option.elim _ _ _)
    cases e : (m.slot j s).bind (·.B) with
    | none => exact .same
    | some B => simp only [Option.elim]; split_ifs with g; exacts [.bind e g.1 g.2.1 g.2.2, .same]
  | fix j B a =>
    simp only [Code.serve]; split
    · rename_i u e
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨s, e1, y, e2, b, e3, h, e4, rfl⟩ := e
      split_ifs with g
      exacts [leaves_map _ fun r => .fix r.1.1 e1 e2 e3 e4 g.1 g.2, same ..]
    · exact same ..
  | ask j B x I msg =>
    simp only [Code.serve]; split_ifs with g
    exacts [leaves_map _ fun μ => .ask msg μ g.1 g.2.1 g.2.2, same ..]
  | settle W a =>
    simp only [Code.serve]; split_ifs with g
    exacts [leaves_map _ fun _ => .settle g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2, same ..]
  | bare j s =>
    simp only [Code.serve]; split
    · rename_i y h e
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨y, e1, h, e2, rfl, rfl⟩ := e
      split_ifs with g
      exacts [leaves_map _ fun r => .bare r.1 e1 e2 g.1 g.2, same ..]
    · exact same ..
  | «unseal» j B a =>
    simp only [Code.serve]; split
    · rename_i u h _ e
      by_cases g : ¬ m.opened h ∧ (j ∈ (m.settled B a).getD ∅ ∨ m.falling = some j)
      · rw [if_pos g]
        exact leaves_bind (leaves_elim _ _) fun r l => any fun _ => .unseal r.1 e g.1 g.2 l
      · rw [if_neg g]; exact same ..
    · exact same ..
  | emit j W =>
    simp only [Code.serve]; split
    · split_ifs with g
      exacts [leaves_map _ fun _ => .emit g.1 g.2.1 g.2.2, same ..]
    · exact same ..
  | steer j B a o =>
    simp only [Code.serve]; split
    · rename_i u h own W _ e _
      split_ifs with g
      · refine any fun t => ?_
        split_ifs
        · refine leaves_bind (leaves_elim _ _) fun r l => ?_
          split_ifs
          exacts [leaves_map _ fun p => .steer r.1 o p e g.1 l g.2.1 g.2.2, Step.fetch r.1 e g.1 l]
        · exact same ..
      · exact same ..
    · exact same ..
  | tell j B a =>
    simp only [Code.serve]; split
    · split_ifs with g
      exacts [leaves_map _ fun _ => .tell ‹_› g.1 g.2, same ..]
    · exact same ..
  | close j B a v' =>
    simp only [Code.serve]; split
    · rename_i y l' e e'
      by_cases g : m.Free j ∧ (m.tries j B a).told ∧ (m.tries j B a).closed = none
      · rw [if_pos g]
        refine leaves_map _ fun r => ?_
        dsimp only
        split_ifs
        · obtain ⟨f, h, q⟩ := note_eq c { m.put j B a { m.tries j B a with closed := some (v', l') } with
            book := (m.book.send (Input.name P) Input.set (y.onResponse P v') j).send (Input.name P) Input.set (y.onLock P v' l') j } B a _ y.W.μ l'
          rw [q]; exact .close f e e' g.1 g.2.1 g.2.2 h
        · exact .close _ e e' g.1 g.2.1 g.2.2 (List.Subset.refl _)
      · rw [if_neg g]; exact same ..
    · exact same ..
  | mark i =>
    simp only [Code.serve]; split_ifs with g
    exacts [leaves_map _ fun _ => .mark g.1 g.2, same ..]
  | sync j B a k =>
    simp only [Code.serve]; split
    · rename_i i x e _
      split
      · rename_i g
        refine leaves_map _ fun r => ?_
        have plain := Step.sync (P := P) _ e g.1 g.2.1 g.2.2.1 (List.Subset.refl _)
        dsimp only
        split
        · split_ifs
          · obtain ⟨f, h, q⟩ := note_eq c { m with book := m.book.drop Input.set _ i } B a _ _ _
            rw [q]; exact .sync f e g.1 g.2.1 g.2.2.1 h
          · exact plain
        · exact plain
      · exact same ..
    · exact same ..
  | finish =>
    simp only [Code.serve]; split
    · rename_i i e
      split_ifs with g
      · refine leaves_bind (leaves_each (q := fun j v => ∀ k ∈ m.keys (min i j, max i j), v = k) fun j => ?_)
          fun K l => .finish K e g.1 g.2 l
        cases m.keys (min i j, max i j)
        · exact leaves_weak (leaves_true _) fun _ _ _ h => nomatch h
        · rintro _ ⟨⟩; rfl
      · exact same ..
    · exact same ..
end Graupel.Falls.Wide
