import Graupel.Adaptive.Whole.Proof.Memory
import Graupel.Moves.Statement.Requests
/-! # Across resharing: the steps of the rules' memory, for each code -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
export Graupel.Falls.Wide (leaves_weak leaves_each leaves_elim)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {Z σ : Type} {R : Z → Type} {E : Evaluator} {L : Line} (P : Setting E)

namespace Memory
variable (m : Memory E L)
def setSlot (j : Party) (s : Seed) (y : Slot E L) : Memory E L := { m with slot := update m.slot j (update (m.slot j) s (some y)) }
/-- The records of the attempts I of one batch at one party change by f. -/
def many (j : Party) (B : Fixed E L) (I : Finset Attempt) (f : Try E L → Try E L) : Memory E L :=
  { m with tries := update m.tries j (update (m.tries j) B fun a => if a ∈ I then f (m.tries j B a) else m.tries j B a) }
def opens (h : Handle) (o : Opener) : Memory E L := { m with opener := update m.opener h (some o), opened := update m.opened h true }
/-- The records on pads after the pads of j on w were read. -/
def reads (j : Party) (B : Fixed E L) (a : Attempt) : L.Place → Book (Input E L) := m.booked B.t.c fun b =>
  (B.t.signers.erase j).sort.foldl (fun b k => b.edge (Input.name P) Input.set (.w, ⟨B.rid P, a, 0⟩) (min j k) (max j k)) b
end Memory
/-- The memory after one request. The list of released messages may grow. -/
inductive Step (m : Memory E L) : Memory E L → Prop
  | same : Step m m
  | edge (c n i k) : Step m { m with book := m.booked c (·.edge (Input.name P) Input.set n i k) }
  | give (c n i k) : Step m { m with
      book := m.booked c (·.edge (Input.name P) Input.set n i k), bad := m.bad || decide (m.Uses P c n i ∨ m.Uses P c n k) }
  | look (c i) : Step m { m with bad := m.bad || decide ¬ (m.falling = none ∧ i ∈ (m.book c).marked) }
  | hold (f) : (∀ i, ∀ v ∈ m.held i, v ∈ f i) → Step m { m with held := f }
  | coin {j s t h} (c) : handle none m.next = some (h : Handle) → m.Free t.c j → m.slot j s = none → j ∈ t.signers →
      L.t t.c ≤ #t.signers → m.next + t.extra < caps.blocks → m.held (t.c, j) = some t.name →
      Step m { m.setSlot j s ⟨t, m.next, c, none, none⟩ with
        next := m.next + t.extra + 1, tasks := t :: m.tasks, bad := m.bad || decide (∃ t' ∈ m.tasks, t' ≠ t ∧ P.tid t' = P.tid t) }
  | reveal {j s y h l} (o) : m.slot j s = some y → handle none y.no = some h → m.Free y.t.c j → y.l = none → ¬ m.opened h →
      On (· ∈ y.t.signers) l → l j = some y.c →
      Step m { (m.setSlot j s { y with l := some l }).opens h o with listed := (y.t, l) :: m.listed }
  | toss {j s t no own l} (coin blocks) : m.slot j s = some ⟨t, no, own, some l, none⟩ → m.Free t.c j → blocks.length = t.extra.val + 1 →
      Step m (m.setSlot j s ⟨t, no, own, some l, some ⟨t, l, coin, blocks⟩⟩)
  | bind {j s B} : (m.slot j s).bind (·.B) = some B → m.Free B.t.c j → (∀ b ∈ B.blocks, E.passes b) →
      (∀ B', (m.bound j B').isSome → B'.rid P ≠ B.rid P) → Step m { m with
        bound := update m.bound j (update (m.bound j) B (some s))
        bad := m.bad || decide (∃ k B', (m.bound k B').isSome ∧ B' ≠ B ∧ B'.rid P = B.rid P) }
  | fix {j B a s y b h} (c) : m.bound j B = some s → m.slot j s = some y → B.blocks[a.val / 7]? = some b →
      handle (some (Attempt.position a)) (y.no + a / 7) = some (h : Handle) → m.Free B.t.c j → (m.tries j B a).fixed = none →
      Step m (m.put j B a { m.tries j B a with fixed := some (b, c) })
  | ask {j B} {x : Bodies} {I : Finset Attempt} (msg μ) : m.Free B.t.c j → I.Nonempty →
      (∀ a ∈ I, (m.tries j B a).asked = none ∧ On (· ∈ B.t.signers) (x a).2 ∧ ∃ u ∈ m.at' j B a, (x a).2 j = some u.2.2) →
      Step m (m.many j B I fun y => { y with asked := some (⟨B, x, I, μ⟩, msg) })
  | settle {W : Content E L} {a} : a ∈ W.I → m.settled W.toFixed a = none → (W.t.signers \ (m.book W.t.c).marked).Nonempty →
      (∀ k ∈ W.t.signers \ (m.book W.t.c).marked, (m.tries k W.toFixed a).asked.map (·.1) = some W) → (∀ i ∈ m.falling, m.Bare i) →
      m.count < caps.tries → Step m { m with
        settled := update m.settled W.toFixed (update (m.settled W.toFixed) a (some (W.t.signers \ (m.book W.t.c).marked)))
        count := m.count + 1, book := m.booked W.t.c (·.all (Input.name P) Input.set (.w W.toFixed a)), mus := W.μ :: m.mus }
  | bare {j s y h} (o) : m.slot j s = some y → handle none y.no = some h → m.falling = some (y.t.c, j) → ¬ m.opened h →
      Step m (m.opens h o)
  | «unseal» {j B a u h c} (o) : m.at' j B a = some (u, h, c) → ¬ m.opened h →
      (j ∈ (m.settled B a).getD ∅ ∨ m.falling = some (B.t.c, j)) → (∀ o' ∈ m.opener h, o = o') →
      Step m { m.opens h o with book := if j ∈ (m.settled B a).getD ∅ then m.book else m.reads P j B a }
  | emit {j} {W : Content E L} : m.Free W.t.c j → W.I.Nonempty →
      (∀ a ∈ W.I, (m.tries j W.toFixed a).asked.map (·.1) = some W ∧ ¬ (m.tries j W.toFixed a).sent) →
      Step m (m.many j W.toFixed W.I fun y => { y with sent := true })
  | fetch {j B a u h c} (r) : m.at' j B a = some (u, h, c) → m.Free B.t.c j → (∀ o' ∈ m.opener h, r = o') →
      Step m { m with opener := update m.opener h (some r) }
  | steer {j B a u h c} (r o p) : m.at' j B a = some (u, h, c) → m.Free B.t.c j → (∀ o' ∈ m.opener h, r = o') → (m.tries j B a).sent →
      (m.tries j B a).steered = none →
      Step m (Memory.put { m with opener := update m.opener h (some r) } j B a { m.tries j B a with steered := some (o, p) })
  | tell {j B a y} : m.live j B a = some y → m.Free B.t.c j → ¬ (m.tries j B a).told →
      Step m { m.put j B a { m.tries j B a with told := true } with
        book := m.booked B.t.c (·.send (Input.name P) Input.set (y.onValue P) j) }
  | close {j B a y v' l'} (f) : m.live j B a = some y → v' a = some l' → m.Free B.t.c j → (m.tries j B a).told →
      (m.tries j B a).closed = none → m.freed ⊆ f → Step m { m.put j B a { m.tries j B a with closed := some (v', l') } with
        book := m.booked B.t.c fun b =>
          (b.send (Input.name P) Input.set (y.onResponse P v') j).send (Input.name P) Input.set (y.onLock P v' l') j
        freed := f }
  | mark {i : Seat L} : m.Free i.1 i.2 → #(m.book i.1).marked + 1 < L.t i.1 →
      Step m { m with book := m.booked i.1 (·.mark i.2), falling := some i }
  | sync {c i x} (f) : m.falling = some (c, i) → x ∈ (m.book c).seen → i ∈ (m.book c).honest Input.set x →
      (((m.book c).honest Input.set x).erase i).Nonempty → m.freed ⊆ f →
      Step m { m with book := m.booked c (·.drop Input.set x i), freed := f }
  | finish {i} : m.falling = some i → m.Bare i → (∀ x ∈ (m.book i.1).seen, i.2 ∉ (m.book i.1).honest Input.set x) →
      Step m { m with falling := none }
/-- The machine that stores a share on this request and reply, with the name of the share. -/
def keeper : (y : Deal.Call L) → y.Reply → Option (Seat L × Digest) | .keep _ _ name, some i => some (i, name) | _, _ => none
theorem Memory.stored_eq (m : Memory E L) (y : Deal.Call L) (r : y.Reply) :
    m.stored y r = { m with held := (keeper y r).elim m.held fun p => update m.held p.1 (some p.2) } := by
  cases y with
  | keep => cases r <;> rfl
  | _ => rfl
/-- A share is stored at a machine that holds none. -/
theorem Step.stored {m : Memory E L} (y : Deal.Call L) (r : y.Reply) (h : ∀ p ∈ keeper y r, m.held p.1 = none) :
    Step P m (m.stored y r) := by
  rw [Memory.stored_eq]
  refine .hold _ fun i v q => ?_
  cases e : keeper y r with
  | none => exact q
  | some p => rw [Option.elim_some, update_of_ne fun d => by simp [d, h p e] at q]; exact q
/-- The first shares are dealt while no machine holds one. -/
theorem Step.dealt {m : Memory E L} (name : Digest) (h : ∀ s, m.held s = none) : Step P m (m.dealt name) :=
  .hold _ fun i v q => by simp [h i] at q

variable (c : Code R E L σ)
theorem note_eq (m : Memory E L) (B a H μ l') : ∃ f, m.freed ⊆ f ∧ c.note m B a H μ l' = { m with freed := f } := by
  unfold Code.note; split_ifs
  exacts [⟨_, List.subset_cons_self .., rfl⟩, ⟨_, List.Subset.refl _, rfl⟩]
theorem serve_step (x : Call E L) (m : Memory E L) (s : σ) : Leaves (fun r => Step P m r.2.1) (c.serve P x (m, s)) := by
  have same {ρ : Type} (r : ρ) (s : σ) : Leaves (fun r : ρ × Memory E L × σ => Step P m r.2.1) (pure (r, m, s) : Prog Z R _) := Step.same
  have any {α β : Type} {p : Prog Z R α} {f : α → Prog Z R β} {q : β → Prop} (h : ∀ a, Leaves q (f a)) : Leaves q (p >>= f) :=
    leaves_bind (leaves_true _) fun a _ => h a
  cases x with
  | ora z => cases z <;> exact leaves_map _ fun _ => .same
  | read r x =>
    cases x
    exacts [leaves_map _ fun _ => .edge .., leaves_map _ fun _ => .same, leaves_map _ fun _ => .look ..]
  | give r x v =>
    cases x
    exacts [leaves_bind (P := fun r => Step P m r.1) (leaves_map _ fun _ => .give ..) fun _ => id,
      leaves_bind (P := fun r => Step P m r.1) (leaves_map _ fun _ => .same) fun _ => id, Step.same]
  | coin j s t =>
    simp only [Code.serve]; split
    · split_ifs with g
      exacts [leaves_map _ fun r => .coin r.1 ‹_› g.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2 g.2.1, same ..]
    · exact same ..
  | reveal j s l =>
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
      by_cases g : ¬ m.opened h ∧ (j ∈ (m.settled B a).getD ∅ ∨ m.falling = some (B.t.c, j))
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
      by_cases g : m.Free B.t.c j ∧ (m.tries j B a).told ∧ (m.tries j B a).closed = none
      · rw [if_pos g]
        refine leaves_map _ fun r => ?_
        dsimp only
        split_ifs
        · obtain ⟨f, h, q⟩ := note_eq c { m.put j B a { m.tries j B a with closed := some (v', l') } with
            book := update m.book B.t.c ((((m.book B.t.c).send (Input.name P) Input.set (y.onResponse P v') j)).send (Input.name P)
              Input.set (y.onLock P v' l') j) } B a _ y.W.μ l'
          rw [q]; exact .close f e e' g.1 g.2.1 g.2.2 h
        · exact .close _ e e' g.1 g.2.1 g.2.2 (List.Subset.refl _)
      · rw [if_neg g]; exact same ..
    · exact same ..
  | mark i =>
    simp only [Code.serve]; split_ifs with g
    exacts [leaves_map _ fun _ => .mark g.1 g.2, same ..]
  | sync j B a k =>
    simp only [Code.serve]; split
    · rename_i r i x e _
      split
      · rename_i g
        refine leaves_map _ fun _ => ?_
        have plain := Step.sync (P := P) _ e g.2.1 g.2.2.1 g.2.2.2.1 (List.Subset.refl _)
        dsimp only
        split
        · split_ifs
          · obtain ⟨f, h, q⟩ := note_eq c { m with book := m.booked r (·.drop Input.set _ i) } B a _ _ _
            rw [q]; exact .sync f e g.2.1 g.2.2.1 g.2.2.2.1 h
          · exact plain
        · exact plain
      · exact same ..
    · exact same ..
  | finish =>
    show Step P m (ite _ _ _)
    split_ifs with g
    · cases e : m.falling with
      | none => exact (show { m with falling := none } = m by rw [← e]) ▸ .same
      | some i => exact .finish e (g i e).1 (g i e).2
    · exact .same
end Graupel.Reshare.Moves.Wide
