import Mathlib.Order.WellFounded
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic
/-! Lemma 6 and the deterministic part of Theorem 1 of ledger-registered-claims, in the page's own shape:
ternary trees, one tag for each level and for each step of a leaf's chain, entries grafted under the ledger tree. -/
namespace HashProofs.LedgerPaths

inductive Tag | lf (j : ℕ) | nd (l : ℕ)
  deriving DecidableEq

variable {W : Type*} (h : Tag → W × W × W → W)

/-- the words of a leaf: w₁, then the pairs (w₂ⱼ, w₂ⱼ₊₁), last pair first -/
abbrev Words (W : Type*) := W × List (W × W)
/-- an input of h with its tag -/
abbrev Input (W : Type*) := Tag × (W × W × W)

/-- the end of the chain of calls under the tags (lf,1), (lf,2), ... -/
def chain (w : W) : List (W × W) → W
  | [] => w
  | p :: ps => h (.lf (ps.length + 1)) (chain w ps, p.1, p.2)
def chainInputs (w : W) : List (W × W) → List (Input W)
  | [] => []
  | p :: ps => (.lf (ps.length + 1), (chain h w ps, p.1, p.2)) :: chainInputs w ps
def leaf (z : Words W) : W := chain h z.1 z.2

/-- a ternary tree that spans the levels from b up to its index -/
inductive Tr (α : Type*) (b : ℕ) : ℕ → Type _
  | slot : α → Tr α b b
  | node {n} : Tr α b n → Tr α b n → Tr α b n → Tr α b (n + 1)

variable {α β : Type*} {b : ℕ}
def Tr.root (f : α → W) : {n : ℕ} → Tr α b n → W
  | _, .slot a => f a
  | _, .node (n := n) x y z => h (.nd (n + 1)) (x.root f, y.root f, z.root f)
def Tr.slots : {n : ℕ} → Tr α b n → List α
  | _, .slot a => [a]
  | _, .node x y z => x.slots ++ y.slots ++ z.slots
/-- all inputs of h in a tree of leaves, the chains included -/
def Tr.inputs : {n : ℕ} → Tr (Words W) 0 n → List (Input W)
  | _, .slot a => chainInputs h a.1 a.2
  | _, .node (n := n) x y z =>
    (.nd (n + 1), (x.root h (leaf h), y.root h (leaf h), z.root h (leaf h))) :: (x.inputs ++ y.inputs ++ z.inputs)
/-- attach a tree under each slot -/
def Tr.graft (g : α → Tr β 0 b) : {n : ℕ} → Tr α b n → Tr β 0 n
  | _, .slot a => g a
  | _, .node x y z => .node (x.graft g) (y.graft g) (z.graft g)

/-- a step of a path: a position digit and two siblings -/
abbrev Step (W : Type*) := Fin 3 × W × W
def place (y : W) (s : Step W) : W × W × W :=
  if s.1 = 0 then (y, s.2.1, s.2.2) else if s.1 = 1 then (s.2.1, y, s.2.2) else (s.2.1, s.2.2, y)
/-- hash y up a path (top step first), under the tags (nd,1), (nd,2), ... -/
def climb (y : W) : List (Step W) → W
  | [] => y
  | s :: p => h (.nd (p.length + 1)) (place (climb y p) s)
def climbInputs (y : W) : List (Step W) → List (Input W)
  | [] => []
  | s :: p => (.nd (p.length + 1), place (climb h y p) s) :: climbInputs y p
/-- the inputs of h in Check -/
def checkInputs (z : Words W) (p : List (Step W)) : List (Input W) :=
  climbInputs h (leaf h z) p ++ chainInputs h z.1 z.2

/-- an input of the first list collides with one of the second, under the same tag -/
def Collide (A B : List (Input W)) : Prop :=
  ∃ τ u v, (τ, u) ∈ A ∧ (τ, v) ∈ B ∧ u ≠ v ∧ h τ u = h τ v

theorem Collide.mono {A B A' B' : List (Input W)} (hA : A ⊆ A') (hB : B ⊆ B') :
    Collide h A B → Collide h A' B'
  | ⟨τ, u, v, a, c, d⟩ => ⟨τ, u, v, hA a, hB c, d⟩

theorem chain_eq (w w' : W) : ∀ (ps qs : List (W × W)), ps.length = qs.length →
    chain h w ps = chain h w' qs → (w, ps) = (w', qs) ∨ Collide h (chainInputs h w ps) (chainInputs h w' qs)
  | [], [], _, e => .inl (by simpa [chain] using e)
  | p :: ps, q :: qs, hl, e => by
    have hl' : ps.length = qs.length := by simpa using hl
    by_cases e' : (chain h w ps, p.1, p.2) = (chain h w' qs, q.1, q.2)
    · simp only [Prod.mk.injEq] at e'
      rcases chain_eq w w' ps qs hl' e'.1 with r | r
      · left
        simp only [Prod.mk.injEq] at r ⊢
        exact ⟨r.1, by rw [r.2, Prod.ext e'.2.1 e'.2.2]⟩
      · exact .inr (r.mono h (List.subset_cons_self _ _) (List.subset_cons_self _ _))
    · refine .inr ⟨.lf (ps.length + 1), _, _, by simp [chainInputs], by simp [chainInputs, hl'], e', ?_⟩
      simpa [chain, hl'] using e

/-- a path that reaches the root of a tree of the same height ends in one of its leaves, or collides with it -/
theorem path (z : Words W) : ∀ {n} (t : Tr (Words W) 0 n) (p : List (Step W)), p.length = n →
    (∀ a ∈ t.slots, a.2.length = z.2.length) → climb h (leaf h z) p = t.root h (leaf h) →
    z ∈ t.slots ∨ Collide h (checkInputs h z p) (t.inputs h) := by
  intro n t
  induction t with
  | slot a =>
    intro p hp hl e
    obtain rfl := List.length_eq_zero_iff.mp hp
    rcases chain_eq h z.1 a.1 z.2 a.2 (hl a (by simp [Tr.slots])).symm e with r | r
    · left; simp only [Tr.slots, List.mem_singleton]; exact r
    · right; simpa [checkInputs, climbInputs, Tr.inputs] using r
  | @node n x y w ihx ihy ihw =>
    intro p hp hl e
    obtain _ | ⟨s, p⟩ := p
    · simp at hp
    have hp' : p.length = n := by simpa using hp
    have sub : checkInputs h z p ⊆ checkInputs h z (s :: p) := by
      intro i hi; simp only [checkInputs, climbInputs, List.cons_append]; exact List.mem_cons_of_mem _ hi
    simp only [Tr.slots, List.mem_append] at hl ⊢
    by_cases e' : place (climb h (leaf h z) p) s = (x.root h (leaf h), y.root h (leaf h), w.root h (leaf h))
    · unfold place at e'
      split_ifs at e' <;> simp only [Prod.mk.injEq] at e'
      · rcases ihx p hp' (fun a ha => hl a (.inl (.inl ha))) e'.1 with r | r
        · exact .inl (.inl (.inl r))
        · exact .inr (r.mono h sub fun i hi => by simp [Tr.inputs, hi])
      · rcases ihy p hp' (fun a ha => hl a (.inl (.inr ha))) e'.2.1 with r | r
        · exact .inl (.inl (.inr r))
        · exact .inr (r.mono h sub fun i hi => by simp [Tr.inputs, hi])
      · rcases ihw p hp' (fun a ha => hl a (.inr ha)) e'.2.2 with r | r
        · exact .inl (.inr r)
        · exact .inr (r.mono h sub fun i hi => by simp [Tr.inputs, hi])
    · refine .inr ⟨.nd (n + 1), _, _, by simp [checkInputs, climbInputs, hp'], by simp [Tr.inputs], e', ?_⟩
      simpa [climb, Tr.root, hp'] using e

theorem root_graft (f : β → W) (g : α → Tr β 0 b) (ρ : α → W) (hg : ∀ a, (g a).root h f = ρ a) :
    ∀ {n} (U : Tr α b n), (U.graft g).root h f = U.root h ρ := by
  intro n U
  induction U with
  | slot a => exact hg a
  | node x y z a c d => simp [Tr.graft, Tr.root, a, c, d]

theorem mem_graft (g : α → Tr β 0 b) (z : β) :
    ∀ {n} (U : Tr α b n), z ∈ (U.graft g).slots → ∃ a ∈ U.slots, z ∈ (g a).slots := by
  intro n U
  induction U with
  | slot a => exact fun hz => ⟨a, by simp [Tr.slots], hz⟩
  | node x y w a c d =>
    simp only [Tr.graft, Tr.slots, List.mem_append]
    rintro ((hz | hz) | hz)
    · obtain ⟨e, he, r⟩ := a hz; exact ⟨e, .inl (.inl he), r⟩
    · obtain ⟨e, he, r⟩ := c hz; exact ⟨e, .inl (.inr he), r⟩
    · obtain ⟨e, he, r⟩ := d hz; exact ⟨e, .inr he, r⟩

/-- Entries E, each with the root ρ that is on chain and the tree of leaves from its witness. -/
structure Ledger (E : Type*) (d₀ μ : ℕ) where
  ρ : E → W
  tree : E → Tr (Words W) 0 d₀
  /-- the all-zero words, and the tree of empty leaves -/
  zero : Words W
  empty : Tr (Words W) 0 d₀
  root_tree : ∀ e, (tree e).root h (leaf h) = ρ e
  slots_empty : ∀ a ∈ empty.slots, a = zero
  len_tree : ∀ e, ∀ a ∈ (tree e).slots, a.2.length = μ
  len_zero : zero.2.length = μ

variable {h} {E : Type*} {d₀ μ : ℕ} (L : Ledger h E d₀ μ)
/-- the anchor over a part U of the ledger tree, whose slots hold an entry's root or that of the empty tree -/
def Ledger.anchor {n} (U : Tr (Option E) d₀ n) : W :=
  U.root h fun o => o.elim (L.empty.root h (leaf h)) L.ρ
/-- the whole tree under that anchor -/
def Ledger.whole {n} (U : Tr (Option E) d₀ n) : Tr (Words W) 0 n := U.graft fun o => o.elim L.empty L.tree
def Ledger.Check {n} (U : Tr (Option E) d₀ n) (z : Words W) (p : List (Step W)) : Prop :=
  z ≠ L.zero ∧ z.2.length = μ ∧ p.length = n ∧ climb h (leaf h z) p = L.anchor U

/-- Lemma 6 -/
theorem Ledger.paths {n} (U : Tr (Option E) d₀ n) (z : Words W) (p : List (Step W)) (c : L.Check U z p) :
    (∃ e, some e ∈ U.slots ∧ z ∈ (L.tree e).slots) ∨ Collide h (checkInputs h z p) ((L.whole U).inputs h) := by
  obtain ⟨c0, c1, c2, c3⟩ := c
  have r := root_graft h (leaf h) (fun o : Option E => o.elim L.empty L.tree)
    (fun o => o.elim (L.empty.root h (leaf h)) L.ρ) (by rintro (_ | e); exacts [rfl, L.root_tree e]) U
  refine (path h z (L.whole U) p c2 (fun a ha => ?_) (c3.trans r.symm)).imp_left fun hz => ?_
  · obtain ⟨_ | e, -, he⟩ := mem_graft _ a U ha
    · rw [L.slots_empty a he, L.len_zero, c1]
    · rw [L.len_tree e a he, c1]
  · obtain ⟨_ | e, hU, he⟩ := mem_graft _ z U hz
    · exact absurd (L.slots_empty z he) c0
    · exact ⟨e, hU, he⟩

/-- a receipt for the words z: an anchor's part of the ledger tree, and a path -/
structure Receipt (W E : Type*) (d₀ : ℕ) where
  z : Words W
  n : ℕ
  U : Tr (Option E) d₀ n
  p : List (Step W)

def Ledger.Bad (k : Receipt W E d₀) : Prop := Collide h (checkInputs h k.z k.p) ((L.whole k.U).inputs h)

/-- A derivation of the leaf z of entry e: Φ holds in the context of e, and each child is a derived leaf of a strictly
earlier entry. Being inductive, it is finite and has no cycle. -/
inductive Ledger.Der (Φ : E → Words W → List (Words W) → Prop) (height : E → ℕ) : E → Words W → Prop
  | mk (e z zs) (f : Words W → E) : z ∈ (L.tree e).slots → Φ e z zs → (∀ y ∈ zs, height (f y) < height e) →
      (∀ y ∈ zs, Der Φ height (f y) y) → Der Φ height e z

/-- The deterministic part of Theorem 1. Let every non-empty slot of an entry meet Φ, with children whose receipts pass
Check at anchors over strictly earlier entries, and let none of these receipts collide with the tree under its anchor.
Then every non-empty slot has a derivation. And an opening that passes Check (a child of a release is one) names a
derived leaf of an entry under its anchor, or collides. -/
theorem Ledger.derivation (Φ : E → Words W → List (Words W) → Prop) (height : E → ℕ)
    (kids : E → Words W → List (Receipt W E d₀))
    (hΦ : ∀ e, ∀ z ∈ (L.tree e).slots, z ≠ L.zero → Φ e z ((kids e z).map (·.z)))
    (hk : ∀ e, ∀ z ∈ (L.tree e).slots, z ≠ L.zero → ∀ k ∈ kids e z,
      L.Check k.U k.z k.p ∧ ∀ e', some e' ∈ k.U.slots → height e' < height e)
    (good : ∀ e, ∀ z ∈ (L.tree e).slots, ∀ k ∈ kids e z, ¬ L.Bad k) :
    (∀ e, ∀ z ∈ (L.tree e).slots, z ≠ L.zero → L.Der Φ height e z) ∧
    ∀ o : Receipt W E d₀, L.Check o.U o.z o.p → (∃ e, some e ∈ o.U.slots ∧ L.Der Φ height e o.z) ∨ L.Bad o := by
  have main : ∀ e, ∀ z ∈ (L.tree e).slots, z ≠ L.zero → L.Der Φ height e z := by
    intro e
    induction e using (InvImage.wf height wellFounded_lt).induction with
    | _ e ih =>
      intro z hz h0
      have : ∀ y, ∃ e', y ∈ (kids e z).map (·.z) → height e' < height e ∧ L.Der Φ height e' y := by
        intro y
        by_cases hy : y ∈ (kids e z).map (·.z)
        · obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hy
          obtain ⟨c, lt⟩ := hk e z hz h0 k hk'
          rcases L.paths k.U k.z k.p c with ⟨e', h1, h2⟩ | r
          · exact ⟨e', fun _ => ⟨lt e' h1, ih e' (lt e' h1) _ h2 c.1⟩⟩
          · exact absurd r (good e z hz k hk')
        · exact ⟨e, fun h => absurd h hy⟩
      choose f hf using this
      exact .mk e z _ f hz (hΦ e z hz h0) (fun y hy => (hf y hy).1) fun y hy => (hf y hy).2
  exact ⟨main, fun o c => (L.paths o.U o.z o.p c).imp_left fun ⟨e, h1, h2⟩ => ⟨e, h1, main e _ h2 c.1⟩⟩

/-! Completeness of Check, and an instance at the page's sizes. -/

theorem path_complete (z : Words W) : ∀ {n} (t : Tr (Words W) 0 n), z ∈ t.slots →
    ∃ p : List (Step W), p.length = n ∧ climb h (leaf h z) p = t.root h (leaf h) := by
  intro n t
  induction t with
  | slot a => intro hz; obtain rfl := List.mem_singleton.mp hz; exact ⟨[], rfl, rfl⟩
  | node x y w a c d =>
    simp only [Tr.slots, List.mem_append]
    rintro ((hz | hz) | hz)
    · obtain ⟨p, l, e⟩ := a hz
      exact ⟨(0, y.root h (leaf h), w.root h (leaf h)) :: p, by simp [l], by simp [climb, place, Tr.root, l, e]⟩
    · obtain ⟨p, l, e⟩ := c hz
      exact ⟨(1, x.root h (leaf h), w.root h (leaf h)) :: p, by simp [l], by simp [climb, place, Tr.root, l, e]⟩
    · obtain ⟨p, l, e⟩ := d hz
      exact ⟨(2, x.root h (leaf h), y.root h (leaf h)) :: p, by simp [l], by simp [climb, place, Tr.root, l, e]⟩

theorem mem_graft_of (g : α → Tr β 0 b) (z : β) (a : α) (hz : z ∈ (g a).slots) :
    ∀ {n} (U : Tr α b n), a ∈ U.slots → z ∈ (U.graft g).slots := by
  intro n U
  induction U with
  | slot c => intro ha; obtain rfl := List.mem_singleton.mp ha; exact hz
  | node x y w i j k =>
    simp only [Tr.graft, Tr.slots, List.mem_append]
    rintro ((ha | ha) | ha)
    exacts [.inl (.inl (i ha)), .inl (.inr (j ha)), .inr (k ha)]

/-- every non-empty slot of an entry under an anchor has a receipt that passes Check -/
theorem Ledger.check_complete {n} (U : Tr (Option E) d₀ n) (e : E) (he : some e ∈ U.slots) (z : Words W)
    (hz : z ∈ (L.tree e).slots) (h0 : z ≠ L.zero) : ∃ p, L.Check U z p := by
  obtain ⟨p, l, c⟩ := path_complete (h := h) z (L.whole U) (mem_graft_of _ z (some e) hz U he)
  exact ⟨p, h0, L.len_tree e z hz, l, c.trans (root_graft h (leaf h) _ _
    (by rintro (_ | e); exacts [rfl, L.root_tree e]) U)⟩

/-- the first slot holds a, and all others hold c -/
def Tr.first (a c : α) (b : ℕ) : (n : ℕ) → Tr α b (b + n)
  | 0 => .slot a
  | n + 1 => .node (first a c b n) (first c c b n) (first c c b n)
theorem first_mem (a c : α) (b n : ℕ) : a ∈ (Tr.first a c b n).slots := by
  induction n with
  | zero => simp [Tr.first, Tr.slots]
  | succ n ih => simp [Tr.first, Tr.slots, ih]
theorem mem_first (c x : α) (b n : ℕ) : ∀ a, x ∈ (Tr.first a c b n).slots → x = a ∨ x = c := by
  induction n with
  | zero => intro a; simp +contextual [Tr.first, Tr.slots]
  | succ n ih =>
    intro a
    simp only [Tr.first, Tr.slots, List.mem_append]
    rintro ((hx | hx) | hx)
    exacts [ih a hx, .inr ((ih c hx).elim id id), .inr ((ih c hx).elim id id)]

/-- formal terms, on which h has no collision -/
inductive Tm | atom (n : ℕ) | app (τ : Tag) (a b c : Tm)
def hT (τ : Tag) (u : Tm × Tm × Tm) : Tm := .app τ u.1 u.2.1 u.2.2
def words (n : ℕ) : Words Tm := (.atom n, List.replicate 7 (.atom 0, .atom 0))
/-- two entries of 10 levels, with leaves of 7 calls; each entry holds one claim, words 1 for false and words 2 for true -/
def twoEntries : Ledger hT Bool 10 7 where
  ρ e := (Tr.first (words (e.toNat + 1)) (words 0) 0 10).root hT (leaf hT)
  tree e := Tr.first (words (e.toNat + 1)) (words 0) 0 10
  zero := words 0
  empty := Tr.first (words 0) (words 0) 0 10
  root_tree _ := rfl
  slots_empty a ha := (mem_first _ a 0 10 _ ha).elim id id
  len_tree e a ha := by rcases mem_first _ a 0 10 _ ha with rfl | rfl <;> rfl
  len_zero := rfl

/-- The hypotheses of Ledger.derivation hold together: the second entry's claim cites the first by a path of 21 levels.
So that claim has a derivation. -/
theorem twoEntries_der :
    let Φ := fun (e : Bool) z zs => z = words (e.toNat + 1) ∧ zs = if e then [words 1] else []
    (∃ p, p.length = 21 ∧
      let kids := fun (e : Bool) (_ : Words Tm) =>
        if e then [(⟨words 1, 21, Tr.first (some false) none 10 11, p⟩ : Receipt Tm Bool 10)] else []
      (∀ e, ∀ z ∈ (twoEntries.tree e).slots, z ≠ twoEntries.zero → Φ e z ((kids e z).map (·.z))) ∧
      (∀ e, ∀ z ∈ (twoEntries.tree e).slots, z ≠ twoEntries.zero → ∀ k ∈ kids e z,
        twoEntries.Check k.U k.z k.p ∧ ∀ e', some e' ∈ k.U.slots → e'.toNat < e.toNat) ∧
      ∀ e, ∀ z ∈ (twoEntries.tree e).slots, ∀ k ∈ kids e z, ¬ twoEntries.Bad k) ∧
    twoEntries.Der Φ Bool.toNat true (words 2) := by
  intro Φ
  have ne : ∀ n, words (n + 1) ≠ twoEntries.zero := fun n => by simp [twoEntries, words]
  obtain ⟨p, hp⟩ := twoEntries.check_complete (Tr.first (some false) none 10 11) false (first_mem ..) (words 1)
    (first_mem ..) (ne 0)
  refine (and_iff_left_of_imp ?_).2 ⟨p, hp.2.2.1, ?_, ?_, ?_⟩
  · rintro ⟨p, -, a, b, c⟩
    exact (twoEntries.derivation _ _ _ a b c).1 true _ (first_mem ..) (ne 1)
  · intro e z hz h0
    exact ⟨(mem_first _ z 0 10 _ hz).resolve_right h0, by cases e <;> simp⟩
  · rintro (_ | _) z _ _ k hk
    · simp at hk
    · obtain rfl := List.mem_singleton.mp hk
      refine ⟨hp, fun e' he => ?_⟩
      rcases mem_first _ _ 10 11 _ he with r | r <;> simp_all
  · rintro e z _ k _ ⟨τ, ⟨_, _, _⟩, ⟨_, _, _⟩, -, -, ne, eq⟩
    simp_all [hT]

/-- The strict inequality is needed. A claim whose predicate asks for itself has a receipt that passes Check under its
own entry, without a collision, and it has no derivation. -/
theorem self_citing (height : Bool → ℕ) :
    (∃ p, twoEntries.Check (Tr.first (some false) none 10 11) (words 1) p ∧
      ¬ twoEntries.Bad ⟨words 1, 21, Tr.first (some false) none 10 11, p⟩) ∧
    ∀ e z, ¬ twoEntries.Der (fun _ z zs => zs = [z]) height e z := by
  refine ⟨(twoEntries.check_complete _ false (first_mem ..) (words 1) (first_mem ..)
    (by simp [twoEntries, words])).imp fun p hp => ⟨hp, ?_⟩, fun e z d => ?_⟩
  · rintro ⟨τ, ⟨_, _, _⟩, ⟨_, _, _⟩, -, -, ne, eq⟩
    simp_all [hT]
  · induction d with
    | mk e z zs f _ h _ _ ih => exact ih z (by simp [h])

/-- a derivation needs its children in earlier entries, and its claim in a slot -/
theorem der_needs : let Φ := fun (e : Bool) (_ : Words Tm) zs => zs = if e then [words 1] else []
    ¬ twoEntries.Der Φ (fun _ => 0) true (words 2) ∧ ¬ twoEntries.Der Φ Bool.toNat false (words 3) := by
  refine ⟨fun d => ?_, fun d => ?_⟩ <;> cases d with
  | mk _ _ zs f m h lt _ => ?_
  · exact lt_irrefl _ (lt (words 1) (by simp [h]))
  · simpa [words] using mem_first _ _ 0 10 _ m

/-- the collision is found by comparing the two lists -/
theorem collide_iff {A B : List (Input W)} :
    Collide h A B ↔ ∃ a ∈ A, ∃ b ∈ B, a.1 = b.1 ∧ a.2 ≠ b.2 ∧ h a.1 a.2 = h a.1 b.2 :=
  ⟨fun ⟨_, _, _, a, b, n, e⟩ => ⟨_, a, _, b, rfl, n, e⟩,
    fun ⟨a, ha, b, hb, t, n, e⟩ => ⟨a.1, a.2, b.2, ha, t ▸ hb, n, e⟩⟩

/-- a hash on bytes, which has collisions under every tag -/
def hByte (_ : Tag) (u : Fin 256 × Fin 256 × Fin 256) : Fin 256 := 1 + u.1 + 3 * u.2.1 + 7 * u.2.2
/-- With it, in a tree of three leaves, the honest path of a leaf meets no collision, and a path from a word that is
not a leaf meets one. -/
theorem byte_tree : let t : Tr (Words (Fin 256)) 0 1 := .node (.slot (1, [(2, 3)])) (.slot (0, [(0, 0)])) (.slot (0, [(0, 0)]))
    climb hByte (leaf hByte (1, [(2, 3)])) [(0, 1, 1)] = t.root hByte (leaf hByte) ∧
    ¬ Collide hByte (checkInputs hByte (1, [(2, 3)]) [(0, 1, 1)]) (t.inputs hByte) ∧
    climb hByte (leaf hByte (4, [(1, 3)])) [(0, 1, 1)] = t.root hByte (leaf hByte) ∧
    Collide hByte (checkInputs hByte (4, [(1, 3)]) [(0, 1, 1)]) (t.inputs hByte) := by
  simp only [collide_iff]; decide +kernel

end HashProofs.LedgerPaths
#print axioms HashProofs.LedgerPaths.Ledger.paths
#print axioms HashProofs.LedgerPaths.Ledger.derivation
#print axioms HashProofs.LedgerPaths.Ledger.check_complete
#print axioms HashProofs.LedgerPaths.twoEntries_der
#print axioms HashProofs.LedgerPaths.self_citing
#print axioms HashProofs.LedgerPaths.byte_tree
