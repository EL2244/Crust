/-! Epoch trees and reads (section 3 of the page), for any hash h on the three kinds of call. -/
namespace SpendWindowRules

abbrev Word := BitVec 256

structure Quad where
  (a b c d : Word)
  deriving DecidableEq
def Quad.list (q : Quad) : List Word := [q.a, q.b, q.c, q.d]
def Quad.of (f : Nat → Word) : Quad := ⟨f 0, f 1, f 2, f 3⟩

/-- The inputs of the trees' hash. -/
inductive Call where
  | leaf (q : Quad)
  | node (q : Quad)
  | record (prev : Word) (top : Quad) (f lo : BitVec 24)
  deriving DecidableEq

def insertWord (x : Word) : List Word → List Word
  | [] => [x]
  | y :: r => if x ≤ y then x :: y :: r else y :: insertWord x r
def sorted (F : List Word) : List Word := F.foldr insertWord []

/-- z₀, the sorted words, and then all ones. -/
def seq (z₀ : Word) (ks : List Word) : Nat → Word
  | 0 => z₀
  | i+1 => ks.getD i (.allOnes 256)

def leaves (ks : List Word) : Nat := ks.length / 3 + 1
def leafAt (ks : List Word) (p : Nat) : Quad := .of fun j => seq 0 ks (3*p + j)
/-- Node p of level l; a missing node is 0. -/
def node (h : Call → Word) (ks : List Word) : Nat → Nat → Word
  | 0, p => if p < leaves ks then h (.leaf (leafAt ks p)) else 0
  | l+1, p => if p * 4^(l+1) < leaves ks then h (.node (.of fun j => node h ks l (4*p + j))) else 0
/-- The level of the four top nodes. The depth is level + 1. -/
def level (ks : List Word) : Nat := (ks.length / 3).log2 / 2
def top (h : Call → Word) (F : List Word) : Quad := .of (node h (sorted F) (level (sorted F)))

/-- The call whose output is node p of level l. -/
def callAt (h : Call → Word) (ks : List Word) : Nat → Nat → Call
  | 0, p => .leaf (leafAt ks p)
  | l+1, p => .node (.of fun j => node h ks l (4*p + j))
/-- The calls that build the tree of F. -/
def TreeCall (h : Call → Word) (F : List Word) (y : Call) : Prop :=
  ∃ l ≤ level (sorted F), ∃ p, p * 4^l < leaves (sorted F) ∧ y = callAt h (sorted F) l p

/-- x hashes to 0, or collides with one of the honest calls. -/
def Clash (h : Call → Word) (Honest : Call → Prop) (x : Call) : Prop := h x = 0 ∨ ∃ y, Honest y ∧ y ≠ x ∧ h y = h x

/-- A path of any length from four nodes down to a leaf: each output is one of the four words above it. -/
def opens (h : Call → Word) : Quad → List Quad → Quad → Bool
  | q, [], lf => decide (h (.leaf lf) ∈ q.list)
  | q, n :: r, lf => decide (h (.node n) ∈ q.list) && opens h n r lf
def between (q : Quad) (g : Word) : Bool := decide ((q.a < g ∧ g < q.b) ∨ (q.b < g ∧ g < q.c) ∨ (q.c < g ∧ g < q.d))

theorem mem_insertWord {x z : Word} : ∀ {l}, z ∈ insertWord x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertWord]
  | y :: r => by
    unfold insertWord; split
    · simp
    · simp only [List.mem_cons, mem_insertWord (l := r)]; constructor <;> rintro (h | h | h) <;> simp [h]
theorem mem_sorted {z : Word} : ∀ {F}, z ∈ sorted F ↔ z ∈ F
  | [] => Iff.rfl
  | x :: r => by
    show z ∈ insertWord x (sorted r) ↔ _
    rw [mem_insertWord, mem_sorted, List.mem_cons]
theorem length_insertWord (x : Word) : ∀ l, (insertWord x l).length = l.length + 1
  | [] => rfl
  | y :: r => by unfold insertWord; split <;> simp [length_insertWord x r]
theorem length_sorted : ∀ F, (sorted F).length = F.length
  | [] => rfl
  | x :: r => by
    show (insertWord x (sorted r)).length = _
    rw [length_insertWord, length_sorted r, List.length_cons]
theorem pairwise_insertWord (x : Word) : ∀ l : List Word, l.Pairwise (· ≤ ·) → (insertWord x l).Pairwise (· ≤ ·)
  | [], _ => by simp [insertWord]
  | y :: r, h => by
    have ⟨h1, h2⟩ := List.pairwise_cons.1 h
    unfold insertWord; split
    · next c => exact List.pairwise_cons.2 ⟨fun z m => (List.mem_cons.1 m).elim (· ▸ c) fun m => BitVec.le_trans c (h1 z m), h⟩
    · next c =>
      refine List.pairwise_cons.2 ⟨fun z m => (mem_insertWord.1 m).elim (fun e => ?_) (h1 z), pairwise_insertWord x r h2⟩
      rw [e]; rw [BitVec.le_def] at *; omega
theorem pairwise_sorted : ∀ F, (sorted F).Pairwise (· ≤ ·)
  | [] => .nil
  | x :: r => pairwise_insertWord x _ (pairwise_sorted r)

theorem seq_cons (z k : Word) (r : List Word) (i : Nat) : seq z (k :: r) (i+1) = seq k r i := by cases i <;> rfl

/-- No member lies strictly between two neighbors. -/
theorem gap_excl {g : Word} : ∀ (ks : List Word) (z : Word) (i : Nat), ks.Pairwise (· ≤ ·) →
    seq z ks i < g → g < seq z ks (i+1) → g ∉ ks
  | [], _, _, _, _, _ => nofun
  | k :: r, z, 0, s, _, b => fun m => by
    have b : g < k := b
    rcases List.mem_cons.1 m with e | m
    · rw [e, BitVec.lt_def] at b; omega
    · have := (List.pairwise_cons.1 s).1 g m; rw [BitVec.lt_def] at b; rw [BitVec.le_def] at this; omega
  | k :: r, z, i+1, s, a, b => fun m => by
    rw [seq_cons] at a b
    have ⟨s1, s2⟩ := List.pairwise_cons.1 s
    rcases List.mem_cons.1 m with e | m
    · have : k ≤ seq k r i := by
        cases i with
        | zero => exact BitVec.le_refl _
        | succ i =>
          simp only [seq, List.getD_eq_getElem?_getD]
          cases q : r[i]? with
          | none => exact BitVec.le_def.2 (by have := k.isLt; simp only [Option.getD_none, BitVec.toNat_allOnes]; omega)
          | some y => exact s1 y (List.mem_of_getElem? q)
      rw [e, BitVec.lt_def] at a; rw [BitVec.le_def] at this; omega
    · exact gap_excl r k i s2 a b m

/-- The number of words up to g. -/
def rank (g : Word) : List Word → Nat
  | [] => 0
  | k :: r => if g < k then 0 else rank g r + 1
theorem gap_ex {g : Word} (h1 : g ≠ .allOnes 256) : ∀ (ks : List Word) (z : Word), z < g → g ∉ ks →
    rank g ks ≤ ks.length ∧ seq z ks (rank g ks) < g ∧ g < seq z ks (rank g ks + 1)
  | [], z, a, _ => ⟨Nat.le_refl _, a, by
      have := g.isLt; have : g.toNat ≠ 2^256 - 1 := fun e => h1 (BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_allOnes]))
      show g < .allOnes 256
      rw [BitVec.lt_def, BitVec.toNat_allOnes]; omega⟩
  | k :: r, z, a, n => by
    unfold rank; split
    · next c => exact ⟨Nat.zero_le _, a, c⟩
    · next c =>
      have ne : g.toNat ≠ k.toNat := fun e => n (BitVec.eq_of_toNat_eq e ▸ List.mem_cons_self)
      have := gap_ex h1 r k (by rw [BitVec.lt_def] at *; omega) fun m => n (List.mem_cons_of_mem _ m)
      rw [seq_cons, seq_cons]; exact ⟨Nat.succ_le_succ this.1, this.2⟩

variable {h : Call → Word}

theorem node_eq (ks : List Word) (l p : Nat) : node h ks l p = if p * 4^l < leaves ks then h (callAt h ks l p) else 0 := by
  cases l <;> simp [node, callAt]

theorem mem_of {f : Nat → Word} {v : Word} : v ∈ (Quad.of f).list ↔ ∃ j < 4, v = f j := by
  simp only [Quad.of, Quad.list, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (e | e | e | e) <;> exact ⟨_, by omega, e⟩
  · rintro ⟨j, l, e⟩
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [e]

/-- A call whose output is a node of the tree is the true call, or clashes. -/
theorem true_call {F : List Word} {x : Call} {l p : Nat} (hl : l ≤ level (sorted F)) (e : h x = node h (sorted F) l p) :
    x = callAt h (sorted F) l p ∨ Clash h (TreeCall h F) x := by
  rw [node_eq] at e
  split at e
  · next c =>
    by_cases q : x = callAt h (sorted F) l p
    · exact .inl q
    · exact .inr (.inr ⟨_, ⟨l, hl, p, c, rfl⟩, fun z => q z.symm, e.symm⟩)
  · exact .inr (.inl e)

theorem opens_sound {F : List Word} {lf : Quad} : ∀ (path : List Quad) (q : Quad),
    (∀ v ∈ q.list, ∃ l ≤ level (sorted F), ∃ p, v = node h (sorted F) l p) → opens h q path lf = true →
    (∃ p, lf = leafAt (sorted F) p) ∨ ∃ x ∈ Call.leaf lf :: path.map .node, Clash h (TreeCall h F) x
  | [], q, k, o => by
    obtain ⟨l, hl, p, e⟩ := k _ (of_decide_eq_true o)
    rcases true_call hl e with t | t
    · cases l with
      | zero => exact .inl ⟨p, Call.leaf.inj t⟩
      | succ l => cases t
    · exact .inr ⟨_, List.mem_cons_self, t⟩
  | n :: r, q, k, o => by
    simp only [opens, Bool.and_eq_true, decide_eq_true_eq] at o
    obtain ⟨l, hl, p, e⟩ := k _ o.1
    rcases true_call hl e with t | t
    · cases l with
      | zero => cases t
      | succ l =>
        refine (opens_sound r n (fun v m => ?_) o.2).imp_right fun ⟨x, m, c⟩ => ⟨x, ?_, c⟩
        · rw [Call.node.inj t] at m; obtain ⟨j, _, e⟩ := mem_of.1 m; exact ⟨l, by omega, _, e⟩
        · simp only [List.mem_cons, List.map_cons] at m ⊢; rcases m with m | m <;> simp [m]
    · exact .inr ⟨_, by simp, t⟩

/-- A read under the true top nodes shows that its word is absent, or one of its calls clashes. -/
theorem read_sound {F : List Word} {g : Word} {path : List Quad} {lf : Quad} (o : opens h (top h F) path lf = true)
    (b : between lf g = true) : g ∉ F ∨ ∃ x ∈ Call.leaf lf :: path.map .node, Clash h (TreeCall h F) x := by
  refine (opens_sound path _ (fun v m => ?_) o).imp_left ?_
  · obtain ⟨j, _, e⟩ := mem_of.1 m; exact ⟨_, Nat.le_refl _, j, e⟩
  · rintro ⟨p, rfl⟩ m
    rcases of_decide_eq_true b with b | b | b <;> exact gap_excl _ 0 _ (pairwise_sorted F) b.1 b.2 (mem_sorted.2 m)

/-- The four top nodes cover the leaves, and no smaller positive depth does. -/
theorem level_least (ks : List Word) : leaves ks ≤ 4^(level ks + 1) ∧ (level ks = 0 ∨ 4^level ks < leaves ks) := by
  unfold leaves level
  generalize ks.length / 3 = n
  have e : ∀ k, 4^k = 2^(2*k) := fun k => by rw [Nat.pow_mul]
  constructor
  · have := Nat.lt_log2_self (n := n)
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show n.log2 + 1 ≤ 2 * (n.log2 / 2 + 1) by omega)
    rw [e]; omega
  · rcases Nat.eq_zero_or_pos n with rfl | z
    · simp
    · have := Nat.log2_self_le (n := n) (by omega)
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show 2 * (n.log2 / 2) ≤ n.log2 by omega)
      rw [e]; omega

/-- The honest path to leaf p, from level l down. -/
def pathTo (h : Call → Word) (ks : List Word) (p : Nat) : Nat → List Quad
  | 0 => []
  | l+1 => .of (fun j => node h ks l (4 * (p / 4^(l+1)) + j)) :: pathTo h ks p l
theorem length_pathTo (ks : List Word) (p : Nat) : ∀ l, (pathTo h ks p l).length = l
  | 0 => rfl
  | l+1 => by simp [pathTo, length_pathTo ks p l]
theorem opens_pathTo {ks : List Word} {p : Nat} (hp : p < leaves ks) :
    ∀ l, opens h (.of fun j => node h ks l (4 * (p / 4^(l+1)) + j)) (pathTo h ks p l) (leafAt ks p) = true := by
  have m : ∀ l, h (callAt h ks l (p / 4^l)) ∈ (Quad.of fun j => node h ks l (4 * (p / 4^(l+1)) + j)).list := fun l =>
    mem_of.2 ⟨p / 4^l % 4, Nat.mod_lt _ (by omega), by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod, node_eq,
        if_pos (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hp)]⟩
  intro l
  induction l with
  | zero => have := m 0; simp only [Nat.pow_zero, Nat.div_one] at this; exact decide_eq_true this
  | succ l ih => simp only [pathTo, opens, ih, Bool.and_true]; exact decide_eq_true (m (l+1))

/-- Every absent word other than 0 and all ones has a read, with one node for each level. -/
theorem read_complete {F : List Word} {g : Word} (h0 : g ≠ 0) (h1 : g ≠ .allOnes 256) (n : g ∉ F) :
    let ks := sorted F; let p := rank g ks / 3
    opens h (top h F) (pathTo h ks p (level ks)) (leafAt ks p) = true ∧ between (leafAt ks p) g = true := by
  intro ks p
  have z : (0 : Word) < g := by
    have : g.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq e)
    rw [BitVec.lt_def]; exact Nat.pos_of_ne_zero this
  obtain ⟨a, b, c⟩ := gap_ex h1 ks 0 z fun m => n (mem_sorted.1 m)
  have hp : p < leaves ks := by unfold leaves; omega
  constructor
  · have := opens_pathTo (h := h) hp (level ks)
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hp (level_least ks).1)] at this
    simp only [Nat.mul_zero, Nat.zero_add] at this; exact this
  · refine decide_eq_true ?_
    have : rank g ks = 3*p + 0 ∨ rank g ks = 3*p + 1 ∨ rank g ks = 3*p + 2 := by omega
    rcases this with e | e | e <;> rw [e] at b c
    · exact .inl ⟨b, c⟩
    · exact .inr (.inl ⟨b, c⟩)
    · exact .inr (.inr ⟨b, c⟩)

/-- A set of fewer than 3 · 4^14 words has a tree of depth at most 14. -/
theorem level_le {F : List Word} (l : F.length < 3 * 4^14) : level (sorted F) ≤ 13 := by
  rcases (level_least (sorted F)).2 with e | e
  · omega
  · unfold leaves at e; rw [length_sorted] at e
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (a := 4) (by omega)).1 (by omega))

end SpendWindowRules
