import Isa.IR
import Isa.Sym.Trie
/-!
# Cutting a part out of a word function

A small function `h` *embeds* in a large one `g` if its statements occur among those of `g`
after renaming the nodes by a map `ρ`.  Then the nodes of `g` that stand for the outputs of `h` have the
values that `h` computes from the nodes that stand for its inputs.
-/
namespace Isa

def Atom.rename (ρ : List Atom) : Atom → Atom
  | .c v => .c v
  | .n i => ρ.getD i (.c 0)

def Stmt.rename (ρ : List Atom) : Stmt → Stmt
  | .op o a b c => .op o (a.rename ρ) (b.rename ρ) (c.rename ρ)
  | .cat l => .cat (l.map fun s => ⟨s.src.rename ρ, s.lo, s.len⟩)
  | .sel x alts => .sel (x.rename ρ) (alts.map (·.rename ρ))
  | .app f args k => .app f (args.map (·.rename ρ)) k
  | .assert a => .assert (a.rename ρ)

/-- `ρ` sends the `k` nodes from `i` on to the `k` nodes from `j` on. -/
def mapsTo (ρ : List Atom) (i j : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => ρ.getD (i + k) (.c 0) == .n (j + k) && mapsTo ρ i j k

/-- The statement of `g` (nodes from `j` on) whose first node is `x`. -/
def stmtAt : List Stmt → Nat → Nat → Option Stmt
  | [], _, _ => none
  | t :: g, j, x => if j == x && t.width != 0 then some t else stmtAt g (j + t.width) x

def Op.commutes : Op → Bool
  | .add | .mul | .umulh | .smulh | .adc | .carry _ | .and | .or | .xor | .mul52lo | .mul52hi | .mul32u | .mul32s => true
  | _ => false

/-- The statement with the operands of a commutative operation exchanged. -/
def Stmt.swap : Stmt → Stmt
  | .op o a b c => if o.commutes then .op o b a c else .op o a b c
  | s => s

def sameStmt (t : Option Stmt) (s : Stmt) : Bool := t == some s || t == some s.swap

/-- The statements `h` (defining nodes from `i` on) occur in `g` (nodes from `j` on), in any order. -/
def embeds (ρ : List Atom) (g : List Stmt) (j : Nat) : Nat → List Stmt → Bool
  | _, [] => true
  | i, s :: h =>
    (match ρ.getD i (.c 0) with
     | .n x => sameStmt (stmtAt g j x) (s.rename ρ) && mapsTo ρ i x s.width
     | .c _ => false) && embeds ρ g j (i + s.width) h

/-- What is left of a body after `n` statements, with the number of its first node. -/
def skip : Nat → List Stmt → Nat → List Stmt × Nat
  | n + 1, t :: g, j => skip n g (j + t.width)
  | _, g, j => (g, j)

def pull (σ : Nat → W) (ρ : List Atom) : Nat → W := fun i => (ρ.getD i (.c 0)).eval σ

theorem Atom.eval_rename (σ : Nat → W) (ρ : List Atom) (a : Atom) :
    (a.rename ρ).eval σ = a.eval (pull σ ρ) := by
  cases a <;> rfl

theorem catNat_rename (σ : Nat → W) (ρ : List Atom) (l : List Slice) :
    catNat σ (l.map fun s => ⟨s.src.rename ρ, s.lo, s.len⟩) = catNat (pull σ ρ) l := by
  induction l with
  | nil => rfl
  | cons s r ih => simp [catNat, ih, Atom.eval_rename]

theorem mapsTo_spec {ρ : List Atom} {i j k : Nat} (h : mapsTo ρ i j k = true) (σ : Nat → W) :
    ∀ d, d < k → pull σ ρ (i + d) = σ (j + d) := by
  induction k with
  | zero => intro d hd; omega
  | succ k ih =>
    simp only [mapsTo, Bool.and_eq_true, beq_iff_eq] at h
    intro d hd
    by_cases e : d = k
    · subst e; simp only [pull, h.1, Atom.eval]
    · exact ih h.2 d (by omega)

theorem Stmt.width_rename (ρ : List Atom) (s : Stmt) : (s.rename ρ).width = s.width := by
  cases s <;> rfl

theorem Stmt.sat_rename {F : Calls} {σ : Nat → W} {ρ : List Atom} {s : Stmt} {i j : Nat}
    (hm : mapsTo ρ i j s.width = true) (h : (s.rename ρ).Sat F σ j) : s.Sat F (pull σ ρ) i := by
  have m := mapsTo_spec hm σ
  cases s with
  | op o a b c =>
    have := m 0 (by simp [Stmt.width])
    simp only [Stmt.rename, Stmt.Sat, Atom.eval_rename, Nat.add_zero] at *
    rw [this, h]
  | cat l =>
    have := m 0 (by simp [Stmt.width])
    simp only [Stmt.rename, Stmt.Sat, catEval, catNat_rename, Nat.add_zero] at *
    rw [this, h]
  | sel x alts =>
    have := m 0 (by simp [Stmt.width])
    simp only [Stmt.rename, Stmt.Sat, Atom.eval_rename, Nat.add_zero] at *
    rw [this, h]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases alts[(x.eval (pull σ ρ)).toNat]? with
    | none => rfl
    | some a => exact Atom.eval_rename σ ρ a
  | app f args k =>
    intro d hd
    have := m d hd
    have h' := h d hd
    simp only [List.map_map] at h'
    rw [this, h']
    congr 2
    apply List.map_congr_left
    intro a _
    exact Atom.eval_rename σ ρ a
  | assert a => trivial

theorem stmtAt_sat {F : Calls} {σ : Nat → W} {x : Nat} {t : Stmt} :
    ∀ (g : List Stmt) (j : Nat), stmtAt g j x = some t → Sat F σ j g → t.Sat F σ x := by
  intro g
  induction g with
  | nil => intro j e; simp [stmtAt] at e
  | cons s g ih =>
    intro j e hs
    unfold stmtAt at e
    split at e
    · rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      cases e
      exact c.1 ▸ hs.1
    · exact ih _ e hs.2

theorem Op.eval_comm {o : Op} (h : o.commutes = true) (a b c : W) : o.eval a b c = o.eval b a c := by
  cases o <;> simp only [Op.commutes, Bool.false_eq_true] at h <;> simp only [Op.eval]
  · exact BitVec.add_comm ..
  · exact BitVec.mul_comm ..
  · rw [Nat.mul_comm]
  · rw [Int.mul_comm]
  · rw [BitVec.add_comm a]
  · rw [Nat.add_comm (a.toNat % _)]
  · exact BitVec.and_comm ..
  · exact BitVec.or_comm ..
  · exact BitVec.xor_comm ..
  · rw [Nat.mul_comm]
  · rw [Nat.mul_comm]
  · rw [Nat.mul_comm]
  · rw [Int.mul_comm]

theorem Stmt.sat_swap {F : Calls} {σ : Nat → W} {x : Nat} {s : Stmt} (h : s.swap.Sat F σ x) : s.Sat F σ x := by
  cases s with
  | op o a b c =>
    simp only [Stmt.swap] at h
    split at h
    · rename_i hc; exact h.trans (Op.eval_comm hc ..)
    · exact h
  | _ => exact h

theorem skip_sat {F : Calls} {σ : Nat → W} :
    ∀ (n : Nat) (g : List Stmt) (j : Nat), Sat F σ j g → Sat F σ (skip n g j).2 (skip n g j).1 := by
  intro n
  induction n with
  | zero => intro g j h; simpa [skip] using h
  | succ n ih =>
    intro g j h
    cases g with
    | nil => simpa [skip] using h
    | cons t g => exact ih _ _ h.2

theorem embeds_sat {F : Calls} {σ : Nat → W} {ρ : List Atom} {g : List Stmt} {j : Nat} (hs : Sat F σ j g) :
    ∀ (h : List Stmt) (i : Nat), embeds ρ g j i h = true → Sat F (pull σ ρ) i h := by
  intro h
  induction h with
  | nil => intro i _; trivial
  | cons s h ih =>
    intro i e
    simp only [embeds, Bool.and_eq_true] at e
    refine ⟨?_, ih _ e.2⟩
    have e1 := e.1
    split at e1
    · simp only [Bool.and_eq_true] at e1
      refine Stmt.sat_rename e1.2 ?_
      have e0 := e1.1
      simp only [sameStmt, Bool.or_eq_true, beq_iff_eq] at e0
      rcases e0 with e0 | e0
      · exact stmtAt_sat _ _ e0 hs
      · exact Stmt.sat_swap (stmtAt_sat _ _ e0 hs)
    · cases e1

/-! The same check with search trees in place of lists, for large parts. -/

/-- `k x`, with `x` evaluated first. -/
@[inline] def force {α : Type} (x : Nat) (k : Nat → α) : α := Nat.casesOn x (k 0) fun n => k (Nat.succ n)

theorem force_eq {α : Type} (x : Nat) (k : Nat → α) : force x k = k x := by cases x <;> rfl

def index : List Stmt → Nat → Sym.Trie Stmt → Sym.Trie Stmt
  | [], _, T => T
  | t :: g, j, T => force (j + t.width) fun j' => index g j' (if t.width = 0 then T else T.set j t)

def Atom.renameT (ρ : Sym.Trie Atom) : Atom → Atom
  | .c v => .c v
  | .n i => (ρ.get i).getD (.c 0)

def embedsT (ρ : Sym.Trie Atom) (T : Sym.Trie Stmt) : Nat → List Stmt → Bool
  | _, [] => true
  | i, s :: h =>
    (match (ρ.get i).getD (.c 0), s with
     | .n x, .op o a b c => sameStmt (T.get x) (.op o (a.renameT ρ) (b.renameT ρ) (c.renameT ρ))
     | .n x, .cat l => T.get x == some (.cat (l.map fun s => ⟨s.src.renameT ρ, s.lo, s.len⟩))
     | _, _ => false) && force (i + 1) fun i' => embedsT ρ T i' h

theorem index_sat {F : Calls} {σ : Nat → W} : ∀ (g : List Stmt) (j : Nat) (T : Sym.Trie Stmt), Sat F σ j g →
    (∀ x t, T.get x = some t → t.Sat F σ x) → ∀ x t, (index g j T).get x = some t → t.Sat F σ x := by
  intro g
  induction g with
  | nil => intro j T _ h; exact h
  | cons s g ih =>
    intro j T hs h
    rw [index, force_eq]
    refine ih _ _ hs.2 fun x t e => ?_
    split at e
    · exact h x t e
    · rw [Sym.Trie.get_set] at e
      split at e
      · rename_i c; cases e; exact c ▸ hs.1
      · exact h x t e

theorem Atom.renameT_eq (ρ : List Atom) (a : Atom) : a.renameT (.ofList ρ) = a.rename ρ := by
  cases a <;> simp [Atom.renameT, Atom.rename]

theorem embedsT_sat {F : Calls} {σ : Nat → W} {ρ : List Atom} {T : Sym.Trie Stmt}
    (hT : ∀ x t, T.get x = some t → t.Sat F σ x) :
    ∀ (h : List Stmt) (i : Nat), embedsT (.ofList ρ) T i h = true → Sat F (pull σ ρ) i h := by
  intro h
  induction h with
  | nil => intro i _; trivial
  | cons s h ih =>
    intro i e
    simp only [embedsT, Bool.and_eq_true, force_eq, Atom.renameT_eq, Sym.Trie.get_ofList,
      ← List.getD_eq_getElem?_getD] at e
    have e1 := e.1
    split at e1
    · rename_i x o a b c hx
      refine ⟨Stmt.sat_rename (j := x) (by simp only [Stmt.width, mapsTo, Nat.add_zero, hx]; simp) ?_, ih _ e.2⟩
      simp only [sameStmt, Bool.or_eq_true, beq_iff_eq] at e1
      rcases e1 with e0 | e0
      · exact hT _ _ e0
      · exact Stmt.sat_swap (hT _ _ e0)
    · rename_i x l hx
      refine ⟨Stmt.sat_rename (j := x) (by simp only [Stmt.width, mapsTo, Nat.add_zero, hx]; simp) ?_, ih _ e.2⟩
      exact hT _ _ (beq_iff_eq.1 e1)
    · cases e1

theorem catNat_congr_lt {σ τ : Nat → W} {k : Nat} (e : ∀ i, i < k → σ i = τ i) {l : List Slice}
    (h : (l.map (·.src)).all (·.lt k) = true) : catNat σ l = catNat τ l := by
  induction l with
  | nil => rfl
  | cons s r ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at h
    simp only [catNat, Atom.eval_congr e h.1, ih h.2]

theorem map_eval_congr {σ τ : Nat → W} {k : Nat} (e : ∀ i, i < k → σ i = τ i) {l : List Atom}
    (h : l.all (·.lt k) = true) : l.map (·.eval σ) = l.map (·.eval τ) := by
  apply List.map_congr_left
  intro a ha
  exact Atom.eval_congr e (List.all_eq_true.mp h a ha)

/-- Number of nodes that a body defines. -/
def bodyWidth : List Stmt → Nat
  | [] => 0
  | s :: r => s.width + bodyWidth r

/-- The equations of a well-formed body have one solution. -/
theorem Sat.unique {F : Calls} {σ τ : Nat → W} :
    ∀ (b : List Stmt) (k : Nat), wfBody k b = true → (∀ i, i < k → σ i = τ i) → Sat F σ k b → Sat F τ k b →
      ∀ i, i < k + bodyWidth b → σ i = τ i := by
  intro b
  induction b with
  | nil => intro k _ e _ _ i hi; exact e i (by simpa [bodyWidth] using hi)
  | cons s r ih =>
    intro k w e hσ hτ i hi
    simp only [wfBody, Bool.and_eq_true] at w
    refine ih (k + s.width) w.2 ?_ hσ.2 hτ.2 i (by simp only [bodyWidth] at hi; omega)
    intro x hx
    by_cases hk : x < k
    · exact e x hk
    have h1 := hσ.1
    have h2 := hτ.1
    have w1 := w.1
    cases s with
    | op o a b c =>
      have : x = k := by simp only [Stmt.width] at hx; omega
      subst this
      simp only [Stmt.atoms, List.all_cons, Bool.and_eq_true] at w1
      simp only [Stmt.Sat] at h1 h2
      rw [h1, h2, Atom.eval_congr e w1.1, Atom.eval_congr e w1.2.1, Atom.eval_congr e w1.2.2.1]
    | cat l =>
      have : x = k := by simp only [Stmt.width] at hx; omega
      subst this
      simp only [Stmt.Sat, catEval] at h1 h2
      rw [h1, h2, catNat_congr_lt e w1]
    | sel y alts =>
      have : x = k := by simp only [Stmt.width] at hx; omega
      subst this
      simp only [Stmt.atoms, List.all_cons, Bool.and_eq_true] at w1
      simp only [Stmt.Sat] at h1 h2
      rw [h1, h2, Atom.eval_congr e w1.1]
      apply Atom.eval_congr e
      rw [List.getD_eq_getElem?_getD]
      cases hq : alts[(y.eval τ).toNat]? with
      | none => rfl
      | some a => exact List.all_eq_true.mp w1.2 a (List.mem_of_getElem? hq)
    | app f args n =>
      simp only [Stmt.width] at hx
      obtain ⟨d, rfl⟩ : ∃ d, x = k + d := ⟨x - k, by omega⟩
      rw [h1 d (by omega), h2 d (by omega), map_eval_congr (l := args) e w1]
    | assert a => simp only [Stmt.width] at hx; omega

def Fn.wf (h : Fn) : Bool := wfBody h.nIn h.body && h.outs.all (·.lt (h.nIn + bodyWidth h.body))

/-- A valuation that satisfies the body of `h` gives the value of `h` at its inputs. -/
theorem Fn.eval_of_sat {F : Calls} {τ : Nat → W} (h : Fn) (w : h.wf = true) (s : Sat F τ h.nIn h.body) :
    h.eval F ((List.range h.nIn).map τ) = h.outs.map (·.eval τ) := by
  simp only [Fn.wf, Bool.and_eq_true] at w
  refine map_eval_congr (Sat.unique h.body h.nIn w.1 ?_ (h.nodes_sat F _ w.1) s) w.2
  intro i hi
  rw [h.nodes_in F _ i hi]
  simp [hi]

/-- A place where a small function occurs: statements of the large body to skip, and the map of nodes. -/
structure Site where
  skip : Nat
  map : List Atom
  deriving DecidableEq, Repr, Inhabited

def Site.ins (p : Site) (h : Fn) : List Atom := (List.range h.nIn).map (p.map.getD · (.c 0))
def Site.outs (p : Site) (h : Fn) : List Atom := h.outs.map (·.rename p.map)

/-- The check that `h` occurs in `g` at the site `p`. -/
def Fn.occurs (h g : Fn) (p : Site) : Bool :=
  h.wf && let r := skip p.skip g.body g.nIn
    bif (h.body.drop 60).isEmpty then embeds p.map r.1 r.2 h.nIn h.body
    else embedsT (.ofList p.map) (index r.1 r.2 .nil) h.nIn h.body

/-- STATUS: if the check `occurs` accepts, the named nodes of the large function are related by the small one. -/
theorem Fn.occurs_sound {F : Calls} {σ : Nat → W} {h g : Fn} {p : Site}
    (c : h.occurs g p = true) (s : Sat F σ g.nIn g.body) :
    (p.outs h).map (·.eval σ) = h.eval F ((p.ins h).map (·.eval σ)) := by
  simp only [Fn.occurs, Bool.and_eq_true] at c
  have := h.eval_of_sat (F := F) (τ := pull σ p.map) c.1 (by
    have c2 := c.2
    cases e : (h.body.drop 60).isEmpty <;> rw [e] at c2
    · exact embedsT_sat (index_sat _ _ _ (skip_sat _ _ _ s) (by simp)) _ _ c2
    · exact embeds_sat (skip_sat _ _ _ s) _ _ c2)
  simp only [Site.ins, Site.outs, List.map_map] at *
  rw [show ((fun x => Atom.eval σ x) ∘ fun x => p.map.getD x (.c 0)) = pull σ p.map from rfl, this]
  apply List.map_congr_left
  intro a _
  exact Atom.eval_rename σ p.map a

/-- A chain of occurrences of the functions `hs`: the outputs of each are the inputs of the next. -/
def chain (hs : List Fn) (g : Fn) : List Atom → List (Nat × Site) → List Atom → Bool
  | st, [], last => st == last
  | st, (k, p) :: r, last =>
    match hs[k]? with
    | some h => h.occurs g p && p.ins h == st && chain hs g (p.outs h) r last
    | none => false

/-- STATUS: if each function of a chain carries a relation from index `i` to `i + 1`, the chain carries it from end to end. -/
theorem chain_sound {F : Calls} {σ : Nat → W} {hs : List Fn} {g : Fn} (s : Sat F σ g.nIn g.body)
    (R : Nat → List W → Prop) (n : Nat)
    (step : ∀ h ∈ hs, ∀ i x, i < n → R i x → R (i + 1) (h.eval F x)) :
    ∀ (l : List (Nat × Site)) (st last : List Atom) (i : Nat), chain hs g st l last = true → i + l.length ≤ n →
      R i (st.map (·.eval σ)) → R (i + l.length) (last.map (·.eval σ)) := by
  intro l
  induction l with
  | nil => intro st last i c _ r; simp only [chain, beq_iff_eq] at c; subst c; exact r
  | cons a l ih =>
    intro st last i c hn r
    obtain ⟨k, p⟩ := a
    unfold chain at c
    split at c
    · rename_i h hk
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      simp only [List.length_cons] at hn ⊢
      have := ih _ last (i + 1) c.2 (by omega) (by
        rw [Fn.occurs_sound c.1.1 s, c.1.2]
        exact step h (List.mem_of_getElem? hk) i _ (by omega) r)
      rwa [show i + (l.length + 1) = i + 1 + l.length by omega]
    · cases c

end Isa
