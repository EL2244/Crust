import NistP.GoSmall.Check.Bits
import NistP.GoSmall.Words.Spec
/-! # The checker of bits is sound -/
namespace NistP.GoSmall.Bits
open Isa NistP.GoSmall.Words

variable {u : Nat}

def sum (u : Nat) (l : List Nat) : Bool := l.foldr (fun v c => u.testBit v ^^ c) false
def Form.eval (u : Nat) (a : Form) : Bool := a.c ^^ sum u a.vars

theorem sum_toggle (v : Nat) : ∀ l, sum u (toggle v l) = (u.testBit v ^^ sum u l)
  | [] => rfl
  | w :: r => by
    unfold toggle
    split
    · subst_vars; simp [sum]
    · split
      · rfl
      · have := sum_toggle v r
        simp only [sum, List.foldr] at this ⊢
        rw [this]; cases u.testBit v <;> cases u.testBit w <;> simp

theorem eval_xor (a b : Form) : (a.xor b).eval u = (a.eval u ^^ b.eval u) := by
  have : ∀ l : List Nat, sum u (l.foldr toggle b.vars) = (sum u l ^^ sum u b.vars) := fun l => by
    induction l with
    | nil => simp [sum]
    | cons v l ih => rw [List.foldr, sum_toggle, ih]; simp [sum]
  simp only [Form.eval, Form.xor, this]
  cases a.c <;> cases b.c <;> cases sum u a.vars <;> simp
theorem eval_not (a : Form) : a.not.eval u = !a.eval u := by simp [Form.eval, Form.not]
theorem eval_const (c : Bool) : (const c).eval u = c := by simp [Form.eval, const, sum]
theorem eval_var (v : Nat) : (var v).eval u = u.testBit v := by simp [Form.eval, var, sum]

def Is (u : Nat) (a : B) (x : Bool) : Prop := ∀ f, a = some f → f.eval u = x

theorem is_none {x} : Is u none x := nofun
theorem is_some {f x} : Is u (some f) x ↔ f.eval u = x := ⟨fun h => h f rfl, fun h _ e => by cases e; exact h⟩
theorem is_const {c} : Is u (some (const c)) c := is_some.2 (eval_const c)

theorem is_xor {a b x y} (h : Is u a x) (k : Is u b y) : Is u (bxor a b) (x ^^ y) := by
  cases a <;> cases b <;> first | exact is_none | skip
  rw [bxor, is_some, eval_xor, is_some.1 h, is_some.1 k]
theorem is_not {a x} (h : Is u a x) : Is u (bnot a) (!x) := by
  cases a
  · exact is_none
  · exact is_some.2 (by rw [eval_not, is_some.1 h])
theorem is_and {a b x y} (h : Is u a x) (k : Is u b y) : Is u (band a b) (x && y) := by
  unfold band
  split
  · rename_i e
    rcases e with e | e
    · rw [← h _ e, eval_const]; exact is_const
    · rw [← k _ e, eval_const, Bool.and_false]; exact is_const
  split
  · rename_i e; rw [← h _ e, eval_const]; exact k
  split
  · rename_i e; rw [← k _ e, eval_const, Bool.and_true]; exact h
  split
  · subst_vars; intro f e; rw [← k f e, ← h f e, Bool.and_self]
  · exact is_none
theorem is_or {a b x y} (h : Is u a x) (k : Is u b y) : Is u (bor a b) (x || y) := by
  have := is_not (is_and (is_not h) (is_not k))
  cases x <;> cases y <;> exact this
theorem is_maj {a b c x y z} (h : Is u a x) (k : Is u b y) (l : Is u c z) : Is u (maj a b c) (Bool.atLeastTwo x y z) := by
  cases a <;> cases b <;> first | exact is_none | skip
  rename_i a b
  replace h := is_some.1 h; replace k := is_some.1 k
  rw [maj]
  split
  · subst_vars; exact is_some.2 (by generalize Form.eval u _ = w; cases w <;> cases z <;> rfl)
  split
  · subst_vars; rw [eval_not]; cases b.eval u <;> cases z <;> exact l
  split
  · rename_i e
    rcases e with e | e <;> have := l _ e <;> (try rw [eval_not] at this) <;> subst_vars <;>
      exact is_some.2 (by cases a.eval u <;> cases b.eval u <;> rfl)
  split
  · rename_i e
    rcases e with e | e <;> have := l _ e <;> (try rw [eval_not] at this) <;> subst_vars <;>
      exact is_some.2 (by cases a.eval u <;> cases b.eval u <;> rfl)
  · exact is_none

def Holds (u : Nat) (a : Word) (w : W) : Prop := ∀ i, i < 64 → Is u (a.at i) (w.getLsbD i)

theorem holds_make {f w} (h : ∀ i, i < 64 → Is u (f i) (w.getLsbD i)) : Holds u (make f) w := fun i hi => by
  simpa [Word.at, make, hi] using h i hi
theorem holds_nil {w} : Holds u [] w := fun _ _ => is_none
theorem holds_word (v : W) : Holds u (word v) v := holds_make fun _ _ => is_const

theorem ripple_is (p q : Nat → Bool) (k : Nat → Bool) (hk : ∀ i, k (i + 1) = Bool.atLeastTwo (p i) (q i) (k i)) :
    ∀ (a b : List B) (c : B) (o n : Nat), (∀ i, i < n → Is u (a.getD i none) (p (o + i))) → (∀ i, i < n → Is u (b.getD i none) (q (o + i))) →
      Is u c (k o) → ∀ i, i < n → Is u ((ripple a b c).getD i none) (p (o + i) ^^ (q (o + i) ^^ k (o + i)))
  | [], _, _, _, _, _, _, _, _, _ => is_none
  | _ :: _, [], _, _, _, _, _, _, _, _ => is_none
  | a :: r, b :: s, c, o, n, ha, hb, hc, 0, hi => is_xor (ha 0 hi) (is_xor (hb 0 hi) hc)
  | a :: r, b :: s, c, o, n + 1, ha, hb, hc, i + 1, hi => by
    have := ripple_is p q k hk r s (maj a b c) (o + 1) n
      (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1] using ha (j + 1) (by omega))
      (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1] using hb (j + 1) (by omega))
      (hk o ▸ is_maj (ha 0 (by omega)) (hb 0 (by omega)) hc) i (by omega)
    simpa [ripple, Nat.add_assoc, Nat.add_comm 1] using this

theorem holds_adc {a b x y} (c : Bool) (h : Holds u a x) (k : Holds u b y) :
    Holds u (ripple a b (some (const c))) (x + y + BitVec.setWidth 64 (BitVec.ofBool c)) := fun i hi => by
  have := ripple_is (u := u) x.getLsbD y.getLsbD (fun i => BitVec.carry i x y c) (fun i => BitVec.carry_succ i x y c) a b _ 0 64
    (fun j hj => by rw [Nat.zero_add]; exact h j hj) (fun j hj => by rw [Nat.zero_add]; exact k j hj) (by simpa using is_const) i hi
  rw [BitVec.getLsbD_add_add_bool hi]
  simpa [Word.at] using this

theorem holds_add {a b x y} (h : Holds u a x) (k : Holds u b y) : Holds u (ripple a b (some (const false))) (x + y) := by
  simpa using holds_adc false h k

theorem holds_sub {a b x y} (h : Holds u a x) (k : Holds u b y) : Holds u (ripple a (b.map bnot) (some (const true))) (x - y) := by
  have n : Holds u (b.map bnot) (~~~y) := fun i hi => by
    have := is_not (k i hi)
    have e : Word.at (b.map bnot) i = bnot (b.at i) := by
      simp only [Word.at, List.getD_eq_getElem?_getD, List.getElem?_map]; cases b[i]? <;> rfl
    simpa [e, hi] using this
  have := holds_adc true h n
  rwa [BitVec.add_assoc, show ~~~y + BitVec.setWidth 64 (BitVec.ofBool true) = -y from (BitVec.neg_eq_not_add y).symm,
    ← BitVec.sub_eq_add_neg] at this

theorem holds_times {a x} (c : W) (h : Holds u a x) : ∀ k, Holds u (times a c k) (x * BitVec.ofNat 64 (c.toNat % 2 ^ k))
  | 0 => by simpa [times, Nat.mod_one] using holds_word (u := u) 0
  | k + 1 => by
    have ih := holds_times c h k
    have e : c.toNat % 2 ^ (k + 1) = c.toNat % 2 ^ k + 2 ^ k * (c.getLsbD k).toNat := by
      rw [Nat.mod_pow_succ, BitVec.getLsbD, Nat.toNat_testBit]
    unfold times
    split
    · rename_i b
      have s : Holds u (shifted a k) (x <<< k) := holds_make fun i hi => by
        split
        · simpa [*] using is_const
        · rw [BitVec.getLsbD_shiftLeft, decide_eq_true hi, decide_eq_false ‹_›]; exact h (i - k) (by omega)
      have := holds_add ih s
      rwa [e, b, BitVec.ofNat_add, BitVec.mul_add, show x * BitVec.ofNat 64 (2 ^ k * true.toNat) = x <<< k from
        BitVec.eq_of_toNat_eq (by simp [Nat.shiftLeft_eq])]
    · rename_i b
      simpa [e, b] using ih

def Env (u : Nat) (e : Array Word) (σ : Nat → W) : Prop := ∀ i, Holds u (e.getD i []) (σ i)

theorem holds_atom {e σ} (h : Env u e σ) : ∀ a, Holds u (atom e a) (a.eval σ)
  | .c v => holds_word v
  | .n i => h i

theorem catBit_is {e σ} (h : Env u e σ) : ∀ l i, Is u (catBit e l i) ((catNat σ l).testBit i)
  | [], i => by simpa [catBit, catNat] using is_const
  | s :: r, i => by
    rw [catNat, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)), catBit]
    split
    · rename_i hi
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hi, Bool.true_and]
      split
      · exact holds_atom h _ _ ‹_›
      · rw [show (s.src.eval σ).toNat.testBit (s.lo + i) = false from BitVec.getLsbD_of_ge _ _ (by omega)]; exact is_const
    · exact catBit_is h r _

theorem length_stmt (e : Array Word) (s : Stmt) : (stmt e s).length = s.width := by
  unfold stmt; split <;> simp [Stmt.width]

theorem stmt_holds {F e σ s} (h : Env u e σ) (k : s.Sat F σ e.size) (j : Nat) : Holds u ((stmt e s).getD j []) (σ (e.size + j)) := by
  have one : ∀ {a w}, Holds u a w → σ e.size = w → Holds u ([a].getD j []) (σ (e.size + j)) := fun ha e => by
    cases j
    · exact e ▸ ha
    · exact holds_nil
  have A := holds_atom h
  unfold stmt
  split
  · exact one (holds_make fun i hi => by
      rw [catEval, BitVec.getLsbD_ofNat, decide_eq_true hi]; exact catBit_is h _ i) k
  · exact one (holds_make fun i hi => by simpa [Op.eval] using is_xor (A _ i hi) (A _ i hi)) k
  · exact one (holds_make fun i hi => by simpa [Op.eval] using is_and (A _ i hi) (A _ i hi)) k
  · exact one (holds_make fun i hi => by simpa [Op.eval] using is_or (A _ i hi) (A _ i hi)) k
  · exact one (holds_add (A _) (A _)) k
  · exact one (holds_sub (A _) (A _)) k
  · rename_i a v _
    refine one ?_ k
    have := holds_times v (A a) 64
    rwa [Nat.mod_eq_of_lt v.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> exact holds_nil

theorem body_env {F σ} : ∀ (l : List Stmt) (e : Array Word), Env u e σ → Sat F σ e.size l → Env u (body e l) σ
  | [], _, h, _ => h
  | s :: r, e, h, k => by
    refine body_env r _ (fun i => ?_) (by simpa [length_stmt] using k.2)
    by_cases hi : i < e.size
    · simpa [Array.getElem?_append_left hi] using h i
    · have := stmt_holds h k.1 (i - e.size)
      rw [show e.size + (i - e.size) = i by omega] at this
      simpa [Array.getElem?_append_right (Nat.le_of_not_lt hi)] using this

theorem testBit_val : ∀ (x : List W) (v : Nat), (val 64 x).testBit v = (x.getD (v / 64) 0).getLsbD (v % 64)
  | [], v => by simp [val]
  | w :: r, v => by
    rw [val, Nat.add_comm, Nat.testBit_two_pow_mul_add _ w.isLt]
    split
    · rw [Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›]; rfl
    · rw [testBit_val r, show v / 64 = (v - 64) / 64 + 1 by omega, show v % 64 = (v - 64) % 64 by omega]; rfl

theorem gives_sound {f n want} (h : gives f n want = true) (F : Calls) (x : List W) : (f.eval F x).length = n ∧
    ∀ j, j < n → ∀ i, i < 64 → ((f.eval F x).getD j 0).getLsbD i = (want j i).eval (val 64 x) := by
  simp only [gives, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨by simp [Fn.eval, h.1.2], fun j hj i hi => ?_⟩
  have E := body_env (u := val 64 x) f.body ((List.range f.nIn).map fun k => make fun i => some (var (64 * k + i))).toArray (fun k => ?_)
    (by simpa using f.nodes_sat F x h.1.1)
  · rw [holds_atom E _ i hi _ (h.2 j hj i hi)]
    simp [Fn.eval, h.1.2, hj]
  · by_cases hk : k < f.nIn
    · have : Holds (val 64 x) (make fun i => some (var (64 * k + i))) (f.nodes F.fn x k) := holds_make fun i hi => by
        rw [is_some, eval_var, testBit_val, f.nodes_in F x k hk, show (64 * k + i) / 64 = k by omega, show (64 * k + i) % 64 = i by omega]
      simpa [hk] using this
    · simpa [hk] using holds_nil

end NistP.GoSmall.Bits
