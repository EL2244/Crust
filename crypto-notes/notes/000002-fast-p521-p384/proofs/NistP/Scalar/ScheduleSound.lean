import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Prime.Basic
import NistP.Scalar.ScheduleCheck
import NistP.Scalar.RecodeSigned

/-!
# Soundness of the schedule checker
-/
namespace NistP.Sched

@[simp] theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := rfl

@[simp] theorem test_eq {α : Type} (b : Bool) (t e : Unit → α) :
    test b t e = if b = true then t () else e () := by
  cases b <;> rfl

@[simp] theorem forceInt_eq {α : Type} (i : Int) (k : Int → α) : forceInt i k = k i := by
  cases i <;> rfl

@[simp] theorem Groups.force_eq {α : Type} (l : Groups) (k : Groups → α) : l.force k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons t l ih => simp [Groups.force, ih]

@[simp] theorem Form.force_eq {α : Type} (f : Form) (k : Form → α) : f.force k = k f := by
  cases f; simp [Form.force]

/-! ## Masks -/

theorem and_split (y m i : Nat) (h : m &&& i = i) : y &&& m = (y &&& (m - i)) + (y &&& i) := by
  have := sval_add (M₁ := m ^^^ i) (M₂ := i) (by
    rw [Nat.and_xor_distrib_right, h, Nat.and_self, Nat.xor_self]) y
  have e : (m ^^^ i) + i = m := by
    rw [← xor_eq_add_of_and_eq_zero (by
      rw [Nat.and_xor_distrib_right, h, Nat.and_self, Nat.xor_self]), Nat.xor_assoc, Nat.xor_self,
      Nat.xor_zero]
  have e' : m - i = m ^^^ i := by omega
  rw [e] at this
  simp only [sval] at this
  rw [e']; omega

theorem and_add (y a b : Nat) (h : a &&& b = 0) : y &&& (a + b) = (y &&& a) + (y &&& b) := by
  have := sval_add h y
  simp only [sval] at this
  omega

theorem and_pow_mul (y m t : Nat) : y &&& (2 ^ t * m) = 2 ^ t * (y >>> t &&& m) := by
  have := sval_pow_mul y m t
  simp only [sval] at this
  have h2 : ((y &&& (2 ^ t * m) : Nat) : Int) = 2 ^ t * ((y >>> t &&& m : Nat) : Int) := by
    push_cast at this; linarith
  exact_mod_cast h2

theorem val2Aux_spec {α : Type} (k : Nat → α) (l : List Nat) (m t : Nat) :
    ∃ u, val2Aux k l m t = k (t + u) ∧ 2 ^ u ∣ m := by
  induction l generalizing m t with
  | nil => exact ⟨0, rfl, by simp⟩
  | cons j l ih =>
    simp only [val2Aux, test_eq, forceNat_eq, Nat.beq_eq, Nat.one_shiftLeft]
    split
    · rename_i h
      obtain ⟨u, h1, h2⟩ := ih (m >>> j) (t + j)
      refine ⟨j + u, by rw [h1, add_assoc], ?_⟩
      obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h
      rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity)] at h2
      rw [pow_add]; exact Nat.mul_dvd_mul_left _ h2
    · exact ih m t

theorem val2_spec {α : Type} (m : Nat) (k : Nat → α) : ∃ t, val2 m k = k t ∧ 2 ^ t ∣ m := by
  simp only [val2, test_eq, Nat.beq_eq]
  split
  · exact ⟨0, rfl, by simp⟩
  split
  · exact ⟨1, rfl, by omega⟩
  · simpa using val2Aux_spec k _ m 0

/-! ## Forms -/

theorem Group.norm_spec {α : Type} (g : Group) (k : Group → α) (x : Nat) :
    ∃ g', g.norm k = k g' ∧ g'.eval x = g.eval x := by
  obtain ⟨c, s, m⟩ := g
  obtain ⟨t, e, h⟩ := val2_spec c.natAbs fun t => forceNat (min s t) fun t =>
    forceInt (c / ((1 <<< t : Nat) : Int)) fun c => forceNat (s - t) fun s =>
    forceNat (m <<< t) fun m => k ⟨c, s, m⟩
  refine ⟨_, by rw [Group.norm, e]; simp only [forceNat_eq, forceInt_eq]; rfl, ?_⟩
  have h1 : 2 ^ min s t ∣ c.natAbs := (pow_dvd_pow 2 (min_le_right s t)).trans h
  generalize hu : min s t = u at h1
  have hus : u ≤ s := hu ▸ min_le_left s t
  obtain ⟨d, rfl⟩ : ((2 ^ u : Nat) : Int) ∣ c := Int.natCast_dvd.2 h1
  simp only [Group.eval, Nat.shiftLeft_eq, one_mul]
  rw [Int.mul_ediv_cancel_left _ (by positivity), mul_comm m, and_pow_mul, ← Nat.shiftRight_add,
    Nat.sub_add_cancel hus]
  push_cast; ring

theorem Groups.overlap_spec {s m : Nat} {l l' : Groups} {h : Group}
    (e : l.overlap s m = some (h, l')) (x : Nat) : h.s = s ∧ l.eval x = h.eval x + l'.eval x := by
  induction l generalizing l' with
  | nil => cases e
  | cons g l ih =>
    simp only [Groups.overlap, cond_eq_ite] at e
    split at e
    · rename_i hc
      cases e
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc
      exact ⟨hc.1, rfl⟩
    · obtain ⟨⟨h', l''⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
      cases e2
      obtain ⟨h1, h2⟩ := ih e1
      exact ⟨h1, by simp only [Groups.eval, h2]; ring⟩

theorem Groups.eval_unite (g : Group) (l : Groups) (x : Nat) :
    (l.unite g).eval x = g.eval x + l.eval x := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    simp only [Groups.unite, cond_eq_ite, forceNat_eq]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hc
      simp only [Groups.eval, Group.eval, and_add _ _ _ hc.2.2, hc.1, hc.2.1]
      push_cast; ring
    · simp only [Groups.eval, ih]; ring

theorem Groups.eval_ins (f : Nat) (g : Group) (l : Groups) (x : Nat) :
    (Groups.ins f g l).eval x = g.eval x + l.eval x := by
  induction f generalizing g l with
  | zero => rfl
  | succ f ih =>
    simp only [Groups.ins, forceInt_eq, forceNat_eq, cond_eq_ite]
    split
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq, Nat.beq_eq] at hc
      rcases hc with hc | hc <;> simp [Group.eval, hc]
    generalize hk : (fun g : Group => match l.overlap g.s g.m with
      | none => l.unite g
      | some (h, l) => Groups.ins f ⟨g.c + h.c, g.s, h.m &&& g.m⟩
          (Groups.ins f ⟨g.c, g.s, g.m - (h.m &&& g.m)⟩
            (Groups.ins f ⟨h.c, g.s, h.m - (h.m &&& g.m)⟩ l))) = k
    obtain ⟨g', e, h⟩ := g.norm_spec k x
    rw [e, ← h, ← hk]
    dsimp only
    split
    · exact Groups.eval_unite _ _ _
    · rename_i h' l' e'
      obtain ⟨h1, h2⟩ := Groups.overlap_spec e' x
      simp only [ih, h2, Group.eval, h1]
      have a1 := and_split (x >>> g'.s) g'.m (h'.m &&& g'.m)
        (by rw [Nat.and_comm h'.m, ← Nat.and_assoc, Nat.and_self])
      have a2 := and_split (x >>> g'.s) h'.m (h'.m &&& g'.m) (by rw [← Nat.and_assoc, Nat.and_self])
      rw [a1, a2]
      push_cast; ring

theorem Groups.eval_addMul (a : Int) (l acc : Groups) (x : Nat) :
    (l.addMul a acc).eval x = a * l.eval x + acc.eval x := by
  induction l generalizing acc with
  | nil => simp [Groups.addMul, Groups.eval]
  | cons g l ih => simp only [Groups.addMul, ih, Groups.eval_ins, Groups.eval, Group.eval]; ring

@[simp] theorem Form.eval_zero (x : Nat) : Form.zero.eval x = 0 := by
  simp [Form.zero, Form.eval, Groups.eval]

@[simp] theorem Form.eval_addMul (x : Nat) (a : Int) (f g : Form) :
    (f.addMul a g).eval x = a * f.eval x + g.eval x := by
  simp only [Form.addMul, Form.eval, Groups.eval_addMul]; ring

/-! ## The range -/

/-- `x` is in the range, and the range's claim about the high bits was checked. -/
structure Range.Mem (R : Range) (x : Nat) : Prop where
  ok : R.ok = true
  lo : R.lo ≤ x
  hi : x ≤ R.hi

theorem Range.Mem.shift {R : Range} {x : Nat} (h : R.Mem x) : x >>> R.fix = R.lo >>> R.fix := by
  have := h.ok
  simp only [Range.ok, beq_iff_eq, Nat.shiftRight_eq_div_pow] at this ⊢
  exact le_antisymm (this ▸ Nat.div_le_div_right h.hi) (Nat.div_le_div_right h.lo)

theorem Range.Mem.testBit {R : Range} {x p : Nat} (h : R.Mem x) (hp : ¬ p < R.fix) :
    x.testBit p = R.lo.testBit p := by
  obtain ⟨j, rfl⟩ : ∃ j, p = R.fix + j := ⟨p - R.fix, by omega⟩
  rw [← Nat.testBit_shiftRight, ← Nat.testBit_shiftRight, h.shift]

theorem shiftRight_and_one (x p : Nat) : x >>> p &&& 1 = if x.testBit p then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ p) with e | e <;> simp [e]

theorem Sel.eval_form {R : Range} {x : Nat} (h : R.Mem x) (c : Int) (s : Sel) :
    (s.form R c).eval x = if s.eval x then c else -c := by
  cases s with
  | bit p =>
    simp only [Sel.form, Sel.eval]; split
    · by_cases hb : x.testBit p = true <;>
        simp [Form.eval, Groups.eval, Group.eval, -Nat.and_one_is_mod, shiftRight_and_one, hb]
      ring
    · simp [Form.eval, Groups.eval, h.testBit ‹_›]
  | nbit p =>
    simp only [Sel.form, Sel.eval]; split
    · by_cases hb : x.testBit p = true <;>
        simp [Form.eval, Groups.eval, Group.eval, -Nat.and_one_is_mod, shiftRight_and_one, hb]
      ring
    · by_cases hb : R.lo.testBit p = true <;> simp [Form.eval, Groups.eval, h.testBit ‹_›, hb]
  | one => simp [Sel.form, Sel.eval, Form.eval, Groups.eval]
  | zero => simp [Sel.form, Sel.eval, Form.eval, Groups.eval]

theorem index_lt (x : Nat) (s : Bool) (l : List Sel) : index x s l < 2 ^ l.length := by
  induction l with
  | nil => simp [index]
  | cons b l ih => simp only [index, List.length_cons, pow_succ]; split <;> omega

theorem teethForm_eval {R : Range} {x : Nat} (h : R.Mem x) (s : Bool) (cs : List Int)
    (l : List Sel) (hl : l.length = cs.length) :
    (teethForm R cs l).eval x =
      if s then signedSum cs (index x s l) else -signedSum cs (index x s l) := by
  induction cs generalizing l with
  | nil => simp [teethForm, signedSum]
  | cons c cs ih =>
    match l, hl with
    | b :: l, hl =>
      have e1 : index x s (b :: l) / 2 = index x s l := by
        simp only [index]; split <;> omega
      have e2 : index x s (b :: l) % 2 = 1 ↔ b.eval x = s := by
        simp only [index]; split <;> simp [*]
      simp only [teethForm, Form.eval_addMul, Sel.eval_form h, ih l (by simpa using hl), signedSum,
        e1, e2]
      cases s <;> by_cases hb : b.eval x = true <;> simp [hb] <;> ring

theorem Range.Mem.self {R : Range} {x : Nat} (h : R.Mem x) : R.self.eval x = x := by
  simp only [Range.self, Form.eval, Groups.eval, Group.eval, ← h.shift, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, one_mul, pow_zero, Nat.div_one, Nat.and_two_pow_sub_one_eq_mod, add_zero]
  rw [← Nat.cast_add, mul_comm, Nat.div_add_mod]

theorem Goal.eval_form {R : Range} {x : Nat} (h : R.Mem x) (g : Goal) :
    (g.form R).eval x = g.eval x := by
  rw [Goal.form, Goal.eval, Form.eval_addMul, Form.eval_addMul, h.self, Sel.eval_form h, Sel.eval]
  simp only [Form.eval, Groups.eval]
  by_cases hb : x.testBit g.p = true <;> simp [hb] <;> ring

theorem Groups.eval_mod_succ (l : Groups) (x w : Nat) :
    l.eval (x % 2 ^ (w + 1)) = l.eval (x % 2 ^ w) + if x.testBit w then l.coeff w else 0 := by
  induction l with
  | nil => simp [Groups.eval, Groups.coeff]
  | cons g l ih =>
    have key : (x % 2 ^ (w + 1)) >>> g.s &&& g.m = ((x % 2 ^ w) >>> g.s &&& g.m) +
        if x.testBit w ∧ g.s ≤ w ∧ g.m.testBit (w - g.s) then 2 ^ (w - g.s) else 0 := by
      split
      · rename_i hc
        rw [← or_eq_add_of_and_eq_zero (b := 2 ^ (w - g.s))]
        · apply Nat.eq_of_testBit_eq
          intro i
          simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
            Nat.testBit_two_pow]
          by_cases hi : w - g.s = i
          · subst hi
            simp [show g.s + (w - g.s) = w by omega, hc.1, hc.2.2]
          · have : g.s + i < w + 1 ↔ g.s + i < w := by omega
            simp [hi, this]
        · apply Nat.eq_of_testBit_eq
          intro i
          simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
            Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases hi : w - g.s = i
          · simp [show ¬ g.s + i < w by omega]
          · simp [hi]
      · rename_i hc
        rw [add_zero]
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
        by_cases hi : g.s + i = w
        · subst hi
          simp only [Nat.le_add_right, Nat.add_sub_cancel_left, true_and, not_and] at hc
          simp; exact fun h => by simpa using hc h
        · have : g.s + i < w + 1 ↔ g.s + i < w := by omega
          simp [this]
    simp only [Groups.eval, Group.eval, ih, key, Groups.coeff, cond_eq_ite, Bool.and_eq_true,
      Nat.ble_eq, Nat.one_shiftLeft]
    by_cases h1 : x.testBit w = true <;> by_cases h2 : g.s ≤ w ∧ g.m.testBit (w - g.s) = true <;>
      simp [h1, h2] <;> ring

theorem Groups.allDvd_sound {n : Nat} {l : Groups} {w : Nat} (h : l.allDvd n w = true) (x : Nat) :
    (n : Int) ∣ l.eval (x % 2 ^ w) := by
  induction w with
  | zero =>
    have : ∀ l : Groups, l.eval 0 = 0 := by
      intro l; induction l <;> simp_all [Groups.eval, Group.eval]
    simp [Nat.mod_one, this]
  | succ w ih =>
    simp only [Groups.allDvd, Bool.and_eq_true, beq_iff_eq] at h
    rw [Groups.eval_mod_succ]
    refine dvd_add (ih h.2) ?_
    split
    · exact Int.dvd_of_emod_eq_zero h.1
    · simp

theorem Groups.eval_mod {l : Groups} {w : Nat} (h : ∀ g ∈ l, g.m <<< g.s < 2 ^ w) (x : Nat) :
    l.eval (x % 2 ^ w) = l.eval x := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [Groups.eval, Group.eval, ih fun g hg => h g (List.mem_cons_of_mem _ hg)]
    congr 3
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    by_cases hi : g.s + i < w
    · simp [hi]
    · have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (h g List.mem_cons_self)
        (Nat.pow_le_pow_right (by norm_num) (show w ≤ g.s + i by omega)))
      simp only [Nat.testBit_shiftLeft, ge_iff_le, Nat.le_add_right, decide_true,
        Nat.add_sub_cancel_left, Bool.true_and] at this
      simp [this]

theorem Form.allDvd_sound {n w : Nat} {f : Form} (h : f.allDvd n w = true) (x : Nat) :
    (n : Int) ∣ f.eval x := by
  simp only [Form.allDvd, Form.force_eq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    List.isEmpty_iff, List.all_eq_true, Nat.blt_eq, Nat.one_shiftLeft] at h
  refine dvd_add (Int.dvd_of_emod_eq_zero h.1) ?_
  rcases h.2 with h | h
  · simp [h, Groups.eval]
  · rw [← Groups.eval_mod h.1]; exact Groups.allDvd_sound h.2 x

/-! ## The search -/

def Part.eval (p : Part) (x : Nat) : Nat :=
  p.a * if p.flip then p.m - (x >>> p.s &&& p.m) else x >>> p.s &&& p.m

def partsEval (x : Nat) : List Part → Nat
  | [] => 0
  | p :: l => p.eval x + partsEval x l

def partsTot : List Part → Nat
  | [] => 0
  | p :: l => p.a * p.m + partsTot l

structure Part.Ok (p : Part) : Prop where
  pow : ∃ t, p.b = 2 ^ t
  dvd : p.b ∣ p.m
  w : p.w = p.a * p.b

set_option exponentiation.threshold 4096 in
theorem Part.make_spec {α : Type} (a : Nat) (flip : Bool) (s m tag : Nat) (k : Part → α) :
    ∃ b w key, Part.make a flip s m tag k = k ⟨a, flip, s, m, b, w, key, tag⟩ ∧
      Part.Ok ⟨a, flip, s, m, b, w, key, tag⟩ := by
  refine ⟨_, _, _, rfl, ?_, Nat.gcd_dvd_left _ _, rfl⟩
  obtain ⟨t, -, h⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right m (2 ^ 2048))
  exact ⟨t, h⟩

theorem Part.eval_le (p : Part) (x : Nat) : p.eval x ≤ p.a * p.m := by
  refine Nat.mul_le_mul_left _ ?_
  split
  · omega
  · exact Nat.and_le_right

theorem partsEval_le (x : Nat) (l : List Part) : partsEval x l ≤ partsTot l := by
  induction l with
  | nil => rfl
  | cons p l ih => exact Nat.add_le_add (p.eval_le x) ih

theorem Part.Ok.dvd_eval {p : Part} (h : p.Ok) (x : Nat) : p.w ∣ p.eval x := by
  obtain ⟨⟨t, h1⟩, ⟨c, h2⟩, h3⟩ := h
  rw [h3]
  refine Nat.mul_dvd_mul_left _ ?_
  have : p.b ∣ x >>> p.s &&& p.m := by rw [h2, h1, and_pow_mul]; exact Dvd.intro _ rfl
  split
  · exact Nat.dvd_sub ⟨c, h2⟩ this
  · exact this

theorem Groups.parts_spec {α : Type} (x : Nat) (l : Groups) (k : List Part → Nat → Nat → α) :
    ∃ ps neg, l.parts k = k ps (partsTot ps) neg ∧ (∀ p ∈ ps, p.Ok) ∧
      (partsEval x ps : Int) = l.eval x + neg := by
  induction l generalizing k with
  | nil => exact ⟨[], 0, rfl, by simp, rfl⟩
  | cons g l ih =>
    obtain ⟨c, s, m⟩ := g
    rw [Groups.parts]
    obtain ⟨ps, neg, e, h1, h2⟩ := ih _
    rw [e]
    cases c with
    | ofNat a =>
      obtain ⟨b, w, key, e', h3⟩ := Part.make_spec a false s m 0 _
      refine ⟨_ :: ps, neg, by dsimp only; rw [e', forceNat_eq, add_comm]; rfl,
        List.forall_mem_cons.2 ⟨h3, h1⟩, ?_⟩
      simp only [partsEval, Part.eval, Groups.eval, Group.eval, Nat.cast_add, h2]
      simp; ring
    | negSucc a =>
      obtain ⟨b, w, key, e', h3⟩ := Part.make_spec (a + 1) true s m 0 _
      refine ⟨_ :: ps, neg + (a + 1) * m,
        by dsimp only; rw [forceNat_eq, e', forceNat_eq, forceNat_eq, add_comm (partsTot ps)]; rfl,
        List.forall_mem_cons.2 ⟨h3, h1⟩, ?_⟩
      simp only [partsEval, Part.eval, Groups.eval, Group.eval, Nat.cast_add, h2, Int.negSucc_eq,
        ite_true, Nat.cast_mul, Nat.cast_sub (Nat.and_le_right (n := x >>> s) (m := m))]
      ring

theorem Part.gcd_spec {α : Type} (x : Nat) (k : Nat → α) {l : List Part} (h : ∀ p ∈ l, p.Ok)
    (g v : Nat) (hv : g ∣ v) : ∃ d, Part.gcd k l g = k d ∧ d ∣ v + partsEval x l := by
  induction l generalizing g v with
  | nil => exact ⟨g, rfl, hv⟩
  | cons p l ih =>
    obtain ⟨d, e, hd⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) (Nat.gcd p.w g)
      (v + p.eval x) (dvd_add ((Nat.gcd_dvd_right _ _).trans hv)
        ((Nat.gcd_dvd_left _ _).trans ((h p List.mem_cons_self).dvd_eval x)))
    exact ⟨d, e, by rwa [partsEval, ← add_assoc]⟩

theorem Part.least_spec {α : Type} (x : Nat) (k : Part → List Part → α) (l : List Part) (g : Part)
    (acc : List Part) (h : ∀ p ∈ l, p.Ok) (hg : g.Ok) (ha : ∀ p ∈ acc, p.Ok) :
    ∃ g' l', Part.least k l g acc = k g' l' ∧ g'.Ok ∧ (∀ p ∈ l', p.Ok) ∧
      partsEval x (g' :: l') = partsEval x (g :: l) + partsEval x acc ∧
      partsTot (g' :: l') = partsTot (g :: l) + partsTot acc := by
  induction l generalizing g acc with
  | nil => exact ⟨g, acc, rfl, hg, ha, by simp [partsEval], by simp [partsTot]⟩
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    simp only [Part.least, test_eq]
    split
    · obtain ⟨g', l', h1, h2, h3, h4, h5⟩ := ih g (p :: acc) h.2 hg (List.forall_mem_cons.2 ⟨h.1, ha⟩)
      refine ⟨g', l', h1, h2, h3, ?_, ?_⟩
      · rw [h4]; simp only [partsEval]; ring
      · rw [h5]; simp only [partsTot]; ring
    · obtain ⟨g', l', h1, h2, h3, h4, h5⟩ := ih p (g :: acc) h.2 h.1 (List.forall_mem_cons.2 ⟨hg, ha⟩)
      refine ⟨g', l', h1, h2, h3, ?_, ?_⟩
      · rw [h4]; simp only [partsEval]; ring
      · rw [h5]; simp only [partsTot]; ring

/-- The state is consistent with `x` and has remainder `v`. -/
structure State.Fits (s : State) (x : Nat) (v : Nat) : Prop where
  rem : s.rem = v
  must : ∀ i, s.must.testBit i = true → x.testBit i = true
  may : ∀ i, x.testBit i = true → s.may.testBit i = true

def Covers (l : List State) (x : Nat) (v : Nat) : Prop := ∃ s ∈ l, s.Fits x v

theorem State.Fits.must_le {s : State} {x v : Nat} (h : s.Fits x v) : s.must ≤ x :=
  Nat.le_of_testBit h.must

theorem State.Fits.le_may {s : State} {x v : Nat} (h : s.Fits x v) : x ≤ s.may :=
  Nat.le_of_testBit h.may

theorem Covers.cons {l : List State} {x v : Nat} (h : Covers l x v) (s : State) :
    Covers (s :: l) x v := by
  obtain ⟨t, ht, hf⟩ := h
  exact ⟨t, List.mem_cons_of_mem _ ht, hf⟩

theorem covers_cons {l : List State} {s : State} {x v : Nat} :
    Covers (s :: l) x v ↔ s.Fits x v ∨ Covers l x v := by
  simp [Covers]

theorem State.join_spec {α : Type} (x v : Nat) (s : State) (l : List State) (k : List State → α) :
    ∃ l', s.join l k = k l' ∧ (Covers (s :: l) x v → Covers l' x v) := by
  induction l generalizing k with
  | nil => exact ⟨_, rfl, id⟩
  | cons t l ih =>
    simp only [State.join, test_eq, forceNat_eq, Nat.beq_eq]
    split
    · rename_i e
      refine ⟨_, rfl, fun h => ?_⟩
      simp only [covers_cons] at h ⊢
      rcases h with h | h | h
      · refine .inl ⟨h.rem, fun i hi => h.must i ?_, fun i hi => ?_⟩
        · simp only [Nat.land_eq, Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.1
        · simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true]; exact .inl (h.may i hi)
      · refine .inl ⟨e ▸ h.rem, fun i hi => h.must i ?_, fun i hi => ?_⟩
        · simp only [Nat.land_eq, Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2
        · simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true]; exact .inr (h.may i hi)
      · exact .inr h
    · obtain ⟨l', e, h⟩ := ih fun l => k (t :: l)
      refine ⟨_, e, fun h' => ?_⟩
      simp only [covers_cons] at h h' ⊢
      tauto

theorem State.push_spec {α : Type} {x v lo hi g tot : Nat} (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hg : g ∣ v) (ht : v ≤ tot) (j : Bool) (rem must may tag : Nat) (l : List State)
    (k : List State → α) : ∃ l', State.push lo hi g tot j rem must may tag l k = k l' ∧
      (Covers (⟨rem, must, may, tag⟩ :: l) x v → Covers l' x v) := by
  by_cases hf : State.Fits ⟨rem, must, may, tag⟩ x v
  · obtain rfl : rem = v := hf.rem
    have h1 : Nat.mod rem g = 0 := Nat.mod_eq_zero_of_dvd hg
    have h2 : must ≤ hi := hf.must_le.trans hhi
    have h3 : lo ≤ may := hlo.trans hf.le_may
    have h4 : Nat.land must may = must := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.land_eq, Nat.testBit_and]
      cases h : must.testBit i
      · rfl
      · exact hf.may i (hf.must i h)
    simp only [State.push, test_eq, forceNat_eq, Nat.beq_eq, Nat.ble_eq, h1, h2, h3, h4, ht,
      ite_true]
    cases j
    · exact ⟨_, rfl, id⟩
    · exact State.join_spec x rem _ l k
  · have h0 : Covers (⟨rem, must, may, tag⟩ :: l) x v → Covers l x v :=
      fun h => (covers_cons.1 h).resolve_left hf
    simp only [State.push, test_eq, forceNat_eq]
    split_ifs
    · cases j
      · exact ⟨_, rfl, id⟩
      · exact State.join_spec x v _ l k
    all_goals exact ⟨_, rfl, h0⟩

theorem State.branch_spec {α : Type} {x v lo hi g tot : Nat} (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hg : g ∣ v) (ht : v ≤ tot) (j : Bool) (p w₀ w₁ tag : Nat) (k : List State → α)
    (l acc : List State) : ∃ l', State.branch lo hi g tot j (2 ^ p) w₀ w₁ tag k l acc = k l' ∧
      (Covers l x (v + if x.testBit p then w₁ else w₀) ∨ Covers acc x v → Covers l' x v) := by
  induction l generalizing acc with
  | nil => exact ⟨acc, rfl, fun h => h.resolve_left (by simp [Covers])⟩
  | cons s l ih =>
    rw [State.branch]
    generalize hn : (fun acc => test (Nat.ble w₁ s.rem) _ _) = next
    have h1 : ∀ acc, ∃ l', next acc = k l' ∧
        ((x.testBit p = true ∧ s.Fits x (v + w₁)) ∨
          Covers l x (v + if x.testBit p then w₁ else w₀) ∨ Covers acc x v → Covers l' x v) := by
      intro acc
      rw [← hn]
      simp only [test_eq, forceNat_eq, Nat.ble_eq]
      split
      · obtain ⟨l₁, e₁, c₁⟩ := State.push_spec hlo hhi hg ht j (Nat.sub s.rem w₁)
          (Nat.lor s.must (2 ^ p)) s.may tag acc (State.branch lo hi g tot j (2 ^ p) w₀ w₁ tag k l)
        obtain ⟨l₂, e₂, c₂⟩ := ih l₁
        refine ⟨l₂, e₁.trans e₂, fun h => c₂ ?_⟩
        rcases h with ⟨hb, hf⟩ | h | h
        · refine .inr (c₁ (covers_cons.2 (.inl ⟨by simp [hf.rem], fun i hi => ?_, hf.may⟩)))
          simp only [Nat.lor_eq, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
            decide_eq_true_eq] at hi
          rcases hi with hi | rfl
          · exact hf.must i hi
          · exact hb
        · exact .inl h
        · exact .inr (c₁ (h.cons _))
      · rename_i hw
        obtain ⟨l₂, e₂, c₂⟩ := ih acc
        refine ⟨l₂, e₂, fun h => c₂ (h.resolve_left fun h => hw ?_)⟩
        rw [h.2.rem]; omega
    simp only [test_eq, forceNat_eq, Nat.ble_eq]
    split
    · obtain ⟨l₁, e₁, c₁⟩ := State.push_spec hlo hhi hg ht j (Nat.sub s.rem w₀)
        s.must (Nat.land s.may (Nat.xor s.may (2 ^ p))) tag acc next
      obtain ⟨l₂, e₂, c₂⟩ := h1 l₁
      refine ⟨l₂, e₁.trans e₂, fun h => c₂ ?_⟩
      rcases h with h | h
      · rcases covers_cons.1 h with hf | h
        · cases hb : x.testBit p
          · simp only [hb, Bool.false_eq_true, ite_false] at hf
            refine .inr (.inr (c₁ (covers_cons.2 (.inl ⟨by simp [hf.rem], hf.must, fun i hi => ?_⟩))))
            have : p ≠ i := by rintro rfl; simp [hb] at hi
            simp [Nat.testBit_and, Nat.testBit_xor, hf.may i hi, this]
          · simp only [hb, ite_true] at hf
            exact .inl ⟨rfl, hf⟩
        · exact .inr (.inl h)
      · exact .inr (.inr (c₁ (h.cons _)))
    · rename_i hw
      obtain ⟨l₂, e₂, c₂⟩ := h1 acc
      refine ⟨l₂, e₂, fun h => c₂ ?_⟩
      rcases h with h | h
      · rcases covers_cons.1 h with hf | h
        · cases hb : x.testBit p
          · simp only [hb, Bool.false_eq_true, ite_false] at hf
            exact absurd (by rw [hf.rem]; omega) hw
          · simp only [hb, ite_true] at hf
            exact .inl ⟨rfl, hf⟩
        · exact .inr (.inl h)
      · exact .inr (.inr h)

/-- Taking the lowest bit out of a part. -/
theorem Part.eval_split {g p : Part} {t : Nat} (hb : g.b = 2 ^ t) (hw : g.w = g.a * g.b)
    (hm : g.m &&& g.b = g.b) (ha : p.a = g.a) (hf : p.flip = g.flip) (hs : p.s = g.s)
    (hp : p.m = g.m - g.b) (x : Nat) :
    g.eval x = p.eval x + if x.testBit (g.s + t) then bif g.flip then 0 else g.w
      else bif g.flip then g.w else 0 := by
  have h1 := and_split (x >>> g.s) g.m g.b hm
  have h2 : g.b ≤ g.m := hm ▸ Nat.and_le_left
  have h3 : x >>> g.s &&& (g.m - g.b) ≤ g.m - g.b := Nat.and_le_right
  have h4 : x >>> g.s &&& g.b = if x.testBit (g.s + t) then g.b else 0 := by
    rw [hb, Nat.and_two_pow, Nat.testBit_shiftRight]; cases x.testBit (g.s + t) <;> simp
  simp only [Part.eval, ha, hf, hs, hp, hw]
  rw [h1, h4]
  cases g.flip <;> cases x.testBit (g.s + t) <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.cond_true, Bool.cond_false, add_zero,
      ← mul_add] <;> congr 1 <;> omega

theorem search_covers {x lo hi : Nat} (hlo : lo ≤ x) (hhi : x ≤ hi) (cap f : Nat) (ps : List Part)
    (h : ∀ p ∈ ps, p.Ok) (l : List State) (hc : Covers l x (partsEval x ps)) :
    ∃ v, Covers (search lo hi cap f ps (partsTot ps) l) x v := by
  induction f generalizing ps l with
  | zero => exact ⟨_, hc⟩
  | succ f ih =>
    match ps, l with
    | _, [] => simp [Covers] at hc
    | [], s :: l => exact ⟨_, hc⟩
    | g :: gs, s :: l =>
      rw [List.forall_mem_cons] at h
      rw [search]
      obtain ⟨g', gs', e, h1, h2, h3, h4⟩ := Part.least_spec x _ gs g [] h.2 h.1 (by simp)
      rw [e]
      simp only [partsEval, partsTot, add_zero] at h3 h4
      simp only [test_eq, forceNat_eq, Nat.beq_eq, Nat.land_eq, Nat.sub_eq, Nat.shiftLeft_eq']
      split
      swap
      · exact ⟨_, hc⟩
      rename_i hm
      simp only [Bool.and_eq_true, Nat.beq_eq] at hm
      replace hm := hm.1
      obtain ⟨t, ht⟩ := h1.pow
      have hB : g'.b <<< g'.s = 2 ^ (g'.s + t) := by rw [ht, Nat.shiftLeft_eq]; ring
      have hle : g'.b ≤ g'.m := hm ▸ Nat.and_le_left
      have go : ∀ ps : List Part, (∀ p ∈ ps, p.Ok) →
          partsTot ps = partsTot (g :: gs) - g'.w →
          partsEval x (g :: gs) = partsEval x ps + (if x.testBit (g'.s + t) then
            bif g'.flip then 0 else g'.w else bif g'.flip then g'.w else 0) →
          ∃ v, Covers (Part.gcd (fun d => State.branch lo hi d (partsTot (g :: gs) - g'.w)
            (Nat.ble cap l.length) (g'.b <<< g'.s) (bif g'.flip then g'.w else 0)
            (bif g'.flip then 0 else g'.w) f (search lo hi cap f ps (partsTot (g :: gs) - g'.w))
            (s :: l) []) ps 0) x v := by
        intro ps p1 p2 p3
        obtain ⟨d, e₁, hd⟩ := Part.gcd_spec x _ p1 0 0 dvd_rfl
        rw [e₁, hB, ← p2]
        obtain ⟨l', e₂, c₂⟩ := State.branch_spec hlo hhi (by simpa using hd) (partsEval_le x ps)
          (Nat.ble cap l.length) (g'.s + t) (bif g'.flip then g'.w else 0)
          (bif g'.flip then 0 else g'.w) f (search lo hi cap f ps (partsTot ps)) (s :: l) []
        rw [e₂]
        exact ih ps p1 l' (c₂ (.inl (p3 ▸ hc)))
      have hmul : g'.a * g'.m = g'.a * (g'.m - g'.b) + g'.w := by
        rw [h1.w, ← mul_add, Nat.sub_add_cancel hle]
      split
      · rename_i h0
        have := Part.eval_split (p := { g' with m := g'.m - g'.b }) ht h1.w hm rfl rfl rfl rfl x
        refine go gs' h2 ?_ ?_
        · rw [partsTot, ← h4, hmul, h0]; omega
        · rw [partsEval, ← h3, this]
          simp [Part.eval, h0, add_comm]
      · obtain ⟨b, w, key, e₃, h5⟩ := Part.make_spec g'.a g'.flip g'.s (g'.m - g'.b) f _
        rw [e₃]
        refine go _ (List.forall_mem_cons.2 ⟨h5, h2⟩) ?_ ?_
        · simp only [partsTot, ← h4, hmul]; omega
        · rw [partsEval, ← h3, Part.eval_split (p := ⟨g'.a, g'.flip, g'.s, g'.m - g'.b, b, w, key, f⟩)
            ht h1.w hm rfl rfl rfl rfl x, partsEval]
          ring

theorem starts_spec {α : Type} {x v lo hi g tot : Nat} (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hg : g ∣ v) (ht : v ≤ tot) (n : Nat) {must may : Nat}
    (hf : ∀ tag, State.Fits ⟨v, must, may, tag⟩ x v) (k : List State → α) (cnt v₀ : Nat)
    (acc : List State) : ∃ l', starts lo hi n g tot must may k cnt v₀ acc = k l' ∧
      ((∃ j < cnt, v = v₀ + j * n) ∨ Covers acc x v → Covers l' x v) := by
  induction cnt generalizing v₀ acc with
  | zero => exact ⟨acc, rfl, fun h => h.resolve_left (by simp)⟩
  | succ cnt ih =>
    rw [starts]
    obtain ⟨l₁, e₁, c₁⟩ := State.push_spec hlo hhi hg ht false v₀ must may cnt acc _
    obtain ⟨l₂, e₂, c₂⟩ := ih (v₀ + n) l₁
    refine ⟨l₂, e₁.trans e₂, fun h => c₂ ?_⟩
    rcases h with ⟨j, hj, e⟩ | h
    · cases j with
      | zero =>
        obtain rfl : v = v₀ := by simpa using e
        exact .inr (c₁ (covers_cons.2 (.inl (hf _))))
      | succ j => exact .inl ⟨j, by omega, by rw [e]; ring⟩
    · exact .inr (c₁ (h.cons _))

theorem mem_zerosFrom {n : Nat} {f : Form} {x : Nat} (hd : (n : Int) ∣ f.eval x) (cnt a : Nat)
    (h1 : a ≤ x) (h2 : x < a + cnt) : x ∈ zerosFrom n f cnt a := by
  induction cnt generalizing a with
  | zero => omega
  | succ cnt ih =>
    simp only [zerosFrom]
    rcases h1.eq_or_lt with rfl | h1
    · simp [Int.emod_eq_zero_of_dvd hd]
    · have := ih (a + 1) h1 (by omega)
      split
      · exact List.mem_cons_of_mem _ this
      · exact this

theorem finish_mem {x : Nat} {R : Range} (hx : R.Mem x) {n : Nat} {f : Form}
    (hd : (n : Int) ∣ f.eval x) {l : List State} {v : Nat} (h : Covers l x v) {E : List Nat}
    (hE : finish R n f l = some E) : x ∈ E := by
  induction l generalizing E with
  | nil => obtain ⟨s, hs, -⟩ := h; simp at hs
  | cons t l ih =>
    simp only [finish] at hE
    split at hE
    · obtain ⟨E', h1, rfl⟩ := Option.map_eq_some_iff.1 hE
      obtain ⟨s, hs, hf⟩ := h
      rcases List.mem_cons.1 hs with rfl | hs
      · have := hf.must_le; have := hf.le_may; have := hx.lo; have := hx.hi
        exact List.mem_append_left _ (mem_zerosFrom hd _ _ (by omega) (by omega))
      · exact List.mem_append_right _ (ih ⟨s, hs, hf⟩ h1)
    · cases hE

/-- The search misses no zero. -/
theorem Form.zeros_sound {x : Nat} {R : Range} (hx : R.Mem x) {n : Nat} (hn : 0 < n) {f : Form}
    {E : List Nat} (hE : f.zeros R n = some E) (hd : (n : Int) ∣ f.eval x) : x ∈ E := by
  simp only [Form.zeros, Form.force_eq] at hE
  obtain ⟨ps, neg, e, hok, hv⟩ := f.groups.parts_spec x _
  rw [e] at hE
  simp only [forceNat_eq] at hE
  split at hE
  swap
  · cases hE
  have hle := partsEval_le x ps
  have hn' : (0 : Int) < n := by exact_mod_cast hn
  set d := ((neg - f.const) % (n : Int)).toNat with hd'
  have hd0 : (d : Int) = (neg - f.const) % (n : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
  have hdn : (d : Int) < n := hd0 ▸ Int.emod_lt_of_pos _ hn'
  obtain ⟨q, hq⟩ : (n : Int) ∣ partsEval x ps - d := by
    have h1 : (n : Int) ∣ (neg - f.const) - d := by
      rw [hd0]; exact Int.dvd_self_sub_emod
    have := dvd_add hd h1
    convert this using 1
    simp only [Form.eval, hv]; ring
  have hq0 : 0 ≤ q := by
    by_contra hq0
    have : (n : Int) * q ≤ n * (-1) := mul_le_mul_of_nonneg_left (by omega) hn'.le
    omega
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hq0
  have hj' : partsEval x ps = d + j * n := by
    have : ((d + j * n : Nat) : Int) = d + n * j := by push_cast; ring
    omega
  have hj : j < (partsTot ps + n - d) / n := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hn, add_mul]
    omega
  obtain ⟨g, e₁, hg⟩ := Part.gcd_spec x _ hok 0 0 dvd_rfl
  rw [e₁] at hE
  obtain ⟨l, e₂, c₂⟩ := starts_spec hx.lo hx.hi (by simpa using hg) hle n
    (must := R.lo >>> R.fix <<< R.fix) (may := R.lo >>> R.fix <<< R.fix ||| (1 <<< R.fix - 1))
    (fun _ => ⟨rfl, fun i hi => by
      simp only [← hx.shift, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true,
        decide_eq_true_eq] at hi
      rw [← hi.2]; congr 1; omega, fun i hi => by
      simp only [← hx.shift, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
        Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      by_cases h : i < R.fix
      · exact .inr h
      · exact .inl ⟨by omega, by rw [← hi]; congr 1; omega⟩⟩) _ _ d []
  rw [e₂] at hE
  have hc := c₂ (.inl ⟨j, hj, hj'⟩)
  split at hE
  · rename_i e' he'
    cases hE
    obtain ⟨v, hv⟩ := search_covers hx.lo hx.hi 0 100000 ps hok l hc
    exact finish_mem hx hd hv he'
  · obtain ⟨v, hv⟩ := search_covers hx.lo hx.hi 64 100000 ps hok l hc
    exact finish_mem hx hd hv hE

/-! ## Steps -/

section Group
variable {A : Type*} [AddCommGroup A] {H : A} {n : Nat} {R : Range} {x : Nat}

/-- The points are the forms' values times `H`, and the flags are right unless `x` is listed. -/
structure Inv (H : A) (x : Nat) (env : List (Form × Bool)) (len : Nat) (pts : List A)
    (exc : List Nat) : Prop where
  len_eq : len = pts.length
  env_len : env.length = len
  val : ∀ i, pts.getD i 0 = (reg env len i).1.eval x • H
  flag : x ∉ exc → ∀ i, (reg env len i).2 = true → pts.getD i 0 ≠ 0

theorem reg_cons (env : List (Form × Bool)) (len i : Nat) (e : Form × Bool) :
    reg (e :: env) (len + 1) i = if i = len then e else reg env len i := by
  unfold reg
  by_cases h : i = len
  · simp [h]
  by_cases h' : i < len
  · have e : len - i = (len - 1 - i) + 1 := by omega
    simp [h, h', Nat.lt_succ_of_lt h', e]
  · have : ¬ i < len + 1 := by omega
    simp [h, h', this]

theorem getD_snoc (pts : List A) (v : A) (i : Nat) :
    (pts ++ [v]).getD i 0 = if i = pts.length then v else pts.getD i 0 := by
  rcases lt_trichotomy i pts.length with h | h | h
  · rw [List.getD_append _ _ _ _ h]; simp [h.ne]
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ h.le]; simp [h.ne']

theorem Inv.snoc {env len pts exc} (h : Inv H x env len pts exc) {f : Form} {b : Bool} {v : A}
    {exc' : List Nat} (hv : v = f.eval x • H) (hsub : x ∉ exc' → x ∉ exc)
    (hb : x ∉ exc' → b = true → v ≠ 0) :
    Inv H x ((f, b) :: env) (len + 1) (pts ++ [v]) exc' := by
  refine ⟨by simp [h.len_eq], by simp [h.env_len], fun i => ?_, fun hx i => ?_⟩
  · rw [getD_snoc, reg_cons, ← h.len_eq]; split
    · exact hv
    · exact h.val i
  · rw [getD_snoc, reg_cons, ← h.len_eq]; split
    · exact hb hx
    · exact h.flag (hsub hx) i

theorem Inv.lin {env len pts exc} (h : Inv H x env len pts exc) (l : Lin) :
    Lin.eval pts l = (Lin.form env len l).eval x • H := by
  induction l with
  | nil => simp [Lin.eval, Lin.form]
  | cons t l ih =>
    obtain ⟨c, i⟩ := t
    rw [Lin.eval, ih, h.val]
    simp [Lin.form, add_smul, mul_smul]

theorem zeros_ne (hH : addOrderOf H = n) (hx : R.Mem x) (hn : 0 < n) {f : Form} {E : List Nat}
    (hE : f.zeros R n = some E) (h : x ∉ E) : f.eval x • H ≠ 0 := fun e =>
  h (Form.zeros_sound hx hn hE (by rw [← hH, addOrderOf_dvd_iff_zsmul_eq_zero]; exact e))

theorem Inv.forbidden (hH : addOrderOf H = n) (hx : R.Mem x) (hn : 0 < n) {env len pts exc}
    (h : Inv H x env len pts exc) (hexc : x ∉ exc) (ls : List Lin) {E : List Nat}
    (hE : forbidden R n env len ls = some E) (hxE : x ∉ E) : ∀ l ∈ ls, Lin.eval pts l ≠ 0 := by
  induction ls generalizing E with
  | nil => simp
  | cons l ls ih =>
    simp only [Sched.forbidden, cond_eq_ite] at hE
    intro l' hl'
    split at hE
    · rename_i hk
      rcases List.mem_cons.1 hl' with rfl | hl'
      · unfold Lin.known at hk
        split at hk
        · simpa [Lin.eval] using h.flag hexc _ hk
        · cases hk
      · exact ih hE hxE _ hl'
    · split at hE
      · cases hE
      rename_i e he
      obtain ⟨E', h1, rfl⟩ := Option.map_eq_some_iff.1 hE
      rw [List.mem_append, not_or] at hxE
      rcases List.mem_cons.1 hl' with rfl | hl'
      · rw [h.lin]; exact zeros_ne hH hx hn he hxE.1
      · exact ih h1 hxE.2 _ hl'

theorem Inv.step (hx : R.Mem x) {S : Schedule} {T : Nat → Nat → A} (hT : S.TablesOk H T)
    {env len pts exc} (h : Inv H x env len pts exc) {s : Step} {f : Form}
    (hf : s.form R S.tables env len = some f) : s.eval T x pts = f.eval x • H := by
  cases s with
  | look tab top low =>
    simp only [Step.form] at hf
    split at hf
    · rename_i hc
      cases hf
      simp only [Step.eval, hT tab hc.1 _ (hc.2 ▸ index_lt x _ low), Form.eval_addMul, one_mul,
        Sel.eval_form hx, teethForm_eval hx (top.eval x) _ _ hc.2, Table.entry]
      split
      · rfl
      · rw [← neg_smul, neg_add]
    · cases hf
  | _ => cases hf; exact h.lin _

theorem checkSteps_sound {α : Type} (hH : addOrderOf H = n) (hx : R.Mem x) (hn : 0 < n)
    {S : Schedule} {T : Nat → Nat → A} (hT : S.TablesOk H T)
    (k : List (Form × Bool) → Nat → List Nat → Option α) (ss : List Step) {env len pts exc}
    (h : Inv H x env len pts exc) {a : α} (ha : checkSteps R n S.tables k ss env len exc = some a) :
    ∃ env' len' exc', k env' len' exc' = some a ∧ Inv H x env' len' (run T x pts ss) exc' ∧
      (x ∉ exc' → x ∉ exc ∧ Safe T x pts ss) := by
  induction ss generalizing env len pts exc with
  | nil => exact ⟨env, len, exc, ha, h, fun hx => ⟨hx, trivial⟩⟩
  | cons s ss ih =>
    simp only [checkSteps] at ha
    split at ha
    swap
    · cases ha
    rename_i e f he hf
    simp only [Form.force_eq, forceNat_eq, cond_eq_ite] at ha
    have hv := h.step hx hT hf
    split at ha
    · rename_i hz
      obtain ⟨env', len', exc', h1, h2, h3⟩ :=
        ih (h.snoc hv (fun hx hx' => hx (List.mem_append_right _ hx')) (by simp)) ha
      refine ⟨env', len', exc', h1, h2, fun hx' => ?_⟩
      obtain ⟨h4, h5⟩ := h3 hx'
      rw [List.mem_append, not_or] at h4
      exact ⟨h4.2, ⟨h.forbidden hH hx hn h4.2 _ he h4.1, by simp [hz]⟩, h5⟩
    · split at ha
      swap
      · cases ha
      rename_i e' he'
      have hne : x ∉ e' ++ (e ++ exc) → s.eval T x pts ≠ 0 := fun hx' =>
        hv ▸ zeros_ne hH hx hn he' fun hm => hx' (List.mem_append_left _ hm)
      obtain ⟨env', len', exc', h1, h2, h3⟩ :=
        ih (h.snoc hv (fun hx hx' => hx (List.mem_append_right _ (List.mem_append_right _ hx')))
          fun hx' _ => hne hx') ha
      refine ⟨env', len', exc', h1, h2, fun hx' => ?_⟩
      obtain ⟨h4, h5⟩ := h3 hx'
      have h6 := hne h4
      simp only [List.mem_append, not_or] at h4
      exact ⟨h4.2.2, ⟨h.forbidden hH hx hn h4.2.2 _ he h4.2.1, fun _ => h6⟩, h5⟩

/-- STATUS: If the checker accepts a schedule, then for every point `H` of order `n`, tables that
hold the named multiples of `H`, and every `x` of the interval, the schedule's result is
`goal x` times `H`, and no step is exceptional unless `x` is one of the listed numbers. -/
theorem Schedule.accepts_sound {S : Schedule} {goal : Goal} {E : List Nat}
    (h : S.accepts n R goal E = true) (hH : addOrderOf H = n) {T : Nat → Nat → A}
    (hT : S.TablesOk H T) (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) :
    S.result T x = goal.eval x • H ∧ (x ∉ E → S.Safe T x) := by
  unfold Schedule.accepts at h
  split at h
  swap
  · cases h
  rename_i e he
  simp only [Schedule.check, forceNat_eq, cond_eq_ite, Bool.and_eq_true, Nat.blt_eq] at he
  split at he
  swap
  · cases he
  rename_i hc
  have hx : R.Mem x := ⟨hc.1, hlo, hhi⟩
  have h0 : Inv H x [] 0 [] [] := ⟨rfl, rfl, by simp [reg], by simp [reg]⟩
  obtain ⟨env, len, exc, h1, h2, h3⟩ := checkSteps_sound hH hx hc.2 hT _ _ h0 he
  split at h1
  swap
  · cases h1
  rename_i hd
  cases h1
  constructor
  · have := Form.allDvd_sound hd x
    rw [← hH, addOrderOf_dvd_iff_zsmul_eq_zero] at this
    simp only [Form.eval_addMul, Goal.eval_form hx] at this
    rw [Schedule.result, h2.val, ← sub_eq_zero, ← sub_smul, ← this]
    congr 1; ring
  · intro hE
    refine (h3 fun hm => hE ?_).2
    simpa using List.all_eq_true.1 h x (List.mem_eraseDups.2 hm)

end Group
end NistP.Sched
