import NistP.Cert.Shell.Math
import NistP.Protocol.SlotCheck
import NistP.Protocol.Steps
/-!
# The check of steps as the method runs it
-/
namespace NistP.Shell
open Isa NistP.Vartime

/-- The statements of `set_n` for the places from `j` on. -/
def setBody (n : Nat) : Nat → Nat → List Stmt
  | _, 0 => []
  | j, k + 1 => .op .xor (.n 0) (.c (BitVec.ofNat 64 j)) (.c 0) ::
      .op .mux (.n (n + 2 + 2 * j)) (.n (2 + j)) (.n 1) :: setBody n (j + 1) k

/-- The cells with one of them replaced. -/
def setFn (n : Nat) : Fn := ⟨n + 2, setBody n 0 n, (List.range n).map fun j => .n (n + 2 + 2 * j + 1)⟩

theorem setBody_sat {F σ n} (hn : n < 2 ^ 64) : ∀ k j, j + k ≤ n → Sat F σ (n + 2 + 2 * j) (setBody n j k) →
    ∀ i, j ≤ i → i < j + k → σ (n + 2 + 2 * i + 1) = if (σ 0).toNat = i then σ 1 else σ (2 + i) := by
  intro k
  induction k with
  | zero => intro j _ _ i h1 h2; omega
  | succ k ih =>
    intro j hj h i h1 h2
    obtain ⟨e1, e2, h⟩ := h
    by_cases c : i = j
    · subst c
      have z := n_xor_zero e1
      simp only [Atom.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] at z
      rcases n_mux e2 with m | m
      · rw [ite_eq_left (z.1 m.1)]; exact m.2
      · rw [ite_eq_right fun w => by have := z.2 w; have := m.1; simp only [Atom.eval] at this; omega]; exact m.2
    · exact ih (j + 1) (by omega) h i (by omega) (by omega)

def SetSpec (n : Nat) (f : List W → List W) : Prop := ∀ x, ∀ i, i < n →
  (sub (f x) 0 n).getD i 0 = if (word x 0).toNat = i then word x 1 else (sub x 2 n).getD i 0

theorem setFn_ok (F : Calls) {n : Nat} (hn : n < 2 ^ 64) (w : wfBody (setFn n).nIn (setFn n).body = true) :
    SetSpec n ((setFn n).eval F) := by
  intro x i hi
  obtain ⟨σ, hs, hin, ho, -⟩ := Fn.intro F (setFn n) x w
  have := setBody_sat hn n 0 (by omega) hs i (by omega) (by omega)
  have n2 : (setFn n).nIn = n + 2 := rfl
  rw [ho, hin.one 0 (by omega), hin.one 1 (by omega), hin.part 2 n (by omega), seg_getD hi, sub, seg_getD hi]
  simp only [setFn, List.map_map, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  exact this

/-- The state of the check, held in words. -/
def Holds (bad last : W) (total : List W) (s : SlotState) : Prop :=
  bad = s.bad ∧ last = s.last ∧ ∀ i, i < total.length → total.getD i 0 = s.total i

/-- Turn number `i` of the loop, which does nothing from `count` on. -/
def turn (c : SlotParams) (widths signs count : W) (s : SlotState) (w : W) (i : W) : SlotState :=
  if i.toNat < count.toNat then slotStep c widths signs s w else s

def turns (c : SlotParams) (widths signs count : W) : SlotState → List W → Nat → SlotState
  | s, [], _ => s
  | s, w :: r, i => turns c widths signs count (turn c widths signs count s w (BitVec.ofNat 64 i)) r (i + 1)

theorem turns_eq (c : SlotParams) (widths signs count : W) (l : List W) (s : SlotState) (i : Nat)
    (h : i + l.length ≤ 2 ^ 64) :
    turns c widths signs count s l i = (l.take (count.toNat - i)).foldl (slotStep c widths signs) s := by
  induction l generalizing s i with
  | nil => simp [turns]
  | cons w r ih =>
    simp only [List.length_cons] at h
    rw [turns, ih _ _ (by omega), turn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split
    · rw [show count.toNat - i = count.toNat - (i + 1) + 1 by omega]; rfl
    · rw [show count.toNat - i = 0 by omega, show count.toNat - (i + 1) = 0 by omega]; rfl

def start (c : SlotParams) (count : W) : SlotState :=
  ⟨mask (count == 0) ||| mask ((BitVec.ofNat 64 c.most).ult count), 0, fun _ => 0⟩

theorem slotCheck_iff {c : SlotParams} {steps : List W} (h : steps.length = c.most) (hm : c.most ≤ 2 ^ 64)
    (rows : List Nat) (count : W) (k : Nat → W) (widths signs : W) :
    slotCheck c rows steps count k widths signs = true ↔
      let s := turns c widths signs count (start c count) steps 0
      rows.foldl (fun a t => a ||| carryChain (fun j => s.total (t * c.slots + j)) (halfWord c k t) c.used 0 0)
        (s.bad ||| mask ((BitVec.ofNat 64 c.bits).ult s.last)) = 0 := by
  rw [turns_eq _ _ _ _ _ _ _ (by omega), Nat.sub_zero, slotCheck, beq_iff_eq, ← h, ← List.take_take, List.take_length]
  simp only [start, h]

theorem chain_step {total part : Nat → W} {len j : Nat} {carry a t p u x m a' carry' c₁ c₂ c₃ c₄ c₅ : W}
    (ht : t = total j) (hp : p = part j) (e1 : u = Op.eval .sub t p c₁) (e2 : x = Op.eval .add u carry c₂)
    (e3 : m = Op.eval .and x 4294967295#64 c₃) (e4 : a' = Op.eval .or a m c₄) (e5 : carry' = Op.eval .sar x 32#64 c₅) :
    a ||| carryChain total part (len + 1) j carry = a' ||| carryChain total part len (j + 1) carry' := by
  subst e5 e4 e3 e2 e1 hp ht
  simp only [carryChain, Op.eval, BitVec.or_assoc]; rfl

theorem spare_of_bad {c : SlotParams} {widths signs : W} (l : List W) (s : SlotState)
    (h : (l.foldl (slotStep c widths signs) s).bad = 0) : s.bad = 0 ∧ ∀ w ∈ l, w &&& ~~~0x301ffffff = 0 := by
  induction l generalizing s with
  | nil => simpa using h
  | cons w l ih =>
    obtain ⟨h1, h2⟩ := ih _ h
    simp only [slotStep] at h1
    have h3 := BitVec.or_eq_zero_iff.1 (BitVec.or_eq_zero_iff.1 (BitVec.or_eq_zero_iff.1 h1).1).1
    exact ⟨h3.1, List.forall_mem_cons.2 ⟨h3.2, h2⟩⟩

theorem mask_sub {t a b d : W} (p : Bool) (e : t.toNat = if p then 1 else 0)
    (h : a = Op.eval .sub (BitVec.ofNat 64 0) t d) (_ : b = b := rfl) : a = mask p := by
  apply BitVec.eq_of_toNat_eq
  have := n_sub h
  cases p <;> simp_all [mask]

theorem and63 (b : W) : (b &&& 63#64).toNat = b.toNat % 64 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6

theorem shr_var {r a b t c d : W} (e1 : t = Op.eval .and b 63#64 c) (e2 : r = Op.eval .shr a t d) :
    r = a >>> (b.toNat % 64) := by
  subst e2 e1; simp only [Op.eval, and63]; rw [ite_eq_left (Nat.mod_lt _ (by decide))]

theorem shl_var {r a b t c d : W} (e1 : t = Op.eval .and b 63#64 c) (e2 : r = Op.eval .shl a t d) :
    r = a <<< (b.toNat % 64) := by
  subst e2 e1; simp only [Op.eval, and63]; rw [ite_eq_left (Nat.mod_lt _ (by decide))]

theorem shr_lit {r a c : W} {k : Nat} (e : r = Op.eval .shr a (BitVec.ofNat 64 k) c) (h : k < 64 := by decide) :
    r = a >>> k := by
  subst e; simp only [Op.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]; rw [ite_eq_left h]

theorem mask_ltu {r t a b c d : W} (e1 : t = Op.eval .ltu a b c) (e2 : r = Op.eval .sub (BitVec.ofNat 64 0) t d) :
    r = mask (a.ult b) :=
  mask_sub (b := r) _ (by rw [e1]; exact ofBool_toNat _) e2

theorem mask_eqz {r t a b c d : W} (e1 : t = Op.eval .eqz a b c) (e2 : r = Op.eval .sub (BitVec.ofNat 64 0) t d) :
    r = mask (a == 0) :=
  mask_sub (b := r) _ (by rw [e1]; exact ofBool_toNat _) e2

theorem mask_bit0 {r t a b c d : W} (e1 : t = Op.eval (.ext 0 1) a b c) (e2 : r = Op.eval .sub (BitVec.ofNat 64 0) t d) :
    r = mask (a.getLsbD 0) := by
  refine mask_sub (b := r) _ ?_ e2
  rw [n_ext e1, BitVec.getLsbD, Nat.testBit_zero]
  simp only [decide_eq_true_eq]; split <;> omega

theorem Mask.of_eqz {r t a b c d : W} (e1 : t = Op.eval .eqz a b c) (e2 : r = Op.eval .sub (BitVec.ofNat 64 0) t d) :
    Mask r (a = 0) := (Mask.eqz e1 e2).congr ⟨zero_of, fun h => by rw [h]; rfl⟩

theorem word_seg {σ : Nat → W} {o k i : Nat} (h : i < k) : word (seg σ o k) i = σ (o + i) := seg_getD h

/-- The first `count` words as steps. -/
def stepsOf (steps : List W) (count : W) : List PosStep := (steps.take count.toNat).map fun w => .ofWord w.toNat

/-- What a routine that adds up steps may assume of them. -/
def StepsOk (c : SlotParams) (sizes : List Nat) (steps : List W) (count : W) : Prop :=
  count.toNat ≤ c.most ∧ (∀ w ∈ steps.take count.toNat, w &&& ~~~0x301ffffff = 0) ∧ rising (stepsOf steps count) = true ∧
    ∀ s ∈ stepsOf steps count, s.pos ≤ c.bits ∧ s.index < sizes.getD s.table 0

theorem StepsOk.zero {c sizes steps} : StepsOk c sizes steps (BitVec.ofNat 64 0) := by
  simp [StepsOk, stepsOf, rising]

theorem stepsOk_of_slotCheck {c : SlotParams} (hc : c.Ok) {rows : List ℕ} {steps : List W} {count widths signs : W}
    {k : ℕ → W} (hlen : c.most ≤ steps.length)
    (hw : ∀ t < 4, 1 ≤ (widthOf widths t).toNat ∧ (widthOf widths t).toNat ≤ 64)
    (hr : ∀ t < 4, t ∉ rows → widthOf widths t = 1) (h : slotCheck c rows steps count k widths signs = true) :
    StepsOk c ((List.range 4).map (tableSize widths)) steps count ∧
      ∀ {A : Type} [AddCommGroup A] (P : ℕ → A), runSteps P (stepsOf steps count) =
        tableScalar c rows k signs 0 • P 0 + tableScalar c rows k signs 1 • P 1 +
          tableScalar c rows k signs 2 • P 2 + tableScalar c rows k signs 3 • P 3 := by
  obtain ⟨-, h2, -, h4, h5, h6⟩ := checkSteps_of_slotCheck hc hlen hw hr h
  refine ⟨⟨h2, ?_, ?_, fun s hs => ⟨h5 s hs, ((runSteps_of_check h6 h4 fun _ => (0 : ℤ)).1 s hs).2⟩⟩,
    fun P => runSteps_four h6 h4 P⟩
  · simp only [slotCheck, beq_iff_eq, Nat.min_eq_left h2] at h
    have key : ∀ (l : List ℕ) (f : ℕ → W) (a : W), l.foldl (fun a t => a ||| f t) a = 0 → a = 0 := by
      intro l f
      induction l with
      | nil => exact fun _ h => h
      | cons t l ih => exact fun a h => (BitVec.or_eq_zero_iff.1 (ih _ h)).1
    exact (spare_of_bad _ _ (BitVec.or_eq_zero_iff.1 (key _ _ _ h)).1).2
  · simp only [checkSteps, Bool.and_eq_true] at h6
    exact h6.1.1.2

theorem wordsValue_seg (σ : Nat → W) (len o : Nat) : wordsValue σ len o = wv (seg σ o len) := by
  induction len generalizing o with
  | zero => rfl
  | succ n ih => simp only [wordsValue, seg, val, ih]

theorem signed_smul {C : Curve} {signs : W} {t k r : ℕ} (P : C.Point)
    (h : signs.getLsbD t = false ∧ r = k ∨ signs.getLsbD t = true ∧ r + k = C.n) :
    (signOf signs t * (r : ℤ)) • P = (k : C.S) • P := by
  rw [← Curve.intCast_smul]
  congr 1
  rcases h with ⟨h, rfl⟩ | ⟨h, e⟩
  · simp [signOf, h]
  · have : ((r + k : ℕ) : C.S) = 0 := by rw [e]; exact ZMod.natCast_self _
    simp only [signOf, h, ite_true]
    push_cast at this ⊢
    linear_combination -this

theorem signs_bits {a b s t c d : W} (e1 : t = Op.eval .shl a (BitVec.ofNat 64 2) c) (e2 : s = Op.eval .or b t d)
    {p q p' q' : Prop} (ha : a.toNat = 0 ∧ p ∨ a.toNat = 1 ∧ q) (hb : b.toNat = 0 ∧ p' ∨ b.toNat = 1 ∧ q') :
    (s.getLsbD 2 = false ∧ p ∨ s.getLsbD 2 = true ∧ q) ∧ (s.getLsbD 0 = false ∧ p' ∨ s.getLsbD 0 = true ∧ q') := by
  have z : ∀ {w : W} {n : Nat}, w.toNat = n → n < 2 → w = BitVec.ofNat 64 n := fun h hn =>
    BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat]; omega)
  subst e2 e1
  rcases ha with ⟨ha, x⟩ | ⟨ha, x⟩ <;> rcases hb with ⟨hb, y⟩ | ⟨hb, y⟩ <;> rw [z ha (by omega), z hb (by omega)]
  · exact ⟨.inl ⟨by simp only [Op.eval]; decide, x⟩, .inl ⟨by simp only [Op.eval]; decide, y⟩⟩
  · exact ⟨.inl ⟨by simp only [Op.eval]; decide, x⟩, .inr ⟨by simp only [Op.eval]; decide, y⟩⟩
  · exact ⟨.inr ⟨by simp only [Op.eval]; decide, x⟩, .inl ⟨by simp only [Op.eval]; decide, y⟩⟩
  · exact ⟨.inr ⟨by simp only [Op.eval]; decide, x⟩, .inr ⟨by simp only [Op.eval]; decide, y⟩⟩

end NistP.Shell
