import RecursiveGate.Interface
/-! A call graph read as messages by its flags and lengths alone; stock keyed BLAKE3 reads back; two messages with one digest give two calls with one low half. -/
set_option linter.deprecated false
namespace RecursiveGate.CipherLift
open TowerProofs TowerField Rows List
open ChildLayoutSteps (w8)
open RecursiveVerifier.Tag (Wf)
/-- flags: 0 START, 2 PARENT, 3 ROOT -/
def fg (z : In) (i : ℕ) : Bool := (z.ct.d.toNat / 2 ^ 32).testBit i
def wz (z : In) : List K := (w8 z).take (z.ct.d.toNat % 2 ^ 32 / 8)
/-- key and words under the call z; E y d: the call y has the low half d -/
inductive Ps (E : In → D → Prop) : In → D → List K → Prop
  | st {z} : Wf z.ct → fg z 2 = false → fg z 0 = true → Ps E z z.cv (wz z)
  | nx {z y k w} : Wf z.ct → fg z 2 = false → fg z 0 = false → E y z.cv → Ps E y k w → Ps E z k (w ++ wz z)
  | pa {z x y k l w v} : Wf z.ct → fg z 2 = true → E x z.m0 → E y z.m1 → Ps E x k w → Ps E y l v → Ps E z k (w ++ v)
section
variable {E E' : In → D → Prop} {z : In} {k : D} {w : List K}
theorem Ps.wf (h : Ps E z k w) : Wf z.ct := by cases h <;> assumption
theorem Ps.mono (s : ∀ y d, E y d → E' y d) (h : Ps E z k w) : Ps E' z k w := by
  induction h with | st a b c => exact .st a b c | nx a b c m _ i => exact .nx a b c (s _ _ m) i | pa a b m o _ _ i j => exact .pa a b (s _ _ m) (s _ _ o) i j
theorem Ps.uniq (n : ∀ x y d, Wf x.ct → Wf y.ct → E x d → E y d → x = y) (h : Ps E z k w) : ∀ {k' w'}, Ps E z k' w' → k = k' ∧ w = w' := by
  induction h with
  | st a b c => intro _ _ u; cases u <;> simp_all
  | nx a b c m t i => intro _ _ u; cases u with
    | nx _ _ _ m' t' => cases n _ _ _ t.wf t'.wf m m'; exact (i t').imp_right (congrArg (· ++ _))
    | _ => simp_all
  | pa a b m o t s i j => intro _ _ u; cases u with
    | pa _ _ m' o' t' s' => cases n _ _ _ t.wf t'.wf m m'; cases n _ _ _ s.wf s'.wf o o'; exact (i t').imp_right (congrArg₂ _ · (j s').2)
    | _ => simp_all
end
def zi (u : Cu) : In := ⟨cD u.2.2.1, ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, u.1, u.2.1⟩, cD u.2.2.2.1, cD u.2.2.2.2⟩
variable {c : CompiledCircuits.Cf} {B : Cu → Prop} {k : Leaf.Dg} {m : List K}
theorem lf_z {t n f x} (h : n ≤ 64 ∧ f < 256) : let z := zi (t, lfK n f, x); Wf z.ct ∧ (∀ i, fg z i = f.testBit i) ∧ wz z = (w8 z).take (n / 8) := by
  have : (lfK n f).toNat = n + 2 ^ 32 * f := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
  exact ⟨⟨rfl, rfl, this.trans_lt (by omega)⟩, fun i => congrArg (Nat.testBit · i) ((congrArg (· / 2 ^ 32) this).trans (by omega)), congrArg (take · _) ((congrArg (· % 2 ^ 32 / 8) this).trans (by omega))⟩
theorem bk_z {b} (v) (h : b ≤ (m.length - 1) / 8) : let z := zi (bk m b v); Wf z.ct ∧ fg z 2 = false ∧ fg z 0 = (b % 16 == 0) ∧ fg z 3 = (b == (m.length - 1) / 8 && (m.length - 1) / 8 < 16) ∧ wz z = (m.drop (8 * b)).take 8 := by
  obtain ⟨a, f, w⟩ := lf_z (t := Leaf.n64 (b / 16)) (x := (v, CompiledCircuits.dg m (8 * b), CompiledCircuits.dg m (8 * b + 4))) (RecursiveVerifier.Tag.lfk_ok b m.length)
  have : ∀ x y z : Bool, let n := 16 + x.toNat + 2 * y.toNat + 8 * z.toNat; n.testBit 2 = false ∧ n.testBit 0 = x ∧ n.testBit 3 = z := by decide
  refine ⟨a, (f 2).trans (this ..).1, (f 0).trans (this ..).2.1, (f 3).trans (this ..).2.2, w.trans ?_⟩
  show take _ ((range 8).map fun i => m.getD (8 * b + i) 0) = _
  refine ext_getElem (by simp only [RecursiveVerifier.Tag.lfk, length_take, length_map, length_range, length_drop]; split <;> omega) fun i _ l => ?_
  simp only [length_take, length_drop] at l; simp [getElem?_eq_getElem (show 8 * b + i < m.length by omega)]
variable (c B) in
/-- the calls of B that are no output block but the first, with their low halves -/
def En (z : In) (d : D) : Prop := ∃ u, B u ∧ (fg (zi u) 3 → u.1 = 0) ∧ z = zi u ∧ d = cD (lo c u)
theorem chn_ps {a} : ∀ j ≤ 15, 16 * a + j ≤ (m.length - 1) / 8 → let y := chn c k m (16 * a) j; (∃ v, y.1 = bk m (16 * a + j) v) ∧ ((∀ u ∈ y.2, B u) → Ps (En c B) (zi y.1) (cD k) ((m.drop (128 * a)).take (8 * (j + 1))))
  | 0, _, h => have ⟨a1, a2, a3, _, a5⟩ := bk_z k h; ⟨⟨_, rfl⟩, fun _ => by
    rw [show 128 * a = 8 * (16 * a + 0) by omega, ← a5]; exact .st a1 a2 (a3.trans (by simp))⟩
  | j + 1, l, h => ⟨⟨_, rfl⟩, fun b => by
    obtain ⟨⟨v, e⟩, p⟩ := chn_ps j (by omega) (by omega : 16 * a + j ≤ _); obtain ⟨a1, a2, a3, _, a5⟩ := bk_z (lo c (chn c k m (16 * a) j).1) h
    rw [Nat.mul_succ 8, take_add, drop_drop, show 128 * a + 8 * (j + 1) = 8 * (16 * a + (j + 1)) by omega, ← a5]
    exact .nx a1 a2 (a3.trans (by simp; omega)) ⟨_, b _ (.head _), fun r => by rw [e, (bk_z v (by omega)).2.2.2.1] at r; simp at r; omega, rfl, rfl⟩ (p fun u y => b u (.tail _ y))⟩
theorem tr_ps : ∀ h a n f, n ≤ 2 ^ h → 16 * a ≤ (m.length - 1) / 8 → a + n ≤ (m.length + 127) / 128 → let y := tr c k m h a n f
    (fg (zi y.1) 3 → y.1.1 = 0) ∧ (f → n = (m.length + 127) / 128 → fg (zi y.1) 3) ∧ ((∀ u ∈ y.2, B u) → Ps (En c B) (zi y.1) (cD k) ((m.drop (128 * a)).take (128 * max n 1)))
  | 0, a, n, f, l, x, y => by
    obtain ⟨⟨v, e⟩, p⟩ := chn_ps (c := c) (B := B) (k := k) (m := m) (a := a) _ (Nat.min_le_left 15 ((m.length - 1) / 8 - 16 * a)) (by omega); have r := (bk_z (m := m) v (by omega : 16 * a + min 15 ((m.length - 1) / 8 - 16 * a) ≤ _)).2.2.2.1
    simp only [tr, e, r, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at p ⊢
    exact ⟨fun z => congrArg Leaf.n64 (Nat.div_eq_of_lt (by omega)), fun _ _ => by omega, fun b => by convert p b using 1; rw [take_eq_take_iff, length_drop]; omega⟩
  | h + 1, a, n, f, l, x, y => by
    unfold tr; split; exact tr_ps h a n f ‹_› x y
    have := Nat.two_pow_pos h; obtain ⟨p1, -, p⟩ := tr_ps h a (2 ^ h) false le_rfl x (by omega); obtain ⟨q1, -, q⟩ := tr_ps h (a + 2 ^ h) (n - 2 ^ h) false (by omega) (by omega) (by omega)
    obtain ⟨w, g, -⟩ := lf_z (t := 0) (n := 64) (f := 20 + 8 * f.toNat) (x := (k, lo c (tr c k m h a (2 ^ h) false).1, lo c (tr c k m h (a + 2 ^ h) (n - 2 ^ h) false).1)) (by cases f <;> decide)
    refine ⟨fun _ => rfl, fun e _ => (g 3).trans (by subst e; rfl), fun b => ?_⟩
    rw [show 128 * max n 1 = 128 * max (2 ^ h) 1 + 128 * max (n - 2 ^ h) 1 by omega, take_add, drop_drop, show 128 * a + 128 * max (2 ^ h) 1 = 128 * (a + 2 ^ h) by omega]
    exact .pa w ((g 2).trans (by cases f <;> rfl)) ⟨_, b _ (.head _), p1, rfl, rfl⟩ ⟨_, b _ (.tail _ (.head _)), q1, rfl, rfl⟩ (p fun u y => b u (by simp [y])) (q fun u y => b u (by simp [y]))
/-- the root call of a message is ROOT with counter 0 and reads back -/
theorem top_ps {e} (h : WB c B e) : let u := (top c (uD e.1.1) (RecursiveVerifier.WholeMessageStep.ms e.1)).1; (fg (zi u) 3 ∧ u.1 = 0) ∧ Ps (En c B) (zi u) e.1.1 (RecursiveVerifier.WholeMessageStep.ms e.1) := by
  have l : (RecursiveVerifier.WholeMessageStep.ms e.1).length ≤ 2048 := e.1.2.2
  obtain ⟨a, b, p⟩ := tr_ps (c := c) (B := B) (k := uD e.1.1) (m := RecursiveVerifier.WholeMessageStep.ms e.1) 4 0 _ true (by omega) (Nat.zero_le _) (Nat.zero_add _).le
  exact ⟨⟨b rfl rfl, a (b rfl rfl)⟩, by have := p fun u y => h.2 u (.tail _ y); rwa [Nat.mul_zero, drop_zero, take_of_length_le (by omega)] at this⟩
theorem cD_inj {x y} (e : cD x = cD y) : x = y := congrArg uD e
/-- parsing: distinct calls with distinct low halves give distinct digests -/
theorem nocol (n : ∀ u v, B u → B v → lo c u = lo c v → u = v) : ¬ RecursiveVerifier.WholeMessageStep.sig.Col (WB c B) := fun ⟨e, f, a, b, x, _, d⟩ => by
  have g : ∀ e, WB c B e → RecursiveVerifier.WholeMessageStep.dg e = cD (lo c (top c (uD e.1.1) (RecursiveVerifier.WholeMessageStep.ms e.1)).1) := fun e a => by rw [RecursiveVerifier.WholeMessageStep.dg, a.1, lo, (top_ps a).1.2]; rfl
  have := (top_ps a).2.uniq (by rintro _ _ _ - - ⟨u, p, -, rfl, rfl⟩ ⟨v, q, -, rfl, r⟩; rw [n u v p q (cD_inj r)]) (n _ _ (a.2 _ (.head _)) (b.2 _ (.head _)) (cD_inj ((g e a).symm.trans (d.trans (g f b)))) ▸ (top_ps b).2)
  have : e.1 = f.1 := Prod.ext this.1 (Subtype.ext this.2)
  exact x (Prod.ext this (by rw [a.1, b.1, this]))
#print axioms nocol
end RecursiveGate.CipherLift
