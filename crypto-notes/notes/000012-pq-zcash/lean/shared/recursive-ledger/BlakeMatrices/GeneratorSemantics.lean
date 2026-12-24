import BlakeMatrices.RowGenerator
import BlakeMatrices.Word
/-! Semantics of the generator. -/
namespace GeneratorSemantics
open Bits BlakeCompression
variable (z : Nat → BitVec 64)
def phi (n : Nat) : Nat → Bool
  | 0 => false
  | k+1 => phi n k ^^ (n.testBit k && col z k)
theorem phi_zero (k) : phi z 0 k = false := by induction k <;> simp_all [phi]
theorem phi_xor (a b k) : phi z (a ^^^ b) k = (phi z a k ^^ phi z b k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [phi, ih, Nat.testBit_xor]; cases phi z a k <;> cases phi z b k <;> cases a.testBit k <;> cases b.testBit k <;> cases col z k <;> rfl
theorem phi_one (y k) : phi z (1 <<< y) k = (decide (y < k) && col z y) := by
  induction k with
  | zero => simp [phi]
  | succ k ih =>
    simp only [phi, ih]; rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : y = k
    · subst h; simp
    · by_cases h2 : y < k
      · simp [h, h2, show y < k + 1 by omega]
      · simp [h, h2, show ¬ y < k + 1 by omega]
theorem phi_bs (l : List Nat) (h : l.all (· < 16384) = true) : phi z (bs l) 16384 = ev z l := by
  induction l with
  | nil => exact phi_zero z _
  | cons y l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [bs, ev, phi_xor, phi_one, ih h.2, h.1, Bool.true_and]
theorem ok_ev {l n} (h : ok l n = true) : ev z l = phi z n 16384 := by
  simp only [ok, Bool.and_eq_true] at h
  rw [← phi_bs z l h.1, Nat.eq_of_beq_eq_true h.2]
def hv (q : Nat) : W := (z ((q / 2) % 256)).extractLsb' (32 * (q % 2)) 32
def ones (b : Bool) : W := if b then 0xffffffff#32 else 0#32
def val : E → W
  | .zero => 0#32
  | .var q => hv z q
  | .bc y => ones (col z (y % 16384))
  | .xor a b => val a ^^^ val b
  | .ror a n => (val a).rotateRight n
  | .msk a c => val a &&& BitVec.ofNat 32 c
  | .shl a => val a <<< 1
theorem ones_bit : ∀ b i, i < 32 → (ones b).getLsbD i = b := by decide
theorem sym_val (e : E) : ∀ i, i < 32 → phi z (sym e i) 16384 = (val z e).getLsbD i := by
  induction e with
  | zero => intro i _; simp [sym, val, phi_zero]
  | var q =>
    intro i hi
    have h1 : (32 * (q % 2) + i) * 256 + q / 2 % 256 < 16384 := by omega
    have h2 : ((32 * (q % 2) + i) * 256 + q / 2 % 256) % 256 = q / 2 % 256 := by omega
    have h3 : ((32 * (q % 2) + i) * 256 + q / 2 % 256) / 256 = 32 * (q % 2) + i := by omega
    simp only [sym, val, phi_one, h1, col, h2, h3, hv, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  | bc y => intro i hi; simp only [sym, val, phi_one, ones_bit _ i hi, show y % 16384 < 16384 by omega, decide_true, Bool.true_and]
  | xor a b iha ihb => intro i hi; simp only [sym, val, phi_xor, iha i hi, ihb i hi, BitVec.getLsbD_xor]
  | ror a n ih =>
    intro i hi; simp only [sym, val, BitVec.getLsbD_rotateRight]; rw [ih _ (by omega)]
    by_cases h : i < 32 - n % 32
    · simp [h, Nat.mod_eq_of_lt (show n % 32 + i < 32 by omega)]
    · simp only [h, hi, decide_true, decide_false, cond_false, Bool.true_and]; congr 1; omega
  | msk a c ih =>
    intro i hi; simp only [sym, val, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    cases c.testBit i <;> simp [phi_zero, ih i hi]
  | shl a ih =>
    intro i hi; simp only [sym, val, BitVec.getLsbD_shiftLeft]
    by_cases h : i = 0
    · simp [h, phi_zero]
    · simp only [h, if_false, ih (i-1) (by omega), hi, show ¬ i < 1 by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]
def Hold (r : R) : Prop := val z r.1 &&& val z r.2.1 = val z r.2.2
def RowOk (j i : Nat) : Prop := (ev z (row Dump.A j i) && ev z (row Dump.B j i)) = ev z (row Dump.C j i)
theorem okE_iff {q r} (h : okE q r = true) : (∀ i, i < 32 → RowOk z (q/2) (32*(q%2)+i)) ↔ Hold z r := by
  simp only [okE, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  unfold Hold RowOk; rw [BitVec.eq_of_getLsbD_eq_iff]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  obtain ⟨⟨a, b⟩, c⟩ := h i hi
  rw [ok_ev z a, ok_ev z b, ok_ev z c, sym_val z _ i hi, sym_val z _ i hi, sym_val z _ i hi, BitVec.getLsbD_and]
theorem okL_ev {l l'} (h : okL l l' = true) : ev z l = ev z l' := by
  simp only [okL, Bool.and_eq_true] at h; rw [ok_ev z h.1, phi_bs z _ h.2]

/-! trace semantics -/
def stepV (m s : List W) (t : St) : List W :=
  let s := s.set t.a (rd s t.a + rd s t.b + rd m t.x)
  let s := s.set t.d ((rd s t.d ^^^ rd s t.a).rotateRight t.r1)
  let s := s.set t.c (rd s t.c + rd s t.d)
  s.set t.b ((rd s t.b ^^^ rd s t.c).rotateRight t.r2)
def stepT (m s : List W) (t : St) : List W :=
  let s1 := s.set t.a (rd s t.a + rd s t.b + rd m t.x)
  let s2 := s1.set t.d ((rd s1 t.d ^^^ rd s1 t.a).rotateRight t.r1)
  [Word.maj (rd s t.a) (rd s t.b) (rd m t.x), rd s t.a + rd s t.b + rd m t.x, rd s2 t.c + rd s2 t.d]
def runT (m : List W) : List St → List W → List W
  | [], _ => []
  | t :: l, s => stepT m s t ++ runT m l (stepV m s t)
def allT : Nat → List W → List W → List W
  | 0, _, _ => []
  | n+1, s, m => runT m tab s ++ allT n (round s m) (permute m)
theorem g_eq (s m a b c d x y) : g s a b c d (rd m x) (rd m y) = stepV m (stepV m s ⟨a,b,c,d,x,16,12⟩) ⟨a,b,c,d,y,8,7⟩ := rfl
theorem round_eq (s m) : round s m = tab.foldl (stepV m) s := by
  simp only [round, g_eq, tab, List.foldl]
theorem val_rd (s i) : val z (rdE s i) = rd (s.map (val z)) i := by
  simp only [rdE, rd, List.getD_eq_getElem?_getD, List.getElem?_map]; cases s[i]? <;> rfl
def pv (q n : Nat) : List W := (List.range' q n).map fun q => val z (P q)
theorem pv_app (q n k) : pv z q (n+k) = pv z q n ++ pv z (q+n) k := by
  unfold pv; rw [← List.range'_append_1, List.map_append]
theorem hold_add (s y o) : Hold z (addR s y o) ↔ val z o = val z s + val z y := Word.add_iff _ _ _
theorem step_iff (q s m t) : (∀ r ∈ stepR q s m t, Hold z r) ↔ pv z q 3 = stepT (m.map (val z)) (s.map (val z)) t := by
  simp only [stepR, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, hold_add]
  simp only [Hold, val, Word.maj_iff, val_rd, List.map_set, pv, stepT, List.range', List.map, List.cons.injEq, and_true]
  refine and_congr_right fun h => ?_
  rw [h, Word.csa]
  refine and_congr_right fun h => ?_
  rw [h]
theorem step_st {q s m t} (h : pv z q 3 = stepT m (s.map (val z)) t) : (stepS q s t).map (val z) = stepV m (s.map (val z)) t := by
  simp only [pv, stepT, List.range', List.map, List.cons.injEq, and_true] at h
  simp only [stepS, stepV, val, val_rd, List.map_set, h.2.1, h.2.2]
theorem runT_len (m l s) : (runT m l s).length = 3 * l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons t l ih => simp [runT, stepT, ih]; omega
theorem pv_len (q n) : (pv z q n).length = n := by simp [pv]
theorem run_iff (m l) : ∀ q s, ((∀ r ∈ runR m l q s, Hold z r) ↔ pv z q (3 * l.length) = runT (m.map (val z)) l (s.map (val z))) ∧
    (pv z q (3 * l.length) = runT (m.map (val z)) l (s.map (val z)) → (runS l q s).map (val z) = l.foldl (stepV (m.map (val z))) (s.map (val z))) := by
  induction l with
  | nil => intro q s; simp [runR, runT, runS, pv]
  | cons t l ih =>
    intro q s
    have e : pv z q (3 * (t :: l).length) = runT (m.map (val z)) (t :: l) (s.map (val z)) ↔
        pv z q 3 = stepT (m.map (val z)) (s.map (val z)) t ∧ pv z (q+3) (3 * l.length) = runT (m.map (val z)) l ((stepS q s t).map (val z)) := by
      rw [show 3 * (t :: l).length = 3 + 3 * l.length by simp; omega, pv_app, runT]
      constructor
      · intro h; have := List.append_inj h (by rw [pv_len]; rfl); exact ⟨this.1, by rw [step_st z this.1]; exact this.2⟩
      · intro h; rw [h.1, h.2, step_st z h.1]
    rw [e]; refine ⟨?_, fun h => ?_⟩
    · rw [runR, List.forall_mem_append, step_iff, (ih _ _).1]
    · rw [runS, (ih _ _).2 h.2, step_st z h.1]; rfl
theorem perm_val (m) : (permE m).map (val z) = permute (m.map (val z)) := by
  simp only [permE, permute, List.map_map]; congr 1; funext i; exact val_rd z m i
theorem all_iff (n) : ∀ q s m, ((∀ r ∈ allR n q s m, Hold z r) ↔ pv z q (48 * n) = allT n (s.map (val z)) (m.map (val z))) ∧
    (pv z q (48 * n) = allT n (s.map (val z)) (m.map (val z)) → (allS n q s).map (val z) = rounds n (s.map (val z)) (m.map (val z))) := by
  induction n with
  | zero => intro q s m; simp [allR, allT, allS, pv, rounds]
  | succ n ih =>
    intro q s m
    have r := run_iff z m tab q s
    rw [show 3 * tab.length = 48 from rfl, ← round_eq] at r
    have e : pv z q (48 * (n+1)) = allT (n+1) (s.map (val z)) (m.map (val z)) ↔
        pv z q 48 = runT (m.map (val z)) tab (s.map (val z)) ∧ pv z (q+48) (48 * n) = allT n ((runS tab q s).map (val z)) ((permE m).map (val z)) := by
      rw [show 48 * (n+1) = 48 + 48 * n by omega, pv_app, allT, perm_val]
      constructor
      · intro h; have := List.append_inj h (by rw [pv_len, runT_len]; rfl); exact ⟨this.1, by rw [r.2 this.1]; exact this.2⟩
      · intro h; rw [h.1, h.2, r.2 h.1]
    rw [e]; refine ⟨?_, fun h => ?_⟩
    · rw [allR, List.forall_mem_append, r.1, (ih _ _ _).1]
    · rw [allS, (ih _ _ _).2 h.2, r.2 h.1, perm_val]; rfl
end GeneratorSemantics
