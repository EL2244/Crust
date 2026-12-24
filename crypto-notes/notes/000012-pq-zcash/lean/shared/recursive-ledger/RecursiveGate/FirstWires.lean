import LedgerRules.SpanWideBlocks
/-! FIRST, the wires: in a block that meets its rows each wire of the compression is a fixed XOR of the block's bits, and the inputs fix every stored word. -/
set_option maxRecDepth 20000
set_option linter.deprecated false
namespace RecursiveGate.FirstWires
open Bits GeneratorSemantics BlakeCompression LedgerRules.BackendDecider LedgerRules.BackendDecider.CarryBlocks
/-- what one half of G shows, from message and state -/
abbrev Em := List W → List W → St → List W
def runX (ω : Em) (m : List W) : List St → List W → List W
  | [], _ => []
  | t :: l, s => ω m s t ++ runX ω m l (stepV m s t)
def allX (ω : Em) : Nat → List W → List W → List W
  | 0, _, _ => []
  | n + 1, s, m => runX ω m tab s ++ allX ω n (round s m) (permute m)
/-- the carries out of x + y -/
def cout (x y : W) : W := let c := x ^^^ y ^^^ (x + y); ((x ^^^ c) &&& (y ^^^ c)) ^^^ c
/-- narrow: majority, both sums, the state; wide: a + b, the three carry words, the state -/
def ωN : Em := fun m s t => stepT m s t ++ stepV m s t
def ωW : Em := fun m s t => let a := rd s t.a; let b := rd s t.b; let u := s.set t.a (a + b + rd m t.x); let u := u.set t.d ((rd u t.d ^^^ rd u t.a).rotateRight t.r1)
  [a + b, cout a b, cout (a + b) (rd m t.x), cout (rd u t.c) (rd u t.d)] ++ stepV m s t
/-- The wires of the call on words 166..179 -/
def trace (w : Bool) (z : Nat → BitVec 64) : List W := allX (if w then ωW else ωN) 7 (halves z 352 8 ++ (Block.iv z).take 4 ++ [half z 332, half z 333, half z 334 &&& 0xff#32, half z 335 &&& 0xff#32]) (halves z 336 16)
def scN : List St → Nat → List E → List E
  | [], _, _ => []
  | t :: l, q, s => ([P q, P (q + 1), P (q + 2)] ++ stepS q s t) ++ scN l (q + 3) (stepS q s t)
def alN : Nat → Nat → List E → List E
  | 0, _, _ => []
  | n + 1, q, s => scN tab q s ++ alN n (q + 48) (runS tab q s)
def em (r : Nat) (m : List M) (x : List M × List Rw) (u : St × Nat) : List M := let h := 2 * r + u.2 / 8; let c := u.2 / 2 % 4; let j := 3 * (u.2 % 2)
  [(sm h j c (x.1.getD u.1.a []) (x.1.getD u.1.b [])).1, ofE (cy h j c), ofE (cy h (j + 1) c), ofE (cy h (j + 2) c)] ++ (step r m x u).1
def scW (r : Nat) (m : List M) : List (St × Nat) → List M × List Rw → List M
  | [], _ => []
  | u :: l, x => em r m x u ++ scW r m l (step r m x u)
def alW : Nat → Nat → List M → List M × List Rw → List M
  | 0, _, _, _ => []
  | n + 1, r, m, x => scW r m tab.zipIdx x ++ alW n (r + 1) (wordOrder.map (m.getD · [])) (tab.zipIdx.foldl (step r m) x)
/-- The forms: for each wire 32 column sets, the same for every block -/
def forms (w : Bool) : List M := if w then alW 7 0 (m0.map ofE) (s0.map ofE, []) else (alN 7 0 s0).map ofE
/-- wires are the forms' values; words 184..187 are the output -/
def Wired (w : Bool) (z : Nat → BitVec 64) : Prop := trace w z = (forms w).map (vl z) ∧ Block.HashRel z
variable {z z' : Nat → BitVec 64} {k : ByteArray}
/-- a form is XOR-linear in the block -/
theorem vl_lin (a) : vl (fun j => z j ^^^ z' j) a = vl z a ^^^ vl z' a := BitVec.eq_of_getLsbD_eq fun i h => by
  rw [BitVec.getLsbD_xor, vl_bit _ h, vl_bit _ h, vl_bit _ h]; generalize 16384 = n
  induction n with
  | zero => rfl
  | succ n ih => simp only [phi, ih, col, BitVec.getLsbD_xor]; generalize (a.getD i 0).testBit n = b; cases b <;> simp [Bool.xor_assoc, Bool.xor_left_comm]
attribute [local irreducible] phi vl
theorem init : s0.map (val z) = halves z 352 8 ++ (Block.iv z).take 4 ++ [half z 332, half z 333, half z 334 &&& 0xff#32, half z 335 &&& 0xff#32] := Block.s0_val z
theorem scN_ok (m) : ∀ l q s, (∀ r ∈ runR m l q s, Hold z r) → (scN l q s).map (val z) = runX ωN (m.map (val z)) l (s.map (val z))
  | [], _, _, _ => rfl
  | t :: l, q, s, h => by
    rw [runR, List.forall_mem_append, step_iff] at h
    rw [scN, runX, List.map_append, List.map_append, scN_ok m l _ _ h.2, step_st z h.1, ωN, ← h.1]; rfl
theorem alN_ok : ∀ n q s m, (∀ r ∈ allR n q s m, Hold z r) → (alN n q s).map (val z) = allX ωN n (s.map (val z)) (m.map (val z))
  | 0, _, _, _, _ => rfl
  | n + 1, q, s, m, h => by
    rw [allR, List.forall_mem_append] at h; have r := run_iff z m tab q s
    rw [alN, allX, List.map_append, scN_ok m _ _ _ h.1, alN_ok n _ _ _ h.2, r.2 (r.1.1 h.1), perm_val, GeneratorSemantics.round_eq]
theorem sm_cy {h j c x y} (u : Hd z (sm h j c x y).2) : vl z (ofE (cy h j c)) = cout (vl z x) (vl z y) := by
  simp only [Hd, sm, vl_xr, vl_E] at u ⊢; rw [val, val] at u; generalize val z (cy h j c) = o, vl z x = x, vl z y = y at u ⊢
  have e : x ^^^ y ^^^ (x + y) = o <<< 1 := by rw [← carry u, BitVec.xor_assoc x _ y, BitVec.xor_comm (o <<< 1) y, ← BitVec.xor_assoc x y, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [cout, e, u, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
theorem stV_eq : stV = stepV := rfl
attribute [local irreducible] sm ror xr ofE
theorem em_ok {r m x u} (h : ∀ y ∈ (step r m x u).2, Hd z y) : (em r m x u).map (vl z) = ωW (m.map (vl z)) (x.1.map (vl z)) u.1 := by
  have b := (step_ok h).2; simp only [step, List.forall_mem_cons] at h
  simp only [em, ωW, List.map_append, b, stV_eq, List.map, sm_cy h.1, sm_cy h.2.1, sm_cy h.2.2.1, List.map_set, vl_ror, vl_xr, sm_ok h.1, sm_ok h.2.1, vl_rd]
attribute [local irreducible] step
theorem scW_ok {r m} : ∀ (l : List (St × Nat)) x, (∀ y ∈ (l.foldl (step r m) x).2, Hd z y) → (scW r m l x).map (vl z) = runX ωW (m.map (vl z)) (l.map (·.1)) (x.1.map (vl z))
  | [], _, _ => rfl
  | _ :: l, _, h => by have a := (fold_ok l _ h).1; rw [scW, List.map_append, em_ok a, scW_ok l _ h, (step_ok a).2, stV_eq]; rfl
theorem alW_ok : ∀ n r m x, (∀ y ∈ (run n r m x).2, Hd z y) → (alW n r m x).map (vl z) = allX ωW n (x.1.map (vl z)) (m.map (vl z))
  | 0, _, _, _, _ => rfl
  | n + 1, _, m, _, h => by
    have a := (run_ok n _ _ _ h).1
    rw [alW, allX, List.map_append, scW_ok _ _ a, alW_ok n _ _ _ h, (fold_ok _ _ a).2, List.zipIdx_map_fst, List.map_map, show vl z ∘ (m.getD · []) = BlakeCompression.rd (m.map (vl z)) from funext (vl_rd m), CarryBlocks.round_eq]; rfl
attribute [local irreducible] Dump.A Dump.B Dump.C UpperBlocks.A UpperBlocks.B UpperBlocks.C kl row ko ok CarryBlocks.run alW alN allX
theorem narrow (e : blkEq k = true) (h : SatK k z) : Wired false z := by
  have s : Block.Sat z := fun j a i b => by
    simp only [blkEq, eq1, Bool.and_eq_true, List.all_eq_true, List.mem_range] at e
    have x := e.1.1 j a i b; have y := e.1.2 j a i b; have u := e.2 j a i b
    split_ifs at x y u <;> simp only [decide_eq_true_eq] at x y u
    · rw [x.1, y.1, u.1]; rfl
    · rw [← x, ← y, ← u]; exact h _ (by omega)
  have s := (Block.sat_iff z).1 s
  refine ⟨?_, s.2.1⟩
  rw [trace, forms, if_neg nofun, if_neg nofun, List.map_map, show vl z ∘ ofE = val z from funext vl_E, alN_ok 7 0 s0 m0 ((all_iff z 7 0 s0 m0).1.2 s.1), init, Block.m0_val]
theorem wide (e : wideEq k = true) (s : SatW k z) : Wired true z := by
  refine ⟨?_, (wide_wb e s).1⟩
  simp only [wideEq, par, Task.spawn, List.map_toArray, List.all_toArray, List.all_map, List.all_eq_true, Function.comp, id] at e
  rw [trace, forms, if_pos rfl, if_pos rfl, alW_ok _ _ _ _ fun y m => okR_hd s (e y (List.mem_append_left _ m)), List.map_map, List.map_map, show vl z ∘ ofE = val z from funext vl_E, init, Block.m0_val]
theorem scN_mem : ∀ l q s, ∀ i < 3 * l.length, P (q + i) ∈ scN l q s
  | t :: l, q, s, i, h => by
    rw [scN]; by_cases c : i < 3
    · refine List.mem_append_left _ (List.mem_append_left _ ?_); match i, c with | 0, _ | 1, _ | 2, _ => simp
    · have := scN_mem l (q + 3) (stepS q s t) (i - 3) (by simp at h; omega); rw [show q + 3 + (i - 3) = q + i by omega] at this; exact List.mem_append_right _ this
theorem alN_mem : ∀ n q s, ∀ i < 48 * n, P (q + i) ∈ alN n q s
  | n + 1, q, s, i, h => by
    rw [alN]; by_cases c : i < 48; exact List.mem_append_left _ (scN_mem _ _ _ _ c)
    have := alN_mem n (q + 48) (runS tab q s) (i - 48) (by omega); rw [show q + 48 + (i - 48) = q + i by omega] at this; exact List.mem_append_right _ this
theorem scW_mem {r m u d} (c : d < 3) : ∀ l x, u ∈ l → ofE (cy (2 * r + u.2 / 8) (3 * (u.2 % 2) + d) (u.2 / 2 % 4)) ∈ scW r m l x
  | _ :: l, _, h => by
    rw [scW]; rcases List.mem_cons.1 h with rfl | h
    · refine List.mem_append_left _ (List.mem_append_left _ ?_); match d, c with | 0, _ | 1, _ | 2, _ => simp
    · exact List.mem_append_right _ (scW_mem c l _ h)
theorem alW_mem {u d} (c : d < 3) (h : u ∈ tab.zipIdx) : ∀ n r m x, ∀ i < n, ofE (cy (2 * (r + i) + u.2 / 8) (3 * (u.2 % 2) + d) (u.2 / 2 % 4)) ∈ alW n r m x
  | n + 1, r, m, x, 0, _ => by rw [alW]; exact List.mem_append_left _ (scW_mem c _ _ h)
  | n + 1, r, m, x, i + 1, l => by rw [alW, show r + (i + 1) = r + 1 + i by omega]; exact List.mem_append_right _ (alW_mem c h n _ _ _ i (by omega))
/-- each stored half is a wire -/
theorem stored {w q} (h : q < 332 ∨ w = true ∧ 376 ≤ q ∧ q < 380) : ofE (.var q) ∈ forms w := by
  unfold forms; split
  · have : ∀ q < 380, q < 332 ∨ 376 ≤ q → ∃ r < 7, ∃ u ∈ tab.zipIdx, ∃ d < 3, 4 * (if 6 * (2 * (0 + r) + u.2 / 8) + (3 * (u.2 % 2) + d) = 83 then 94 else 6 * (2 * (0 + r) + u.2 / 8) + (3 * (u.2 % 2) + d)) + u.2 / 2 % 4 = q := by decide +kernel
    obtain ⟨r, a, u, b, d, c, rfl⟩ := this q (by omega) (by omega); exact alW_mem c b _ _ _ _ r a
  · have l : q < 332 := h.resolve_right fun x => ‹¬ _› x.1
    have := alN_mem 7 0 s0 (q + (q - 312) / 5) (by omega)
    rw [show P (0 + (q + (q - 312) / 5)) = .var q by unfold P; split; congr 1; omega; rw [if_neg (by omega)]; congr 1; omega] at this
    exact List.mem_map_of_mem this
/-- The inputs fix the block: stored words and outputs -/
theorem fixed {w} (a : Wired w z) (b : Wired w z') (e : ∀ j, 166 ≤ j → j < 180 → z j = z' j) (j) (h : j < 166 ∨ 184 ≤ j ∧ j < 188 + 2 * w.toNat) : z j = z' j := by
  have f : ∀ q n, 332 ≤ q → q + n ≤ 360 → halves z q n = halves z' q n := fun q n _ _ => List.map_congr_left fun i m => by rw [List.mem_range'_1] at m; rw [half, half, e _ (by omega) (by omega)]
  have g : ∀ q, 332 ≤ q → q < 360 → half z q = half z' q := fun q _ _ => by rw [half, half, e _ (by omega) (by omega)]
  have i : Block.iv z = Block.iv z' := by unfold Block.iv Block.oneBit; rw [e 167 (by omega) (by omega)]
  refine of_halves fun p l => ?_
  suffices half z (2 * j + p) = half z' (2 * j + p) by rwa [half, half, show (2 * j + p) / 2 = j by omega, show (2 * j + p) % 2 = p by omega] at this
  by_cases c : 184 ≤ j ∧ j < 188
  · have := a.2.trans (Eq.trans (by rw [i, f, f, g, g, e] <;> omega) b.2.symm); exact List.map_inj_left.1 this _ (List.mem_range'_1.2 (by omega))
  · have := List.map_inj_left.1 (a.1.symm.trans (Eq.trans (by unfold trace; rw [i, f, f 336, g, g 333, g 334, g 335] <;> omega) b.1)) _ (stored (q := 2 * j + p) (by cases w <;> simp at h ⊢ <;> omega))
    rwa [vl_E, vl_E, val, val, Block.hv_half _ _ (by cases w <;> simp at h <;> omega), Block.hv_half _ _ (by cases w <;> simp at h <;> omega)] at this
#print axioms narrow
#print axioms wide
#print axioms fixed
#print axioms vl_lin
end RecursiveGate.FirstWires
