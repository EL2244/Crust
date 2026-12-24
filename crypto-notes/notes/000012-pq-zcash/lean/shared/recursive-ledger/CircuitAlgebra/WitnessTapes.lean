import CircuitAlgebra.RowAlgebra
import BlakeMatrices.Block
set_option linter.unusedSimpArgs false
namespace RowChecker
open TowerField
def blk (w : Nat → K) (b : Nat) : Nat → K := fun j => w (256 * b + j)
/-- the constant word is 1, blocks zb..cap-1 satisfy the given bit matrices, the glue rows hold -/
def Valid (o zb cap : Nat) (g : Glue) (w : Nat → K) : Prop := w o = 1#64 ∧ (∀ b, zb ≤ b → b < cap → Block.Sat (blk w b)) ∧ g.Sat w
/-! The tapes, read off the witness: an explicit function of w, the program and the column log. -/
def freeW (w : Nat → K) (b : Nat) : List (Option Reg) → Nat → List K
  | [], _ => []
  | some _ :: l, u => freeW w b l (u + 1)
  | none :: l, u => w (256 * b + inW u) :: freeW w b l (u + 1)
/-- the input words of block b outside slot pos -/
def unplace (w : Nat → K) (b pos : Nat) : List K :=
  let W := (List.range' 0 12).map fun u => w (256 * b + inW u); W.take (4 * pos) ++ W.drop (4 * pos + 4)
def rdW (w : Nat → K) (v : Reg → T) (c : Nat → Nat) : Instr → List K
  | .inp _ => [w (c 0)]
  | .hash _ ins => freeW w (c 0 / 256) ins 0
  | .nodeZero _ _ _ _ _ b0 b1 b2 _ _ up => let d := digits (isOne v b0) (isOne v b1) (isOne v b2); unplace w (c 0 / 256) (if up then d.1 else d.2)
  | .nodePub _ _ _ _ _ d => (unplace w (c 0 / 256) ((isOne v d).toNat + 1)).drop 4
  | _ => []
def tapes (w : Nat → K) (o zb cap : Nat) (R : Array Row) (cols : Array Nat) (find : Row → Nat) : List Instr → Sy → List K × List K × List K
  | [], _ => ([], [], [])
  | i :: l, σ => let v := fun r => lcv w (σ.lcs.getD r []); let r := rdW w v (fun j => cols.getD (σ.off + j) 0) i; let n := need v i
      let t := tapes w o zb cap R cols find l (stepS o zb cap R cols find σ i)
      (r.take n.1 ++ t.1, (r.drop n.1).take n.2.1 ++ t.2.1, (r.drop n.1).drop n.2.1 ++ t.2.2)
/-- native start state: registers E, tapes t -/
def St.of (E : Array T) (t : List K × List K × List K) : St := ⟨E, true, t.1, t.2.1, t.2.2⟩
theorem kT_inj {a b} (h : kT a = kT b) : a = b := congrArg T.c0 h
theorem kT_mul (a b) : fmul (kT a) (kT b) = kT (kmul a b) := by simp [kT, fmul]
theorem kT_add (a b) : fadd (kT a) (kT b) = kT (a ^^^ b) := by simp [kT, fadd]
theorem join (a : K) : a.extractLsb' 32 32 ++ a.extractLsb' 0 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_append]; split
  · next h => simp [h]
  · rw [BitVec.getLsbD_extractLsb', show 32 + (i - 32) = i by omega]; simp; omega
def okc (c : K) : Bool := c.getLsbD 56 && c.extractLsb' 0 32 &&& 0xff#32 == 64#32 && c.extractLsb' 32 32 &&& 0xff#32 == 27#32
theorem blkH {w b} (c : K) (h : Block.Sat (blk w b)) (e : w (256*b+167) = c) (hc : okc c = true) :
    (H (w (256*b+166)) ((List.range' 0 12).map fun u => w (256 * b + inW u))).map kT = (outs b).map (lcv w) ∧
    ∀ u, u < 12 → c.getLsbD (57 + u / 2) = true → w (256 * b + inW u) = w (256*b + (180 + u % 4)) := by
  simp only [okc, Bool.and_eq_true, beq_iff_eq] at hc
  subst e
  have a : flat [w (256*b+184), w (256*b+185), w (256*b+186), w (256*b+187)] = BlakeCompression.compress (flat (((List.range' 0 12).map fun u => w (256 * b + inW u)).take 4))
    (flat (((List.range' 0 12).map fun u => w (256 * b + inW u)).drop 4)) (w (256*b+166)) ((w (256*b+167)).extractLsb' 0 32 &&& 0xff#32) ((w (256*b+167)).extractLsb' 32 32 &&& 0xff#32) := Block.hash_sound _ h hc.1.1
  rw [hc.1.2, hc.2] at a
  refine ⟨?_, fun u hu x => (Block.sel_sound _ h u hu x).symm⟩
  unfold H; rw [← a]; simp [flat, unflat, join, outs, lcv_var, -BitVec.extractLsb'_zero]
variable {w : Nat → K} {L : Reg → Lc}
theorem lin_ok {o} (h1 : w o = 1#64) (ts k) : lcv w (linL o L ts k) = linV (fun r => lcv w (L r)) ts k := by
  induction ts with
  | nil => simp [linL, linV, lcv_cons, h1, ← one.eq_1]
  | cons t ts ih => rw [linL, linV, lcv_append, lcv_scale, ih]
theorem dot_ok (ps : List (Reg × Reg)) : dotv w (ps.map fun p => (L p.1, L p.2)) = dotV (fun r => lcv w (L r)) ps := by
  induction ps with
  | nil => rfl
  | cons p l ih => rw [List.map_cons, dotv, dotV, ih]
theorem fill_ok (b) (ins : List (Option Reg)) : ∀ u, (∀ r ∈ wires L b ins u, r.Holds w) →
    ∃ p : List K, p = freeW w b ins u ∧ p.length = ins.count none ∧ fill (fun r => lcv w (L r)) ins p = (List.range' u ins.length).map fun u => w (256 * b + inW u) := by
  induction ins with
  | nil => intro u _; exact ⟨[], rfl, rfl, rfl⟩
  | cons i l ih =>
    intro u h; cases i with
    | none => obtain ⟨p, z, a, e⟩ := ih _ h; exact ⟨w (256 * b + inW u) :: p, by rw [z]; rfl, by simp [a], by simp [fill, e, List.range'_succ]⟩
    | some r =>
      simp only [wires, List.forall_mem_cons, holds_eq, lcv_var] at h
      obtain ⟨p, z, a, e⟩ := ih _ h.2; exact ⟨p, z, by simp [a], by simp [fill, e, List.range'_succ, ← h.1, kT]⟩
theorem bool_var {c} (h : (boolR (var c)).Holds w) : w c = 0#64 ∨ w c = 1#64 := by
  rw [boolR, holds_mul, lcv_var] at h; exact (idem h).imp kT_inj kT_inj
theorem bits_ok (f : Nat → Nat) (n) : ∀ lo, lo + n ≤ 64 → (∀ j ∈ List.range' lo n, w (f j) = 0#64 ∨ w (f j) = 1#64) → ∀ i,
    (lcv w ((List.range' lo n).map fun j => (f j, kT (BitVec.twoPow 64 j)))).c0.getLsbD i = (decide (lo ≤ i ∧ i < lo + n) && decide (w (f i) = 1#64)) := by
  induction n with
  | zero => intro lo _ _ i; simp [T.zero]
  | succ n ih =>
    intro lo hl h i
    rw [List.range'_succ] at h ⊢; rw [List.forall_mem_cons] at h
    rw [List.map_cons, lcv_cons, kT_mul]
    show (_ ^^^ _ : K).getLsbD i = _
    rw [BitVec.getLsbD_xor, ih _ (by omega) h.2]
    by_cases e : lo = i
    · subst e; rcases h.1 with z | z <;> simp [kT, z] <;> omega
    · have : (lo + 1 ≤ i ∧ i < lo + 1 + n) ↔ (lo ≤ i ∧ i < lo + (n + 1)) := by omega
      rcases h.1 with z | z <;> simp only [kT, z, kmul_zero, kmul_one, BitVec.getLsbD_twoPow, this] <;> simp [e]
theorem less_ok {z : Nat → K} (h : Block.AluRel z) (y : K) (e : z 189 = BitVec.allOnes 64 ^^^ y) (b : z 191 ^^^ 2#64 = 0#64 ∨ z 191 ^^^ 2#64 = 1#64) :
    bitK (decide ((z 188).toNat < y.toNat)) = z 191 ^^^ 3#64 := by
  have c := h.2.1
  have s : ∀ k, z 191 ^^^ 2#64 = k → z 191 = k ^^^ 2#64 := fun k x => by rw [← x, BitVec.xor_assoc]; simp
  rw [e, BitVec.allOnes_xor, BitVec.toNat_not, Block.cin] at c
  have := y.isLt
  rcases b with b | b <;> rw [s _ b] at c ⊢ <;> simp at c
  · rw [decide_eq_true (by omega)]; decide
  · rw [decide_eq_false (by omega)]; decide
theorem node_ok {b} (pos : Nat) (hp : pos < 3) (h : Block.Sat (blk w b)) (e : w (256*b+167) = [0x700001b00000040#64, 0x1900001b00000040#64, 0x6100001b00000040#64].getD pos 0) :
    ∃ r : List K, r = unplace w b pos ∧ r.length = 8 ∧ (0 < pos → r.take 4 = [w (256*b+176), w (256*b+177), w (256*b+178), w (256*b+179)]) ∧
      place pos [w (256*b+180), w (256*b+181), w (256*b+182), w (256*b+183)] r = ((List.range' 0 12).map fun u => w (256 * b + inW u)) ∧
      (H (w (256*b+166)) (place pos [w (256*b+180), w (256*b+181), w (256*b+182), w (256*b+183)] r)).map kT = (outs b).map (lcv w) := by
  let W := fun u => w (256 * b + inW u)
  obtain rfl | rfl | rfl : pos = 0 ∨ pos = 1 ∨ pos = 2 := by omega
  all_goals obtain ⟨a, s⟩ := blkH _ h e (by decide); simp only [List.range', List.map_cons, List.map_nil, Nat.reduceAdd] at a ⊢
  · rw [s 0 (by omega) (by decide), s 1 (by omega) (by decide), s 2 (by omega) (by decide), s 3 (by omega) (by decide)] at a ⊢
    exact ⟨[W 4, W 5, W 6, W 7, W 8, W 9, W 10, W 11], rfl, rfl, fun x => absurd x (by omega), rfl, a⟩
  · rw [s 4 (by omega) (by decide), s 5 (by omega) (by decide), s 6 (by omega) (by decide), s 7 (by omega) (by decide)] at a ⊢
    exact ⟨[W 0, W 1, W 2, W 3, W 8, W 9, W 10, W 11], rfl, rfl, fun _ => rfl, rfl, a⟩
  · rw [s 8 (by omega) (by decide), s 9 (by omega) (by decide), s 10 (by omega) (by decide), s 11 (by omega) (by decide)] at a ⊢
    exact ⟨[W 0, W 1, W 2, W 3, W 4, W 5, W 6, W 7], rfl, rfl, fun _ => rfl, rfl, a⟩
theorem ctl3 (x0 x1 x2 : T) (h0 : x0 = T.zero ∨ x0 = one) (h1 : x1 = T.zero ∨ x1 = one) (h2 : x2 = T.zero ∨ x2 = one) (up : Bool) :
    let p := fmul x2 x1; let q := fmul x0 (fadd x2 p); let d := digits (x0 = one) (x1 = one) (x2 = one); let pos := if up then d.1 else d.2
    pos < 3 ∧ fadd (fmul (kT 0x700001b00000040#64) (kT 1#64)) (fadd (fmul (kT 0x1e00000000000000#64) (if up then fadd x1 (fadd p q) else fadd x0 q)) (fmul (kT 0x6600000000000000#64) (if up then p else fadd x2 p)))
      = kT ([0x700001b00000040#64, 0x1900001b00000040#64, 0x6100001b00000040#64].getD pos 0) := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> cases up <;> decide +kernel
theorem ctl2 (x : T) (h : x = T.zero ∨ x = one) : fadd (fmul (kT 0x1900001b00000040#64) (kT 1#64)) (fmul (kT 0x7800000000000000#64) x)
      = kT ([0x700001b00000040#64, 0x1900001b00000040#64, 0x6100001b00000040#64].getD ((decide (x = one)).toNat + 1) 0) := by
  rcases h with rfl | rfl <;> decide +kernel
end RowChecker
