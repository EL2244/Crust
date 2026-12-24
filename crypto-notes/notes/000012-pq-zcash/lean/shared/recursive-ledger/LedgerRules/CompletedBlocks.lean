import LedgerRules.CompletenessTest
import LedgerRules.OpcodeSound
/-! Blocks completed from their input words; the block of one op. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits
open TowerField RowChecker Leaf
theorem kgo_eq (n) : ∀ s r, iK (kgo n s r) * iK s ^ 2 = iK r * iK s ^ 2 ^ (n + 1) := by
  induction n with
  | zero => intro s r; simp [kgo]
  | succ n ih =>
    intro s r
    have := ih (kmul s s) (kmul r (kmul s s))
    simp only [iK_mul] at this
    by_cases h : iK s = 0
    · simp [h]
    · apply mul_right_cancel₀ (pow_ne_zero 2 h)
      rw [kgo, pow_succ' 2 (n+1), pow_mul]
      linear_combination (exp := 1) this + (iK r * iK s ^ 2) * (congrArg (· ^ 2 ^ (n+1)) (sq (iK s)).symm)
theorem kinv_ok {a : K} (h : a ≠ 0) : kmul a (kinv a) = 1#64 := by
  unfold kinv; split; · subst a; exact kmul_one _
  have n : iK a ≠ 0 := fun e => h ((iK_eq_zero a).1 e)
  have := kgo_eq 63 a 1#64
  rw [K_frob, iK_one] at this
  apply iK_inj; rw [iK_mul, iK_one]; apply mul_right_cancel₀ n; exact (by ring : _ = iK (kgo 63 a 1) * iK a ^ 2).trans this
/-- the output of a block that is switched off: any function -/
abbrev Off := K → Dg → Dg → Dg → Dg
def graph (c : Cf) : Calls := fun t lf k p q lo hi => c t lf k p q = (lo, hi)
variable (c : Cf) (off : Off)
def yOf (z : Nat → K) := c (z 166) (z 167 &&& 0xff000000ff) (d4 z 176) (d4 z 168) (d4 z 172)
def oOf (z : Nat → K) := off (z 166) (d4 z 176) (d4 z 168) (d4 z 172)
def cw (a b : Bool) : K := (if a then 2 else 0) ^^^ bitK b
/-- out, the upper half, C, CO, AND from the other words -/
def fin (z : Nat → K) (j : Nat) : K :=
  if 184 ≤ j ∧ j < 188 then (if (z 167).getLsbD 56 then (yOf c z).1 else oOf off z).l.getD (j - 184) 0
  else if (180 ≤ j ∧ j < 184) ∧ (z 167).getLsbD 63 then (yOf c z).2.l.getD (j - 180) 0
  else if j = 190 then z 188 ^^^ z 189 ^^^ (z 188 + z 189 + (BitVec.ofBool (Block.cin z)).setWidth 64)
  else if j = 191 then cw (Block.cin z) ((z 188).toNat + (z 189).toNat + (Block.cin z).toNat ≥ 2 ^ 64)
  else if j = 192 then z 188 &&& z 189 else z j
/-- a true call or an idle block, selectors, adder -/
def Good (z : Nat → K) : Prop := BK (graph c) z ∧ ((z 167).getLsbD 56 = false → z 167 = 0 ∧ d4 z 184 = oOf off z)
variable {c off} {z z' : Nat → K}
theorem fin_in {j} (h : j < 180 ∨ j = 188 ∨ j = 189 ∨ 192 < j) : fin c off z j = z j := by
  unfold fin; rw [if_neg (by omega), if_neg (fun x => by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem fin_cur {j} (b : (z 167).getLsbD 63 = false) (h : j < 184) : fin c off z j = z j := by
  unfold fin; rw [if_neg (by omega), if_neg (fun x => by rw [b] at x; cases x.2), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem y_congr (h : ∀ j, 166 ≤ j → j < 180 → z j = z' j) : yOf c z = yOf c z' ∧ oOf off z = oOf off z' := by
  simp (disch := omega) only [yOf, oOf, d4, h, and_self]
theorem cw_bits (a b) : (cw a b).getLsbD 1 = a ∧ (cw a b).getLsbD 0 = b ∧ (∀ i < 64, 2 ≤ i → (cw a b).getLsbD i = false) ∧ Bit (cw a b ^^^ kmul (bitK a) 2) := by
  unfold Bit; cases a <;> cases b <;> decide +kernel
theorem fin_cin : Block.cin (fin c off z) = Block.cin z := (cw_bits _ _).1
theorem fin_good (on : z 167 = 0 ∨ (z 167).getLsbD 56 = true) (s : Block.SelRel (fin c off z)) : Good c off (fin c off z) := by
  have y := y_congr (c := c) (off := off) (z := fin c off z) (z' := z) fun j _ l => fin_in (.inl l)
  have o : d4 (fin c off z) 184 = if (z 167).getLsbD 56 then (yOf c z).1 else oOf off z := rfl
  have e : fin c off z 167 = z 167 := rfl
  refine ⟨⟨fun b => ⟨(yOf c z).2, y.1.trans (by rw [o, if_pos (e ▸ b)]), fun x => ?_⟩, s, ?_⟩, fun b => ⟨on.resolve_right (by rw [← e, b]; nofun), by rw [o, y.2, if_neg (by rw [← e, b]; nofun)]⟩⟩
  · rw [e] at x; simp [d4, fin, x, D.l, -BitVec.getLsbD_eq_getElem]
  · unfold Block.AluRel; rw [fin_cin]
    refine ⟨?_, (cw_bits _ _).2.1, fun i l => ?_, rfl⟩
    · show z 188 ^^^ z 189 ^^^ (z 188 ^^^ z 189 ^^^ _) = _
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]; rfl
    · by_cases k : i < 64; exacts [(cw_bits _ _).2.2.1 i k l, BitVec.getLsbD_of_ge _ _ (by omega)]
theorem fin_h (h : ∀ j, 166 ≤ j → j < 180 → z j = fin c off z' j) {j} (l : j < 188) (e : z j = fin c off z' j) : fin c off z j = z j := by
  have y := y_congr (c := c) (off := off) (z := z) (z' := z') fun j a b => (h j a b).trans (fin_in (.inl b))
  have f : z 167 = z' 167 := h 167 (by omega) (by omega)
  unfold fin at e ⊢; rw [y.1, y.2, f]
  split; · next a => rw [e, if_pos a]
  split; · next a b => rw [e, if_neg a, if_pos b]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem fin_a (h : ∀ j, 188 ≤ j → j < 193 → z j = fin c off z' j) {j} (a : 188 ≤ j) (l : j < 193) : fin c off z j = z j := by
  have x : z 188 = z' 188 := h 188 (by omega) (by omega)
  have y : z 189 = z' 189 := h 189 (by omega) (by omega)
  have i : Block.cin z = Block.cin z' := (congrArg (·.getLsbD 1) (h 191 (by omega) (by omega))).trans fin_cin
  rw [h j a l]; interval_cases j; exact x; exact y
  all_goals simp only [fin, x, y, i]; rfl
theorem sel_clear (h : ∀ i < 7, (z 167).getLsbD (57 + i) = false) : Block.SelRel (fin c off z) := fun u l b => by
  rw [show fin c off z 167 = z 167 from rfl, h _ (by omega)] at b; cases b
/-- the input words of the block of an op with arguments x -/
def inp (ρ : Env) (o : Opc) (x : List K) (j : Nat) : K := let g := (x.getD · 0)
  if j < 166 then (if o = .isz ∧ j = 101 then kinv (g 0) else (sem ρ o x).getD (j - 100) 0) else match o with
  | .call n fl hi => if j = 167 then .ofNat 64 (n % 256 + fl % 256 * 2 ^ 32 + (1 + 128 * hi.toNat) * 2 ^ 56) else if j = 166 then g 0 else if 176 ≤ j then g (j - 175) else g (j - 163)
  | .node fl => if j = 167 then .ofNat 64 (64 + fl % 256 * 2 ^ 32 + 0x19 * 2 ^ 56) ^^^ kmul (bitK (g 5 = 1)) 0x7800000000000000 else if j = 166 then g 0 else if 180 ≤ j then g (j - 174) else if 176 ≤ j then g (j - 175)
      else if g 5 = 1 then (if 172 ≤ j then g (j - 166) else g (j - 158)) else g (j - 162)
  | .tri fl => if j = 167 then .ofNat 64 (64 + fl % 256 * 2 ^ 32 + 7 * 2 ^ 56) ^^^ (kmul (bitK (g 13 = 1 ∧ g 14 ≠ 1)) e1 ^^^ kmul (bitK (g 14 = 1)) e2)
      else if j = 166 then g 0 else if 180 ≤ j then g (j - if g 14 = 1 then 171 else if g 13 = 1 then 175 else 179) else if 176 ≤ j then g (j - 175) else g (j - 163)
  | .alu => if j = 188 then g 0 else if j = 189 then g 1 else if j = 191 then cw (g 2 = 1) false else 0
  | .band => if j = 188 then g 0 else if j = 189 then g 1 else 0
  | .tst t => if j = 188 then g 0 else if j = 189 then .twoPow 64 t else 0
  | _ => 0
variable {ρ : Env}
theorem call_bits (n fl hi x) : ∀ i < 8, (inp ρ (.call n fl hi) x 167).getLsbD (56 + i) = (1 + 128 * hi.toNat).testBit i := (lfb (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))).2
theorem node_bits (fl x) : ∀ i < 8, (inp ρ (.node fl) x 167).getLsbD (56 + i) = (if x.getD 5 0 = 1 then 0x61 else 0x19).testBit i := fun i l => by
  show BitVec.getLsbD (_ ^^^ kmul (bitK (x.getD 5 0 = 1)) _) _ = _
  rw [BitVec.getLsbD_xor, (lfb (n := 64) (h := 0x19) (by omega) (Nat.mod_lt _ (by omega))).2 i l]; revert i
  by_cases e : x.getD 5 0 = 1 <;> simp only [e, decide_true, decide_false, ite_true, ite_false] <;> decide +kernel
theorem node_63 (fl x) : (inp ρ (.node fl) x 167).getLsbD 63 = false := (node_bits fl x 7 (by omega)).trans (by split <;> decide)
theorem tri_lf (fl x) : ∀ i < 8, (inp ρ (.tri fl) x 167).getLsbD (56 + i) = (if x.getD 14 0 = 1 then 0x61 else if x.getD 13 0 = 1 then 0x19 else 7).testBit i := fun i l => by
  refine (tri_bits (lfb (n := 64) (h := 7) (by omega) (Nat.mod_lt _ (by omega))).2 (bit_bitK _) (bit_bitK _) i l).trans ?_
  by_cases e : x.getD 14 0 = 1 <;> by_cases d : x.getD 13 0 = 1 <;> simp only [e, d, ne_eq, not_true, not_false_eq_true, and_self, and_true, and_false, decide_true, decide_false, ite_true, ite_false] <;> rfl
theorem idle_good (h : z 167 = 0) : Good c off (fin c off z) := fin_good (.inl h) (sel_clear fun _ _ => by rw [h]; simp)
theorem inp_good (o x) : Good c off (fin c off (inp ρ o x)) := by
  cases o
  case call n fl hi =>
    refine fin_good (.inr ((call_bits n fl hi x 0 (by omega)).trans (by cases hi <;> decide))) fun u l b => ?_
    rw [fin_in (.inl (by omega)), show 57 + u / 2 = 56 + (1 + u / 2) by omega, call_bits _ _ _ _ _ (by omega)] at b
    exact absurd b (by clear b; revert u; cases hi <;> decide)
  case node fl =>
    refine fin_good (.inr ((node_bits fl x 0 (by omega)).trans (by split <;> decide))) fun u l b => ?_
    rw [fin_in (.inl (by omega)), show 57 + u / 2 = 56 + (1 + u / 2) by omega, node_bits _ _ _ (by omega)] at b
    rw [fin_cur (node_63 fl x) (by omega), fin_in (.inl (by unfold Block.inW; split <;> omega))]
    by_cases e : x.getD 5 0 = 1 <;> simp only [e, ite_true, ite_false] at b <;> interval_cases u <;> first | exact absurd b (by decide) | simp only [inp, Block.inW, e, ite_true, ite_false]; rfl
  case tri fl =>
    refine fin_good (.inr ((tri_lf fl x 0 (by omega)).trans (by split_ifs <;> decide))) fun u l b => ?_
    rw [fin_in (.inl (by omega)), show 57 + u / 2 = 56 + (1 + u / 2) by omega, tri_lf _ _ _ (by omega)] at b
    rw [fin_cur ((tri_lf fl x 7 (by omega)).trans (by split_ifs <;> decide)) (by omega), fin_in (.inl (by unfold Block.inW; split <;> omega))]
    have t : ∀ i < 4, inp ρ (.tri fl) x (180 + i) = x.getD (180 + i - if x.getD 14 0 = 1 then 171 else if x.getD 13 0 = 1 then 175 else 179) 0 := fun i l => by interval_cases i <;> rfl
    rw [t _ (Nat.mod_lt _ (by omega))]; clear t
    split_ifs at b ⊢ <;> interval_cases u <;> first | exact absurd b (by decide) | rfl
  all_goals exact idle_good rfl
end CompiledCircuits
