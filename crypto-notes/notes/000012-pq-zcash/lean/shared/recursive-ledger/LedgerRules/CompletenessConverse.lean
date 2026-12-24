import CellCircuit.GateTableForms
import LedgerRules.CompletedBlocks
/-! Converse: a block with true outputs has plane words and tables that meet NL's four layers. -/
set_option linter.unusedSimpArgs false
namespace BlockPlanes
open BlakeCompression Bits
def cy (p r : W) : W := p ^^^ r ^^^ (p + r)
theorem cy_bit (p r : W) {i} (h : i < 32) : (cy p r).getLsbD i = BitVec.carry i p r false := by
  rw [cy, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_add h]; cases p.getLsbD i <;> cases r.getLsbD i <;> simp
theorem ex_k (s a b c d m₀ m₁) : ∃ k : Nat → W, (∀ j < 6, k j = cy (rd (step s a b c d m₀ m₁ k).p j) (rd (step s a b c d m₀ m₁ k).r j)) ∧ k 6 = (step s a b c d m₀ m₁ k).x.rotateRight 7 := by
  let f := fun (l : List W) => l ++ [cy (rd (step s a b c d m₀ m₁ (rd l)).p l.length) (rd (step s a b c d m₀ m₁ (rd l)).r l.length)]
  obtain ⟨k0, e0⟩ : ∃ k, [k] = f [] := ⟨_, rfl⟩
  obtain ⟨k1, e1⟩ : ∃ k, [k0, k] = f [k0] := ⟨_, rfl⟩
  obtain ⟨k2, e2⟩ : ∃ k, [k0, k1, k] = f [k0, k1] := ⟨_, rfl⟩
  obtain ⟨k3, e3⟩ : ∃ k, [k0, k1, k2, k] = f [k0, k1, k2] := ⟨_, rfl⟩
  obtain ⟨k4, e4⟩ : ∃ k, [k0, k1, k2, k3, k] = f [k0, k1, k2, k3] := ⟨_, rfl⟩
  obtain ⟨k5, e5⟩ : ∃ k, [k0, k1, k2, k3, k4, k] = f [k0, k1, k2, k3, k4] := ⟨_, rfl⟩
  refine ⟨rd [k0, k1, k2, k3, k4, k5, (step s a b c d m₀ m₁ (rd [k0, k1, k2, k3, k4, k5])).x.rotateRight 7], fun j l => ?_, rfl⟩
  interval_cases j; exacts [congrArg (rd · 0) e0, congrArg (rd · 1) e1, congrArg (rd · 2) e2, congrArg (rd · 3) e3, congrArg (rd · 4) e4, congrArg (rd · 5) e5]
variable (z : Nat → BitVec 64)
/-- the true states and wires -/
def S : Nat → List W
  | 0 => st z (fun _ _ => false) 0
  | n + 1 => g (S n) (ix n 0) (ix n 1) (ix n 2) (ix n 3) (rd (msg z (n / 8)) (2 * (n % 8))) (rd (msg z (n / 8)) (2 * (n % 8) + 1))
noncomputable def K (n : Nat) : Nat → W := (ex_k (S z n) (ix n 0) (ix n 1) (ix n 2) (ix n 3) (rd (msg z (n / 8)) (2 * (n % 8))) (rd (msg z (n / 8)) (2 * (n % 8) + 1))).choose
noncomputable def UK (l p : Nat) : Bool := let q := p / 16; let n := 2 * (7 - p % 8) + p % 16 / 8; (K z (4 * (q / 16) + 2 * (q % 2) + n / 8) (q % 16 / 2)).getLsbD (4 * (n % 8) + l)
noncomputable def bK (w b : Nat) : Bool := if w < 164 then let p := 64 * ((w - 122) % 3) + b; let q := p / 16; let n := 2 * (7 - p % 8) + p % 16 / 8; let m := 4 * ((w - 122) / 3) + 2 * (q % 2) + n / 8
    (if n % 8 = 0 then (K z m 6).getLsbD (4 * (q / 2)) else (K z m (q / 2)).getLsbD (4 * (n % 8))) else (K z (4 * (b % 32 / 2) + 2 * (w - 164) + b / 32) 6).getLsbD (4 * (6 + b % 2))
noncomputable def zK (w : Nat) : BitVec 64 := if w < 166 then (BitVec.ofBoolListLE ((List.range 64).map (bK z w))).cast (by simp) else z w
variable {z}
theorem zK_hi {w} (h : 166 ≤ w) : zK z w = z w := if_neg (by omega)
theorem zK_bt {w b} (h : w < 166) (l : b < 64) : bt (zK z) w b = bK z w b := by rw [bt, zK, if_pos h, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]; simp [List.getD, l]
theorem K0_eq {n a j} (h : n < 56) (ha : a < 6) (hj : j < 8) : K0 (zK z) n a j = if j = 0 then (K z n 6).getLsbD (4 * a) else (K z n a).getLsbD (4 * j) := by
  have e : pos (n % 4) a j / 16 = n % 4 % 4 / 2 + 2 * a + 16 * (n % 4 / 4) ∧ 2 * (7 - pos (n % 4) a j % 8) + pos (n % 4) a j % 16 / 8 = 8 * (n % 4 % 2) + j := PP_dec _ (by omega)
  rw [K0, zK_bt (by omega) (by omega), bK, if_pos (by omega)]
  simp only [show 64 * ((122 + 3 * (n / 4) + pos (n % 4) a j / 64 - 122) % 3) + pos (n % 4) a j % 64 = pos (n % 4) a j by omega, show (122 + 3 * (n / 4) + pos (n % 4) a j / 64 - 122) / 3 = n / 4 by omega, e]
  rw [show (8 * (n % 4 % 2) + j) % 8 = j by omega]; congr <;> omega
theorem wire_eq {n a i} (h : n < 56) (ha : a < 7) (hi : i < 32) : wire (zK z) (UK z) n a i = (K z n a).getLsbD i := by
  unfold wire w0; split
  · split
    · rw [K0_eq h ‹_› (by omega)]; split
      · rw [show i = 0 by omega, K, (ex_k ..).choose_spec.1 a ‹_›, cy_bit _ _ (by omega)]; simp
      · rw [bne_iff_ne.2 ‹_›, Bool.true_and]; congr 1; omega
    · obtain rfl : a = 6 := by omega
      split
      · rw [K0_eq h ‹_› (by omega), if_pos rfl, show 4 * (i / 4) = i by omega]
      · obtain ⟨j, e, l⟩ : ∃ j, i / 4 = j + 6 ∧ j < 2 := ⟨i / 4 - 6, by omega, by omega⟩
        rw [e, ← Nat.add_assoc, Nat.add_sub_cancel, zK_bt (by omega) (by omega), bK, if_neg (by omega), show (32 * (n % 2) + 2 * (n / 4) + j) % 32 / 2 = n / 4 by omega, show (32 * (n % 2) + 2 * (n / 4) + j) / 32 = n % 2 by omega,
          show 4 * (n / 4) + 2 * (164 + n % 4 / 2 - 164) + n % 2 = n by omega, show 4 * (6 + (32 * (n % 2) + 2 * (n / 4) + j) % 2) = i by omega]
  · have e : pos n a (i / 4) / 16 = n % 4 / 2 + 2 * a + 16 * (n / 4) ∧ 2 * (7 - pos n a (i / 4) % 8) + pos n a (i / 4) % 16 / 8 = 8 * (n % 2) + i / 4 := PP_dec _ (by omega)
    simp only [UK, e]; congr <;> omega
theorem msg_eq : ∀ r, msg (zK z) r = msg z r
  | 0 => rfl
  | r + 1 => congrArg permute (msg_eq r)
theorem stp_eq {n} (h : n < 56) (s) : stp (zK z) (UK z) n s = step s (ix n 0) (ix n 1) (ix n 2) (ix n 3) (rd (msg z (n / 8)) (2 * (n % 8))) (rd (msg z (n / 8)) (2 * (n % 8) + 1)) (K z n) := by
  have e : ∀ a < 7, wd (zK z) (UK z) n a = K z n a := fun a l => BitVec.eq_of_getLsbD_eq fun i x => (wd_bit x).trans (wire_eq h l x)
  simp (disch := omega) only [stp, msg_eq, step, e]
theorem st_eq : ∀ n ≤ 56, st (zK z) (UK z) n = S z n
  | 0, _ => rfl
  | n + 1, h => by
    rw [st, st_eq n (by omega), stp_eq h, K]
    exact step_g (fun j l => by conv_lhs => { arg 2; rw [(ex_k ..).choose_spec.1 j l] }; rw [cy, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]) (ex_k ..).choose_spec.2
theorem S_rounds : ∀ k r, r + k = 7 → rounds k (S z (8 * r)) (msg z r) = S z 56
  | 0, r, h => by rw [show r = 7 from h]; rfl
  | k + 1, r, h => by
    have e : ∀ i < 8, S z (8 * r + i + 1) = g (S z (8 * r + i)) (ix i 0) (ix i 1) (ix i 2) (ix i 3) (rd (msg z r) (2 * i)) (rd (msg z r) (2 * i + 1)) := fun i l => by
      have x : ∀ t, ix (8 * r + i) t = ix i t := fun t => by unfold ix; rw [show (8 * r + i) % 8 = i % 8 by omega]; omega
      rw [S, x, x, x, x, show (8 * r + i) / 8 = r by omega, show (8 * r + i) % 8 = i by omega]
    rw [← S_rounds k (r + 1) (by omega), rounds, show 8 * (r + 1) = 8 * r + 7 + 1 from rfl, e 7, e 6, e 5, e 4, e 3, e 2, e 1, e 0] <;> first | rfl | omega
theorem gates {n a i} (h : n < 56) (ha : a < 7) (hi : i < 32) : (gate (zK z) (UK z) (stp (zK z) (UK z) n (st (zK z) (UK z) n)) n a i).T = (i % 4 != 3 && UK z (i % 4 + 1) (pos n a (i / 4))) := by
  have w : (K z n a).getLsbD ((i + 1) % 32) = if i % 4 = 3 then w0 (zK z) n a ((i / 4 + 1) % 8) else UK z (i % 4 + 1) (pos n a (i / 4)) := by
    rw [← wire_eq h ha (by omega)]; unfold wire; split <;> split <;> first | omega | (congr 2 <;> omega)
  have k := (ex_k (S z n) (ix n 0) (ix n 1) (ix n 2) (ix n 3) (rd (msg z (n / 8)) (2 * (n % 8))) (rd (msg z (n / 8)) (2 * (n % 8) + 1))).choose_spec
  rw [st_eq n h.le, stp_eq h, gate, wire_eq h ha hi]; rw [← K] at k; generalize step _ _ _ _ _ _ _ _ = t at k ⊢
  have fin : ((K z n a).getLsbD ((i + 1) % 32) ^^ (i % 4 == 3 && w0 (zK z) n a ((i / 4 + 1) % 8))) = (i % 4 != 3 && UK z (i % 4 + 1) (pos n a (i / 4))) := by
    rw [w]; by_cases c : i % 4 = 3; simp [c]; simp [c, beq_eq_false_iff_ne.2 c, bne_iff_ne.2 c]
  split
  · subst a; rw [← fin, k.2, BitVec.getLsbD_rotateRight, ABC.T, Bool.false_and, Bool.false_xor]; refine congrArg (· ^^ _) ?_
    by_cases c : (i + 1) % 32 < 25 <;> simp only [c, show (i + 1) % 32 < 32 by omega, decide_true, decide_false, cond_true, cond_false, Bool.true_and] <;> congr 1 <;> omega
  · split; · subst i; rfl
    have := ((Word.carry_iff (rd t.p a) (rd t.r a) false (K z n a).getLsbD 31).2 fun j l => by rw [k.1 a (by omega), cy_bit _ _ (by omega)]).2 i (by omega)
    rw [← fin, ABC.T, this, Nat.mod_eq_of_lt (show i + 1 < 32 by omega)]; generalize (i % 4 == 3 && _) = u
    cases (K z n a).getLsbD i <;> cases (K z n a).getLsbD (i + 1) <;> cases u <;> rfl
theorem bits8 {q} {f : Nat → W} (h : halves z (2 * q) 8 = (List.range 8).map f) {c b} (l : c < 4) (k : b < 64) : bt z (q + c) b = (f (2 * c + b / 32)).getLsbD (b % 32) := by
  have := congrArg (rd · (2 * c + b / 32)) (h.symm.trans (halves8 (f := fun i => (z (q + i / 2)).extractLsb' (32 * (i % 2)) 32) fun _ _ _ l => by simp [l, bt]))
  simp only [rd, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show 2 * c + b / 32 < 8 by omega), Option.map_some, Option.getD_some] at this
  rw [this, BitVec.getLsbD_extractLsb', decide_eq_true (by omega : b % 32 < 32), Bool.true_and, bt]; congr <;> omega
theorem rows_of (k1 : Block.HashRel z) (k2 : Block.SelRel z) (k3 : Block.AluRel z) (k4 : Cell.HiRel z) (on : bt z 167 63 = true → bt z 167 56 = true) : Rows (zK z) (UK z) := by
  refine ⟨fun _ h _ a _ => gates h a, fun c l b y => ?_⟩
  have v := S_rounds (z := z) 7 0 rfl
  have e : ∀ w, 166 ≤ w → ∀ b, bt (zK z) w b = bt z w b := fun w x b => by rw [bt, zK_hi x, bt]
  have cr := (Word.carry_iff (z 188) (z 189) (Block.cin z) (fun b => if b < 64 then bt z 190 b else bt z 191 0) 64).2 fun i x => by
    split
    · have := congrArg (·.getLsbD i) k3.1; simp only [BitVec.getLsbD_add_add_bool ‹_›, BitVec.getLsbD_xor, Bool.xor_assoc, Bool.xor_right_inj] at this; exact this
    · rw [show i = 64 by omega]; simpa [BitVec.carry, bt, Nat.mod_eq_of_lt (z 188).isLt, Nat.mod_eq_of_lt (z 189).isLt] using k3.2.1
  rw [st_eq 56 le_rfl]; unfold chk ABC.T; dsimp only
  split
  · rw [e _ (by omega), e _ (by omega), e _ (by split <;> omega)]
    cases x : bt z 167 (57 + c / 2); rfl
    rw [bt, k2 c ‹_› x]; simp [bt, Block.inW]
  split
  · rw [e _ (by omega), e _ (by omega), e _ (by omega)]
    cases x : bt z 167 63; rfl
    have u : halves z (2 * 180) 8 = (List.range 8).map fun i => rd (S z 56) (i + 8) ^^^ rd (halves z 352 8) i := (k4 (on x) x).trans (by rw [← v]; simp only [S, st, on x, if_true, List.map_id']; rfl)
    rw [bits8 u (by omega) y, bits8 (q := 176) (f := rd (halves z 352 8)) rfl (by omega) y, BitVec.getLsbD_xor, show 8 + 2 * (c % 4) + b / 32 = 2 * (c % 4) + b / 32 + 8 by omega]
    cases BitVec.getLsbD _ _ <;> simp
  simp (disch := omega) only [e]
  split
  · have := cr.2 b y; simp only [y, if_true, show b + 1 < 64 ↔ b < 63 by omega] at this; exact (congrArg (· ^^ _) this).trans (Bool.xor_self _)
  split; · rw [bt, bt, bt, k3.2.2.2, BitVec.getLsbD_and]; exact Bool.xor_self _
  split
  · split; rfl
    split; exacts [(Bool.false_xor _).trans ((congrArg (· ^^ _) cr.1).trans (Bool.xor_self _)), (Bool.false_xor _).trans (k3.2.2.1 b (by omega))]
  split; rfl
  have u : halves z (2 * 184) 8 = (List.range 8).map fun i => rd (S z 56) i ^^^ rd (S z 56) (i + 8) := Eq.trans k1 (by rw [← v]; rfl)
  rw [bits8 u (by omega) y, BitVec.getLsbD_xor, Nat.zero_add, show 8 + 2 * (c % 4) + b / 32 = 2 * (c % 4) + b / 32 + 8 by omega]; simp
end BlockPlanes
namespace CompiledCircuits
open TowerField RowChecker Leaf
/-- the output of an idle NL block: the compression with the four constants, length and flags 0 -/
def off0 : Off := fun t k p q => ofL (unflat (BlakeCompression.compressIV (BlakeCompression.IV.map fun _ => 0#32) (flat k.l) (flat (p.l ++ q.l)) t 0#32 0#32))
theorem flat_unflat (f : Nat → BlakeCompression.W) : flat (ofL (unflat ((List.range 8).map f))).l = (List.range 8).map f := by
  have a : ∀ x y : BlakeCompression.W, (y ++ x).extractLsb' 0 32 = x := fun x y => BitVec.extractLsb'_append_eq_right
  have b : ∀ x y : BlakeCompression.W, (y ++ x).extractLsb' 32 32 = y := fun x y => BitVec.extractLsb'_append_eq_left
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, unflat, ofL, D.l, flat, List.getD_cons_zero, List.getD_cons_succ, List.flatMap_cons, List.flatMap_nil, List.append_nil, a, b]
theorem flat_c (i c m t l f) : flat (ofL (unflat (BlakeCompression.compressIV i c m t l f))).l = BlakeCompression.compressIV i c m t l f := by unfold BlakeCompression.compressIV; exact flat_unflat _
theorem Good.rows {z} (h : Good realC off0 z) : BlockPlanes.Rows (BlockPlanes.zK z) (BlockPlanes.UK z) := by
  refine BlockPlanes.rows_of ?_ h.1.2.1 h.1.2.2 (fun on x => ?_) fun x => by by_contra n; rw [BlockPlanes.bt, (h.2 (Bool.eq_false_iff.2 n)).1] at x; cases x
  · show flat (d4 z 184).l = BlakeCompression.compressIV (Block.iv z) _ _ _ ((z 167).extractLsb' 0 32 &&& _) ((z 167).extractLsb' 32 32 &&& _)
    unfold Block.iv Block.oneBit; cases on : (z 167).getLsbD 56
    · rw [(h.2 on).2, (h.2 on).1, oOf, off0, flat_c]; congr 1
    · obtain ⟨_, a, -⟩ := h.1.1 on
      rw [← show _ = d4 z 184 from congrArg Prod.fst a, (lf_lo _).1, (lf_lo _).2]; unfold realC Leaf.cmp BlakeCompression.compress; dsimp only; rw [flat_c]; congr 1
  · obtain ⟨y, a, b⟩ := h.1.1 on
    show flat (d4 z 180).l = (List.range 8).map fun i => BlakeCompression.rd (BlakeCompression.rounds 7 (_ ++ _ ++ [_, _, (z 167).extractLsb' 0 32 &&& _, (z 167).extractLsb' 32 32 &&& _]) _) _ ^^^ _
    rw [b x, ← show _ = y from congrArg Prod.snd a, (lf_lo _).1, (lf_lo _).2]; unfold realC Cell.cmpHi; dsimp only; rw [flat_unflat]; congr 1
#print axioms Good.rows
end CompiledCircuits
