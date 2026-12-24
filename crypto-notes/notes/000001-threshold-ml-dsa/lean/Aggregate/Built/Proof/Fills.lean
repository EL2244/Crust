import Aggregate.Built.Statement.Fills
import Aggregate.Flat.Proof.Fill.Top
import Fips204.Witness.Main
open Aggregate.Circuit Aggregate.Circuit.Rounds.Zerocheck

/-! # A signature fills a slot of the inner proof -/

noncomputable section
namespace Aggregate.Full
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot
open Aggregate.Circuit.Rounds.Circ.Slot.Each Aggregate.Iop.Decode Aggregate.Built Aggregate.Built.Table Aggregate.Flat

/-! ## The states, in the order that the selector gives -/

/-- With two blocks of message unit 1 runs second, and with one it runs last. -/
def order (two : Bool) (j : ℕ) : ℕ :=
  if j < 6400 then if j % 256 < 24 then 100 + j % 256 else if j % 256 < 48 then cond two 102 500 + j % 256
    else if j % 256 < 240 then 200 + j % 256 else 0
  else if 6470 < j ∧ j < 6496 then cond two 124 450 else if 6496 ≤ j ∧ j < 6504 then 160 else 0
/-- The selector, the two selected values and the states. -/
def rule (m : List Octet) (j s : ℕ) : Option ((ℕ → W) → Bool) :=
  if j = 6470 then some fun _ => (sw m 26).getLsbD s
  else if 6470 < j ∧ j < 6496 then some fun z => (z (st (j - 6471) (if 71 < m.length then tMu else tXof))).getLsbD s
  else if 6496 ≤ j ∧ j < 6504 then some fun z => (z (st (j - 6496) (if 71 < m.length then tU else tMu))).getLsbD s
  else turn (slotCirc m).units j s
/-- The words that the later rows leave alone. -/
def kept (j : ℕ) : Bool := j < 6400 ∧ j % 256 < 240 ∨ tag j = 0 ∨ 7168 ≤ j ∧ (j < 8160 ∨ 8176 ≤ j)

theorem ordered : ∀ two, ∀ k : Fin 10, ∀ u ∈ (slotCirc []).units[k.val]?, (u.t0 = 24 * k ∧ u.rc = RC) ∧ ∀ l : Fin 25,
    (u.input l).terms.all (fun t => order two (word t) < order two (24 * k) && kept (word t)) = true := by decide +kernel
theorem ordered' (m : List Octet) (two) (k : Fin 10) (u) (hu : u ∈ (slotCirc m).units[k.val]?) :
    (u.t0 = 24 * k ∧ u.rc = RC) ∧ ∀ l : Fin 25, ∀ t ∈ (u.input l).terms,
      order two (word t) < order two (24 * k) ∧ kept (word t) = true := by
  obtain ⟨u', h', e1, e2, e3⟩ : ∃ u' ∈ (slotCirc []).units[k.val]?, u.t0 = u'.t0 ∧ u.rc = u'.rc ∧
      ∀ l, (u.input l).terms = (u'.input l).terms := by
    obtain ⟨rest, -, e⟩ := units_shape
    rw [e] at hu ⊢
    rcases k with ⟨_ | _ | k, hk⟩
    · obtain rfl := Option.some.inj hu
      exact ⟨_, rfl, rfl, rfl, fun l => by simp only [U0]; split_ifs <;> rfl⟩
    · obtain rfl := Option.some.inj hu
      exact ⟨_, rfl, rfl, rfl, fun l => rfl⟩
    · exact ⟨u, hu, rfl, rfl, fun _ => rfl⟩
  obtain ⟨a, b⟩ := ordered two k u' h'
  refine ⟨by rw [e1, e2]; exact a, fun l t ht => ?_⟩
  simpa using List.all_eq_true.1 (b l) t (e3 l ▸ ht)
theorem places_eq : selW = 6470 ∧ (∀ l < 25, tselW l = 6471 + l ∧ tag (6471 + l) = 0) ∧
    (∀ l < 8, xmuW l = 6496 + l ∧ tag (6496 + l) = 0) ∧ tag 6470 = 0 ∧
    ∀ g < 96, ∀ j ∈ [jw g, mw g, cw g], kept j = true ∧ (j < 6400 → 240 ≤ j % 256) ∧ (j < 6470 ∨ 6504 ≤ j) := by
  simp only [selW, tselW, xmuW, cw, fw_eq]; decide +kernel
theorem eval_congr {z z' : ℕ → W} {e : WordExpr} (h : ∀ t ∈ e.terms, z (word t) = z' (word t)) : e.eval z = e.eval z' := by
  rw [WordExpr.eval, WordExpr.eval]
  congr 1
  generalize e.terms = l at h
  induction l with
  | nil => rfl
  | cons t l ih =>
    have := h t List.mem_cons_self
    rw [evalTerms, evalTerms, ih fun t ht => h t (List.mem_cons_of_mem _ ht)]
    cases t <;> simp only [Term.eval, word] at this ⊢ <;> rw [this]

/-- What a filled slot meets before its glue, hints and SampleInBall are known to be right. -/
structure Filled (m : List Octet) (z : ℕ → W) : Prop where
  units : ∀ u ∈ (slotCirc m).units, u.Ok tl z
  carries : ∀ g < 96, (row1W g).Ok z
  sel : z selW = sw m 26
  next : ∀ l < 25, z (tselW l) = z (st l tXof) ^^^ (z selW &&& (z (st l tXof) ^^^ z (st l tMu)))
  mu : ∀ l < 8, z (xmuW l) = z (st l tMu) ^^^ (z selW &&& (z (st l tMu) ^^^ z (st l tU)))
  later : Later z

theorem filled' (m : List Octet) (z₀ : ℕ → W) : ∃ z : ℕ → W,
    (∀ j, 7168 ≤ j → ∀ s < 64, isC j s = false → (z j).getLsbD s = (z₀ j).getLsbD s) ∧ Filled m z := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := places_eq
  have ord := ordered' m (71 < m.length)
  have stt (l t : ℕ) : st l t = l * 256 + t := rfl
  have ost {l t : ℕ} (two) (hl : l < 25) (ht : t < 256) : order two (l * 256 + t) = order two t := by
    simp only [order, show (l * 256 + t) % 256 = t by omega, Nat.mod_eq_of_lt ht, if_pos (show l * 256 + t < 6400 by omega),
      if_pos (show t < 6400 by omega)]
  obtain ⟨z₁, a1, -, a2⟩ := filled z₀
  obtain ⟨z₂, b⟩ := solve (fun j _ => order (71 < m.length) j) (rule m) (fun j s f hf w w' hb => by
    have same {i} (h : order (71 < m.length) i < order (71 < m.length) j) : w i = w' i :=
      BitVec.eq_of_getLsbD_eq fun s _ => hb i s h
    simp only [rule] at hf
    split_ifs at hf with c1 c2 c3 c4 c5 c6
    · cases hf; rfl
    iterate 4
      cases hf
      refine congrArg (·.getLsbD s) (same ?_)
      rw [stt, ost _ (by omega) (by decide)]
      simp only [order, show ¬ j < 6400 by omega, if_false, *, decide_true, decide_false, and_self, if_true]
      decide
    have h : j < 6400 ∧ j % 256 < 240 := by
      by_contra h; rw [turn, dif_neg (by omega)] at hf; cases hf
    have e : order (71 < m.length) j = order (71 < m.length) (j % 256) := by
      rw [← ost (l := j / 256) (t := j % 256) _ (by omega) (by omega)]; congr 1; omega
    refine round_low hf (fun k u hu => (ord k u hu).1.1)
      (fun k e' u hu l => eval_congr fun t ht => same (by rw [e, e']; exact ((ord k u hu).2 l t ht).1))
      fun a b l hl s => congrArg (·.getLsbD s) (same ?_)
    rw [e, ost _ hl (by omega)]
    exact (by decide +kernel : ∀ two, ∀ t < 240, t % 24 ≠ 0 → order two (t - 1) < order two t) _ _ a b) z₁
  obtain ⟨z, c1, c2⟩ := rows_filled (fun k => 0 < k) (fun _ _ => none) (fun _ _ _ h => nomatch h) z₂
  have keep {j} (h : kept j = true) : z j = z₂ j := BitVec.eq_of_getLsbD_eq fun s hs => c1 j s hs (by
    simp only [kept, decide_eq_true_eq] at h
    rcases h with h | h | h
    · rw [state_kept h.1 h.2, Bool.false_and]
    · simp [h]
    · rw [block_kept h.1 (Bool.eq_false_iff.2 fun a => by
        simp only [isC, Bool.and_eq_true, Nat.blt_eq] at a; omega), Bool.false_and])
  have ks {l t : ℕ} (hl : l < 25) (ht : t < 240) : z (st l t) = z₂ (st l t) :=
    keep (by simp only [kept, stt, decide_eq_true_eq]; omega)
  have old {j} (h1 : j < 6400 → 240 ≤ j % 256) (h2 : j < 6470 ∨ 6504 ≤ j) : z₂ j = z₁ j :=
    BitVec.eq_of_getLsbD_eq fun s hs => by
      rw [b j s hs, rule, if_neg (by omega), if_neg (by omega), if_neg (by omega), turn, dif_neg (by omega), Option.elim_none]
  have sel : z selW = sw m 26 := by
    rw [p1, keep (by simp [kept, p4])]
    exact BitVec.eq_of_getLsbD_eq fun s hs => by rw [b _ s hs, rule, if_pos rfl, Option.elim_some]
  refine ⟨z, fun j hj s hs hc => ?_, round_ok (z₀ := z₁) (units_length m) (fun k u hu => (ord k u hu).1)
    fun j h1 h2 s hs => ?_, fun g hg => ?_, sel, fun l hl => ?_, fun l hl => ?_, fun k hk k0 => c2 k hk (decide_eq_true k0)⟩
  · rw [c1 j s hs (by rw [block_kept hj hc, Bool.false_and]), Option.elim_none, old (by omega) (by omega), a1 j hj s hs hc]
  · rw [keep (by simp only [kept, decide_eq_true_eq]; omega), b j s hs, rule, if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    cases hf : turn (slotCirc m).units j s with
    | none => rfl
    | some f =>
      exact round_low hf (fun k u hu => (ord k u hu).1.1)
        (fun k _ u hu l => eval_congr fun t ht => (keep ((ord k u hu).2 l t ht).2).symm)
        fun a _ l hl s => congrArg (·.getLsbD s) (ks hl (by omega)).symm
  · have one (j) (hj : j ∈ [jw g, mw g, cw g]) : z j = z₁ j :=
      (keep (p5 g hg j hj).1).trans (old (p5 g hg j hj).2.1 (p5 g hg j hj).2.2)
    rw [row1W_ok, one _ (by simp), one (mw g) (by simp), one (cw g) (by simp), ← row1W_ok]
    exact Defined.carries a2 g hg
  · rw [sel, sw26, (p2 l hl).1, keep (by simp [kept, (p2 l hl).2]), ks hl (by decide), ks (t := tMu) hl (by decide)]
    refine Eq.trans (b := z₂ (st l (if 71 < m.length then tMu else tXof))) (BitVec.eq_of_getLsbD_eq fun s hs => ?_) ?_
    · rw [b _ s hs, rule, if_neg (by omega), if_pos (by omega), Option.elim_some, Nat.add_sub_cancel_left]
    · split_ifs; exacts [(pick1 _ _).symm, (pick0 _ _).symm]
  · rw [sel, sw26, (p3 l hl).1, keep (by simp [kept, (p3 l hl).2]), ks (by omega) (by decide), ks (t := tU) (by omega) (by decide)]
    refine Eq.trans (b := z₂ (st l (if 71 < m.length then tU else tMu))) (BitVec.eq_of_getLsbD_eq fun s hs => ?_) ?_
    · rw [b _ s hs, rule, if_neg (by omega), if_neg (by omega), if_pos (by omega), Option.elim_some, Nat.add_sub_cancel_left]
    · split_ifs; exacts [(pick1 _ _).symm, (pick0 _ _).symm]

/-! ## The circuit -/

namespace Filled
variable {m : List Octet} {z : ℕ → W} (h : Filled m z)
include h
theorem split : (∀ u ∈ u0 m, u.Ok tl z) ∧ (u1 m).Ok tl z ∧ (∀ u ∈ u2, u.Ok tl z) ∧ ∀ u ∈ u3, u.Ok tl z := by
  have hu := h.units
  rw [slotCirc_units] at hu
  exact ⟨fun u a => hu u (by simp [a]), hu _ (by simp), fun u a => hu u (by simp [a]), fun u a => hu u (by simp [a])⟩

theorem hashed (hm : m.length ≤ 207) : muB z = Shake.shake256 (bytesToBits (trB z ++ m)) 64 := by
  obtain ⟨hu0, hu1, -, -⟩ := h.split
  have hs := h.sel.trans (sw26 m)
  have h23 := state_tMu m hm z hu0
  rw [Shake.shake256_lanes _ (show 64 ≤ 136 by norm_num), show (64 : ℕ) = 8 * 8 from rfl, Shake.lanesBytes_take _ (by norm_num)]
  by_cases hl : m.length ≤ 71
  · rw [if_neg (by omega)] at hs
    rw [padLanes_one _ (by rw [trm_length]; omega), absorbLanes_one, ← h23, stBytes z _ 8 (by norm_num), muB, wbytes, wbytes]
    exact Shake.lanesBytes_congr fun l hl8 => by rw [h.mu l hl8, hs, pick0]
  · rw [if_pos (by omega)] at hs
    rw [padLanes_two _ (by rw [trm_length]; omega) (by rw [trm_length]; omega), absorbLanes_two, ← h23]
    have h47 := unit_out (u1 m) tl z (u1_rc m) hu1
    rw [u1_t0] at h47
    have hab : Shake.absorbBlock (state tl z tMu) (fun l => Shake.laneOf (Shake.padBytes (trB z ++ m)) (17 + l.val)) =
        state tl z tU := by
      rw [h47, Shake.absorbBlock, u1_inp]
      refine congrArg keccakF (funext fun x => funext fun y => funext fun s => ?_)
      show (_ ^^ if h : (Circ.lane x y).val < 17 then
        (Shake.laneOf (Shake.padBytes (trB z ++ m)) (17 + (Circ.lane x y).val)).getLsbD s.val else false) = _
      rw [h.next _ (Circ.lane x y).isLt, hs, pick1, state_apply]
      by_cases h17 : (Circ.lane x y).val < 17
      · rw [if_pos h17, dif_pos h17, sw_pad (trB z) m (trB_length z) hm (9 + (Circ.lane x y).val)
          (by unfold Shake.nBlocks; rw [trm_length]; omega) (by omega),
          show 8 + (9 + (Circ.lane x y).val) = 17 + (Circ.lane x y).val by omega]
      · rw [if_neg h17, dif_neg h17]
    rw [hab, stBytes z _ 8 (by norm_num), muB, wbytes, wbytes]
    exact Shake.lanesBytes_congr fun l hl8 => by rw [h.mu l hl8, hs, pick1]

theorem meets (hg : ∀ x ∈ glueAnds, x.Ok z) (hw : hintCount z ≤ 55)
    (hs : (sibCap Shake.shake256 (capOf m) (ctB z)).isSome) : (slotCirc m).check z := by
  obtain ⟨-, hu1, -, hu3⟩ := h.split
  have h0 : ∀ x ∈ row0 m, x.Ok z := (push_ok ..).2 ⟨by simp, by simp [eval_xor, eval_wd, eval_kc, h.sel]⟩
  obtain ⟨cap, hn⟩ : (z selW &&& (z (sL.dW 15) ^^^ (0x7f#64 <<< 56))) &&& (0x7f#64 <<< 56) = 0 ∧
      nacc (sbyte8 sLF z) 256 = 49 := by
    rw [h.sel, sw26]
    unfold capOf at hs
    by_cases a : m.length ≤ 71
    · rw [if_pos a] at hs
      rw [if_neg (by omega)]
      exact ⟨by simp, taken sLF z (n := 33) (by omega) le_rfl (by rwa [← sL_eq, ← stream_eq hu1 hu3 a h0 h.next])⟩
    · rw [if_neg a] at hs
      rw [if_pos (by omega)]
      have hn : nacc (sbyte8 sLF z) 128 = 49 := taken sLF z (n := 17) (by omega) (by omega) (by
        rw [sibCap, Shake.shake256_lanes _ le_rfl, ← slot_absorb z hu3, List.take_of_length_le (by rw [lanesBytes_length])] at hs
        rwa [← sL_eq, Shake.lanesBytes_congr (g := Shake.stLanes (state tl z tXof)) fun l hl => by
          rw [stLanes_state _ _ _ _ (by omega), xofLanes8_sL z l (by omega), if_pos hl]; rfl])
      have e : dAfter8 sLF z 127 = 127 := by
        have := counter sLF z h.later.counts.2.1 h.later.counts.2.2 128 (by omega)
        rwa [hn] at this
      refine ⟨BitVec.eq_of_getLsbD_eq fun i hi => ?_,
        le_antisymm (nacc_le _ _) (hn.ge.trans (nacc_mono _ 128 128))⟩
      have bit : ∀ i < 64, (0x7f#64 <<< 56).getLsbD i = decide (56 ≤ i ∧ i < 63) := by decide
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_xor, bit i hi]
      by_cases c : 56 ≤ i ∧ i < 63
      · have := congrArg (·.testBit (i - 56)) e
        simp only [dAfter8, db8, testBit_bval, show i - 56 < 7 by omega, show 8 * (127 % 8) + (i - 56) = i by omega,
          decide_true, Bool.true_and, Nat.reduceDiv, Nat.reduceEqDiff, false_and, if_false] at this
        rw [sL_eq, this, (by decide : ∀ k < 7, Nat.testBit 127 k = true) _ (by omega)]
        simp [c]
      · simp [c]
  refine ⟨h.units, ?_⟩
  rw [slotCirc_rows, pairUp_ok]
  refine h.later.rows m h0 hg (fun x hx => ?_) hw hn
  simp only [selAnds, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
  rcases hx with (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) | rfl <;> rw [pushW_ok] <;> simp only [eval_xor, eval_wd, eval_kc, and_ones]
  · rw [h.next l hl, BitVec.xor_comm (z (st l tXof)) (_ &&& _), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · rw [h.mu l hl, BitVec.xor_comm (z (st l tMu)) (_ &&& _), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · exact cap.trans BitVec.zero_and.symm
end Filled

/-! ## The ring rows -/

theorem ring_rows {A : Fin 6 → Fin 5 → Ring.V} {t1 : Fin 6 → Circuit.Poly} {R : ℕ → ℕ → ℤ} {L : ℕ → W} {zz : Fin 5 → Circuit.Poly} {c : Circuit.Poly}
    (hA : ∀ (k : Fin 6), ∀ u < 256, (∀ m : Fin 5, R (5 * k + m) u = coef (rep (intt (A k m))) u) ∧
      R (30 + k) u = coef (fun n => -2 ^ 13 * t1 k n % q) u)
    (hz : ∀ (m : Fin 5) (u : Fin 256), Z L m u - 524091 = zz m u) (hc : ∀ u : Fin 256, plane L 250 u - plane L 251 u = c u)
    (hy : ∀ (k : Fin 6) (u : Fin 256), yv L k u + 1 ≡ 32 * line9 A zz c t1 k u [ZMOD 8380417])
    (ht : ∀ u < 256, R 36 u = bits L 252 4 u) : RingRows R L := by
  refine ⟨⟨fun k u => line9 A zz c t1 (.ofNat _ k) (.ofNat _ u), fun k hk u hu => ?_⟩, fun u hu => by rw [ht u hu, sub_self]⟩
  lift k to Fin 6 using hk
  lift u to Fin 256 using hu
  simp only [Fin.ofNat_val_eq_self]
  refine ⟨by have := (hy k u).sub_right 1; rwa [add_sub_cancel_right] at this, ?_⟩
  have e1 : ∑ m ∈ range 5, mulX 256 (R (5 * k + m)) (fun n => Z L m n - 524091) u =
      ∑ m, Hint.nmul (rep (intt (A k m))) (zz m) u := by
    rw [sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mulX_coef]
    exact mulX_congr u.2 (fun v hv => (hA k v hv).1 m) fun v hv => by simp only [coef, dif_pos hv, ← hz]
  have e2 : mulX 256 (R (30 + k)) (fun n => plane L 250 n + (q - 1) * plane L 251 n) u ≡
      -Hint.nmul c (fun j => 2 ^ d * t1 k j) u [ZMOD q] := by
    rw [← mulX_coef, mulX_comm u.2 (coef c), ← mulX_neg_left]
    refine mulX_modEq u.2 (fun v hv => ?_) fun v hv => ?_
    · rw [(hA k v hv).2]
      simp only [coef, dif_pos hv, d]
      exact (Int.mod_modEq _ _).trans (by rw [neg_mul])
    · simp only [coef, dif_pos hv, ← hc]
      exact Int.modEq_iff_dvd.2 ⟨-plane L 251 v, by ring⟩
  have e3 := Int.modEq_iff_dvd.2 (line9_coeff A zz c t1 k u)
  rw [e1]
  have := (Int.ModEq.trans (e2.add_left (∑ m, Hint.nmul (rep (intt (A k m))) (zz m) u))
    (b := _ - _) (c := line9 A zz c t1 k u) e3).sub_right (line9 A zz c t1 k u)
  rwa [sub_self] at this

theorem nibbles {z : ℕ → W} {x : List Octet} (h : ∀ i < 8, z (8176 + i) = Shake.laneOf x i) (h0 : ∀ i, 8184 ≤ i → z i = 0)
    {u : ℕ} (hu : u < 256) : bits (blk z) 252 4 u = if u < 128 then ((x.getD (u / 2) 0).val >>> (4 * (u % 2)) % 16 : ℕ) else 0 := by
  have pl (e : ℕ) (he : e < 4) : plane (blk z) (252 + e) u = bit ((z (8176 + u / 16)).getLsbD (4 * (u % 16) + e)) :=
    plane_eq z (by omega) (by omega)
  split_ifs with c
  · rw [Nat.shiftRight_eq_div_pow]
    refine bits_eq (n := 4) fun e he => ?_
    rw [pl e he, h _ (by omega), Shake.laneOf_getLsbD _ _ _ (by omega)]
    rw [show 8 * (u / 16) + (4 * (u % 16) + e) / 8 = u / 2 by omega, show (4 * (u % 16) + e) % 8 = 4 * (u % 2) + e by omega]
  · exact sum_eq_zero fun e he => by rw [pl e (mem_range.1 he), h0 _ (by omega)]; simp [bit]

end Aggregate.Full

namespace Aggregate.Built
open Aggregate.Full Aggregate.Circuit Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop Aggregate.Iop.Decode

theorem Proof.fills : Fills := by
  intro pk M sig b hM hb hv
  obtain ⟨z, zz, c, ⟨chk, hx, h0⟩, hz, hc, hy, e⟩ := fill_of (ok := fun z => (slotCirc M).check z ∧
      (∀ i < 8, z (8176 + i) = Shake.laneOf (Fips204.real.h pk 64) i) ∧ ∀ i, 8184 ≤ i → z i = 0)
    (by unfold capOf; split_ifs <;> omega) hb (fun pl => by
      obtain ⟨z, pl, hm, h0, h⟩ := laid (filled' M) pl (Shake.laneOf (Fips204.real.h pk 64))
      have tr : trB z = Fips204.real.h pk 64 := Flat.held' (Fips204.h_length _ _) hm
      refine ⟨z, pl, h.carries, by rw [← slot_ct z h.split.2.2.1, h.hashed hM, tr, Hash.shake_eq (_ ++ M)], fun hg hw c cap => ?_⟩
      have chk := h.meets hg hw (by rw [cap]; rfl)
      obtain ⟨c', a1, -, a2⟩ := (slot_sound M hM z chk).sib
      obtain rfl : c' = c := Option.some.inj (a1.symm.trans cap)
      exact ⟨⟨chk, hm, h0⟩, a2⟩) hv
  refine ⟨z, chk, fun S i hi hk => ring_rows (fun k u hu => ⟨fun m => ?_, ?_⟩) hz hc hy fun u hu => ?_,
    fun y s key mu j hj hk => ring_pub hj hz hc (hk ▸ hy), h0, e⟩
  all_goals simp only [Mod.Fidelity.End.rowsOf, Fidelity.Built.rowsOf, if_pos hi, hk]
  · have := k.2; have := m.2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by simp), if_neg (by omega), if_neg (by omega),
      show Fin.ofNat 6 ((5 * k + m) / 5) = k from Fin.ext (by simp only [Fin.val_ofNat]; omega),
      show Fin.ofNat 5 (5 * k + m) = m from Fin.ext (by simp only [Fin.val_ofNat]; omega),
      ← Std.pkDecode_fst]
  · have := k.2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by simp), if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel_left, Fin.ofNat_val_eq_self]
  · rw [nibbles hx h0 hu]
    simp [rowTR, hi, hk, Hash.shake_eq]

theorem Proof.fillable : Fillable := by
  obtain ⟨pk, sk, s, -, -, -, h⟩ := Fips204.Witness.signs_published.2.1
  rw [Fips204.verify, if_neg (by simp)] at h
  obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  exact ⟨pk, _, s, _, by decide +kernel, by decide +kernel, h1⟩

end Aggregate.Built
