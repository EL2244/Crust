import Refine.Pingo.Proof.Engine.Send
import Refine.Pingo.Proof.Engine.TakeLoops
/-! # The step on a reply -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Refine.Pingo.Rig (sentIn maskedPlaces width shown batch)
open Engine.Setting (last replies claim toward shownCoins points delta IsLevel reply coins weight keep)
variable {Γ : Family} {R : Rig Γ} {L : R.G.Lay} {p : Parts} {n : ℕ} (c : Ctx R L p n) {e : Engine} {v : R.G.View}

/-- What a step gives. -/
def Gave (R : Rig Γ) (L : R.G.Lay) (p : Parts) (n : ℕ) : Next → R.G.View × Bytes ⊕ List ℕ × Bytes → Prop
  | .Send e' out, .inl y => Holds R L p n e' y.1 ∧ bytes out.val = y.2
  | .Pass k, .inr y => nats k.masked.val = y.1 ∧ bytes k.digest.val = y.2
  | _, _ => False
theorem wipe_elt (y : ext.Ext) : ∃ z, ext.Ext.Insts.ZeroizeZeroize.zeroize y = ok z := by
  obtain ⟨m, hm⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) y
  exact ⟨m, by simp [ext.Ext.Insts.ZeroizeZeroize.zeroize, hm]⟩
theorem shl_one (hw : Words64) (t : ℕ) (h : t ≤ 27) : 1 <<< t % Usize.size = 2 ^ t := by
  rw [Nat.one_shiftLeft]
  refine Nat.mod_eq_of_lt ?_
  rw [Usize.size, Usize.numBits, UScalarTy.numBits, hw]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
theorem rounds_val : circuit.ROUNDS.val = 25 := by simp [circuit.ROUNDS]
include c

/-- The fields after advance. -/
theorem advanced (h : Frame R p n e v) (hv : v.len < last L) (rule) (st) (x : Slice U8) (hx : x.length < 2 ^ 32) :
    Engine.advance { e with stage := st } rule x ⦃ s e' => Frame R p n e' (after L v (bytes x.val)) ∧ e'.at = e.at ∧ e'.masked = e.masked ∧
      e'.drawn = e.drawn ∧ Gives s (stream cshake "pingo/coin-chain" [two (v.len + 1), List.ofFn v.now, bytes x.val]) 64 ⦄ := by
  have := c.last_eq; have := c.plan.2.1; have := h.round
  refine spec_mono (advance_spec c.words _ rule x hx (by dsimp only; omega)) ?_
  rintro ⟨s, _⟩ ⟨h1, g, k, rfl, h2, h3⟩
  dsimp only at h1 h2 h3
  rw [h.round, h.digest] at h1 h2
  exact ⟨⟨h.layout, h.order, h.drawn, by rw [after_len]; dsimp only; omega, by rw [after_now]; exact h2⟩, rfl, rfl, rfl, h1⟩

theorem Ctx.small : batch Γ n < 2 ^ 28 := by
  have := Nat.mul_le_mul (counts c.parts.row).2.1 c.most; rw [batch]; omega
theorem Ctx.size_le (i : ℕ) : Engine.size (batch Γ n) i ≤ batch Γ n := by
  have := Nat.mul_le_mul (counts c.parts.row).1 c.pos
  unfold Engine.size; split
  · exact le_rfl
  · exact (Nat.pow_le_pow_right (by norm_num) (show _ ≤ Engine.levels (batch Γ n) - 1 by omega)).trans
      (Nat.pow_pred_clog_lt_self (by norm_num) (by rw [batch]; omega)).le
theorem rows_products (I : Points Γ R.τ) :
    (((Rig.circuit Γ).order.map (rowOf R I)).map (·.1.length)).sum = (Rig.circuit Γ).products.length := by
  simp [Engine.Circuit.products, List.length_flatMap, rowOf, Function.comp_def]

set_option maxHeartbeats 2000000 in
theorem take_spec' (h : Holds R L p n e v) (x : Slice U8) : Engine.take e p x ⦃ r => Res (Gave R L p n) r (R.stepOn L v (bytes x.val)) ⦄ := by
  have big := @usize_big
  obtain ⟨fr, st⟩ := h
  have le := c.last_eq; have pl := c.plan; have most := c.most; have rd := fr.round; have rv := rounds_val
  have wl := c.words_lt; have cn := counts c.parts.row
  unfold Engine.take
  step with count_spec c fr.layout as ⟨m, hm⟩
  step with message_bits_spec c fr.layout e.round (by omega) as ⟨w, hw, hw'⟩
  step with fits_spec x w hw' as ⟨b, hb⟩
  rw [hw, rd] at hb
  have lb : (bytes x.val).length = x.length := by simp [bytes]
  have ft : b = true ↔ Fits Γ L.atts.length (v.len + 1) (bytes x.val) := by rw [hb, Fits, c.len, lb]
  split
  swap
  · refine (spec_ok _).2 ?_
    by_cases hv : v.len < last L
    · rw [stepOn_lt hv, if_neg (by rwa [← ft])]; rfl
    · have wd : width Γ n (v.len + 1) = 256 := by rw [width, if_neg (by omega), if_neg (by omega)]
      rw [Rig.stepOn, if_neg hv, if_pos]; · rfl
      intro l
      refine ‹¬ b = true› (hb.2 ⟨by rw [wd, ← lb, l], ?_⟩)
      rw [wd]; exact (number_lt _).trans_eq (by rw [l]; norm_num)
  have fits := ft.1 ‹_›
  obtain ⟨f1, f2⟩ := hb.1 ‹_›
  have xl : x.length < 2 ^ 32 := by rw [hw, rd] at hw'; omega
  step with levels_spec c fr.layout as ⟨P, hP⟩
  obtain ⟨pl1, pl2⟩ := plan_get hP
  rcases hs : e.stage with ⟨k, waiting, lines⟩ | k | own | _ <;> rw [hs] at st <;> dsimp only at st ⊢
  · obtain ⟨s1, s2, s3, s4, s5⟩ := st
    have hv : v.len < last L := by omega
    have old (j q) (hq : (Rig.circuit Γ).round q < v.len + 1) : (pointsOf R L (after L v (bytes x.val))).e j q = (pointsOf R L v).e j q :=
      c.old v _ _ q (by omega)
    rw [stepOn_lt hv, if_pos fits, if_neg fun h => absurd h.1.1 (by show ¬ 25 < _; omega)]
    have split := filter_step (Rig.circuit Γ).round v.len _ order_sorted
    have ln := List.length_filter_le (fun q => decide ((Rig.circuit Γ).round q ≤ v.len + 1)) (Rig.circuit Γ).order
    rw [split, List.length_append] at ln
    have ii : alloc.vec.IntoIteratorVec.into_iter waiting = ok (show alloc.vec.into_iter.IntoIter _ from waiting) := rfl
    rw [ii, bind_tc_ok]
    step with fill_spec c v x m hm k waiting lines ((Rig.circuit Γ).order.filter fun q => (Rig.circuit Γ).round q ≤ v.len)
      (s2.congr rfl rfl old)
      ((List.forall₂_and_left _ _).1 ((List.forall₂_iff_zip.2 ⟨s3.length_eq, fun {a q} hz => by
        have g := (List.forall₂_iff_zip.1 s3).2 hz
        have r : (Rig.circuit Γ).round q = v.len + 1 := of_decide_eq_true (List.mem_filter.1 (List.of_mem_zip hz).2).2
        exact ⟨trivial, IsOutput.congr c.parts.row g.1 rfl rfl fun j y hy => old j y (r ▸ hy), g.2⟩⟩ : List.Forall₂ (fun a q => True ∧ _) _ _))).2
      (by rw [List.map_congr_left fun q hq => c.row_old v _ q (of_decide_eq_true (List.mem_filter.1 hq).2)]; exact s4)
      (by exact ln.trans cn.2.2.1) (by rw [width, if_pos (by omega)] at f1; omega) as ⟨k', lines', g1, g2⟩
    step with advanced c fr hv _ _ x xl as ⟨s, e1, a1, a2, a3, a4, a5⟩
    have rdy := g1.done
    have lns : Lines R L n (after L v (bytes x.val)) lines'.val (after L v (bytes x.val)).len := by
      rw [Lines, after_len, split]; exact g2
    split
    · step with send_circuit_spec c a1 (by rw [after_len]; scalar_tac) k' (by rw [after_len]; exact rdy) lines' lns
        (by rw [after_len, a2]; exact s5) as ⟨e2, out, b1, b2⟩
      exact ⟨b1, b2⟩
    · have l24 : v.len = 24 := by scalar_tac
      rw [l24] at rdy s5
      have s5 : e.at.val = rowsBelow Γ 26 * wide n := s5
      step with masked_spec k'.shown.deref m (fun l j => (pointsOf R L (after L v (bytes x.val))).e j ((Rig.circuit Γ).out l))
        (by rw [hm]; simpa using rdy.shown) as ⟨mk, hmk⟩
      have dw : drawnWords Γ n = rowsBelow Γ 26 * wide n + 4 * (offset Γ n (Engine.levels (batch Γ n)) + 1) := rfl
      step with last_loop c P hP e1.at (by rw [a2, s5]; omega) as ⟨la, hla⟩
      rw [a2, s5] at hla
      simp only [Engine.holds, bind_tc_ok, if_true]
      step with element_spec c.words a1.drawn la (by omega) (by omega) as ⟨lm, hlm⟩
      rw [hla, ← c.last_mask] at hlm
      rw [Lines, after_len, l24, c.all] at lns
      step with batch_spec R.τ lines'.deref _ m s _ 64 lm (by rw [hm]; exact c.pos) (by omega) (by rw [hm, deref_val]; exact lns)
        (by rw [rows_products c]; exact cn.2.1) a5 as ⟨r, s', cl, d1, d2, d3⟩
      rw [hm, hlm, rows_products c, c.batch_eq _ _ fun q j hj => by
        rw [Engine.Setting.weight, show R.G.circ.depth = v.len + 1 from by show 25 = _; omega, after_coins]
        have : (Rig.circuit Γ).order.idxOf q < 2 ^ 10 := (List.idxOf_lt_length_of_mem (c.reads.2.1 q)).trans_le cn.2.2.1
        have t := Nat.mul_le_mul this.le most
        simp only [Rig.chain, Fin.ofNat, c.len]
        rw [show L.atts.idxOf (⟨j % 2 ^ 16, _⟩ : Rig.Att) = j from c.idx hj, Nat.mod_eq_of_lt (by omega)]] at d3
      subst d1
      simp only [branch_ok, bind_tc_ok]
      have ck : Checks R L n { e1 with masked := mk } (after L v (bytes x.val)) cl := by
        refine ⟨by rw [after_len]; omega, by rw [after_len]; omega, by rw [after_len, l24]; exact d3, by rw [after_len, l24]; simpa using d2,
          by rw [after_len, l24]; simpa [offset, a2] using s5, ?_⟩
        rw [Coins, c.atts, List.map_map, ← hm]; exact hmk
      step with send_check_spec c (e := { e1 with masked := mk }) ⟨a1.1, a1.2, a1.3, a1.4, a1.5⟩ cl ck as ⟨out, ho⟩
      exact ⟨⟨⟨a1.1, a1.2, a1.3, a1.4, a1.5⟩, ck⟩, ho⟩
  · obtain ⟨s1, hv, s3, s4, s5, s6⟩ := st
    obtain ⟨i, hi⟩ : ∃ i, v.len = 25 + i := ⟨v.len - 25, by omega⟩
    rw [hi, Nat.add_sub_cancel_left] at s3 s5
    rw [stepOn_lt hv, if_pos fits]
    step with advanced c fr hv _ _ x xl as ⟨s, e1, a1, a2, a3, a4, a5⟩
    step with element_of_spec R.τ a5 as ⟨γ, s', hγ⟩
    have cγ : extVal R.τ γ = (R.chain (.chain (v.len + 1) v.now (bytes x.val))).2 0 := hγ
    step as ⟨i1, h1⟩
    step as ⟨lv, h2⟩
    have hl : lv.val = i := by omega
    have cs : Coins R L e1 (after L v (bytes x.val)) := by rw [Coins, a3, c.coins_old v _ s1]; exact s6
    have sm := c.small
    have a2v : e1.at.val = e.at.val := by rw [a2]
    have pv : P.len.val = Engine.levels (batch Γ n) := by rw [← pl1]; simp
    split
    · have il : i < Engine.levels (batch Γ n) := by have t : lv.val < P.len.val := ‹lv < P.len›; omega
      obtain ⟨⟨b2, b8⟩, z1, z2⟩ := pl.2.2.2 i il
      have lev : IsLevel L (v.len + 1) := ⟨by show 25 < _; omega, by omega⟩
      simp only [Engine.holds, bind_tc_ok, if_true]
      step with is_node_spec R.τ γ as ⟨nd, hnd⟩
      rw [cγ] at hnd
      split
      · rw [if_pos ⟨lev, hnd.1 ‹_›⟩]; exact (spec_ok _).2 rfl
      rw [if_neg fun h => ‹¬ nd = true› (hnd.2 h.2)]
      have wd : width Γ n (v.len + 1) = 256 * (2 * Engine.blocks (batch Γ n) (i + 1) - 2) := by
        rw [width, if_neg (by omega), if_pos (by omega), Rig.shown, show v.len + 1 - 25 = i + 1 by omega]
      rw [wd] at f1
      have of1 : offset Γ n (i + 1) = offset Γ n i + (2 * Engine.blocks (batch Γ n) (i + 1) - 2) := Finset.sum_range_succ ..
      have of2 := offset_mono (Γ := Γ) (n := n) (show i + 1 ≤ Engine.levels (batch Γ n) from il)
      have dw : drawnWords Γ n = rowsBelow Γ 26 * wide n + 4 * (offset Γ n (Engine.levels (batch Γ n)) + 1) := rfl
      step as ⟨q0, _⟩
      step as ⟨q, hq⟩
      have hq : q.val = 2 * Engine.blocks (batch Γ n) (i + 1) - 2 := by
        have t : x.len.val = x.length := by simp
        omega
      step with shown_loop c.words e1 a1.drawn (by omega) x q (by omega) (by omega) (alloc.vec.Vec.with_capacity _ q0) rfl as ⟨e2, sh, he, hsh⟩
      subst he
      have sl : sh.val.length = q.val := by simpa using congrArg List.length hsh
      step as ⟨t1, g1⟩; step as ⟨t2, g2⟩
      step as ⟨bk, g3⟩
      have g3 : bk.val = Engine.blocks (batch Γ n) (i + 1) := by rw [g3, pl2, hl]
      step as ⟨t3, g4⟩; step as ⟨t4, g5⟩; step as ⟨t5, g6⟩
      have t5l : t5.val ≤ 27 := by omega
      have bits : t5.val < System.Platform.numBits := by rw [c.words]; omega
      step as ⟨sz, g7⟩
      have g7 : sz.val = Engine.span (batch Γ n) (i + 1) := by
        rw [g7, shl_one c.words _ t5l, g6, pow_mul, Engine.span]
        congr 1; omega
      have szb := c.size_le i
      step with fold_spec R.τ s3 bk sz ⟨by omega, by omega⟩ ⟨by omega, by rw [g3, g7]; exact z2, by omega, by rw [g7]; exact Nat.pow_pos (by norm_num)⟩
        (fun h => by
          have : i = 0 := by have := s4.1 h; omega
          rw [g7, Engine.span, this, show Engine.levels (batch Γ n) - (0 + 1) = (Engine.levels (batch Γ n) - 3) + 2 by omega, pow_add]
          exact Dvd.dvd.mul_left (by norm_num) _) sh.deref
        (fun m => Engine.entry (reply (after L v (bytes x.val)).seen (25 + i + 1)).2 (m - 1) + (mine R L v).level (i + 1) m)
        (by
          rw [deref_val, hsh, hq, g3]
          refine List.map_congr_left fun m hm => ?_
          have hm := List.mem_range.1 hm
          rw [c.level v il (by omega), ← hi, after_reply, Nat.add_sub_cancel, Engine.entry, dif_pos (show m < 14 by omega), a2, s5]
          refine congrArg₂ (· + ·) (if_pos (.inl ⟨lev, ?_⟩)).symm (by rw [show ∀ a b c : ℕ, a + 4 * b + 4 * c = a + 4 * (b + c) by intros; ring]; rfl)
          rw [c.count_eq, show v.len + 1 - R.G.circ.depth = i + 1 by show _ - 25 = _; omega]; exact hm) γ as ⟨d, r, d1, d2, d3⟩
      subst d1
      step with wipe_any ext.Ext.Insts.ZeroizeZeroize wipe_elt sh as ⟨_⟩
      simp only [branch_ok, bind_tc_ok]
      have ck : Checks R L n { e2 with «at» := t2 } (after L v (bytes x.val)) d := by
        refine ⟨by rw [after_len]; omega, by rw [after_len]; omega, ?_, by rw [after_len]; exact ⟨fun h => (d2 h).elim, by omega⟩,
          by rw [after_len, show v.len + 1 - 25 = i + 1 by omega]; dsimp only; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at g1; omega, cs⟩
        rw [after_len, show v.len + 1 - 25 = i + 1 by omega, Engine.size, if_neg (by omega), Engine.Setting.claim, c.count_eq,
          c.claim_old v _ (by omega), ← g3, ← g7, show coins _ (R.G.circ.depth + i + 1) = coins _ (v.len + 1) from by rw [hi]; rfl, after_coins]
        rw [cγ] at d3; exact d3
      step with send_check_spec c (e := { e2 with «at» := t2 }) ⟨a1.1, a1.2, a1.3, a1.4, a1.5⟩ d ck as ⟨out, ho⟩
      exact ⟨⟨⟨a1.1, a1.2, a1.3, a1.4, a1.5⟩, ck⟩, ho⟩
    · have il : i = Engine.levels (batch Γ n) := by have t : ¬ lv.val < P.len.val := ‹¬ lv < P.len›; omega
      rw [if_neg fun h => absurd h.1.2 (by omega)]
      have wd : width Γ n (v.len + 1) = 256 := by rw [width, if_neg (by omega), if_neg (by omega)]
      rw [wd] at f1
      step with decode_spec R.τ x (by omega) as ⟨y, hy⟩
      step with error_spec R.τ s3 (by rw [Engine.size, if_neg (by omega)]; exact Nat.pow_pos (by norm_num))
        (fun h => by have := s4.1 h; omega) y γ as ⟨er, her⟩
      have al : (after L v (bytes x.val)).len = last L := by rw [after_len]; omega
      step with send_verdict_spec c a1 al er (by
        rw [her, delta, c.count_eq, c.claim_old v _ (by omega), ← il, show last L = v.len + 1 by omega, after_reply, after_coins, cγ, hy]
        exact congrArg₂ _ (if_pos (.inr ⟨by omega, rfl⟩)).symm rfl) as ⟨own, out, o1, o2⟩
      obtain ⟨_, hz⟩ := wipe_elt er
      simp only [hz, zeroize.Zeroizing.new, bind_tc_ok]
      exact (spec_ok _).2 ⟨⟨⟨a1.1, a1.2, a1.3, a1.4, a1.5⟩, al, o1, cs⟩, o2⟩
  · obtain ⟨s1, s2, s3⟩ := st
    have wd : width Γ n (v.len + 1) = 256 := by rw [width, if_neg (by omega), if_neg (by omega)]
    rw [wd] at f1
    rw [Rig.stepOn, if_neg (by omega), if_neg (by omega)]
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step with decode_spec R.τ x (by omega) as ⟨y, hy⟩
    rw [List.take_of_length_le (by omega)] at hy
    step with ext_plus_spec R.τ own.val y as ⟨g, hg⟩
    step with differs_loop R.τ g as ⟨d, hd⟩
    step as ⟨d', hd'⟩
    simp only [ct.open, bind_tc_ok]
    rw [hg, s2, hy, CharTwo.add_eq_zero] at hd
    split
    · rw [if_neg fun h => by
        have := hd.2 h.symm
        have t : (d' != 0#u32) = true := ‹_›
        rw [hd', show d = 0#u32 from UScalar.eq_of_val_eq this] at t; cases t]; exact (spec_ok _).2 rfl
    · rw [if_pos (hd.1 (by
        have t : ¬ (d' != 0#u32) = true := ‹_›
        rw [hd'] at t; simpa using t)).symm]; exact (spec_ok _).2 ⟨s3, fr.digest⟩

theorem take_spec (h : Holds R L p n e v) (x : Slice U8) : Engine.take e p x ⦃ r => Res (fun
    | .Send e' out, .inl y => Holds R L p n e' y.1 ∧ bytes out.val = y.2
    | .Pass k, .inr y => nats k.masked.val = y.1 ∧ bytes k.digest.val = y.2
    | _, _ => False) r (R.stepOn L v (bytes x.val)) ⦄ := take_spec' c h x

end Refine.Pingo.Eng
