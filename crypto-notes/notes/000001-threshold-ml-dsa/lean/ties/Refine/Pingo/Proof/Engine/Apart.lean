import Refine.Pingo.Statement.EngineOwn
import Refine.Pingo.Proof.Engine.Model
import Refine.Pingo.Proof.Engine.Stays
/-! # Distinct places, and one form for a reply -/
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
open Refine.Pingo.Rig (sentIn maskedPlaces width shown batch fairAt Drawn)
open Engine.Setting (last keep group)
variable {Γ : Family}

theorem fair_apart : Function.Injective (fairAt (Γ := Γ)) ∧ ∀ i, fairAt (Γ := Γ) i < 94 + Γ.row.nE := by
  refine ⟨?_, ?_⟩
  · rintro (⟨⟨t, _⟩, ⟨b, _⟩ | ⟨b, _⟩⟩ | ⟨b, _⟩) (⟨⟨t', _⟩, ⟨b', _⟩ | ⟨b', _⟩⟩ | ⟨b', _⟩) e <;> simp only [fairAt] at e
    all_goals first
      | (exfalso; omega)
      | (obtain rfl : t = t' := by omega
         obtain rfl : b = b' := by omega
         rfl)
      | (obtain rfl : b = b' := by omega
         rfl)
  · rintro (⟨t, b | s⟩ | s) <;> simp only [fairAt] <;> omega
theorem rows_clear {w i a i' a' : ℕ} (h : a < w) (h' : a' < w) : i = i' ∧ a = a' ∨ Clear (w * i + a, 1) (w * i' + a', 1) := by
  rcases lt_trichotomy i i' with l | rfl | l
  · have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt l); exact .inr (.inl (by dsimp only; rw [Nat.mul_succ] at this; omega))
  · unfold Clear; dsimp only; omega
  · have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt l); exact .inr (.inr (by dsimp only; rw [Nat.mul_succ] at this; omega))
theorem row_below {w i a k : ℕ} (h : a < w) (l : i < k) : w * i + a + 1 ≤ w * k := by
  have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt l); rw [Nat.mul_succ] at this; omega
theorem sums_apart (s : ℕ → ℕ) {i m j : ℕ} (h : m < s i) (l : i < j) : ∑ k ∈ range i, s k + m < ∑ k ∈ range j, s k := by
  have := Finset.sum_le_sum_of_subset (f := s) (Finset.range_subset_range.2 (Nat.succ_le_of_lt l))
  rw [Finset.sum_range_succ] at this; omega

theorem engineApart : EngineApart := by
  intro Γ R L hr hl h0 n j
  have ne : Γ.row.nE ≤ 21 := (by decide : ∀ r ∈ Coin.rows.take 10, r.nE ≤ 21) _ hr
  have mem (p : (Rig.circuit Γ).P) (h : ¬ (Rig.circuit Γ).Open p) : p ∈ maskedPlaces Γ :=
    List.mem_filter.2 ⟨Engine.Proof.Wires.order_mem ne p, by simpa using h⟩
  have most : n ≤ 2 ^ 16 := by simpa using L.nodup.length_le_card
  have wn : n ≤ 64 * ((n + 63) / 64) := by omega
  have atts : ∀ k < n, (Fin.ofNat (2 ^ 16) k : Rig.Att) ∈ L.atts := fun k hk => by
    have e : R.K.blocks * R.K.size = n := by have := congrArg List.length hl.2.1; simpa using this.symm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hl.2.1 ▸ List.mem_range.2 (e ▸ hk) : k ∈ L.atts.map (·.val))
    rwa [show Fin.ofNat (2 ^ 16) a.val = a from Fin.ext (Nat.mod_eq_of_lt a.2)]
  have below (a : Rig.Att) (h : a ∈ L.atts) : a.val < n := by
    have e : R.K.blocks * R.K.size = n := by have := congrArg List.length hl.2.1; simpa using this.symm
    exact e ▸ List.mem_range.1 (hl.2.1 ▸ List.mem_map_of_mem h)
  have ll : last L = 25 + Engine.levels (batch Γ n) + 1 := by
    simp [Engine.Setting.last, Engine.Setting.count, Engine.Setting.pairs, Rig.batch, List.length_flatMap, n, Engine.coinCircuit]
  have cnt : Engine.Setting.count L = batch Γ n := by
    simp [Engine.Setting.count, Engine.Setting.pairs, Rig.batch, List.length_flatMap, n]
  have b8 (i) : Engine.blocks (batch Γ n) i ≤ 8 := by
    unfold Engine.blocks Engine.span
    split
    · have up : batch Γ n ≤ 8 ^ Engine.levels (batch Γ n) := Nat.le_pow_clog (by norm_num) _
      have : 8 ^ Engine.levels (batch Γ n) ≤ 8 * 8 ^ (Engine.levels (batch Γ n) - 1) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have p : 0 < 8 ^ (Engine.levels (batch Γ n) - 1) := by positivity
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p).2 (by omega))
    · rfl
  have k14 (r) (h : ¬ r ≤ 25) : width Γ n r / 256 ≤ 14 := by
    rw [Rig.width, if_neg h]; split
    · have := b8 (r - 25); rw [Nat.mul_div_cancel_left _ (by norm_num), Rig.shown]; omega
    · norm_num
  refine ⟨fun x hx => ⟨fun f => ?_, fun y hy => ?_⟩, fun v t t' a b c d h => ?_, fun g U => ⟨?_, fun w => ?_, fun a s l => ?_⟩, fun g p => ⟨fun r => ?_, fun w => ?_⟩,
    fun r r' g g' h => ?_, fun r r1 r2 => ⟨fun e m hm => ?_, fun m => ?_⟩, fun y => ⟨R.τ.put y, ⟨put_length _ y, get_put _ y⟩, fun e q => by rw [← q.2, put_get _ e q.1]⟩⟩
  · rcases x with x | x | x
    · exact bitE_up R.τ _ _
    · exact bitE_up R.τ _ _
    · have e : (Drawn.spot (Γ := Γ) n (.inr (.inr x))).1 / 8 =
          8 * ((n + 63) / 64) * (94 + Γ.row.nE + (maskedPlaces Γ).length) + 32 * (∑ k ∈ range x.1, shown Γ n (k + 1) + x.2) :=
        Nat.div_eq_of_eq_mul_right (by norm_num) (by dsimp only [Drawn.spot]; ring)
      rw [Rig.found, if_neg (show ¬ (Drawn.spot (Γ := Γ) n (.inr (.inr x))).2 = 1 from (by norm_num : ¬ 256 = 1)), e]
      simp only [Rig.value, Engine.entry]
      rcases hx with q | q
      · have := b8 (x.1 + 1)
        have top : Engine.levels (batch Γ n) ≤ R.G.top := by
          have card : n ≤ @Fintype.card R.G.Att R.G.att := L.nodup.length_le_card
          unfold Engine.Setting.top Engine.levels Rig.batch
          refine Nat.clog_mono_right 8 ?_
          generalize @Fintype.card R.G.Att R.G.att = N at card ⊢
          exact Nat.succ_le_succ (Nat.mul_le_mul_left _ card)
        rw [if_neg q.1.ne, dif_pos (q.1.trans_le top), dif_pos (by have := q.2; unfold Rig.shown at this; omega)]; rfl
      · rw [q, if_pos rfl]; rfl
  · have i1 (p) (h) := List.idxOf_lt_length_of_mem (mem p h)
    rcases x with ⟨i, a⟩ | ⟨p, a⟩ | ⟨i, m⟩ <;> rcases y with ⟨i', a'⟩ | ⟨p', a'⟩ | ⟨i', m'⟩ <;> simp only [Drawn.Used, Drawn.spot] at hx hy ⊢
    · exact (rows_clear (hx.trans_le wn) (hy.trans_le wn)).imp_left fun q => by rw [fair_apart.1 q.1, Fin.ext q.2]
    · exact (rows_clear (hx.trans_le wn) (hy.1.trans_le wn)).imp_left fun q => by have := fair_apart.2 i; omega
    · exact .inr (.inl ((row_below (hx.trans_le wn) ((fair_apart.2 i).trans_le (Nat.le_add_right ..))).trans (Nat.le_add_right ..)))
    · exact (rows_clear (hx.1.trans_le wn) (hy.trans_le wn)).imp_left fun q => by have := fair_apart.2 i'; omega
    · exact (rows_clear (hx.1.trans_le wn) (hy.1.trans_le wn)).imp_left fun q => by
        rw [(List.idxOf_inj (mem p hx.2)).1 (Nat.add_left_cancel q.1), Fin.ext q.2]
    · exact .inr (.inl ((row_below (hx.1.trans_le wn) (Nat.add_lt_add_left (i1 p hx.2) _)).trans (Nat.le_add_right ..)))
    · exact .inr (.inr ((row_below (hy.trans_le wn) ((fair_apart.2 i').trans_le (Nat.le_add_right ..))).trans (Nat.le_add_right ..)))
    · exact .inr (.inr ((row_below (hy.1.trans_le wn) (Nat.add_lt_add_left (i1 p' hy.2) _)).trans (Nat.le_add_right ..)))
    · simp only [Prod.mk.injEq] at hx hy
      rcases lt_trichotomy i i' with l | rfl | l
      · have := sums_apart (fun k => shown Γ n (k + 1)) (m := m) (by omega) l
        exact .inr (.inl (by dsimp only; omega))
      · by_cases q : m = m'
        · exact .inl (by rw [q])
        · right; unfold Clear; dsimp only; omega
      · have := sums_apart (fun k => shown Γ n (k + 1)) (m := m') (by omega) l
        exact .inr (.inr (by dsimp only; omega))
  · have inj : Function.Injective (up R.τ.E) := (up R.τ.E).injective
    refine St.stays L v t t' j a b c d (fun A a ha => funext fun i => inj (h A (.inl (i, a)) (below a ha)))
      (fun A a ha p o => inj (h A (.inr (.inl (p, a))) ⟨below a ha, o⟩)) (fun A i m hi hm => ?_) fun A => ?_
    · rw [cnt] at hi hm
      have := h A (.inr (.inr (i, m))) (.inl ⟨hi, hm⟩)
      simpa only [Rig.value, if_neg hi.ne] using this
    · simpa only [Rig.value, if_true] using h A (.inr (.inr (_, 0))) (.inr rfl)
  · simp only [Rig.table, Ctx.ofGroup]
  · simp only [Rig.table, Ctx.ofGroup]
  · simp only [Rig.table, Ctx.ofGroup, Signer.bit]
  · simp only [Rig.table, j, Ctx.ofTwo, n]
  · simp only [Rig.table, j, Ctx.ofTwo]
  · have t : two r.val = two r'.val ∧ List.ofFn g = List.ofFn g' := h.elim (fun q => List.append_inj q (by rw [two_length, two_length]))
      fun q => (List.append_inj q (by rw [List.length_ofFn, List.length_ofFn])).symm
    refine ⟨Fin.ext ?_, List.ofFn_injective t.2⟩
    refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < 16
    · rw [← testBit_le 2 r i hi, ← testBit_le 2 r' i hi]; exact congrArg (fun b => (number b).testBit i) t.1
    · have p : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (r.2.trans_le p), Nat.testBit_lt_two_pow (r'.2.trans_le p)]
  · have hm : (if e.length = (width Γ n r + 7) / 8 ∧ number e < 2 ^ width Γ n r then some (R.decode n r e) else none) = some m := hm
    split_ifs at hm with c
    cases hm
    refine bytes_ext (by rw [encode_length, c.1]) fun i hi => ?_
    rw [encode_length] at hi
    by_cases q : i < width Γ n r
    · by_cases h : r ≤ 25
      · have w : width Γ n r = (sentIn Γ r).length * n := by rw [Rig.width, if_pos h]
        have hj : i / n < (sentIn Γ r).length := (Nat.div_lt_iff_lt_mul h0).2 (w ▸ q)
        have hk := Nat.mod_lt i h0
        rw [← Nat.div_add_mod' i n, encode_bit R h _ _ _ hj hk]
        show decide ((((number e).testBit ((sentIn Γ r).idxOf _ * n + (i % n % 2 ^ 16))).toNat : Bit) = 1) = _
        rw [(sentIn_nodup r).idxOf_getElem, Nat.mod_eq_of_lt (hk.trans_le most : i % n < 2 ^ 16)]
        generalize (number e).testBit _ = y
        revert y; decide
      · obtain ⟨w, hw⟩ := width_dvd (Γ := Γ) (n := n) h
        have := k14 r h
        have ht := Nat.mod_lt i (show 0 < 256 by norm_num)
        rw [← Nat.div_add_mod i 256, encode_elt R h _ _ _ (by omega) ht, ← chunk_bit _ _ _ ht, Engine.entry, dif_pos (by omega)]
        show (number (R.τ.put (R.τ.get _))).testBit _ = _
        rw [put_get _ _ (by simp; omega)]
    · rw [encode_past R _ i (by omega) hi, Nat.testBit_lt_two_pow (c.2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · have fit : number (R.encode n r m) < 2 ^ width Γ n r := Nat.lt_pow_two_of_testBit _ fun i hi => by
      by_cases q : i < 8 * ((width Γ n r + 7) / 8)
      · exact encode_past R m i hi q
      · rw [testBit_number, List.getD_eq_default _ _ (by rw [encode_length]; omega)]; simp
    refine ⟨R.decode n r (R.encode n r m), if_pos ⟨encode_length R m, fit⟩, Prod.ext (funext fun p => funext fun a => ?_) (funext fun k => ?_)⟩
    · simp only [keep]
      split_ifs with c
      · have r25 : r ≤ 25 := c.1 ▸ (Engine.Proof.Wires.round_range ne p).2
        have hp : p ∈ sentIn Γ r := List.mem_filter.2 ⟨Engine.Proof.Wires.order_mem ne p, by simpa using c.1⟩
        have e := encode_bit R r25 m _ _ (List.idxOf_lt_length_of_mem hp) (below a c.2)
        have e2 : (Fin.ofNat (2 ^ 16) a.val : Rig.Att) = a := Fin.ext (Nat.mod_eq_of_lt a.2)
        simp only [Rig.decode, e, List.getElem_idxOf, e2]
        generalize m.1 p a = x
        revert x; decide
      · rfl
    · simp only [keep]
      split_ifs with c
      · have h : ¬ r ≤ 25 := by rcases c with c | c; exacts [c.1.1.not_ge, by omega]
        have hk : k.val < width Γ n r / 256 := by
          rw [Rig.width, if_neg h]
          rcases c with c | c
          · rw [if_pos (by have := c.1.2; omega), Nat.mul_div_cancel_left _ (by norm_num), Rig.shown, ← cnt]; exact c.2
          · rw [if_neg (by omega), c.2]; norm_num
        obtain ⟨w, hw⟩ := width_dvd (Γ := Γ) (n := n) h
        show R.τ.get _ = _
        rw [← get_put R.τ (m.2 k)]
        refine congrArg _ (bytes_ext (by simp [encode_length, put_length]; omega) fun i hi => ?_)
        have hi : i < 256 := by simp at hi; omega
        rw [chunk_bit _ _ _ hi, encode_elt R h _ _ _ hk hi, Engine.entry, dif_pos k.2]
      · rfl

end Refine.Pingo.Eng
