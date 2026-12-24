import Refine.Pingo.Proof.Rests.Check
import Refine.Pingo.Statement.Keys
/-! # The key check on all active sets -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Coin (Row)
namespace Rs
open Finset
abbrev Longs := zeroize.Zeroizing (alloc.vec.Vec I64)
theorem carry_loop (v : Longs) (lv : v.val.length = 2816) (out : Slice Poly) (lo : out.length = 11) :
    keygen.KeyGen.check_loop0_loop0_loop0 ⟨0#usize, 2816#usize⟩ v out ⦃ y => y.val.length = 2816 ∧
      ∀ c < 2816, (y.val.val[c]!).val = ((v.val.val[c]!).val + get out.val (c / 256) (c % 256)).bmod (2 ^ 64) ⦄ := by
  unfold keygen.KeyGen.check_loop0_loop0_loop0
  refine index_loop _ (fun n (y : Longs) => y.val.length = 2816 ∧ ∀ c < 2816, (y.val.val[c]!).val =
    if c < n then ((v.val.val[c]!).val + get out.val (c / 256) (c % 256)).bmod (2 ^ 64) else (v.val.val[c]!).val) _ _ _ _ (by simp) ⟨lv, by simp⟩ ?_ ?_
  · rintro c it it' y hc e ⟨h1, h2⟩
    simp only [keygen.KeyGen.check_loop0_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    have hc : c.val < 2816 := hc
    step with Sto.uget y.val c (by show _ < y.val.length; omega) as ⟨x, ex⟩
    step as ⟨j, ej⟩; step as ⟨t, et⟩
    step with Sto.sget out j (by show _ < out.length; omega) as ⟨a, ea⟩
    step with Sto.aget a t (by simp; omega) as ⟨u, eu⟩
    step with Sto.umut y.val c (by show _ < y.val.length; omega) as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simpa [hb] using h1, fun b hb' => ?_⟩
    rw [hb, Sto.bang_set _ _ _ _ (by show _ < y.val.length; omega)]
    split
    · next q =>
      have w : (IScalar.cast .I64 u).val = u.val := by scalar_tac
      rw [q, if_pos (by omega), core.num.I64.wrapping_add_val_eq, w, ex, h2 c hc, if_neg (by omega), get, eu, ea, ej, et]
    · rw [h2 b hb']; simp only [show b < c.val + 1 ↔ b < c.val by omega]
  · rintro it it' y e ⟨h1, h2⟩
    simp only [keygen.KeyGen.check_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun c hc => by simpa [hc] using h2 c hc⟩

variable {ρ : Row} (k : Keyed ρ)
def carriedTo (b c : ℕ) : ℤ := ∑ a ∈ range b, if dealer ρ k.held[a]! = k.i then pc k k.held[a]! (c / 256) (c % 256) else 0
/-- The state after b pieces. -/
def Stored' (R₀ R : ramp.rests.Rests) (v : Longs) (b : ℕ) : Prop := R.sums = R₀.sums ∧ R.scale = R₀.scale ∧ R.at = R₀.at ∧ R.outside.val.val = 0 ∧
  Room R (2 ^ 20 < (rampOf ρ).piece.1) k.held.length (fun _ => True) ∧ v.val.length = 2816 ∧ (k.Good →
    (∀ j < 11, ∀ a < b, ∀ t < 256, cell R (2 ^ 20 < (rampOf ρ).piece.1) j (256 * a + t) = pc k k.held[a]! j t) ∧
    ∀ c < 2816, (v.val.val[c]!).val = carriedTo k b c)
theorem pc_le (h : ρ ∈ Coin.rows.take 10) (H j t : ℕ) : |pc k H j t| ≤ 2 ^ 20 := by
  obtain ⟨-, -, b, -⟩ := Rp.draws_of ρ h
  unfold pc; split
  · exact ((draw_le k h j t).1 _).trans (max_le (b _ (by simp)).le (b _ (by simp)).le)
  · simp
theorem carried_le (h : ρ ∈ Coin.rows.take 10) (b c : ℕ) : |carriedTo k b c| ≤ b * 2 ^ 20 :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 20) fun a _ => by split; exacts [pc_le k h .., by simp]).trans_eq (by simp))
theorem chunk_loop (hw : Words64) (h : ρ ∈ Coin.rows.take 10) (R₀ R : ramp.rests.Rests) (v : Longs) (i : Usize) (hi : i.val = k.i) (ds : alloc.vec.Vec Usize)
    (hd : nats ds.val = k.held.map (dealer ρ)) (a b : Usize) (ab : a.val ≤ b.val) (b16 : b.val ≤ a.val + 16) (bn : b.val ≤ k.held.length)
    (P : zeroize.Zeroizing (alloc.vec.Vec Poly)) (lP : P.val.length = 176)
    (hP : ∀ m < b.val - a.val, (∀ p ∈ (P.val.val.drop (11 * m)).take 11, ∀ v ∈ p.val, |v.val| < 2 ^ 20 ∧ ((rampOf ρ).piece.1 ≤ 2 ^ 20 → |v.val| < 2 ^ 15)) ∧
      ∀ V : Sets ρ.N (ρ.active - 1), word V.1ᶜ = k.held[a.val + m]! → ∀ x ∈ k.piece V, HoldsPair ((P.val.val.drop (11 * m)).take 11) x)
    (hk : Stored' k R₀ R v a.val) : keygen.KeyGen.check_loop0_loop0 ⟨a, b⟩ i ds R P v a ⦃ R' v' => Stored' k R₀ R' v' b.val ⦄ := by
  obtain ⟨n0, n1⟩ := held_count k h
  have ld : ds.val.length = k.held.length := by simpa [nats] using congrArg List.length hd
  unfold keygen.KeyGen.check_loop0_loop0
  refine index_loop _ (fun m (x : ramp.rests.Rests × Longs) => a.val ≤ m ∧ Stored' k R₀ x.1 x.2 m) _ _ _ _ ab ⟨le_rfl, hk⟩ ?_ ?_
  · rintro m it it' ⟨S, w⟩ hm e ⟨am, k1, k2, k3, k4, k5, k6, k7⟩
    simp only [keygen.KeyGen.check_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Dr.L_eq, Dr.K_eq,
      Dr.eleven, Sto.size_eq]
    dsimp only at k1 k2 k3 k4 k5 k6 k7
    have big := hw.max
    step as ⟨p, ep⟩
    step with Usize.mul_spec (x := 11#usize) (y := p) (by show 11 * p.val ≤ _; omega) as ⟨q, eq⟩
    step as ⟨p', ep'⟩
    step with Usize.add_spec (x := p') (y := 1#usize) (by show p'.val + 1 ≤ _; omega) as ⟨r, er⟩
    step with Usize.mul_spec (x := 11#usize) (y := r) (by show 11 * r.val ≤ _; omega) as ⟨q', eq'⟩
    simp only [alloc.vec.Vec.index]
    refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨q, q'⟩ P.val.slice (show q.val ≤ q'.val by omega) (by show q'.val ≤ P.val.length; omega)) ?_
    rintro out ⟨eo, lo⟩
    replace eo : out.val = (P.val.val.drop (11 * (m.val - a.val))).take 11 := by
      rw [eo, List.slice]; show (P.val.val.drop q.val).take (q'.val - q.val) = _; congr 2 <;> omega
    replace lo : out.length = 11 := by rw [lo]; show q'.val - q.val = 11; omega
    obtain ⟨p1, p2⟩ := hP (m.val - a.val) (by omega)
    rw [← eo] at p1 p2
    rw [show a.val + (m.val - a.val) = m.val by omega] at p2
    have val (g : k.Good) (j t) (hj : j < 11) (ht : t < 256) : ((out.val[j]!).val[t]!).val = pc k k.held[m.val]! j t := by
      obtain ⟨V, v1, v2, -⟩ := idle_of k h (show m.val < _ by omega)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (g.1 V v1)
      rw [← v2, pc_word, show k.draw.piece V = x by simp [Keyed.draw, hx]]
      exact held_pair (p2 V v2 x hx) hj ht
    step with put_spec hw S _ _ n1 k5 m (by omega) out lo k4 (fun j hj t ht => by
      have := p1 _ (Sto.bang_mem (i := j) (by simp at lo; omega)) _ (Sto.bang_mem (i := t) (by simpa using ht))
      exact ⟨this.1, fun c => this.2 (by omega)⟩) as ⟨S', f1, f2, f3, f4, f5, f6⟩
    have cells (g : k.Good) : ∀ j < 11, ∀ a < m.val + 1, ∀ t < 256, cell S' (2 ^ 20 < (rampOf ρ).piece.1) j (256 * a + t) = pc k k.held[a]! j t := fun j hj c hc t ht => by
      rw [f6 j hj]; split
      · rw [show c = m.val by omega, Nat.add_sub_cancel_left, val g j t hj ht]
      · exact (k7 g).1 j hj c (by omega) t ht
    refine spec_bind (Sto.vget ds m (by omega)) fun dl edl => ?_
    have dv : dl.val = dealer ρ k.held[m.val]! := by
      have := congrArg (fun l : List ℕ => l[m.val]?) hd
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show m.val < ds.val.length by omega),
        List.getElem?_eq_getElem (show m.val < k.held.length by omega), Option.map_some, Option.some.injEq] at this
      rw [edl, getElem!_pos ds.val m.val (by omega), this, getElem!_pos k.held m.val (by omega)]
    split
    · next c =>
      step with carry_loop w k6 out lo as ⟨w', w1, w2⟩
      refine ⟨(_, _), rfl, by omega, f1.trans k1, f2.trans k2, f3.trans k3, f4, f5, w1, fun g => ⟨cells g, fun t ht => ?_⟩⟩
      have := abs_le.1 (carried_le k h (m.val + 1) t)
      rw [w2 t ht, (k7 g).2 t ht, get, val g _ _ (by omega) (by omega)]
      have s : carriedTo k (m.val + 1) t = carriedTo k m.val t + pc k k.held[m.val]! (t / 256) (t % 256) := by
        rw [carriedTo, sum_range_succ, if_pos (by rw [← dv, ← hi, c])]; rfl
      rw [← s]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    · next c =>
      refine (spec_ok _).2 ⟨(_, _), rfl, by omega, f1.trans k1, f2.trans k2, f3.trans k3, f4, f5, k6, fun g => ⟨cells g, fun t ht => ?_⟩⟩
      rw [(k7 g).2 t ht, carriedTo, carriedTo, sum_range_succ, if_neg fun x => c (by scalar_tac), add_zero]
  · rintro it it' ⟨S, w⟩ e ⟨-, q⟩
    simp only [keygen.KeyGen.check_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
theorem dealer_mem (h : ρ ∈ Coin.rows.take 10) (V : Sets ρ.N (ρ.active - 1)) (e : dealer ρ (word V.1ᶜ) = k.i) : k.i ∉ V.1 := by
  have z := Rp.sizes_of ρ h
  have c : ((List.range ρ.N).filter (word V.1ᶜ).testBit).length = Ramp.holders ρ := by
    rw [← (holders_iff h _).2 ⟨V, rfl⟩, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← card_map Fin.valEmbedding]
    congr 1; ext p
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Sd.testBit_word', mem_map, Fin.valEmbedding_apply]
    exact ⟨fun x => x.2, fun ⟨u, a, b⟩ => ⟨b ▸ u.2, u, a, b⟩⟩
  have := Sto.bang_mem (l := (List.range ρ.N).filter (word V.1ᶜ).testBit) (i := (holderSets ρ).idxOf (word V.1ᶜ) % Ramp.holders ρ)
    (by rw [c]; exact Nat.mod_lt _ (by omega))
  rw [dealer] at e
  rw [e, List.mem_filter] at this
  exact mem_compl.1 ((Sd.testBit_word _ _).1 this.2)
theorem carried_eq (h : ρ ∈ Coin.rows.take 10) (c : ℕ) :
    carriedTo k k.held.length c = co (c / 256) (c % 256) (∑ V with dealer ρ (word V.1ᶜ) = k.i, k.draw.piece V) := by
  rw [carriedTo, sum_list k.held fun H => if dealer ρ H = k.i then pc k H (c / 256) (c % 256) else 0, sum_held k h, map_sum, ← sum_filter, filter_filter]
  simp only [pc_word]
  exact sum_congr (filter_congr fun V _ => ⟨fun x => x.2, fun x => ⟨dealer_mem k h V x, x⟩⟩) fun _ _ => rfl
theorem coeffs_eq (l : List I64) (hl : l.length = 2816) (x : Common.Pair) (h : ∀ c < 2816, (l[c]!).val = co (c / 256) (c % 256) x) : ints l = Run.coeffs x := by
  refine List.ext_getElem (by simp only [ints, Run.coeffs, List.length_map, hl, List.length_append, List.length_ofFn]) fun c h1 h2 => ?_
  have hc : c < 2816 := by simpa [ints, hl] using h1
  have := h c hc
  rw [getElem!_pos l c (by omega)] at this
  simp only [ints, List.getElem_map, this, Run.coeffs, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
  show dite _ _ _ = _
  rw [dif_pos ⟨by omega, by omega⟩, Pieces.coeff]
  dsimp only
  split <;> split <;> first | omega | exact congrArg _ (Fin.ext (by dsimp only; omega))
end Rs
open Rs in
/-- The key check of key generation, (G5), with the carried sum. -/
theorem key_check_spec [Keys] (hw : Words64) {d ρ} (h : OnRow d ρ) (x : keygen.KeyGen) (k : Keyed ρ) (hr : x.s.row = d.row) (hrow : d.row ∈ params.ROWS.val)
    (hg : ramp.Ramp.new d.row = ok (some x.s.ramp)) (hs : bytes x.sid.val = k.sid) (ht : bytes x.salt.val = k.salt) (hi : x.i.val = k.i)
    (hh : nats x.held.val = k.held) (hd : nats x.dealers.val = k.held.map (dealer ρ)) (hb : bytes x.seeds.val.val = k.held.flatMap k.seed)
    (hl : ∀ H ∈ k.held, (k.seed H).length = 32) : keygen.KeyGen.check x ⦃ y =>
      if k.Good ∧ ∀ A, A.card = ρ.active → k.i ∈ A → k.Passes A then ∃ v, y = .Ok v ∧
        ints v.val.val = Run.coeffs (∑ V with dealer ρ (word V.1ᶜ) = k.i, k.draw.piece V) ∧ ∀ c ∈ v.val.val, |c.val| < 2 ^ 45
      else y = .Err .Own ⦄ := by
  obtain ⟨n0, n1⟩ := held_count k h.2
  have big := hw.max
  have lh : x.held.val.length = k.held.length := by simpa [nats] using congrArg List.length hh
  have at' (a) (ha : a < k.held.length) : (x.held.val[a]!).val = k.held[a]! := by
    rw [← hh, nats, getElem!_pos x.held.val a (by omega), getElem!_pos _ a (by simp; omega), List.getElem_map]
  have ls : x.seeds.val.val.length = 32 * k.held.length := by
    have := congrArg List.length hb
    rw [List.length_flatMap, List.map_congr_left hl] at this; simpa [bytes, mul_comm] using this
  unfold keygen.KeyGen.check
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, bind_tc_ok, Dr.L_eq, Dr.K_eq, Dr.eleven, Sto.size_eq,
    core.iter.traits.iterator.Iterator.step_by.trait_default, core.iter.traits.iterator.Iterator.step_by.default, keygen.BLOCK]
  step with noises_spec h hg hw k x.sid x.salt hs ht (Array.make 2#usize [x.sid, x.salt]) rfl x.i hi _ _ (by rw [deref_val, hh]) (by rw [deref_val, hb]) hl as ⟨l, g₀, _, el, l1, l2⟩
  simp only [el, branch_ok, bind_tc_ok, uncurry_apply_pair]
  step with new_spec h hg k.i x.i hi (alloc.vec.Vec.deref x.held) (by simp; omega) hw (fun y hy => by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hy
    simp only [deref_val] at ha ⊢
    obtain ⟨-, -, -, -, c⟩ := idle_of k h.2 (lh ▸ ha)
    rw [← getElem!_pos x.held.val a ha, at' a (lh ▸ ha), others_set, Finset.inter_erase, Finset.inter_univ]; exact c.le) as ⟨R₀, _, e, r1, r2, r3, r4, r5, r6⟩
  simp only [e, branch_ok, bind_tc_ok]
  step as ⟨c, hc⟩
  step with room_spec _ _ c (Array.repeat 256#usize 0#i32) (clone_arr core.clone.CloneI32 (fun _ => rfl) _) as ⟨P, _, eP, vP⟩
  obtain ⟨P⟩ := P
  have lP : P.length = c.val := by simpa using congrArg List.length vP
  simp only [eP, branch_ok, bind_tc_ok]
  step with lanes_spec h hg as ⟨B, _, eB, lB⟩
  simp only [eB, branch_ok, bind_tc_ok]
  step with alloc.vec.from_elem_spec core.clone.CloneI64 0#i64 2816#usize rfl as ⟨v, ev, lv⟩
  have lp : keygen.KeyGen.check_loop0 ⟨⟨0#usize, x.held.len⟩, 16#usize⟩ x.i x.held x.dealers x.seeds x.sid x.salt x.s.ramp g₀ R₀ ⟨P⟩ B ⟨v⟩ ⦃ g R w =>
      (g = true ↔ k.Good) ∧ Stored' k R₀ R w k.held.length ⦄ := by
    unfold keygen.KeyGen.check_loop0
    refine Sq.step_loop _ (fun b (y : Bool × ramp.rests.Rests × zeroize.Zeroizing (alloc.vec.Vec Poly) × Nc.Blocks × Longs) =>
      (y.1 = true ↔ g₀ = true ∧ ∀ a < b, ∀ V : Sets ρ.N (ρ.active - 1), word V.1ᶜ = k.held[a]! → (k.piece V).isSome) ∧
      (y.2.2.1.val.length = 176 ∧ y.2.2.2.1.val.val.length = 1280) ∧
      Stored' k R₀ y.2.1 y.2.2.2.2 b) _ _ _ _ _ (by simp) (by simp) ⟨by simp, ⟨by show P.length = 176; omega, lB⟩, rfl, rfl, rfl, r5, by simpa [lh] using r6, lv, fun _ =>
        ⟨by simp, fun c hc => by
          simp only [ev]; rw [getElem!_pos _ c (by rw [List.length_replicate]; exact hc), List.getElem_replicate]; rfl⟩⟩ ?_ ?_
    · rintro a it it' ⟨g, R, P, B, w⟩ ha e ⟨q1, ⟨q2, q5⟩, q3⟩
      simp only [keygen.KeyGen.check_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, keygen.BLOCK]
      dsimp only at q1 q2 q3 q5
      have ha : a.val < k.held.length := by simpa [lh] using ha
      step as ⟨u, eu⟩; step as ⟨b, eb⟩
      replace eb : b.val = min (a.val + 16) k.held.length := by rw [eb]; simp [lh, eu, min_comm]
      step as ⟨s1, e1⟩; step as ⟨s2, e2⟩
      simp only [alloc.vec.Vec.index]
      refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨s1, s2⟩ x.seeds.val.slice (show s1.val ≤ s2.val by omega)
        (by show s2.val ≤ x.seeds.val.val.length; omega)) ?_
      rintro sd ⟨es, -⟩
      refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ x.held.slice (show a.val ≤ b.val by omega) (by show b.val ≤ x.held.val.length; omega)) ?_
      rintro H ⟨eH, lH⟩
      replace eH : H.val = (x.held.val.drop a.val).take (b.val - a.val) := eH
      replace lH : H.length = b.val - a.val := lH
      have nH : nats H.val = (k.held.drop a.val).take (b.val - a.val) := by rw [eH, ← hh]; simp [nats, List.map_take, List.map_drop]
      have gH (m) (hm : m < b.val - a.val) : (H.val[m]!).val = k.held[a.val + m]! := by
        rw [← at' _ (by omega), eH, getElem!_pos _ m (by simp; omega), getElem!_pos x.held.val _ (by omega)]; simp
      have cut (l : List ℕ) (hl : ∀ H ∈ l, (k.seed H).length = 32) (n : ℕ) :
          (l.flatMap k.seed).drop (32 * n) = (l.drop n).flatMap k.seed ∧ (l.flatMap k.seed).take (32 * n) = (l.take n).flatMap k.seed := by
        have : ((l.take n).flatMap k.seed).length = 32 * min n l.length := by
          rw [List.length_flatMap, List.map_congr_left fun H m => hl H (List.mem_of_mem_take m)]; simp [mul_comm]
        by_cases c : n ≤ l.length
        · rw [min_eq_left c] at this
          conv => enter [1, 1, 2]; rw [← List.take_append_drop n l, List.flatMap_append]
          conv => enter [2, 1, 2]; rw [← List.take_append_drop n l, List.flatMap_append]
          exact ⟨List.drop_left' this, List.take_left' this⟩
        · rw [List.take_of_length_le (i := n) (by omega)] at this ⊢
          rw [List.drop_of_length_le (i := n) (by omega), List.drop_of_length_le (by omega), List.take_of_length_le (by omega)]; simp
      step with pieces_spec h hg hw k x.sid x.salt hs ht H sd B P.val.slice q5 (fun y hy => List.mem_of_mem_drop (List.mem_of_mem_take (nH ▸ show y.val ∈ nats H.val from List.mem_map_of_mem hy)))
        (by
          rw [nH, es, ← (cut _ (fun H m => hl H (List.mem_of_mem_drop m)) _).2, ← (cut _ hl _).1, ← hb, List.slice]
          show bytes ((x.seeds.val.val.drop s1.val).take (s2.val - s1.val)) = _
          rw [show s2.val - s1.val = 32 * (b.val - a.val) by omega, e1]; simp [bytes, List.map_take, List.map_drop]) hl
        (by show _ ≤ P.val.length; omega) as ⟨gd, B', P', p0, p1, p2, p3⟩
      step with chunk_loop k hw h.2 R₀ R w x.i hi x.dealers hd a b (by omega) (by omega) (by omega) ⟨⟨P'⟩⟩ (p1.trans q2)
        (fun m hm => gH m hm ▸ p3 m (by omega)) q3 as ⟨R', w', q⟩
      refine ⟨(_, _, _, _, _), rfl, ?_, p1.trans q2, p0, by simpa [lh, ← eb] using q⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, q1, p2, and_assoc, show (16#usize).val = 16 from rfl, alloc.vec.Vec.len_val, alloc.vec.Vec.length, lh, ← eb]
      refine and_congr_right fun _ => ⟨fun ⟨z1, z2⟩ c hc V hV => ?_, fun z => ⟨fun c hc => z c (by omega), fun y hy V hV => ?_⟩⟩
      · by_cases m : c < a.val
        · exact z1 c m V hV
        · exact z2 _ (Sto.bang_mem (i := c - a.val) (by simp at lH; omega)) V (by rw [gH _ (by omega), hV]; congr; omega)
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
        simp only [Slice.length] at lH
        exact z (a.val + m) (by omega) V (by rw [← gH m (by omega), hV, getElem!_pos H.val m hm])
    · rintro it it' ⟨g, R, P, B, w⟩ e ⟨q1, -, q3⟩
      simp only [keygen.KeyGen.check_loop0.body, e, bind_tc_ok]
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, lh] at q1 q3
      refine (spec_ok _).2 ⟨_, rfl, q1.trans ?_, q3⟩
      rw [l2, Keyed.Good, and_comm]
      refine and_congr_left fun _ => ⟨fun z V hV => ?_, fun z a ha V hV => ?_⟩
      · obtain ⟨a, ha, e⟩ := List.getElem_of_mem ((mem_held k h.2).2 ⟨V, hV, rfl⟩)
        exact z a ha V (by rw [getElem!_pos k.held a ha, e])
      · obtain ⟨U, u1, u2, -⟩ := idle_of k h.2 ha
        exact z V (by rwa [show V = U from Subtype.ext (compl_injective (Sd.word_inj (hV.trans u2.symm)))])
  simp only [show ¬ (16#usize).val = 0 by simp, if_false, bind_tc_ok]
  step with lp as ⟨g, R, w, hg', kk⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := kk
  split
  · next c =>
    have good := hg'.1 c
    obtain ⟨d', ed, hd'⟩ : ∃ d', params.derive x.s.row = ok d' ∧ OnRow d' ρ := by
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hrow
      have fa := derives.1
      obtain ⟨d', ed, e1, e2⟩ := spec_imp_exists (List.Forall₂.get fa hj (fa.length_eq ▸ hj))
      simp only [List.get_eq_getElem, ej] at ed e1 e2
      refine ⟨d', hr ▸ ed, ?_⟩
      have same : ∀ r ∈ Coin.rows.take 10, ∀ r' ∈ Coin.rows.take 10, r.N = r'.N → r.active = r'.active → r = r' := by decide +kernel
      rwa [← same _ e2.2 _ h.2 (by rw [← e2.1.N, ← h.1.N, e1]) (by rw [← e2.1.active, ← h.1.active, e1])]
    simp only [ed, bind_tc_ok]
    step with check_all hw hd' R (k1 ▸ r2) k.i (by rw [k1, r1, hi]) (k3 ▸ placed k h.2 R₀.at (by rw [r4, deref_val, ← hh]; simp [nats])) n1 n0 _ k5 l.val
      (fine k h.2 l.val l1) (fun j a t => pc k k.held[a]! j t) (fun j a t => yAt k (idle k a)ᶜ j t) (k7 good).1
      (fun j hj o ho a ha u => ⟨passed_eq k h.2 l.val l1 good j hj o ho a ha u, y_le k h.2 _ (active_of k h.2 ha).1 (active_of k h.2 ha).2 _ _⟩)
      (k2 ▸ r3) k4 as ⟨b, _, eb, hb'⟩
    have same (a) : (fun j : Fin 11 => polyOf (fun j a t => yAt k (idle k a)ᶜ j t) a j) = k.draw.rest k.i (idle k a)ᶜ :=
      funext fun j => funext fun t => rest_y k _ j t
    simp only [same] at hb'
    have all : b = true ↔ ∀ A, A.card = ρ.active → k.i ∈ A → k.Passes A := hb'.trans
      ⟨fun z A hA m => by obtain ⟨a, ha, rfl⟩ := all_active k h.2 A hA m; exact z a ha, fun z a ha => z _ (active_of k h.2 ha).1 (active_of k h.2 ha).2⟩
    simp only [eb, branch_ok, bind_tc_ok]
    split
    · next c =>
      rw [spec_ok, if_pos ⟨good, all.1 c⟩]
      refine ⟨_, rfl, coeffs_eq _ k6 _ fun c hc => by rw [(k7 good).2 c hc, carried_eq k h.2], fun y hy => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hy
      have := carried_le k h.2 k.held.length c
      rw [← (k7 good).2 c (by simp at k6; omega), getElem!_pos w.val.val c hc] at this; omega
    · next c => rw [spec_ok, if_neg fun z => c (all.2 z.2)]
  · next c => rw [spec_ok, if_neg fun z => c (hg'.2 z.1)]

end Refine.Pingo
