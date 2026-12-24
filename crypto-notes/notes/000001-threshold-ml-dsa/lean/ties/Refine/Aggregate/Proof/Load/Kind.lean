import Refine.Aggregate.Proof.Field.Points
import Refine.Aggregate.Proof.Layers.Sizes
import Refine.Aggregate.Proof.Load.KindAbs
import Refine.Aggregate.Proof.Load.Lib
import Refine.Aggregate.Proof.Load.MathKind
import Rust.AggregateVerify.Funs.AggregateHashSrcFrame
import Rust.AggregateVerify.Funs.SystemsKey
open Refine.Aggregate.Layers aggregate_verify.base aggregate_verify.layout aggregate_verify.outer.params

namespace Refine.Aggregate.Load.Kind
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify Refine.Aggregate.Load Refine.Aggregate.Packed

theorem nw_le (g : ℕ) : nw g ≤ 69 := by unfold nw; split <;> omega
theorem powW_le (d : ℕ) : powW d ≤ 69 := nw_le _

theorem try_spec {α β : Type} {m : Result (core.result.Result α base.Error)} {P : α → Prop}
    {k : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible base.Error) α → Result β}
    {Q : β → Prop} (hm : m ⦃ r => OkThen r P ⦄) (hb : ∀ e, k (.Break (.Err e)) ⦃ Q ⦄)
    (hk : ∀ x, P x → k (.Continue x) ⦃ Q ⦄) :
    (do let r ← m
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        k cf) ⦃ Q ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists hm
  rw [e]
  cases r with
  | Ok x => simpa using hk x (by simpa using h)
  | Err x => simpa using hb x

theorem ite_err {β : Type} {c : Prop} [Decidable c] {e : base.Error} {b : Result (core.result.Result β base.Error)}
    {P : β → Prop} (h : ¬c → b ⦃ r => OkThen r P ⦄) :
    (if c then ok (.Err e) else b) ⦃ r => OkThen r P ⦄ := by
  split
  · simp
  · exact h ‹_›

theorem ite_else_err {β : Type} {c : Prop} [Decidable c] {e : base.Error}
    {b : Result (core.result.Result β base.Error)} {P : β → Prop} (h : c → b ⦃ r => OkThen r P ⦄) :
    (if c then b else ok (.Err e)) ⦃ r => OkThen r P ⦄ := by
  split
  · exact h ‹_›
  · simp

theorem check_spec (b : Bool) (s : base.Check) : base.check b s ⦃ r => OkThen r fun _ => b = true ⦄ := by
  rw [Table.check_eq]; cases b <;> simp

theorem size_spec (x : U64) : base.Layout.size x ⦃ r => OkThen r fun y => y.val = x.val ⦄ := by
  unfold base.Layout.size
  simp only [lift, bind_tc_ok]
  split
  · rename_i h
    simp only [spec_ok, okThen_ok]
    rw [← cast64, h]
  · simp

theorem grinding_spec (x : U64) : grinding x ⦃ r => OkThen r fun y => y.val = x.val ⦄ := by
  unfold grinding
  step*
  all_goals simp only [okThen_ok, okThen_err]
  scalar_tac

@[step] theorem nonce_spec (g : U32) : nonce_width g ⦃ r => r.val = nw g.val ⦄ :=
  Field.nonce_width_spec g

@[step] theorem pow_width_spec (d : Usize) (h : d.val < 2 ^ 32) :
    pow_width d ⦃ r => r.val = powW d.val ⦄ := by
  unfold pow_width
  simp only [lift, bind_tc_ok]
  step with Field.pow_grind_spec as ⟨i1, h1⟩
  step with nonce_spec as ⟨i2, h2⟩
  rw [Field.castU32_val, h2, h1, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simpa using h)]
  rfl

structure LayIs (l : base.Layout) (w : List U64) : Prop where
  mu : l.mu.val = w[0]!.val
  lu : l.lu.val = w[1]!.val
  nn : l.nn.val = w[2]!.val
  nb : l.nb.val = w[3]!.val
  na : l.na.val = w[4]!.val
  mi : l.mi.val = w[5]!.val
  sl : l.sl.val = w[6]!.val
  cut : l.cut = w[7]!
  small : l.mu.val ≤ 30
  cutLt : l.cut.val < 2 ^ l.mu.val

theorem index_bang (w : Slice U64) (i : Usize) (h : i.val < w.length) :
    Slice.index_usize w i = ok w.val[i.val]! := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (Slice.index_usize_spec w i h)
  rw [e, hx, getElem!_pos w.val i.val h]

theorem from_words_in_spec (w : Slice U64) :
    Layout.from_words w ⦃ r => OkThen r fun l => LayIs l w.val ⦄ := by
  unfold Layout.from_words
  dsimp only
  split
  · simp
  have hl : 8 ≤ w.length := by scalar_tac
  have ix : ∀ i : Usize, i.val < 8 → Slice.index_usize w i = ok w.val[i.val]! := fun i h =>
    index_bang w i (by omega)
  simp (disch := decide) only [ix, bind_tc_ok]
  refine try_spec (check_spec _ _) (fun _ => by simp) fun _ h0 => ?_
  dsimp only
  have h0 : w.val[0]!.val ≤ 30 := by simpa [base.Layout.MAX_MU] using h0
  step as ⟨p, hp⟩
  refine try_spec (check_spec _ _) (fun _ => by simp) fun _ h7 => ?_
  dsimp only
  refine try_spec (size_spec _) (fun _ => by simp) fun a0 e0 => ?_
  dsimp only
  refine try_spec (size_spec _) (fun _ => by simp) fun a1 e1 => ?_
  dsimp only
  refine try_spec (size_spec _) (fun _ => by simp) fun a2 e2 => ?_
  dsimp only
  refine try_spec (size_spec _) (fun _ => by simp) fun a3 e3 => ?_
  dsimp only
  refine try_spec (size_spec _) (fun _ => by simp) fun a4 e4 => ?_
  dsimp only
  refine try_spec (size_spec _) (fun _ => by simp) fun a5 e5 => ?_
  dsimp only
  refine try_spec (size_spec _) (fun _ => by simp) fun a6 e6 => ?_
  dsimp only
  simp only [spec_ok, okThen_ok]
  refine ⟨e0, e1, e2, e3, e4, e5, e6, rfl, by dsimp only; rw [e0]; exact h0, ?_⟩
  dsimp only
  rw [e0]
  have h7 : w.val[7]!.val < p.val := by simpa using h7
  have : p.val = 2 ^ w.val[0]!.val := by
    rw [hp, Nat.shiftLeft_eq, one_mul]
    refine Nat.mod_eq_of_lt ?_
    exact (Nat.pow_le_pow_right (by omega) h0).trans_lt (by simp [U64.size, U64.numBits])
  exact this ▸ h7

theorem sum_within_spec (a b most : Usize) :
    sum_within a b most ⦃ r => r = true → a.val + b.val ≤ most.val ⦄ := by
  unfold sum_within
  step*

theorem check_layout_spec (l : base.Layout) (st : Stack)
    (hmu : l.mu.val ≤ 30) : check_layout l st ⦃ r => OkThen r fun _ => l.mi.val + 5 ≤ st.m_max.val ⦄ := by
  unfold check_layout
  apply spec_bind (Pₘ := fun b => b = true → l.mi.val + 5 ≤ st.m_max.val)
  · simp only [lift, bind_tc_ok]
    split; swap; simp
    split; swap; simp
    step with sum_within_spec as ⟨b, hb⟩
    split; swap; simp
    have hb : l.mi.val + 5 ≤ st.m_max.val := hb ‹_›
    split; swap; simp
    split; swap; simp
    step with sum_within_spec as ⟨b1, hb1⟩
    split; swap; simp
    have hb1 : l.lu.val + 6 ≤ l.mu.val := hb1 ‹_›
    split; swap; simp
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with one_shl_spec as ⟨i4, h4⟩
    exact spec_mono (sum_within_spec _ _ _) fun _ _ _ => hb
  · intro b hb
    exact spec_mono (check_spec b _) fun r h x e => hb (h x e)

theorem shl_val (x : U64) (c k : ℕ) (hc : c ≤ 2) (hk : k ≤ 30) (h : x.val = (c <<< k) % U64.size) :
    x.val = c * 2 ^ k := by
  rw [h, Nat.shiftLeft_eq]
  refine Nat.mod_eq_of_lt ?_
  have : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have : c * 2 ^ k ≤ 2 * 2 ^ 30 := Nat.mul_le_mul hc this
  simp only [U64.size, U64.numBits, UScalarTy.numBits]
  omega

theorem top_spec (l : base.Layout) (h : l.mu.val ≤ 30) (hc : l.cut.val < 2 ^ l.mu.val) :
    base.Layout.top l ⦃ r => r.val = 2 ^ l.mu.val - l.cut.val ⦄ := by
  unfold base.Layout.top
  step as ⟨p, hp⟩
  have := shl_val p 1 _ (by omega) h hp
  step as ⟨q, hq⟩
  omega

theorem small_cast (x : U64) (h : x.val ≤ 65536) : (UScalar.cast .Usize x).val = x.val :=
  castUsize x (by scalar_tac)

theorem read_level_spec (l : base.Layout) (first : Bool) (before k rate gq t : U64) (h : l.mu.val ≤ 30)
    (hc : l.cut.val < 2 ^ l.mu.val) (hb : before.val ≤ 30) :
    read_level l first before (Array.make 4#usize [k, rate, gq, t]) ⦃ r => OkThen r fun v =>
      absLevel v = levelOf (2 ^ l.mu.val - l.cut.val) first before.val k.val rate.val gq.val t.val ∧
        v.k.val ≤ 8 ∧ v.n.val ≤ 30 ⦄ := by
  unfold read_level
  step as ⟨k', e0⟩
  step as ⟨r', e1⟩
  step as ⟨g', e2⟩
  step as ⟨t', e3⟩
  obtain rfl : k' = k := by simpa using e0
  obtain rfl : r' = rate := by simpa using e1
  obtain rfl : g' = gq := by simpa using e2
  obtain rfl : t' = t := by simpa using e3
  cases first
  all_goals
    simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok, lift]
    refine ite_err fun _ => ?_
    refine ite_err fun _ => ?_
    step as ⟨i, hi⟩
    refine ite_err fun _ => ?_
    refine ite_err fun _ => ?_
    refine ite_err fun _ => ?_
    refine ite_err fun _ => ?_
    refine ite_err fun _ => ?_
    step as ⟨n, hn⟩
  · step as ⟨ws, hw⟩
    have hw := shl_val ws 2 _ (by omega) (by scalar_tac) hw
    have : 2 ^ k'.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by scalar_tac)
    step as ⟨d, hd⟩
    refine ite_err fun _ => ?_
    step as ⟨d', hd'⟩
    refine try_spec (grinding_spec _) (fun _ => by simp) fun g hg => ?_
    simp only [spec_ok, okThen_ok, absLevel, levelOf]
    rw [small_cast _ (by scalar_tac), small_cast _ (by scalar_tac), small_cast _ (by scalar_tac),
      small_cast _ (by omega), small_cast _ (by scalar_tac), hg, hd', hn, hw]
    exact ⟨by simp, by scalar_tac, by omega⟩
  · step with top_spec as ⟨tp, htp⟩
    step as ⟨ws, hw⟩
    step as ⟨d, hd⟩
    refine ite_err fun _ => ?_
    step as ⟨p, hp⟩
    simp only [core.num.U64.is_multiple_of, UScalar.is_multiple_of, bind_tc_ok]
    refine ite_else_err fun _ => ?_
    refine ite_else_err fun _ => ?_
    refine ite_else_err fun _ => ?_
    step as ⟨d', hd'⟩
    refine try_spec (grinding_spec _) (fun _ => by simp) fun g hg => ?_
    simp only [spec_ok, okThen_ok, absLevel, levelOf]
    rw [small_cast _ (by scalar_tac), small_cast _ (by scalar_tac), small_cast _ (by scalar_tac),
      small_cast _ (by scalar_tac), small_cast _ (by scalar_tac), hg, hd', hw, hn, htp, Nat.shiftRight_eq_div_pow]
    exact ⟨by simp, by scalar_tac, by omega⟩

theorem index_nat (w : Slice U64) (i : Usize) (h : i.val < w.length) :
    Slice.index_usize w i ⦃ x => x.val = (w.val.map (·.val)).getD i.val 0 ⦄ := by
  refine spec_mono (Slice.index_usize_spec w i h) fun x hx => ?_
  have : i.val < w.val.length := h
  simp [hx, List.getD_eq_getElem?_getD, this]

theorem read_levels_spec (l : base.Layout) (w : Slice U64) (h : l.mu.val ≤ 30)
    (hc : l.cut.val < 2 ^ l.mu.val) : read_levels l w ⦃ r => OkThen r fun v =>
      v.val.map absLevel = levelsOf (2 ^ l.mu.val - l.cut.val) (w.val.map (·.val)) (w.length / 4) 0 l.mu.val ∧
        v.length = w.length / 4 ∧ ∀ x ∈ v.val, x.k.val ≤ 8 ∧ x.n.val ≤ 30 ⦄ := by
  unfold read_levels read_levels_loop
  simp only [lift, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn : n.val = w.length / 4 := by simpa using hn
  generalize hT : 2 ^ l.mu.val - l.cut.val = T
  generalize hW : w.val.map (·.val) = W
  refine exit_loop _ (w.length / 4) (fun i (s : alloc.vec.Vec outer.params.Level × U64) =>
    s.1.val.map absLevel ++ levelsOf T W (w.length / 4 - i) i s.2.val = levelsOf T W (w.length / 4) 0 l.mu.val ∧
      s.2.val ≤ 30 ∧ s.1.length = i ∧ ∀ x ∈ s.1.val, x.k.val ≤ 8 ∧ x.n.val ≤ 30) _ _ _ hn (by simp) ?_ ?_ ?_
  · simp [h]
  · rintro i it it' ⟨v, b⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [read_levels_loop.body, e, bind_tc_ok, lift]
    have hw : w.length ≤ Usize.max := by scalar_tac
    step as ⟨j0, e0⟩
    step with index_nat as ⟨a0, f0⟩
    step as ⟨j1, e1⟩
    step as ⟨k1, g1⟩
    step with index_nat as ⟨a1, f1⟩
    step as ⟨j2, e2⟩
    step as ⟨k2, g2⟩
    step with index_nat as ⟨a2, f2⟩
    step as ⟨j3, e3⟩
    step as ⟨k3, g3⟩
    step with index_nat as ⟨a3, f3⟩
    refine try_spec (read_level_spec l _ b a0 a1 a2 a3 h hc h2) (fun _ => by simp) fun x hx => ?_
    dsimp only
    step as ⟨v', hv⟩
    refine Or.inl ⟨_, rfl, ?_, by rw [cast64]; exact hx.2.2, by simp [hv, ← h3], ?_⟩
    · rw [← h1, show w.length / 4 - i.val = w.length / 4 - (i.val + 1) + 1 by omega, levelsOf]
      have z : decide (i = 0#usize) = decide (i.val = 0) := by
        simp only [decide_eq_decide]; constructor <;> intro q <;> scalar_tac
      have := hx.1
      rw [hT, z, f0, f1, f2, f3, hW, g1, g2, g3, e0, e1, e2, e3] at this
      simp only [hv, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append, cast64, ← this]
      rfl
    · intro y hy
      rw [hv] at hy
      rcases List.mem_append.1 hy with q | q
      · exact h4 y q
      · rw [List.mem_singleton.1 q]; exact hx.2
  · rintro it ⟨v, b⟩ e ⟨h1, -, h3, h4⟩
    simp only [read_levels_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [levelsOf] using ⟨by simpa [levelsOf] using h1, h3, h4⟩⟩

theorem after_loop_spec (v : alloc.vec.Vec outer.params.Level) (hl : v.length ≤ 4)
    (hv : ∀ x ∈ v.val, x.k.val ≤ 8 ∧ x.n.val ≤ 30) :
    Params.nonce_bits_after_front_loop { start := 0#usize, «end» := v.len } v 0#usize 0#usize
      ⦃ s last => s.val = ((v.val.map absLevel).map levelBits).sum ∧ s.val ≤ 8000 ∧
        last.val = (v.val.map absLevel).getLast?.elim 0 Packed.Level.n ∧ last.val ≤ 30 ⦄ := by
  unfold Params.nonce_bits_after_front_loop
  refine exit_loop _ v.length (fun i (s : Usize × Usize) =>
    s.1.val = (((v.val.take i).map absLevel).map levelBits).sum ∧ s.1.val ≤ 2000 * i ∧
      s.2.val = ((v.val.take i).map absLevel).getLast?.elim 0 Packed.Level.n ∧ s.2.val ≤ 30) _ _ _ (by simp) (by simp)
    (by simp) ?_ ?_
  · rintro i it it' ⟨s, b⟩ hi e ⟨h1, h2, -, -⟩
    dsimp only at h1 h2
    simp only [Params.nonce_bits_after_front_loop.body, e, bind_tc_ok, lift]
    step as ⟨l, el⟩
    have hi' : i.val < v.val.length := hi
    obtain ⟨a, c⟩ := hv l (el ▸ List.getElem_mem hi')
    have s1 : (core.num.Usize.saturating_sub l.k 1#usize).val = l.k.val - 1 := by
      simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
      have := l.k.bv.isLt
      have o : (1#usize).bv.toNat = 1 := by simp
      rw [o, Nat.zero_max]
      exact Nat.mod_eq_of_lt (by omega)
    step as ⟨p4, q4⟩
    have b4 : l.k.val * p4.val ≤ 8 * 69 := Nat.mul_le_mul a (q4 ▸ powW_le _)
    step as ⟨m4, r4⟩
    step as ⟨p1, q1⟩
    have b1 : (l.k.val - 1) * p1.val ≤ 8 * 69 := Nat.mul_le_mul (by omega) (q1 ▸ powW_le _)
    step as ⟨m1, r1⟩
    rw [s1] at r1
    step as ⟨t1, u1⟩
    step with nonce_spec as ⟨g, hg⟩
    have bg := nw_le l.gq.val
    have cg := Field.castU32_val g
    step as ⟨t2, u2⟩
    step as ⟨t3, u3⟩
    refine Or.inl ⟨_, rfl, ?_, by dsimp only; omega, ?_, c⟩
    · dsimp only
      rw [List.take_succ_eq_append_getElem hi', ← el, u3, h1, u2, u1, r4, r1, cg, hg, q4, q1]
      simp [levelBits, absLevel]
    · rw [List.take_succ_eq_append_getElem hi', ← el]
      simp [absLevel]
  · rintro it ⟨s, b⟩ e ⟨h1, h2, h3, h4⟩
    simp only [Params.nonce_bits_after_front_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h1 h3
    exact ⟨_, rfl, h1, by dsimp only at h2 ⊢; omega, h3, h4⟩

theorem after_spec (k : outer.params.Params) (hm : k.lay.mi.val ≤ 25) (hl : k.levels.length ≤ 4)
    (hv : ∀ x ∈ k.levels.val, x.k.val ≤ 8 ∧ x.n.val ≤ 30) :
    Params.nonce_bits_after_front k ⦃ r =>
      r.val = afterBits (k.lay.mi.val + 5) k.gm.val (k.levels.val.map absLevel) ∧ r.val ≤ 20000 ⦄ := by
  unfold Params.nonce_bits_after_front base.Layout.m
  simp only [lift, bind_tc_ok]
  step as ⟨m, em⟩
  step as ⟨i, e0⟩
  step as ⟨p7, q7⟩
  step as ⟨j, e1⟩
  step as ⟨p3, q3⟩
  have b7 := powW_le i.val
  have b3 : j.val * p3.val ≤ 25 * 69 := Nat.mul_le_mul (by omega) (q3 ▸ powW_le _)
  step as ⟨a1, f1⟩
  step as ⟨a2, f2⟩
  step as ⟨p4, q4⟩
  have b4 : p4.val ≤ 69 := q4 ▸ powW_le _
  step as ⟨a3, f3⟩
  step as ⟨rows, f4⟩
  step with after_loop_spec as ⟨s, last, s1, s2, s3, s4⟩
  step with nonce_spec as ⟨g, hg⟩
  have bg := nw_le k.gm.val
  have cg := Field.castU32_val g
  step as ⟨a5, f5⟩
  step as ⟨a6, f6⟩
  step as ⟨p2, q2⟩
  have b2 : last.val * p2.val ≤ 30 * 69 := Nat.mul_le_mul s4 (q2 ▸ powW_le _)
  step as ⟨a7, f7⟩
  step as ⟨a8, f8⟩
  refine ⟨?_, by omega⟩
  rw [f8, f7, f6, f5, f4, f3, f2, f1, cg, hg, q2, q3, q4, q7, s1, s3, e1, e0, em]
  rfl

theorem front_spec (l : base.Layout) {ly : Aggregate.Iop.Layout} (h : LayoutOk l ly) :
    front_nonce_bits l ⦃ r => OkThen r fun x => x.val = frontBits ly.lu ly.lf ∧ x.val ≤ 20000 ⦄ := by
  unfold front_nonce_bits
  obtain ⟨_, e, sz, rfl, hs⟩ := spec_imp_exists (sizes_of_spec l h)
  obtain ⟨-, s1, s2, s3, s4, s5, -⟩ := fits_small h.fits
  have hv := hs.v
  have hu := hs.lu
  have hf := hs.lf
  have w2 := powW_le 2
  have w3 := powW_le 3
  have w5 := powW_le 5
  have wv := powW_le (13 + ly.fv)
  have m1 : (6 + ly.lu) * powW 2 ≤ 29 * 69 := Nat.mul_le_mul (by omega) w2
  have m2 : (4 + ly.lf) * powW 3 ≤ 23 * 69 := Nat.mul_le_mul (by omega) w3
  have m3 : ly.fv * powW 2 ≤ 24 * 69 := Nat.mul_le_mul s5 w2
  have m4 : (6 + ly.lf) * powW 2 ≤ 25 * 69 := Nat.mul_le_mul (by omega) w2
  simp only [e, bind_tc_ok, branch_ok]
  step as ⟨i, e0⟩
  step as ⟨i1, e1⟩
  rw [e0, hv] at e1
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have e3 : i3.val = powW 2 := e3
  have x4 : i2.val * i3.val = (6 + ly.lu) * powW 2 := by rw [e2, e3, hu]
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  have x8 : i6.val * i7.val = (4 + ly.lf) * powW 3 := by rw [e6, e7, hf]
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  have e10 : i10.val = powW 5 := e10
  step as ⟨top, et⟩
  step as ⟨i11, e11⟩
  have e11 : i11.val = powW 3 := e11
  step as ⟨i12, e12⟩
  step as ⟨i13, e13⟩
  have x14 : sz.v.val * i13.val = ly.fv * powW 2 := by rw [hv, e13]
  step as ⟨i14, e14⟩
  step as ⟨i15, e15⟩
  step as ⟨i16, e16⟩
  have e16 : i16.val = powW 5 := e16
  step as ⟨lower, el⟩
  step as ⟨i17, e17⟩
  step as ⟨i18, e18⟩
  step as ⟨i19, e19⟩
  step as ⟨i20, e20⟩
  have x21 : i19.val * i20.val = (6 + ly.lf) * powW 2 := by rw [e19, e20, hf]
  step as ⟨i21, e21⟩
  step as ⟨i22, e22⟩
  simp only [okThen_ok, frontBits, ← s4]
  omega

theorem bang_nat (l : List U64) (i : ℕ) : (l.map (·.val)).getD i 0 = l[i]!.val := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem!_eq_getElem?_getD]
  cases l[i]? <;> rfl

theorem from_words_spec (w : Slice U64) (stack : Stack) (hs : stack.m_max.val ≤ 30)
    (hf : Aggregate.Iop.Keccak.Fits ⟨w.val[0]!.val, w.val[1]!.val, w.val[2]!.val, w.val[3]!.val, w.val[4]!.val,
      w.val[5]!.val, w.val[6]!.val, w.val[7]!.val⟩) :
    Params.from_words w stack ⦃ r => OkThen r fun k => absKind k = kindOfWords (w.val.map (·.val)) ⦄ := by
  unfold Params.from_words
  simp only [lift, bind_tc_ok]
  refine ite_err fun h8 => ?_
  have h8 : 8 ≤ w.length := by scalar_tac
  step as ⟨s, es, _⟩
  have sw : ∀ i < 8, s.val[i]! = w.val[i]! := fun i hi => by
    simp [es, List.slice, List.getElem!_eq_getElem?_getD, hi]
  refine try_spec (from_words_in_spec s) (fun _ => by simp) fun l hl => ?_
  dsimp only
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, lmu, lcut⟩ := hl
  rw [sw _ (by omega)] at l0 l1 l2 l3 l4 l5 l6 l7
  refine try_spec (check_layout_spec l stack lmu) (fun _ => by simp) fun _ hmi => ?_
  dsimp only
  refine ite_err fun h14 => ?_
  have h14 : 14 ≤ w.length := by scalar_tac
  step as ⟨d, _⟩
  refine ite_err fun _ => ?_
  step with index_nat as ⟨n1, _⟩
  refine ite_err fun _ => ?_
  step with index_nat as ⟨n2, f2⟩
  refine ite_err fun hn2 => ?_
  step as ⟨e, he⟩
  have he : e.val = w.length - 3 := by scalar_tac
  step with index_nat as ⟨gm, fg⟩
  step with index_nat as ⟨nl, fn⟩
  step with index_nat as ⟨av, fa⟩
  step as ⟨j1, g1⟩
  step with index_nat as ⟨pl, fp⟩
  step as ⟨j2, g2⟩
  step with index_nat as ⟨ix, fi⟩
  step as ⟨j8, g8⟩
  have nl4 : nl.val ≤ 4 := by rw [fn, ← f2]; scalar_tac
  step as ⟨j10, g10⟩
  refine ite_err fun hc => ?_
  have hc : j8.val = 4 * nl.val := by
    rw [← g10]
    simpa using hc
  step as ⟨c1, k1⟩
  have k1 := shl_val c1 1 10 (by omega) (by omega) k1
  refine ite_err fun hav => ?_
  step as ⟨c2, k2⟩
  have k2 := shl_val c2 1 16 (by omega) (by omega) k2
  refine ite_err fun hpl => ?_
  refine ite_err fun _ => ?_
  step as ⟨s1, es1, ls1⟩
  have ls1 : s1.length = e.val - 11 := by simpa using ls1
  refine try_spec (read_levels_spec l s1 lmu lcut) (fun _ => by simp) fun v ⟨v1, v2, v3⟩ => ?_
  dsimp only
  refine try_spec (grinding_spec _) (fun _ => by simp) fun g hg => ?_
  dsimp only
  refine try_spec (front_spec l ⟨l0, l1, l2, l3, l4, hf⟩) (fun _ => by simp) fun fr ⟨r1, r2⟩ => ?_
  dsimp only
  step with after_spec as ⟨af, a1, a2⟩
  step as ⟨tot, ht⟩
  simp only [okThen_ok, absKind, kindOfWords, bang_nat, List.length_map]
  have m1 : s1.val.map (·.val) = ((w.val.map (·.val)).take (w.val.length - 3)).drop 11 := by
    simp [es1, List.slice, he, List.map_drop, List.map_take, List.drop_take]
  rw [bang_nat] at fg fa fp fi
  rw [ls1, m1, l0, l7, he] at v1
  rw [ht, r1, a1, v1, small_cast _ (by scalar_tac), small_cast _ (by scalar_tac), hg, fg, fa, fp, fi, g1, g2, he,
    l0, l1, l2, l3, l4, l5, l6, l7]
  rfl

end Refine.Aggregate.Load.Kind
