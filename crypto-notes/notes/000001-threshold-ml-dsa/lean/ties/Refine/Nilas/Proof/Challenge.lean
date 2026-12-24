import Refine.Nilas.Proof.Commit
import Refine.Nilas.Proof.Ledger
import Refine.Nilas.Proof.Vector
import Refine.Mldsa.Proof.Ntt
import Refine.Mldsa.Proof.Round
/-! # The challenge (challenge.rs) -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Function

/-! ## Vectors by their polynomials -/

theorem rows_val : suite.K.val = 6 := by unfold suite.K; rfl

theorem set_eq : suite.SET = .MlDsa65 := by unfold suite.SET; rfl

theorem nat_at (v : List Words) (i : ℕ) {k : ℕ} (hk : k < 256) : nat v (256 * i + k) = (v[i]!.val[k]!).val := by
  rw [nat, show (256 * i + k) / 256 = i by omega, show (256 * i + k) % 256 = k by omega]

theorem Within.under {m n : ℕ} {v : List Words} (h : Within m n v) {i : ℕ} (hi : i < n) : Refine.Mldsa.Under m v[i]! :=
  fun k hk => nat_at v i hk ▸ h _ (by nlinarith)

theorem within_of_under {m n : ℕ} {v : List Words} (h : ∀ i < n, Refine.Mldsa.Under m v[i]!) : Within m n v :=
  fun i hi => h (i / 256) (by omega) _ (Nat.mod_lt _ (by decide))

theorem rq_at (a : Words) (k : Fin 256) : (Refine.Mldsa.rq a)[k] = ((a.val[k.val]!).val : Fq) := by
  simp [Refine.Mldsa.rq]

/-! ## The first column and the shift -/

@[step] theorem first_column_spec (m : mldsa.ring.Matrix) (A : Mat) (h : IsMat m A) :
    challenge.first_column m ⦃ r => Within q 6 r.val ∧ modQ 6 r.val = ShortLived.column A ⦄ := by
  obtain ⟨B, ⟨-, -, -, -, hB⟩, hA⟩ := h
  unfold challenge.first_column challenge.first_column_loop
  refine spec_mono (fill_loop _ (fun i (p : Words) => ∀ r : Fin 6, r.val = i →
    Refine.Mldsa.Red p ∧ Refine.Mldsa.rq p = Fips204.intt B[r][(0 : Fin 5)]) _ _ _ (by simp) (by simp [rows_val]) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    rw [rows_val] at hi
    unfold challenge.first_column_loop.body
    simp only [e, bind_tc_ok]
    obtain ⟨⟨hl, hr⟩, hq⟩ := hB ⟨i.val, hi⟩
    step as ⟨a1, h1⟩
    step as ⟨a2, h2⟩
    step as ⟨c1, h3⟩
    step as ⟨a3, back, h4, h5⟩
    have e1 : a1 = m.rows.val[i.val]! := by rw [h1, getElem!_pos m.rows.val i.val (by scalar_tac)]
    have e2 : a3 = (m.rows.val[i.val]!).val[0]! := by
      rw [h4, ← getElem!_pos c1.val i.val (by scalar_tac), h3, at_set _ _ _ _ hi, if_pos rfl, h2, ← e1,
        getElem!_pos a1.val 0 (by scalar_tac)]
    have hred : Refine.Mldsa.Red a3 := e2 ▸ hr 0 (by decide)
    step as ⟨a4, h6, h7⟩
    refine ⟨a4, fun r hr => ⟨h6, ?_⟩, ?_⟩
    · obtain rfl : r = ⟨i.val, hi⟩ := Fin.ext hr
      rw [h7, ← hq, e2]
      simp [Refine.Mldsa.vq]
    · rw [h5, h3]
      congr 2
      simp [Array.eq_iff]
  · intro it it' x e
    unfold challenge.first_column_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨hr, -⟩
    rw [rows_val] at hr
    refine ⟨within_of_under fun i hi => (hr i (by simp) hi ⟨i, hi⟩ rfl).1, funext fun c => ?_⟩
    have := (hr c.divNat (by simp) c.divNat.isLt c.divNat rfl).2
    rw [ShortLived.column, hA, ← this, rq_at]
    rfl

@[step] theorem shifted_spec (w col : WordsK) (κ : U16) (hw : Within q 6 w.val) (hc : Within q 6 col.val)
    (hκ : κ.val < 512) : challenge.shifted w col κ ⦃ r => Within q 6 r.val ∧
      modQ 6 r.val = modQ 6 w.val + rot (κ.val : ZMod 512) (modQ 6 col.val) ⦄ :=
  vectors.2.2.2.2.1 w col κ hw hc hκ

/-! ## Scores and steering -/

/-- The score of one value. -/
def cost (R : ℤ) (x : Fq) : ℤ := (max (R + |(decompose x).2| - 261888) 0) ^ 2

@[step] theorem poly_score_spec (p : Words) (R : U32) (hp : Refine.Mldsa.Red p) (hR : R.val < 2 ^ 20) :
    challenge.poly_score p R ⦃ r => (r.val : ℤ) = ∑ k ∈ Finset.range 256, cost R.val ((p.val[k]!).val : Fq) ∧
      r.val ≤ 256 * 2 ^ 40 ⦄ := by
  unfold challenge.poly_score challenge.poly_score_loop
  rw [set_eq]
  step as ⟨low, _, hlow⟩
  have hat (k : ℕ) (hk : k < 256) : (low.val[k]!).val = (decompose ((p.val[k]!).val : Fq)).2 := by
    have := congrArg (·[(⟨k, hk⟩ : Fin 256)]) hlow
    simp only [Refine.Mldsa.si, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map, Refine.Mldsa.rq,
      Fips204.lowBits] at this
    rw [this, Fips204.decompose_eq rfl]
  have hrange (x : Fq) : |(decompose x).2| ≤ 261888 := by
    have := Fips204.decompose_range (p := Fips204.ml65) (.inr (.inl rfl)) x
    rw [Fips204.decompose_eq rfl] at this
    generalize decompose x = d at this ⊢
    obtain ⟨-, -, a, b⟩ := this
    norm_num [q] at a b
    exact abs_le.2 ⟨a, b⟩
  refine index_loop _ (fun n (s : U64) => (s.val : ℤ) = ∑ k ∈ Finset.range n, cost R.val ((p.val[k]!).val : Fq) ∧
    s.val ≤ n * 2 ^ 40) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' s hj e ⟨h1, h2⟩
    have hj' : j.val < 256 := by scalar_tac
    unfold challenge.poly_score_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    have hv : i.val = (decompose ((p.val[j.val]!).val : Fq)).2 := by
      rw [← hat _ hj', hi, getElem!_pos low.val j.val (by simp [hj'])]
    have hb := hrange ((p.val[j.val]!).val : Fq)
    step as ⟨i1, hi1⟩
    have hz : (i1.val : ℤ) = |(decompose ((p.val[j.val]!).val : Fq)).2| := by rw [hi1, hv, Int.natCast_natAbs]
    step as ⟨reach, hreach⟩
    have hG : challenge.GAMMA2.val = 261888 := by unfold challenge.GAMMA2; rfl
    rw [Finset.sum_range_succ, cost, ← hz, ← h1]
    split_ifs with c
    · have c' : 261888 < reach.val := by scalar_tac
      step as ⟨i2, hi2⟩
      step as ⟨o, ho⟩
      have ho' : o.val = i2.val := by scalar_tac
      have hs : o.val * o.val ≤ 2 ^ 40 := by
        calc _ ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
          _ = _ := by norm_num
      step as ⟨i3, hi3⟩
      step as ⟨s1, hs1⟩
      refine ⟨_, rfl, ?_, by omega⟩
      rw [max_eq_left (by omega), show (R.val : ℤ) + i1.val - 261888 = o.val by omega, hs1, hi3]
      push_cast; ring
    · have c' : ¬ 261888 < reach.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, ?_, h2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
      rw [max_eq_right (by omega)]; simp
  · intro it it' s e h
    unfold challenge.poly_score_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

@[step] theorem score_spec (w : WordsK) (R : U32) (hw : Within q 6 w.val) (hR : R.val < 2 ^ 20) :
    challenge.score w R ⦃ r => (r.val : ℤ) = ShortLived.score R.val (modQ 6 w.val) ∧ r.val ≤ 6 * (256 * 2 ^ 40) ⦄ := by
  unfold challenge.score challenge.score_loop
  refine index_loop _ (fun n (s : U64) => (s.val : ℤ) = ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range 256,
    cost R.val ((w.val[i]!.val[k]!).val : Fq) ∧ s.val ≤ n * (256 * 2 ^ 40)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    rw [rows_val] at hi
    unfold challenge.score_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : a = w.val[i.val]! := by rw [ha, getElem!_pos w.val i.val (by scalar_tac)]
    have hred : Refine.Mldsa.Red a := ea ▸ hw.under hi
    step as ⟨t, ht, hb⟩
    step as ⟨s1, hs1⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [Finset.sum_range_succ, ← h1, ← ea, ← ht, hs1]
    push_cast; rfl
  · rintro it it' s e ⟨h1, h2⟩
    unfold challenge.score_loop.body
    simp only [e, bind_tc_ok]
    rw [rows_val] at h1 h2
    refine ⟨_, rfl, ?_, h2⟩
    rw [h1, ShortLived.score, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cost, modQ, finProdFinEquiv_apply_val, Nat.add_comm, nat_at _ _ k.isLt]

@[step] theorem steer_spec (w col : WordsK) (R : U32) (A : Mat) (hw : Within q 6 w.val) (hc : Within q 6 col.val)
    (hA : modQ 6 col.val = ShortLived.column A) (hR : R.val < 2 ^ 20) :
    challenge.steer w col R ⦃ r => r.val = (ShortLived.pick R.val A (modQ 6 w.val)).val ⦄ := by
  unfold challenge.steer challenge.steer_loop
  have hO : challenge.OFFSETS.val = 16 := by unfold challenge.OFFSETS; rfl
  let f : Fin 16 → ℤ := fun κ => ShortLived.score R.val (modQ 6 w.val + rot κ.val (ShortLived.column A))
  refine span_loop steps16 _ (fun n (s : U16 × U64) => (n = 0 ∧ s.2 = core.num.U64.MAX) ∨
    ∃ κ : Fin 16, ((List.finRange 16).take n).argmin f = some κ ∧ s.1.val = κ.val ∧ (s.2.val : ℤ) = f κ) _ _ _ _
    (.inl ⟨rfl, rfl⟩) ?_ ?_
  · rintro k it it' ⟨best, least⟩ - hk e hI
    rw [hO] at hk
    unfold challenge.steer_loop.body
    simp only [e, bind_tc_ok]
    step with shifted_spec w col k hw hc (by omega) as ⟨a, ha1, ha2⟩
    step as ⟨s, hs, hb⟩
    have hf : (s.val : ℤ) = f ⟨k.val, hk⟩ := by rw [hs, ha2, hA]
    have ht : (List.finRange 16).take (k.val + 1) = (List.finRange 16).take k.val ++ [⟨k.val, hk⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk), List.getElem_finRange]; rfl
    dsimp only at hI
    split_ifs with c
    · refine (spec_ok _).2 (.inl ⟨_, rfl, .inr ⟨⟨k.val, hk⟩, ?_, rfl, hf⟩⟩)
      rw [ht, List.argmin_concat]
      rcases hI with ⟨h0, -⟩ | ⟨κ, h1, -, h3⟩
      · rw [show (List.finRange 16).take k.val = [] by rw [h0]; rfl]; rfl
      · rw [h1]
        exact if_pos (by rw [← hf, ← h3]; scalar_tac)
    · rcases hI with ⟨-, h0⟩ | ⟨κ, h1, h2, h3⟩
      · exfalso
        have : least.val = 2 ^ 64 - 1 := by rw [h0]; rfl
        scalar_tac
      · refine (spec_ok _).2 (.inl ⟨_, rfl, .inr ⟨κ, ?_, h2, h3⟩⟩)
        rw [ht, List.argmin_concat, h1]
        exact if_neg (by rw [← hf, ← h3]; scalar_tac)
  · rintro it it' ⟨best, least⟩ e hI
    unfold challenge.steer_loop.body
    simp only [e, bind_tc_ok]
    rw [hO] at hI
    rcases hI with ⟨h0, -⟩ | ⟨κ, h1, h2, -⟩
    · simp at h0
    · refine ⟨_, rfl, ?_⟩
      rw [List.take_of_length_le (by simp)] at h1
      rw [ShortLived.pick, h1]
      exact h2

/-! ## Hashes -/

theorem h_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (x : Slice U8) :
    @nilas.hash.h X x ⦃ o => bytes o.val = List.ofFn (O.h (bytes x.val)) ⦄ := by
  obtain ⟨o, e, ho⟩ := h.2.2.1 x
  simp only [nilas.hash.h, e, spec_ok]
  rw [← ho]
  exact (ofFn_fixed 256 _ o.property).symm

theorem ofFn_fix_le (n : ℕ) (x : Bytes) (h : n ≤ x.length) : List.ofFn (fix n x) = x.take n := by
  rw [← fix_take, ofFn_fix _ _ (by simp [h])]

/-- The first 64 bytes of H. -/
theorem h_digest {X : nilas.Ext} {O : Oracles} (h : Runs X O) (x : Slice U8) :
    (do let a ← @nilas.hash.h X x
        let s ← lift (Array.to_slice a)
        commit.digest_from s 0#usize) ⦃ r => List.ofFn (Rust.fixed 64 r.val) = take 64 (O.h (bytes x.val)) ⦄ := by
  apply spec_bind (h_spec h x)
  intro a ha
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_from_spec _ _ (by simp)) fun r hr => ?_
  rw [hr, ofFn_fix_le _ _ (by simp), take, ← ha, to_slice_val]
  rfl

theorem key_hash_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (pk : Slice U8) :
    @challenge.key_hash X pk ⦃ r => List.ofFn (Rust.fixed 64 r.val) = take 64 (O.h (bytes pk.val)) ⦄ := by
  exact h_digest h pk

theorem message_hash_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (tr : Std.Array U8 64#usize) (ctx M : Slice U8)
    (hl : 64 + 2 + ctx.val.length + M.val.length ≤ Usize.max) : @challenge.message_hash X tr ctx M ⦃ r =>
      if ctx.val.length ≤ 255 then (r.map fun (d : Std.Array U8 64#usize) => List.ofFn (Rust.fixed 64 d.val)) =
        some (take 64 (O.h (bytes tr.val ++ Nilas.formatted (bytes ctx.val) (bytes M.val))))
      else r = none ⦄ := by
  have := tr.property
  unfold challenge.message_hash
  dsimp only
  by_cases c : ctx.val.length ≤ 255
  · rw [if_neg (by scalar_tac)]
    simp only [if_pos c]
    step as ⟨s, hs⟩
    step as ⟨v0, h0⟩
    have l0 : v0.val.length = 64 := by simp [h0, hs]
    step as ⟨v1, h1⟩
    step as ⟨n, hn⟩
    have l1 : v1.val.length = 65 := by simp [h1, l0]
    step as ⟨v2, h2⟩
    have l2 : v2.val.length = 66 := by simp [h2, l1]
    step as ⟨v3, h3⟩
    have l3 : v3.val.length = 66 + ctx.val.length := by simp [h3, l2]
    step as ⟨v4, h4⟩
    have hi : byte n = Fin.ofNat 256 ctx.val.length := by
      apply Fin.ext
      simp only [byte_val, hn, UScalar.cast_val_eq, Slice.len_val, Fin.val_ofNat]
      rfl
    have hb : bytes v4.val = bytes tr.val ++ Nilas.formatted (bytes ctx.val) (bytes M.val) := by
      simp [h4, h3, h2, h1, h0, hs, hi, Nilas.formatted]
      rfl
    apply spec_bind (h_spec h _)
    intro a ha
    simp only [lift, bind_tc_ok]
    apply spec_bind (digest_from_spec _ _ (by simp))
    intro r hr
    rw [deref_val, hb] at ha
    rw [spec_ok, Option.map_some, hr, ofFn_fix_le _ _ (by simp), take, ← ha, to_slice_val]
    rfl
  · rw [if_pos (by scalar_tac), spec_ok, if_neg c]

/-! ## SampleInBall -/

/-- One turn of SampleInBall, on the byte j. The state holds c and i. -/
def ballTurn (o : Out) (s : (ℕ → ℤ) × ℕ) (j : Fin 256) : (ℕ → ℤ) × ℕ :=
  if s.2 < 256 ∧ j.val ≤ s.2 then (update (update s.1 s.2 (s.1 j)) j
    (if (o (.ofNat _ ((s.2 - 207) / 8))).val.testBit ((s.2 - 207) % 8) then -1 else 1), s.2 + 1) else s

theorem sampleInBall_eq (o : Out) (k : Fin 256) :
    sampleInBall o k = (((List.ofFn o).drop 8).foldl (ballTurn o) (fun _ => 0, 207)).1 k := by
  unfold sampleInBall
  generalize (List.ofFn o).drop 8 = l
  rfl

/-- The words c hold the signs f, with q - 1 for -1. -/
def SignWords (c : Words) (f : ℕ → ℤ) : Prop :=
  ∀ n < 256, ((c.val[n]!).val = 0 ∧ f n = 0) ∨ ((c.val[n]!).val = 1 ∧ f n = 1) ∨ ((c.val[n]!).val = 8380416 ∧ f n = -1)

theorem ball_words (x : Std.Array U8 256#usize) : challenge.ball x ⦃ c =>
    SignWords c (((List.ofFn (Rust.fixed 256 x.val)).drop 8).foldl (ballTurn (Rust.fixed 256 x.val)) (fun _ => 0, 207)).1 ⦄ := by
  have hx : x.val.length = 256 := x.property
  rw [ofFn_fixed _ _ hx]
  set o := Rust.fixed 256 x.val with ho
  let st (n : ℕ) := ((((bytes x.val).drop 8).take (n - 8)).foldl (ballTurn o) (fun _ => 0, 207))
  have hT : suite.TAU.val = 49 := by unfold suite.TAU; rfl
  unfold challenge.ball challenge.ball_loop
  step as ⟨i0, hi0⟩
  refine span_loop stepsSize _ (fun n (s : Words × Usize) => SignWords s.1 (st n).1 ∧ s.2.val = (st n).2 ∧
    207 ≤ s.2.val ∧ s.2.val ≤ 256) _ _ _ _ ⟨fun n hn => .inl ⟨?_, rfl⟩, show i0.val = 207 by omega,
    show 207 ≤ i0.val by omega, show i0.val ≤ 256 by omega⟩ ?_ ?_
  · rw [Array.repeat_val, getElem!_pos _ n (by rw [List.length_replicate]; exact hn), List.getElem_replicate]; rfl
  · rintro a it it' ⟨c, i⟩ h8 ha e ⟨h1, h2, h3, h4⟩
    have h8' : 8 ≤ a.val := by simpa using h8
    have ha' : a.val < 256 := by simpa using ha
    dsimp only at h1 h2 h3 h4
    have hst : st (a.val + 1) = ballTurn o (st a.val) (byte (x.val[a.val]'(by omega))) := by
      simp only [st]
      rw [show a.val + 1 - 8 = a.val - 8 + 1 by omega, List.take_add_one, List.getElem?_drop,
        show 8 + (a.val - 8) = a.val by omega, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
        List.foldl_append]
      simp [bytes]
    unfold challenge.ball_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨b, hb⟩
    step as ⟨j, hj⟩
    have hj' : j.val = (byte (x.val[a.val]'(by omega))).val := by rw [byte_val, ← hb]; scalar_tac
    have hjl : j.val < 256 := hj' ▸ (byte _).isLt
    rw [hst, ballTurn, ← h2, ← hj']
    by_cases c0 : i.val < 256 ∧ j.val ≤ i.val
    · obtain ⟨c1, c2⟩ := c0
      rw [if_pos (by scalar_tac), if_pos (by scalar_tac), if_pos ⟨c1, c2⟩]
      step as ⟨n0, hn0⟩
      step as ⟨n, hn'⟩
      have hn : n.val = i.val - 207 := by omega
      step as ⟨v, hv⟩
      step as ⟨d, hd⟩
      step as ⟨n3, hn3⟩
      step as ⟨y, hy⟩
      step as ⟨n5, hn5⟩
      step as ⟨y6, hy6⟩
      step as ⟨y7, hy7⟩
      have hl : n3.val < 256 := by omega
      have hbit : (o (Fin.ofNat 256 ((i.val - 207) / 8))).val.testBit ((i.val - 207) % 8) = decide (y7.val = 1) := by
        have : (o (Fin.ofNat 256 ((i.val - 207) / 8))).val = y.val := by
          rw [ho, Rust.fixed, fix, Fin.val_ofNat, ← hn, ← hn3, Nat.mod_eq_of_lt hl, bytes_getD (by omega), hy]
        rw [this, Nat.testBit_eq_decide_div_mod_eq, hy7, hy6, Nat.shiftRight_eq_div_pow, hn5, hn]
      have hQ : mldsa.ring.Q.val = 8380417 := by unfold mldsa.ring.Q; rfl
      have key (z : U32) (s : ℤ) (hz : (z.val = 1 ∧ s = 1) ∨ (z.val = 8380416 ∧ s = -1)) :
          SignWords (d.set j z) (update (update (st a.val).1 i.val ((st a.val).1 j.val)) j.val s) := by
        intro m hm
        rw [at_set _ _ _ _ hjl, hd, at_set _ _ _ _ c1, update_apply, update_apply]
        split_ifs with e1 e2
        · exact .inr hz
        · rw [hv, ← getElem!_pos c.val j.val (by scalar_tac)]
          exact h1 _ hjl
        · exact h1 _ hm
      rw [hbit]
      by_cases c7 : y7 = 1#u8
      · rw [if_pos c7, if_pos (by rw [c7]; rfl)]
        step as ⟨z, hz⟩
        step as ⟨g, hg⟩
        step as ⟨i9, hi9⟩
        exact .inl ⟨_, rfl, hg ▸ key z _ (.inr ⟨by omega, rfl⟩), hi9, by dsimp only; omega, by dsimp only; omega⟩
      · rw [if_neg c7, if_neg (by simp only [decide_eq_true_eq]; scalar_tac)]
        simp only [bind_tc_ok]
        step as ⟨g, hg⟩
        step as ⟨i9, hi9⟩
        exact .inl ⟨_, rfl, hg ▸ key _ _ (.inl ⟨rfl, rfl⟩), hi9, by dsimp only; omega, by dsimp only; omega⟩
    · rw [if_neg c0]
      split_ifs with c1 c2
      · exact absurd ⟨by scalar_tac, by scalar_tac⟩ c0
      all_goals exact (spec_ok _).2 (.inl ⟨_, rfl, h1, h2, h3, h4⟩)
  · rintro it it' ⟨c, i⟩ e ⟨h1, -⟩
    unfold challenge.ball_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [st] at h1
    rwa [List.take_of_length_le (by simp [hx])] at h1

@[step] theorem ball_spec (x : Std.Array U8 256#usize) : challenge.ball x ⦃ c => Within q 1 [c] ∧
    signs c = sampleInBall (Rust.fixed 256 x.val) ∧
    ∀ k, (coeffs c k : ℤ) = sampleInBall (Rust.fixed 256 x.val) k % q ⦄ := by
  refine spec_mono (ball_words x) fun c h => ⟨fun i hi => ?_, funext fun k => ?_, fun k => ?_⟩
  · have := h i (by omega)
    rw [nat, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [List.getElem!_cons_zero, q]
    omega
  · rw [sampleInBall_eq, signs, coeffs]
    rcases h k k.isLt with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> rfl
  · rw [sampleInBall_eq, coeffs]
    rcases h k k.isLt with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> rfl

/-! ## The challenge of a session -/

@[step] theorem new_loop_spec (v z : WordsK) (hv : Within q 6 v.val) :
    challenge.Challenge.new_loop ⟨0#usize, suite.K⟩ v z ⦃ r => Within 16 6 r.val ∧
      (fun i : Fin (6 * 256) => (nat r.val i : ZMod 16)) = highBits (modQ 6 v.val) ⦄ := by
  unfold challenge.Challenge.new_loop
  refine spec_mono (fill_loop _ (fun i (p : Words) => Refine.Mldsa.Under 16 p ∧
    ∀ k < 256, ((p.val[k]!).val : ℤ) = (decompose ((v.val[i]!.val[k]!).val : Fq)).1) _ _ _ (by simp)
    (by simp [rows_val]) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    rw [rows_val] at hi
    unfold challenge.Challenge.new_loop.body
    simp only [e, bind_tc_ok, set_eq]
    step as ⟨a, ha⟩
    have ea : a = v.val[i.val]! := by rw [ha, getElem!_pos v.val i.val (by scalar_tac)]
    have hred : Refine.Mldsa.Red a := ea ▸ hv.under hi
    step as ⟨a1, h1, h2⟩
    step as ⟨a2, h3⟩
    refine ⟨a1, h1, fun k hk => ?_, by rw [h3]⟩
    have := congrArg (·[(⟨k, hk⟩ : Fin 256)]) h2
    simp only [Refine.Mldsa.ri, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map, Refine.Mldsa.rq,
      Fips204.highBits] at this
    rw [this, Fips204.decompose_eq rfl, ea]
  · intro it it' x e
    unfold challenge.Challenge.new_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨hr, -⟩
    rw [rows_val] at hr
    refine ⟨within_of_under fun i hi => (hr i (by simp) hi).1, funext fun c => ?_⟩
    have := (hr (c.val / 256) (by simp) (by omega)).2 (c.val % 256) (Nat.mod_lt _ (by decide))
    simp only [highBits_form, useHint_form, modQ, nat, Bool.false_eq_true, if_false]
    rw [← this, Int.cast_natCast]

theorem packed_w1 {v : List Words} (hv : Within 16 6 v) :
    packed 4 6 v = w1Encode fun i : Fin (6 * 256) => (nat v i : ZMod 16) := by
  (unfold packed; rewrite [w1Encode_fun]; beta_reduce)
  refine congrArg (bitPack 4) (funext fun i => ?_)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hv i (by omega))]

theorem new_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (w col : WordsK) (R : U32)
    (mu : Std.Array U8 64#usize) (A : Mat) (hw : Within q 6 w.val) (hc : Within q 6 col.val)
    (hA : modQ 6 col.val = ShortLived.column A) (hR : R.val < 2 ^ 20) :
    @challenge.Challenge.new X w col R mu ⦃ ch =>
      let w1 := ShortLived.steered R.val A (modQ 6 w.val)
      let ct := take 48 (O.h (bytes mu.val ++ w1Encode w1))
      ch.kappa.val = (ShortLived.pick R.val A (modQ 6 w.val)).val ∧ Within 16 6 ch.w1.val ∧
      (fun i : Fin (6 * 256) => (nat ch.w1.val i : ZMod 16)) = w1 ∧ bytes ch.c_tilde.val = ct ∧ Within q 1 [ch.c] ∧
      signs ch.c = sampleInBall (O.h ct) ∧ ∀ k, (coeffs ch.c k : ℤ) = sampleInBall (O.h ct) k % q ⦄ := by
  unfold challenge.Challenge.new
  apply spec_bind (steer_spec w col R A hw hc hA hR)
  intro κ hκ
  have hκ' : κ.val < 16 := hκ ▸ (ShortLived.pick _ _ _).isLt
  apply spec_bind (shifted_spec w col κ hw hc (by omega))
  rintro v ⟨hv1, hv2⟩
  dsimp only
  apply spec_bind (new_loop_spec v _ hv1)
  rintro w1 ⟨h1, h2⟩
  have hw1 : (fun i : Fin (6 * 256) => (nat w1.val i : ZMod 16)) = ShortLived.steered R.val A (modQ 6 w.val) := by
    rw [h2, hv2, hκ, hA]; rfl
  simp only [lift, bind_tc_ok, to_vec_eq]
  have big := usize_big
  have lm : mu.val.length = 64 := mu.property
  have put := vectors.2.2.2.2.2.2.2.2.1 ⟨mu.to_slice⟩ w1.to_slice suite.K 4#u32 (by simp [rows_val]) (by simp) (by simp)
    (by rw [rows_val, to_slice_val]; exact h1) (by simp [rows_val]; omega)
  apply spec_bind put
  intro input hin
  have hb : bytes input.deref.val = bytes mu.val ++ w1Encode (ShortLived.steered R.val A (modQ 6 w.val)) := by
    rw [deref_val, hin, rows_val, vec_mk_val, to_slice_val, to_slice_val, ← hw1, ← packed_w1 h1]; rfl
  have hH : suite.HASH.val = 48 := by unfold suite.HASH; rfl
  simp only [Array.to_slice_mut]
  apply spec_bind (h_spec h _)
  intro a1 ha1
  step as ⟨s4, hs4, hl4⟩
  step as ⟨s5, hs5⟩
  obtain ⟨ct, ect, hct⟩ : ∃ ct : Std.Array U8 48#usize, ct = (Array.repeat 48#usize 0#u8).from_slice s5 ∧ ct.val = s4.val :=
    ⟨_, rfl, by rw [hs5]; exact Array.from_slice_val _ _ (by simpa [hH] using hl4)⟩
  rw [← ect]
  have hc' : bytes ct.val = take 48 (O.h (bytes mu.val ++ w1Encode (ShortLived.steered R.val A (modQ 6 w.val)))) := by
    rw [hct, hs4, take, ← hb, ← ha1, hH, ← bytes_take, to_slice_val]
    rfl
  apply spec_bind (h_spec h _)
  intro a2 ha2
  have ho : Rust.fixed 256 a2.val = O.h (bytes ct.val) := by rw [Rust.fixed, ha2, fix_ofFn, to_slice_val]
  apply spec_bind (ball_spec a2)
  rintro c ⟨c1, c2, c3⟩
  rw [ho, hc'] at c2 c3
  exact (spec_ok _).2 ⟨hκ, h1, hw1, hc', c1, c2, c3⟩

theorem eval_challengeOf (H : Bytes → Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    eval H (challengeOf (fun y => (call y : Prog Bytes (fun _ => Out) Out)) mu w1) =
      some (take 48 (H (mu ++ w1Encode w1)), sampleInBall (H (take 48 (H (mu ++ w1Encode w1))))) := rfl

theorem challenges (O : Oracles) : Challenges O := by
  refine ⟨first_column_spec, shifted_spec, fun w R hw hR => spec_mono (score_spec w R hw hR) fun _ h => h.1,
    steer_spec, fun _ pk h => key_hash_spec h pk, fun _ tr ctx M h hl => message_hash_spec h tr ctx M hl, ball_spec,
    fun _ w col R mu A h hw hc hA hR => spec_mono (new_spec h w col R mu A hw hc hA hR) ?_⟩
  intro ch h
  simp only [eval_challengeOf, Option.getD_some]
  exact h

end Refine.Nilas
