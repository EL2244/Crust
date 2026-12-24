import Refine.Pingo.Proof.Steering.Pair
import Refine.Pingo.Statement.Steering
import Refine.Pingo.Proof.Stream
/-! # The pairs of four streams -/
noncomputable section
namespace Refine.Pingo.Turn
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar Classical pingo Finset
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow Runs retry roundedUp draws firstKept two)
open Refine.Glaze.Rotation

open latent.rotation

abbrev src := stream.Four.Insts.PingoLatentRotationSource
def word (F : Flow) (j : ℕ) : ℕ := number (read F j 8)
theorem word_laced (fs : ℕ → Flow) (N : ℕ) : word (laced fs) (8 * N) = number (read (fs (N % 4)) (8 * (N / 4)) 8) := by
  unfold word
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  have := i.2
  show laced fs _ = _
  rw [laced, show (8 * N + i.val) / 8 = N by omega, show (8 * N + i.val) / 32 = N / 4 by omega, show (8 * N + i.val) % 8 = i by omega]
theorem chunk_val : CHUNK.val = 136 := by simp [CHUNK]

theorem fill_spec (hx : Laws) {x : stream.Four} {fs c} (h : Ahead x fs (2 * c)) (out) : src.fill x out ⦃ y w =>
    Ahead y fs (2 * (c + 1)) ∧ ∀ n < 136, (w.val[n]!).val = word (laced fs) (1088 * c + 8 * n) ⦄ := by
  have l4 : stream.LANES.val = 4 := by simp [stream.LANES]
  have w17 : stream.WORDS.val = 17 := by simp [stream.WORDS]
  have ch := chunk_val
  show stream.Four.Insts.PingoLatentRotationSource.fill x out ⦃ _ ⦄
  unfold stream.Four.Insts.PingoLatentRotationSource.fill
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  have e1 : i1.val = 2 := by rw [h1, hi, l4, w17, ch]
  unfold stream.Four.Insts.PingoLatentRotationSource.fill_loop0
  refine index_loop _ (fun k (s : stream.Four × Std.Array U64 136#usize) => Ahead s.1 fs (2 * c + k) ∧
    ∀ n < 68 * k, (s.2.val[n]!).val = word (laced fs) (1088 * c + 8 * n)) _ _ _ _ (by simp) ⟨h, by simp⟩ ?_ ?_
  · rintro p it it' ⟨y, o⟩ hp e ⟨g1, g2⟩
    rw [e1] at hp
    dsimp only at g1 g2
    simp only [stream.Four.Insts.PingoLatentRotationSource.fill_loop0.body, e, bind_tc_ok]
    step with block_spec hx g1 as ⟨b, y', b1, b2, b3⟩
    have inner : stream.Four.Insts.PingoLatentRotationSource.fill_loop0_loop0 ⟨0#usize, stream.WORDS⟩ o p b ⦃ o' =>
        ∀ n < 68 * (p.val + 1), (o'.val[n]!).val = word (laced fs) (1088 * c + 8 * n) ⦄ := by
      unfold stream.Four.Insts.PingoLatentRotationSource.fill_loop0_loop0
      refine index_loop _ (fun k (s : Std.Array U64 136#usize) =>
        ∀ n < 68 * p.val + 4 * k, (s.val[n]!).val = word (laced fs) (1088 * c + 8 * n)) _ _ _ _ (by simp) (by simpa using g2) ?_ ?_
      · rintro w it it' o hw e g
        rw [w17] at hw
        simp only [stream.Four.Insts.PingoLatentRotationSource.fill_loop0_loop0.body, e, bind_tc_ok, lift]
        step as ⟨a0, f0⟩
        step as ⟨a1, f1⟩
        step as ⟨a2, f2⟩
        step as ⟨a3, f3⟩
        rw [f1, f0, l4, w17] at f2
        rw [l4] at f3
        step as ⟨s, back, s1, s2, s3⟩
        step as ⟨a, fa⟩
        step as ⟨s', fs'⟩
        refine ⟨_, rfl, fun n hn => ?_⟩
        have ol : o.val.length = 136 := o.property
        have al : a.val.length = 4 := a.property
        rw [s3, fs']
        by_cases c' : n < a2.val
        · rw [← g n (by omega)]; congr 1; simp_lists [List.getElem!_setSlice!_prefix]
        · have q := b2 (n - a2.val) (by omega) w.val (by simp at b1; omega)
          rw [show 1088 * c + 8 * n = 8 * (136 * c + n) by ring, word_laced, show (136 * c + n) % 4 = n - a2.val by omega,
            show (136 * c + n) / 4 = 17 * (2 * c + p.val) + w.val by omega, ← q, getElem!_pos b.val _ (by simp at b1; omega), ← fa]
          congr 1
          simp_lists [List.getElem!_setSlice!_middle]
      · rintro it it' o e g
        simp only [stream.Four.Insts.PingoLatentRotationSource.fill_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by rw [w17] at g; exact fun n hn => g n (by omega)⟩
    step with inner as ⟨o', ho⟩
    exact ⟨_, rfl, b3, ho⟩
  · rintro it it' ⟨y, o⟩ e ⟨g1, g2⟩
    simp only [stream.Four.Insts.PingoLatentRotationSource.fill_loop0.body, e, bind_tc_ok]
    rw [e1] at g1 g2
    exact (spec_ok _).2 ⟨_, rfl, g1, g2⟩

/-- The rounded values of two words. -/
def both (x y : ℕ) : ℤ × ℤ := (roundedUp (box x y).1 20, roundedUp (box x y).2 20)
/-- Pair i of the values belongs to pair i of the words. -/
def Fine (w : Std.Array U64 136#usize) (v : Std.Array I64 136#usize) (i : ℕ) : Prop := 2 ^ 28 ≤ (w.val[2 * i]!).val →
  ((v.val[2 * i]!).val, (v.val[2 * i + 1]!).val) = both (w.val[2 * i]!).val (w.val[2 * i + 1]!).val
theorem fine_set (w v : _) (i k : ℕ) (a b : I64) (hk : k < 68) (hi : i ≠ k) (h : Fine w v i) {v' : Std.Array I64 136#usize}
    (e : v'.val = (v.val.set (2 * k) a).set (2 * k + 1) b) : Fine w v' i := fun c => by
  rw [← h c, e]; congr 2 <;> simp_lists
theorem fine_new (w : _) (v : Std.Array I64 136#usize) (k : ℕ) (a b : I64) (hk : k < 68) {v' : Std.Array I64 136#usize}
    (e : v'.val = (v.val.set (2 * k) a).set (2 * k + 1) b)
    (h : 2 ^ 28 ≤ (w.val[2 * k]!).val → (a.val, b.val) = both (w.val[2 * k]!).val (w.val[2 * k + 1]!).val) : Fine w v' k := fun c => by
  have : v.val.length = 136 := v.property
  rw [← h c, e]; congr 2 <;> simp_lists

theorem propose_loop [Ext] (hp : Proposes) (w v o) (n : Usize) (hn : n.val = 68) : Pairs.refill_loop0 ⟨0#usize, n⟩ w v o ⦃ v' o' =>
    ∀ i < 68, o'.val[i]! = false → Fine w v' i ⦄ := by
  unfold Pairs.refill_loop0
  refine index_loop _ (fun k (s : Std.Array I64 136#usize × Std.Array Bool 68#usize) => ∀ i < k, s.2.val[i]! = false → Fine w s.1 i)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨v, o⟩ hi e g
    rw [hn] at hi
    dsimp only at g
    simp only [Pairs.refill_loop0.body, e, bind_tc_ok]
    step as ⟨a1, f1⟩
    step as ⟨x, fx⟩
    step as ⟨a2, f2⟩
    step as ⟨a3, f3⟩
    step as ⟨y, fy⟩
    step with hp x y as ⟨a, b, cl, fp⟩
    step as ⟨a4, f4⟩
    step as ⟨v1, g1⟩
    step as ⟨a5, f5⟩
    step as ⟨a6, f6⟩
    step as ⟨v2, g2⟩
    step as ⟨o1, g3⟩
    have e2 : v2.val = (v.val.set (2 * i.val) a).set (2 * i.val + 1) b := by simp [g2, g1, f4, f6, f5]
    have ol : o.val.length = 68 := o.property
    have wl : w.val.length = 136 := w.property
    refine ⟨_, rfl, fun j hj c => ?_⟩
    dsimp only at c ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · refine fine_set w v j i.val a b hi (by omega) (g j hj ?_) e2
      rw [← c, g3]; simp_lists
    · refine fine_new w v _ a b hi e2 ?_
      have ex : w.val[2 * i.val]! = x := by rw [fx, getElem!_pos _ _ (by omega)]; simp [f1]
      have ey : w.val[2 * i.val + 1]! = y := by rw [fy, getElem!_pos _ _ (by omega)]; simp [f3, f2]
      rw [ex, ey]
      refine fun q => Prod.ext (fp ?_ q).1 (fp ?_ q).2 <;> (rw [← c, g3]; simp_lists)
  · rintro it it' ⟨v, o⟩ e g
    simp only [Pairs.refill_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hn] at g; exact g⟩
theorem down_eq : Pairs.refill.DOWN = ok 20#u32 := by
  have : Pairs.refill.DOWN ⦃ r => r.val = 20 ⦄ := by
    have : ENTRY_BITS.val = 28 := by simp [ENTRY_BITS]
    unfold Pairs.refill.DOWN
    step as ⟨r, e⟩; omega
  obtain ⟨r, e, h⟩ := spec_imp_exists this
  rw [e, (UScalar.eq_of_val_eq h : r = 20#u32)]
theorem exact_loop (w v o) (n : Usize) (hn : n.val = 68) (h : ∀ i < 68, o.val[i]! = false → Fine w v i) :
    Pairs.refill_loop1 ⟨0#usize, n⟩ w v o ⦃ v' => ∀ i < 68, Fine w v' i ⦄ := by
  unfold Pairs.refill_loop1
  refine index_loop _ (fun k (s : Std.Array I64 136#usize) => ∀ i < 68, (i < k ∨ o.val[i]! = false) → Fine w s i)
    _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro i it it' v hi e g
    rw [hn] at hi
    have ol : o.val.length = 68 := o.property
    have wl : w.val.length = 136 := w.property
    simp only [Pairs.refill_loop1.body, e, down_eq, lift, bind_tc_ok]
    step as ⟨c, fc⟩
    split
    · step as ⟨a1, f1⟩
      step as ⟨x, fx⟩
      step as ⟨a2, f2⟩
      step as ⟨a3, f3⟩
      step as ⟨y, fy⟩
      step with pair_spec x y as ⟨a, b, fp⟩
      have bd := box_all (x := x.val) y.val (by scalar_tac)
      rw [← fp] at bd
      have := abs_le.1 bd.1; have := abs_le.1 bd.2
      have half (u : U32) (hu : u.val = 19) : (1#i128 <<< u : Result I128) ⦃ r => r.val = 2 ^ 19 ⦄ := by
        step as ⟨r, er⟩; rw [er, hu]; exact (shl128 (by norm_num)).trans (by norm_num)
      have cut (z s r : I128) (hz : |z.val| ≤ 2 ^ 53) (hs : s.val = z.val + 2 ^ 19) (hr : r.val = s.val >>> (20#u32).val) :
          (IScalar.cast .I64 r).val = roundedUp z.val 20 := by
        have : r.val = roundedUp z.val 20 := by rw [hr, shr_eq, hs]; rfl
        rw [IScalar.cast_val_eq, this]
        exact bmod_small (k := 63) ((roundedUp_abs (b := 2 ^ 33) (by norm_num) (hz.trans (by norm_num))).trans_lt (by norm_num))
      step as ⟨u1, k1⟩
      step with half u1 (by simpa using k1) as ⟨h1, k2⟩
      step as ⟨s1, k3⟩
      step as ⟨r1, k4⟩
      step as ⟨a4, f4⟩
      step as ⟨v1, g1⟩
      step as ⟨u2, m1⟩
      step with half u2 (by simpa using m1) as ⟨h2, m2⟩
      step as ⟨s2, m3⟩
      step as ⟨r2, m4⟩
      step as ⟨a5, f5⟩
      step as ⟨a6, f6⟩
      step as ⟨v2, g2⟩
      have e2 : v2.val = (v.val.set (2 * i.val) (IScalar.cast .I64 r1)).set (2 * i.val + 1) (IScalar.cast .I64 r2) := by simp [g2, g1, f4, f6, f5]
      refine ⟨_, rfl, fun j hj c => ?_⟩
      by_cases ji : j = i.val
      · subst ji
        refine fine_new w v _ _ _ hi e2 fun _ => ?_
        have ex : w.val[2 * i.val]! = x := by rw [fx, getElem!_pos _ _ (by omega)]; simp [f1]
        have ey : w.val[2 * i.val + 1]! = y := by rw [fy, getElem!_pos _ _ (by omega)]; simp [f3, f2]
        rw [ex, ey, both, ← fp, cut a s1 r1 bd.1 (by rw [k3, k2]) k4, cut b s2 r2 bd.2 (by rw [m3, m2]) m4]
      · exact fine_set w v j i.val _ _ hi ji (g j hj (c.imp_left fun _ => by omega)) e2
    · rename_i c'
      refine (spec_ok _).2 ⟨_, rfl, fun j hj q => g j hj ?_⟩
      by_cases ji : j = i.val
      · subst ji; right; rw [getElem!_pos _ _ (by omega), ← fc]; simpa using c'
      · exact q.imp_left fun _ => by omega
  · rintro it it' v e g
    simp only [Pairs.refill_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun i hi => g i hi (.inl (by omega))⟩

/-- The chunk in hand starts at the byte b. -/
def Filled (fs : ℕ → Flow) (P : Pairs stream.Four) (b : ℕ) : Prop :=
  (∀ n < 136, (P.words.val[n]!).val = word (laced fs) (b + 8 * n)) ∧ ∀ i < 68, Fine P.words P.values i
/-- P stands at the byte j of the laced streams. -/
def At (fs : ℕ → Flow) (P : Pairs stream.Four) (j : ℕ) : Prop := ∃ c, Ahead P.source fs (2 * c) ∧ P.at.val % 2 = 0 ∧ P.at.val ≤ 136 ∧
  j + 1088 = 1088 * c + 8 * P.at.val ∧ (P.at.val < 136 → Filled fs P (j - 8 * P.at.val))
variable [Ext] (hp : Proposes) (hx : Laws) {fs : ℕ → Flow}
include hp hx
theorem refill_spec {P : Pairs stream.Four} {c} (h : Ahead P.source fs (2 * c)) : Pairs.refill src P ⦃ P' =>
    Ahead P'.source fs (2 * (c + 1)) ∧ P'.at.val = 0 ∧ Filled fs P' (1088 * c) ⦄ := by
  have ch := chunk_val
  unfold Pairs.refill
  step with fill_spec hx h as ⟨y, w, h1, h2⟩
  step as ⟨n, hn⟩
  step with propose_loop hp w _ _ n (by omega) as ⟨v, o, h3⟩
  step as ⟨n', hn'⟩
  step with exact_loop w v o n' (by omega) h3 as ⟨v', h4⟩
  exact ⟨h1, rfl, h2, h4⟩
theorem word_spec {P j} (h : At fs P j) : Pairs.word src P ⦃ x P' => x.val = word (laced fs) j ∧ At fs P' (j + 16) ∧ 2 ≤ P'.at.val ∧
    (2 ^ 28 ≤ x.val → ((P'.values.val[P'.at.val - 2]!).val, (P'.values.val[P'.at.val - 1]!).val) =
      both x.val (word (laced fs) (j + 8))) ⦄ := by
  have ch := chunk_val
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := h
  unfold Pairs.word
  have first : (if P.at = CHUNK then Pairs.refill src P else ok P) ⦃ Q => ∃ c, Ahead Q.source fs (2 * c) ∧ Q.at.val % 2 = 0 ∧
      Q.at.val < 136 ∧ j + 1088 = 1088 * c + 8 * Q.at.val ∧ 1 ≤ c ∧ Filled fs Q (j - 8 * Q.at.val) ⦄ := by
    split
    · rename_i e
      rw [e, ch] at h4
      refine spec_mono (refill_spec hp hx h1) fun Q ⟨q1, q2, q3⟩ => ⟨c + 1, q1, by omega, by omega, by omega, by omega, ?_⟩
      rwa [q2, show j - 8 * 0 = 1088 * c by omega]
    · rename_i e
      have : P.at.val ≠ 136 := fun c => e (UScalar.eq_of_val_eq (c.trans ch.symm))
      exact (spec_ok _).2 ⟨c, h1, h2, by omega, h4, by omega, h5 (by omega)⟩
  refine spec_bind first fun Q ⟨d, q1, q2, q3, q4, q5, q6, q7⟩ => ?_
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨x, ex⟩
  have wl : Q.words.val.length = 136 := Q.words.property
  have ex' : Q.words.val[Q.at.val]! = x := by rw [ex, getElem!_pos _ _ (by omega)]; congr 1; omega
  obtain ⟨k, hk⟩ : ∃ k, Q.at.val = 2 * k := ⟨Q.at.val / 2, by omega⟩
  refine ⟨?_, ⟨d, q1, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun _ => ?_⟩, by omega, fun c => ?_⟩
  · rw [← ex', q6 _ q3]; congr 1; omega
  · rw [show j + 16 - 8 * i.val = j - 8 * Q.at.val by omega]; exact ⟨q6, q7⟩
  · have := q7 k (by omega) (by rw [← hk, ex']; exact c)
    rw [← hk, ex', q6 _ (by omega), show j - 8 * Q.at.val + 8 * (Q.at.val + 1) = j + 8 by omega] at this
    rw [show i.val - 2 = Q.at.val by omega, show i.val - 1 = Q.at.val + 1 by omega]
    exact this
theorem pair_runs {P j} (h : At fs P j) : Runs (Pairs.pair src P) (Glaze.Rotation.pair (laced fs) j) fun r y =>
    (r.1.1.val, r.1.2.val) = (roundedUp y.1.1 20, roundedUp y.1.2 20) ∧ At fs r.2 y.2 := by
  unfold Pairs.pair
  have lp : Runs (Pairs.pair_loop src P) (Glaze.Rotation.pair (laced fs) j) fun Q y => At fs Q y.2 ∧ 2 ≤ Q.at.val ∧
      ((Q.values.val[Q.at.val - 2]!).val, (Q.values.val[Q.at.val - 1]!).val) = (roundedUp y.1.1 20, roundedUp y.1.2 20) := by
    unfold Pairs.pair_loop Glaze.Rotation.pair
    refine Glaze.Runs.firstKept _ 16 _ _ (At fs) _ P j h fun P j h => ?_
    unfold Pairs.pair_loop.body
    step with word_spec hp hx h as ⟨x, Q, q1, q2, q3, q4⟩
    step as ⟨u, hu⟩
    have hu' : u.val = 2 ^ 28 := by rw [hu]; simp [U64.size, U64.numBits]
    rw [(read_take _ j).1, (read_take _ j).2]
    unfold word at q1 q4
    rw [← q1]
    split
    · rename_i c
      rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 ⟨_, rfl, q2⟩
    · rename_i c
      rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨_, rfl, q2, q3, Prod.mk.inj (q4 (by scalar_tac))⟩
  rw [← Option.map_id' (x := Glaze.Rotation.pair (laced fs) j)]
  refine Glaze.Runs.map lp ?_
  rintro Q y - ⟨q1, q2, q3⟩
  obtain ⟨c, -, -, q4, -⟩ := id q1
  have vl : Q.values.val.length = 136 := Q.values.property
  step as ⟨i, hi⟩
  step as ⟨a, ea⟩
  step as ⟨i', hi'⟩
  step as ⟨b, eb⟩
  obtain ⟨r1, r2⟩ := Prod.mk.inj q3
  refine ⟨?_, ?_, q1⟩
  · rw [← r1, ea, getElem!_pos _ _ (by omega)]; simp [hi]
  · rw [← r2, eb, getElem!_pos _ _ (by omega)]; simp [hi']

end Refine.Pingo.Turn
