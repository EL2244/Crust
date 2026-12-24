import Refine.Mldsa.Proof.Keccak
import Refine.Mldsa.Proof.Params
import Refine.Mldsa.Proof.Scalar
import Refine.Mldsa.Proof.SampleUniform
import Fips204.Proof.Sample
import Fips204.Statement.Model
/-! # The samplers on public seeds -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust Sample

@[step] theorem try_sample_in_ball_spec (P : Fips204.Params) (seed : Slice U8) (tau : Usize) (ht : tau.val = P.tau) (h : P.tau ≤ 64) :
    sample.try_sample_in_ball seed tau ⦃ c b => Red c ∧ norm1 (centre1 (rq c)) ≤ 1 ∧ ∑ j : Fin 256, (centre1 (rq c))[j].natAbs ≤ P.tau ∧
      (b = true ↔ (sampleInBall P real used (bytes seed.val)).isSome) ∧ ∀ x ∈ sampleInBall P real used (bytes seed.val), rq c = toRq x ⦄ := by
  refine WP.spec_mono (ball_spec seed tau (by omega)) ?_
  rintro ⟨c, b⟩ ⟨n, hb, e⟩
  rw [ht] at hb e
  exact ⟨hb.red, hb.norm, hb.weight.trans_le hb.2.1, e.trans (Balls.ends (X := real) (b := used) hb h),
    Balls.value (X := real) (b := used) hb h⟩
@[step] theorem sample_in_ball_spec (P : Fips204.Params) (seed : Slice U8) (tau : Usize) (ht : tau.val = P.tau) (h : P.tau ≤ 64) :
    sample.sample_in_ball seed tau ⦃ c => Red c ∧ norm1 (centre1 (rq c)) ≤ 1 ∧ ∑ j : Fin 256, (centre1 (rq c))[j].natAbs ≤ P.tau ∧
      ∀ x ∈ sampleInBall P real used (bytes seed.val), rq c = toRq x ⦄ := by
  unfold sample.sample_in_ball
  step with try_sample_in_ball_spec P seed tau ht h as ⟨c, b, h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h5⟩
@[step] theorem try_challenge_spec (set : params.Set) (ct : Slice U8) (hc : (par set).lambda / 4 ≤ ct.val.length) :
    sample.try_challenge set ct ⦃ c b => Red c ∧ norm1 (centre1 (rq c)) ≤ 1 ∧ ∑ j : Fin 256, (centre1 (rq c))[j].natAbs ≤ (par set).tau ∧
      (b = true ↔ (sampleInBall (par set) real used ((bytes ct.val).take ((par set).lambda / 4))).isSome) ∧
      ∀ x ∈ sampleInBall (par set) real used ((bytes ct.val).take ((par set).lambda / 4)), rq c = toRq x ⦄ := by
  unfold sample.try_challenge
  step as ⟨p, hp⟩
  have := hp.hash
  step as ⟨s, hs, _⟩
  have e : (bytes ct.val).take ((par set).lambda / 4) = bytes s.val := by rw [hs, ← bytes_take, ← hp.hash]; simp [List.slice]
  rw [e]
  exact try_sample_in_ball_spec (par set) s p.tau hp.tau (by cases set <;> decide)
@[step] theorem challenge_spec (set : params.Set) (ct : Slice U8) (hc : (par set).lambda / 4 ≤ ct.val.length) :
    sample.challenge set ct ⦃ c => Red c ∧ norm1 (centre1 (rq c)) ≤ 1 ∧ ∑ j : Fin 256, (centre1 (rq c))[j].natAbs ≤ (par set).tau ∧
      ∀ x ∈ sampleInBall (par set) real used ((bytes ct.val).take ((par set).lambda / 4)), rq c = toRq x ⦄ := by
  unfold sample.challenge
  step as ⟨c, b, h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h5⟩
/-- RejNTTPoly on the stream f from place i on is the standard's on an oracle that gives this stream. -/
@[step] theorem try_uniform_spec {f i} (s : keccak.Stream) (h : Gives s f i) :
    sample.try_uniform s ⦃ r t => Red r.1 ∧ (r.2 = true ↔ (rejNTTPoly ⟨real.H, fun _ j => f (i + j)⟩ used []).isSome) ∧
      (∀ x ∈ rejNTTPoly ⟨real.H, fun _ j => f (i + j)⟩ used [], rq r.1 = x) ∧ ∃ m ≤ 6, Gives t f (i + 168 * m) ⦄ := by
  unfold sample.try_uniform
  apply WP.spec_bind (uniform_loop_spec s h)
  rintro ⟨t, a, j⟩ ⟨m, h6, hg, hh, e, -⟩
  dsimp only at hg hh e
  have e' : j.val = 256 ∨ 56 * m = used.ntt := e.imp id fun e => by rw [e]; rfl
  have le : 56 * m ≤ used.ntt := by show _ ≤ 336; omega
  refine (WP.spec_ok _).2 ⟨hh.2.1, Iff.trans ?_ (Holds.ends (X := ⟨real.H, fun _ j => f (i + j)⟩) hh le e'),
    Holds.value (X := ⟨real.H, fun _ j => f (i + j)⟩) hh le e', m, h6, hg⟩
  exact decide_eq_true_iff.trans ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
@[step] theorem uniform_spec {f i} (s : keccak.Stream) (h : Gives s f i) :
    sample.uniform s ⦃ a t => Red a ∧ (∀ x ∈ rejNTTPoly ⟨real.H, fun _ j => f (i + j)⟩ used [], rq a = x) ∧
      ∃ m ≤ 6, Gives t f (i + 168 * m) ⦄ := by
  unfold sample.uniform
  apply WP.spec_bind (try_uniform_spec s h)
  rintro ⟨⟨a, b⟩, t⟩ ⟨h1, _, h3, h4⟩
  exact (WP.spec_ok _).2 ⟨h1, h3, h4⟩
/-- The seed of the entry in row r and column s. -/
abbrev Sample.seedOf (rho : Array U8 32#usize) (r s : ℕ) : Bytes := bytes rho.val ++ integerToBytes s 1 ++ integerToBytes r 1
theorem Sample.try_entry_spec (rho : Array U8 32#usize) (r s : Usize) :
    sample.try_entry rho r s ⦃ a b => Red a ∧ (b = true ↔ (rejNTTPoly real used (seedOf rho r.val s.val)).isSome) ∧
      ∀ x ∈ rejNTTPoly real used (seedOf rho r.val s.val), rq a = x ⦄ := by
  have cast8 (x : Usize) : [byte (UScalar.cast .U8 x)] = integerToBytes x.val 1 := by
    rw [integerToBytes_one]; congr 1; apply Fin.ext; rw [byte_val, UScalar.cast_val_eq]; rfl
  unfold sample.try_entry
  step as ⟨x, hx⟩
  step as ⟨s1, hs1⟩
  step as ⟨x1, hx1⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨s2, hs2⟩
  step as ⟨x2, hx2⟩
  step as ⟨st, hst⟩
  have e : [] ++ bytes s1.val ++ bytes s2.val = seedOf rho r.val s.val := by
    rw [seedOf, ← cast8, ← cast8, hs1, hs2, hi, hi1]; simp [Array.make]
  rw [e, shake128_eq] at hst
  step with try_uniform_spec st hst as ⟨p, t, h1, h2, h3, h4⟩
  simp only [Nat.zero_add] at h2 h3
  exact ⟨h1, h2, h3⟩
@[step] theorem expand_a_entry_spec (rho : Array U8 32#usize) (r s : Usize) :
    sample.expand_a_entry rho r s ⦃ a => Red a ∧
      ∀ x ∈ rejNTTPoly real used (bytes rho.val ++ integerToBytes s.val 1 ++ integerToBytes r.val 1), rq a = x ⦄ := by
  unfold sample.expand_a_entry
  step with try_entry_spec as ⟨a, b, h1, h2, h3⟩
  exact ⟨h1, h3⟩
theorem Sample.every_isSome {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → Option α) : (every f).isSome ↔ ∀ i, (f i).isSome := by
  rw [Option.isSome_iff_exists]
  refine ⟨fun ⟨v, e⟩ i => by rw [(every_eq_some f v).1 e i]; rfl, fun h => ⟨Vector.ofFn fun i => (f i).get (h i), ?_⟩⟩
  rw [every_eq_some]; simp
/-- Row r of ExpandA, with l entries. -/
abbrev Sample.rowOf (rho : Array U8 32#usize) (r l : ℕ) : Option (Vector Rq l) :=
  every fun s : Fin l => rejNTTPoly real used (seedOf rho r s)
theorem Sample.row_spec (rho : Array U8 32#usize) (r l : Usize) (hl : l.val ≤ 7) :
    sample.try_row rho r l ⦃ row b => AllRed row.val l.val ∧ (∀ v ∈ rowOf rho r.val l.val, vq row.val l.val = v) ∧
      (b = true ↔ (rowOf rho r.val l.val).isSome) ⦄ := by
  unfold sample.try_row sample.try_row_loop
  refine range_loop _ l.val (fun u (s : Array Poly 7#usize × Bool) =>
    (∀ k < u, Red s.1.val[k]! ∧ ∀ x ∈ rejNTTPoly real used (seedOf rho r.val k), rq s.1.val[k]! = x) ∧
    (s.2 = true ↔ ∀ k < u, (rejNTTPoly real used (seedOf rho r.val k)).isSome)) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨row, g⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    simp only [sample.try_row_loop.body, e, bind_tc_ok]
    step with try_entry_spec as ⟨a, b, e1, e2, e3⟩
    step as ⟨row1, e4⟩
    refine ⟨_, rfl, fun k hk => ?_, by simp only [Bool.and_eq_true, h2, e2, Nat.forall_lt_succ_right]⟩
    dsimp only
    rw [e4, set_get _ _ _ _ (show i.val < 7 by omega)]
    split_ifs with c
    · exact c ▸ ⟨e1, e3⟩
    · exact h1 k (by omega)
  · rintro it ⟨row, g⟩ e ⟨h1, h2⟩
    simp only [sample.try_row_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ⟨hl.trans_eq row.property.symm, fun k hk => (h1 k hk).1⟩,
      fun v hv => vq_ext fun k hk => (h1 k hk).2 _ ((every_eq_some _ _).1 hv ⟨k, hk⟩), ?_⟩
    rw [every_isSome]
    exact h2.trans ⟨fun h k => h k k.isLt, fun h k hk => h ⟨k, hk⟩⟩
theorem Sample.rows_spec (rho : Array U8 32#usize) (k l : Usize) (hk : k.val ≤ 8) (hl : l.val ≤ 7)
    (rows : Array (Array Poly 7#usize) 8#usize) :
    sample.try_expand_a_loop { start := 0#usize, «end» := k } rho l rows true ⦃ m b =>
      (∀ r < k.val, AllRed (m.val[r]!).val l.val ∧ ∀ v ∈ rowOf rho r l.val, vq (m.val[r]!).val l.val = v) ∧
      (b = true ↔ ∀ r < k.val, (rowOf rho r l.val).isSome) ⦄ := by
  unfold sample.try_expand_a_loop
  refine range_loop _ k.val (fun u (s : Array (Array Poly 7#usize) 8#usize × Bool) =>
    (∀ r < u, AllRed (s.1.val[r]!).val l.val ∧ ∀ v ∈ rowOf rho r l.val, vq (s.1.val[r]!).val l.val = v) ∧
    (s.2 = true ↔ ∀ r < u, (rowOf rho r l.val).isSome)) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨m, g⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    simp only [sample.try_expand_a_loop.body, e, bind_tc_ok]
    step with row_spec rho i l hl as ⟨a, b, e1, e2, e3⟩
    step as ⟨m1, e4⟩
    refine ⟨_, rfl, fun r hr => ?_, by simp only [Bool.and_eq_true, h2, e3, Nat.forall_lt_succ_right]⟩
    dsimp only
    rw [e4, set_get _ _ _ _ (show i.val < 8 by omega)]
    split_ifs with c
    · exact c ▸ ⟨e1, e2⟩
    · exact h1 r (by omega)
  · rintro it ⟨m, g⟩ e h
    simp only [sample.try_expand_a_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
@[step] theorem try_expand_a_spec (set : params.Set) (rho : Array U8 32#usize) :
    sample.try_expand_a set rho ⦃ m b => (∃ A : Vector (Vector Rq (par set).l) (par set).k, IsMatrix m A) ∧
      (b = true ↔ (expandA (par set) real used (bytes rho.val)).isSome) ∧
      ∀ A ∈ expandA (par set) real used (bytes rho.val), IsMatrix m A ⦄ := by
  unfold sample.try_expand_a
  step as ⟨p, hp⟩
  have hk : (par set).k ≤ 8 := by cases set <;> decide
  have hl : (par set).l ≤ 7 := by cases set <;> decide
  step with rows_spec rho p.k p.l (hp.k ▸ hk) (hp.l ▸ hl) as ⟨rows, g, h1, h2⟩
  rw [hp.k, hp.l] at h1 h2
  refine ⟨⟨Vector.ofFn fun r => vq (rows.val[r.val]!).val _, hp.k, hp.l, hk, hl, fun r => ⟨(h1 r r.isLt).1, by simp⟩⟩, ?_,
    fun A hA => ⟨hp.k, hp.l, hk, hl, fun r => ⟨(h1 r r.isLt).1, (h1 r r.isLt).2 _ ((every_eq_some _ _).1 hA r)⟩⟩⟩
  rw [h2, expandA, every_isSome]
  exact ⟨fun h r => h r r.isLt, fun h r hr => h ⟨r, hr⟩⟩
@[step] theorem expand_a_spec (set : params.Set) (rho : Array U8 32#usize) :
    sample.expand_a set rho ⦃ m => (∃ A : Vector (Vector Rq (par set).l) (par set).k, IsMatrix m A) ∧
      ∀ A ∈ expandA (par set) real used (bytes rho.val), IsMatrix m A ⦄ := by
  unfold sample.expand_a
  apply WP.spec_bind (try_expand_a_spec set rho)
  rintro ⟨m, b⟩ ⟨h1, _, h3⟩
  exact (WP.spec_ok _).2 ⟨h1, h3⟩

/-! ## The challenge of the games -/

/-- The games' SampleInBall is the standard's state after 256 bytes, whether or not all turns were taken. -/
theorem Sample.common_ball (X : Xof) (M : Bytes) (k : Fin 256) : Common.sampleInBall (X.out M) k = (ballAfter 49 (X.H M) 256).1 k := by
  have l : (List.ofFn (X.out M)).drop 8 = (List.range' 8 (256 - 8)).map (X.H M) :=
    List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_map, List.length_range'])
      fun i _ _ => by simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range', Xof.out, one_mul]
  unfold Common.sampleInBall ballAfter
  rw [l]
  generalize (List.range' 8 (256 - 8)).map (X.H M) = L
  refine congrArg (fun f => (List.foldl f ((fun _ => 0 : ℕ → ℤ), 256 - 49) L).1 k) ?_
  funext ⟨c, i⟩ j
  unfold ballStep
  by_cases h : i < 256 ∧ j.val ≤ i
  · have e : X.out M (Fin.ofNat 256 ((i - 207) / 8)) = X.H M ((i - (256 - 49)) / 8) :=
      congrArg (X.H M) (Nat.mod_eq_of_lt (by omega))
    simp only [if_pos h, e]
  · simp only [h, if_false]
/-- At tau = 49 the code gives the games' total SampleInBall on the first 256 bytes of SHAKE256, on every seed. -/
theorem sample_in_ball_common (seed : Slice U8) (tau : Usize) (ht : tau.val = 49) :
    sample.sample_in_ball seed tau ⦃ c => Red c ∧ (centre1 (rq c)).get = Common.sampleInBall (real.out (bytes seed.val)) ∧
      (rq c).get = fun k => (Common.sampleInBall (real.out (bytes seed.val)) k : Fq) ⦄ := by
  unfold sample.sample_in_ball
  apply WP.spec_bind (ball_spec seed tau (by omega))
  rintro ⟨c, b⟩ ⟨n, hb, _⟩
  rw [ht] at hb
  exact (WP.spec_ok _).2 ⟨hb.red, funext fun k => (hb.centre k k.isLt).trans (common_ball real _ k).symm,
    funext fun k => (hb.rq k k.isLt).trans (congrArg _ (common_ball real _ k).symm)⟩
/-- The same for the challenge of ML-DSA-65, which reads the first 48 bytes. -/
theorem challenge_common (ct : Slice U8) (hc : 48 ≤ ct.val.length) :
    sample.challenge .MlDsa65 ct ⦃ c => Red c ∧ (centre1 (rq c)).get = Common.sampleInBall (real.out ((bytes ct.val).take 48)) ∧
      (rq c).get = fun k => (Common.sampleInBall (real.out ((bytes ct.val).take 48)) k : Fq) ⦄ := by
  unfold sample.challenge sample.try_challenge
  step as ⟨p, hp⟩
  have hh : p.hash.val = 48 := hp.hash
  step as ⟨s, hs, _⟩
  have e : (bytes ct.val).take 48 = bytes s.val := by rw [hs, ← bytes_take, hh]; simp [List.slice]
  rw [e]
  exact sample_in_ball_common s p.tau hp.tau

end Refine.Mldsa
