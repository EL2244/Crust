import Refine.Mldsa.Statement.Samplers
import Refine.Mldsa.Proof.Sample
import Refine.Mldsa.Proof.Secret
/-! # The samplers as functions: their values past a bound, and how far a stream moves -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust Sample
open Rust.Scalar

/-! ## The total functions and the standard -/

variable {p : Params} {X : Xof} {b : Bound} {rho : Bytes}

theorem ballLoop_fold (p : Params) : ballLoop X b p.tau rho =
    ((X.h rho b.ball).drop 8).foldl (vstep p (bytesToBits (X.h rho 8))) (.replicate _ 0, 256 - p.tau) := by
  unfold ballLoop
  simp only [bind_pure_comp, map_pure, ← apply_ite (pure (f := Id)), ← apply_ite ForInStep.yield, List.forIn_pure_yield_eq_foldl]
  rfl
/-- SampleInBall gives ballLoop's polynomial where its counter ends at 256. -/
theorem sampleInBall_total : sampleInBall p X b rho =
    if (ballLoop X b p.tau rho).2 = 256 then some (ballLoop X b p.tau rho).1 else none := by
  rw [sampleInBall_fold, ballLoop_fold]
theorem ballLoop_after {tau : ℕ} (h : tau ≤ 64) : (ballLoop X b tau rho).2 = (ballAfter tau (X.H rho) b.ball).2 ∧
    ∀ k : Fin 256, (ballLoop X b tau rho).1[k] = (ballAfter tau (X.H rho) b.ball).1 k := by
  let p : Params := { ml44 with tau, range := ⟨h, ml44.range.2⟩ }
  rw [show ballLoop X b tau rho = _ from ballLoop_fold p, h_drop]
  unfold ballAfter
  exact vstep_ballStep (p := p) h rho _ _ _ rfl le_rfl (by simp)

theorem accepted_eq (x : ℕ → Fin 256) (n : ℕ) : accepted x n = (kept x n).map Nat.cast := kept_eq x n
/-- RejNTTPoly gives nttPoly where 256 values are accepted. -/
theorem rejNTTPoly_total : rejNTTPoly X b rho =
    if 256 ≤ (accepted (X.G rho) b.ntt).length then some (nttPoly (X.G rho) b.ntt) else none := rfl
/-- ExpandA gives matrixOf where it gives a value. -/
theorem expandA_total {A} (h : A ∈ expandA p X b rho) : A = matrixOf p X b rho := by
  refine Vector.ext fun r hr => Vector.ext fun s hs => ?_
  have e := (every_eq_some _ _).1 ((every_eq_some _ _).1 h ⟨r, hr⟩) ⟨s, hs⟩
  rw [rejNTTPoly_total] at e
  split_ifs at e
  simpa [matrixOf] using (Option.some.inj e).symm

theorem filterMap_filter {α β : Type} (f : α → Option β) (e : β) (l : List α) :
    l.filterMap f = (l.filter fun x => (f x).isSome).map fun x => (f x).getD e := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih]
theorem bounded_list : (X.h rho b.bounded).flatMap (fun z => [z.val % 16, z.val / 16].filterMap (coeffFromHalfByte p)) =
    (halves p X b rho).map fun x => (coeffFromHalfByte p x).getD 0 := by
  simp only [halves, filterMap_filter (coeffFromHalfByte p) 0, List.map_flatMap]
/-- RejBoundedPoly gives boundedPoly where 256 half-bytes are accepted. -/
theorem rejBoundedPoly_total : rejBoundedPoly p X b rho =
    if 256 ≤ (halves p X b rho).length then some (boundedPoly p X b rho) else none := by
  rw [rejBoundedPoly, bounded_list, first256, List.length_map]
  split_ifs with c
  · refine congrArg some (Vector.ext fun j hj => ?_)
    simp only [Vector.getElem_ofFn, boundedPoly]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getD_eq_getElem _ _ (by omega)]
  · rfl
/-- ExpandS gives vectorsOf where it gives a value. -/
theorem expandS_total {v} (h : v ∈ expandS p X b rho) : v = vectorsOf p X b rho := by
  have one {r : Bytes} {a : R} (e : rejBoundedPoly p X b r = some a) : a = boundedPoly p X b r := by
    rw [rejBoundedPoly_total] at e; split_ifs at e; exact (Option.some.inj e).symm
  simp only [expandS, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨s1, e1, s2, e2, rfl⟩ := h
  refine Prod.ext (Vector.ext fun r hr => ?_) (Vector.ext fun r hr => ?_)
  · simpa [vectorsOf] using one ((every_eq_some _ _).1 e1 ⟨r, hr⟩)
  · simpa [vectorsOf] using one ((every_eq_some _ _).1 e2 ⟨r, hr⟩)

/-- Words below q are fixed by their residues, so Red and rq together fix a polynomial of the code. -/
theorem rq_inj {a c : Poly} (ha : Red a) (hc : Red c) (e : rq a = rq c) : a = c := by
  have h : ∀ j < 256, a.val[j]! = c.val[j]! := fun j hj => by
    have v := congrArg ZMod.val (congrArg (fun w : Rq => w[j]'hj) e)
    simp only [rq, Vector.getElem_ofFn, ZMod.val_natCast, Nat.mod_eq_of_lt (ha j hj), Nat.mod_eq_of_lt (hc j hj)] at v
    exact UScalar.eq_of_val_eq v
  have la : a.val.length = 256 := a.property
  have lc : c.val.length = 256 := c.property
  refine Std.Array.ext a c (List.ext_getElem (la.trans lc.symm) fun j h1 h2 => ?_)
  have := h j (la ▸ h1)
  rwa [getElem!_pos a.val j h1, getElem!_pos c.val j h2] at this

/-! ## SampleInBall and the challenge -/

theorem try_sample_in_ball_exact (seed : Slice U8) (tau : Usize) (ht : tau.val ≤ 64) :
    sample.try_sample_in_ball seed tau ⦃ c b => Red c ∧ rq c = toRq (ballLoop real used tau.val (bytes seed.val)).1 ∧
      b = decide ((ballLoop real used tau.val (bytes seed.val)).2 = 256) ⦄ := by
  refine WP.spec_mono (ball_spec seed tau ht) ?_
  rintro ⟨c, b⟩ ⟨n, hb, e⟩
  obtain ⟨e2, e1⟩ := ballLoop_after (X := real) (b := used) (rho := bytes seed.val) ht
  rw [show used.ball = 256 from rfl] at e1 e2
  refine ⟨hb.red, Vector.ext fun k hk => ?_, ?_⟩
  · have := e1 ⟨k, hk⟩
    simp only [Fin.getElem_fin] at this
    rw [hb.rq k hk, toRq, Vector.getElem_map, this]
  · have := hb.1; have := hb.2.1
    rw [e2]
    cases b <;> simp at e ⊢ <;> omega
theorem sample_in_ball_exact (seed : Slice U8) (tau : Usize) (ht : tau.val ≤ 64) :
    sample.sample_in_ball seed tau ⦃ c => Red c ∧ rq c = toRq (ballLoop real used tau.val (bytes seed.val)).1 ⦄ := by
  unfold sample.sample_in_ball
  step with try_sample_in_ball_exact seed tau ht as ⟨c, b, h1, h2, h3⟩
  exact ⟨h1, h2⟩
theorem try_challenge_exact (set : params.Set) (ct : Slice U8) (hc : (par set).lambda / 4 ≤ ct.val.length) :
    sample.try_challenge set ct ⦃ c b => Red c ∧
      rq c = toRq (ballLoop real used (par set).tau ((bytes ct.val).take ((par set).lambda / 4))).1 ∧
      b = (sampleInBall (par set) real used ((bytes ct.val).take ((par set).lambda / 4))).isSome ⦄ := by
  unfold sample.try_challenge
  step as ⟨p, hp⟩
  have := hp.hash
  step as ⟨s, hs, _⟩
  have e : (bytes ct.val).take ((par set).lambda / 4) = bytes s.val := by rw [hs, ← bytes_take, ← hp.hash]; simp [List.slice]
  rw [e, sampleInBall_total]
  refine WP.spec_mono (try_sample_in_ball_exact s p.tau (by rw [hp.tau]; cases set <;> decide)) ?_
  rintro ⟨c, b⟩ ⟨h1, h2, h3⟩
  rw [hp.tau] at h2 h3
  exact ⟨h1, h2, by rw [h3]; split_ifs with c <;> simp [c]⟩
theorem challenge_exact (set : params.Set) (ct : Slice U8) (hc : (par set).lambda / 4 ≤ ct.val.length) :
    sample.challenge set ct ⦃ c => Red c ∧
      rq c = toRq (ballLoop real used (par set).tau ((bytes ct.val).take ((par set).lambda / 4))).1 ⦄ := by
  unfold sample.challenge
  step with try_challenge_exact set ct hc as ⟨c, b, h1, h2, h3⟩
  exact ⟨h1, h2⟩

/-! ## RejNTTPoly and ExpandA -/

theorem blocks_eq {x : ℕ → Fin 256} {m : ℕ} (h6 : m ≤ 6) (hu : ∀ u < m, (kept x (56 * u)).length < 256)
    (he : 256 ≤ (kept x (56 * m)).length ∨ m = 6) : nttBlocks x = m := by
  have len (u : ℕ) : (accepted x (56 * u)).length = (kept x (56 * u)).length := by rw [accepted_eq, List.length_map]
  have h1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp [kept] at he
    · exact h
  unfold nttBlocks
  by_cases c : 256 ≤ (kept x (56 * m)).length
  · rw [List.find?_range'_eq_some.2 ⟨by simp [len, c], List.mem_range'_1.2 ⟨h1, by omega⟩,
      fun u _ h2 => by simp [len]; exact hu u h2⟩]; rfl
  · obtain rfl : m = 6 := he.resolve_left c
    rw [List.find?_range'_eq_none.2 fun u _ h2 => ?_]
    · rfl
    · rcases Nat.lt_or_ge u 6 with h | h
      · rw [len]; simpa using hu u h
      · obtain rfl : u = 6 := by omega
        rw [len]; simpa using c
theorem getD_cast (l : List ℕ) (k : ℕ) : (l.map (Nat.cast : ℕ → Fq)).getD k 0 = ((l.getD k 0 : ℕ) : Fq) := by
  simpa using List.getD_map l 0 (Nat.cast : ℕ → Fq) (n := k)
/-- The code keeps the first 256 values among 336 candidates, with zeros after them, and reads nttBlocks blocks. -/
theorem try_uniform_exact {f i} (s : keccak.Stream) (h : Gives s f i) :
    sample.try_uniform s ⦃ r t => Red r.1 ∧ rq r.1 = nttPoly (fun j => f (i + j)) used.ntt ∧
      r.2 = decide (256 ≤ (accepted (fun j => f (i + j)) used.ntt).length) ∧
      Gives t f (i + 168 * nttBlocks fun j => f (i + j)) ⦄ := by
  unfold sample.try_uniform
  apply WP.spec_bind (uniform_loop_spec s h)
  rintro ⟨t, a, j⟩ ⟨m, h6, hg, ⟨hj, hr, hv⟩, e, hu⟩
  dsimp only at hg hj hr hv e hu
  have hl : (accepted (fun j => f (i + j)) used.ntt).length = (kept (fun j => f (i + j)) 336).length := by
    rw [accepted_eq, List.length_map]; rfl
  have pre := kept_prefix (fun j => f (i + j)) (show 56 * m ≤ 336 by omega)
  have l6 := pre.length_le
  have k6 : m = 6 → kept (fun j => f (i + j)) (56 * m) = kept (fun j => f (i + j)) 336 := by rintro rfl; rfl
  have blocks : nttBlocks (fun j => f (i + j)) = m := blocks_eq h6 hu (e.imp (fun e => by omega) id)
  refine (WP.spec_ok _).2 ⟨hr, rq_ext fun k => ?_, ?_, by rw [blocks]; exact hg⟩
  · have key : (kept (fun j => f (i + j)) (56 * m)).getD k 0 = (kept (fun j => f (i + j)) 336).getD k 0 := by
      by_cases c : k.val < (kept (fun j => f (i + j)) (56 * m)).length
      · exact (getD_prefix pre c 0 0).symm
      · rw [k6 (e.resolve_left (by omega))]
    show _ = (nttPoly _ _)[k.val]
    rw [fv, hv k k.isLt, key, nttPoly, Vector.getElem_ofFn, accepted_eq, getD_cast]; rfl
  · rw [hl, decide_eq_decide]
    refine ⟨fun e' => ?_, fun e' => UScalar.eq_of_val_eq ?_⟩
    · have : j.val = 256 := by rw [e']; rfl
      omega
    · rcases e with e | e
      · exact e
      · rw [k6 e] at hj; show j.val = 256; omega
theorem uniform_exact {f i} (s : keccak.Stream) (h : Gives s f i) :
    sample.uniform s ⦃ a t => Red a ∧ rq a = nttPoly (fun j => f (i + j)) used.ntt ∧
      Gives t f (i + 168 * nttBlocks fun j => f (i + j)) ⦄ := by
  unfold sample.uniform
  apply WP.spec_bind (try_uniform_exact s h)
  rintro ⟨⟨a, b⟩, t⟩ ⟨h1, h2, _, h4⟩
  exact (WP.spec_ok _).2 ⟨h1, h2, h4⟩
theorem Sample.try_entry_exact (rho : Array U8 32#usize) (r s : Usize) :
    sample.try_entry rho r s ⦃ a b => Red a ∧ rq a = nttPoly (real.G (seedOf rho r.val s.val)) used.ntt ∧
      (b = true ↔ (rejNTTPoly real used (seedOf rho r.val s.val)).isSome) ⦄ := by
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
  step with try_uniform_exact st hst as ⟨p, t, h1, h2, h3, h4⟩
  simp only [Nat.zero_add] at h2 h3
  refine ⟨h1, h2, ?_⟩
  rw [h3, rejNTTPoly_total]
  split_ifs with c <;> simpa using c
theorem expand_a_entry_exact (rho : Array U8 32#usize) (r s : Usize) :
    sample.expand_a_entry rho r s ⦃ a => Red a ∧
      rq a = nttPoly (real.G (bytes rho.val ++ integerToBytes s.val 1 ++ integerToBytes r.val 1)) used.ntt ⦄ := by
  unfold sample.expand_a_entry
  step with Sample.try_entry_exact as ⟨a, b, h1, h2, h3⟩
  exact ⟨h1, h2⟩
theorem Sample.row_exact (rho : Array U8 32#usize) (r l : Usize) (hl : l.val ≤ 7) :
    sample.try_row rho r l ⦃ row b =>
      (∀ s < l.val, Red row.val[s]! ∧ rq row.val[s]! = nttPoly (real.G (seedOf rho r.val s)) used.ntt) ∧
      (∀ s < 7, l.val ≤ s → row.val[s]! = Array.repeat 256#usize 0#u32) ∧ (b = true ↔ (rowOf rho r.val l.val).isSome) ⦄ := by
  unfold sample.try_row sample.try_row_loop
  refine range_loop _ l.val (fun u (s : Array Poly 7#usize × Bool) =>
    (∀ k < u, Red s.1.val[k]! ∧ rq s.1.val[k]! = nttPoly (real.G (seedOf rho r.val k)) used.ntt) ∧
    (∀ k < 7, u ≤ k → s.1.val[k]! = Array.repeat 256#usize 0#u32) ∧
    (s.2 = true ↔ ∀ k < u, (rejNTTPoly real used (seedOf rho r.val k)).isSome)) _ _ _ rfl (by simp)
    ⟨by simp, fun k hk _ => repeat_get (n := 7#usize) _ (by simpa using hk), by simp⟩ ?_ ?_
  · rintro i it it' ⟨row, g⟩ hi e ⟨h1, h0, h2⟩
    dsimp only at h1 h0 h2 ⊢
    simp only [sample.try_row_loop.body, e, bind_tc_ok]
    step with try_entry_exact as ⟨a, b, e1, e2, e3⟩
    step as ⟨row1, e4⟩
    refine ⟨_, rfl, fun k hk => ?_, fun k hk hk' => ?_, by simp only [Bool.and_eq_true, h2, e3, Nat.forall_lt_succ_right]⟩
    · dsimp only
      rw [e4, set_get _ _ _ _ (show i.val < 7 by omega)]
      split_ifs with c
      · exact c ▸ ⟨e1, e2⟩
      · exact h1 k (by omega)
    · dsimp only
      rw [e4, set_get _ _ _ _ (show i.val < 7 by omega), if_neg (by omega)]
      exact h0 k hk (by omega)
  · rintro it ⟨row, g⟩ e ⟨h1, h0, h2⟩
    simp only [sample.try_row_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, h1, h0, ?_⟩
    rw [Sample.every_isSome]
    exact h2.trans ⟨fun h k => h k k.isLt, fun h k hk => h ⟨k, hk⟩⟩
theorem Sample.rows_exact (rho : Array U8 32#usize) (k l : Usize) (hk : k.val ≤ 8) (hl : l.val ≤ 7)
    (rows : Array (Array Poly 7#usize) 8#usize) (h0 : ∀ r < (8 : ℕ), ∀ s < (7 : ℕ), (rows.val[r]!).val[s]! = Array.repeat 256#usize 0#u32) :
    sample.try_expand_a_loop { start := 0#usize, «end» := k } rho l rows true ⦃ m b =>
      (∀ r < k.val, (∀ s < l.val, Red (m.val[r]!).val[s]! ∧ rq (m.val[r]!).val[s]! = nttPoly (real.G (seedOf rho r s)) used.ntt) ∧
        ∀ s < 7, l.val ≤ s → (m.val[r]!).val[s]! = Array.repeat 256#usize 0#u32) ∧
      (∀ r < (8 : ℕ), k.val ≤ r → ∀ s < (7 : ℕ), (m.val[r]!).val[s]! = Array.repeat 256#usize 0#u32) ∧
      (b = true ↔ ∀ r < k.val, (rowOf rho r l.val).isSome) ⦄ := by
  unfold sample.try_expand_a_loop
  refine range_loop _ k.val (fun u (s : Array (Array Poly 7#usize) 8#usize × Bool) =>
    (∀ r < u, (∀ t < l.val, Red (s.1.val[r]!).val[t]! ∧ rq (s.1.val[r]!).val[t]! = nttPoly (real.G (seedOf rho r t)) used.ntt) ∧
      ∀ t < 7, l.val ≤ t → (s.1.val[r]!).val[t]! = Array.repeat 256#usize 0#u32) ∧
    (∀ r < (8 : ℕ), u ≤ r → ∀ t < (7 : ℕ), (s.1.val[r]!).val[t]! = Array.repeat 256#usize 0#u32) ∧
    (s.2 = true ↔ ∀ r < u, (rowOf rho r l.val).isSome)) _ _ _ rfl (by simp) ⟨by simp, fun r hr _ => h0 r hr, by simp⟩ ?_ ?_
  · rintro i it it' ⟨m, g⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    simp only [sample.try_expand_a_loop.body, e, bind_tc_ok]
    step with row_exact rho i l hl as ⟨a, b, e1, e2, e3⟩
    step as ⟨m1, e4⟩
    refine ⟨_, rfl, fun r hr => ?_, fun r hr hr' => ?_, by simp only [Bool.and_eq_true, h3, e3, Nat.forall_lt_succ_right]⟩
    · dsimp only
      rw [e4, set_get _ _ _ _ (show i.val < 8 by omega)]
      split_ifs with c
      · exact c ▸ ⟨e1, e2⟩
      · exact h1 r (by omega)
    · dsimp only
      rw [e4, set_get _ _ _ _ (show i.val < 8 by omega), if_neg (by omega)]
      exact h2 r hr (by omega)
  · rintro it ⟨m, g⟩ e h
    simp only [sample.try_expand_a_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
/-- The matrix holds matrixOf in its first k rows and l columns, and zeros elsewhere. -/
theorem try_expand_a_exact (set : params.Set) (rho : Array U8 32#usize) :
    sample.try_expand_a set rho ⦃ m b => IsMatrix m (matrixOf (par set) real used (bytes rho.val)) ∧
      (∀ r < (8 : ℕ), ∀ s < (7 : ℕ), (par set).k ≤ r ∨ (par set).l ≤ s → (m.rows.val[r]!).val[s]! = Array.repeat 256#usize 0#u32) ∧
      b = (expandA (par set) real used (bytes rho.val)).isSome ⦄ := by
  unfold sample.try_expand_a
  step as ⟨p, hp⟩
  have hk : (par set).k ≤ 8 := by cases set <;> decide
  have hl : (par set).l ≤ 7 := by cases set <;> decide
  have z : ∀ r < (8 : ℕ), ∀ s < (7 : ℕ), ((Array.repeat 8#usize (Array.repeat 7#usize (Array.repeat 256#usize 0#u32))).val[r]!).val[s]! =
      Array.repeat 256#usize 0#u32 := fun r hr s hs => by
    rw [repeat_get (n := 8#usize) _ (by simpa using hr), repeat_get (n := 7#usize) _ (by simpa using hs)]
  step with Sample.rows_exact rho p.k p.l (hp.k ▸ hk) (hp.l ▸ hl) _ z as ⟨rows, g, h1, h0, h2⟩
  rw [hp.k] at h1 h0 h2
  rw [hp.l] at h1 h2
  refine ⟨⟨hp.k, hp.l, hk, hl, fun r => ⟨⟨hl.trans_eq (rows.val[r.val]!).property.symm, fun s hs => ((h1 r r.isLt).1 s hs).1⟩,
    vq_ext fun s hs => ?_⟩⟩, fun r hr s hs c => ?_, ?_⟩
  · rw [((h1 r r.isLt).1 s hs).2]; simp [matrixOf]
  · by_cases d : r < (par set).k
    · exact (h1 r d).2 s hs (c.resolve_left (by omega))
    · exact h0 r hr (by omega) s hs
  · rw [Bool.eq_iff_iff, h2, expandA, Sample.every_isSome]
    exact ⟨fun h r => h r r.isLt, fun h r hr => h ⟨r, hr⟩⟩
theorem expand_a_exact (set : params.Set) (rho : Array U8 32#usize) :
    sample.expand_a set rho ⦃ m => IsMatrix m (matrixOf (par set) real used (bytes rho.val)) ∧
      ∀ r < (8 : ℕ), ∀ s < (7 : ℕ), (par set).k ≤ r ∨ (par set).l ≤ s → (m.rows.val[r]!).val[s]! = Array.repeat 256#usize 0#u32 ⦄ := by
  unfold sample.expand_a
  apply WP.spec_bind (try_expand_a_exact set rho)
  rintro ⟨m, b⟩ ⟨h1, h2, _⟩
  exact (WP.spec_ok _).2 ⟨h1, h2⟩

/-! ## RejBoundedPoly and ExpandS -/

theorem halves_eq (h : p.eta = 2 ∨ p.eta = 4) : halves p X b rho = halvesBelow (if p.eta = 2 then 15 else 9) (X.h rho b.bounded) := by
  unfold halves halvesBelow
  congr 1; funext z; congr 1; funext x
  rcases h with h | h <;> simp only [coeffFromHalfByte, h] <;> split_ifs <;> simp_all
theorem coeff_eq (h : p.eta = 2 ∨ p.eta = 4) {x : ℕ} (hx : x < if p.eta = 2 then 15 else 9) :
    (coeffFromHalfByte p x).getD 0 = coeffOf p.eta x := by
  rcases h with h | h <;> simp only [coeffFromHalfByte, coeffOf, h] at hx ⊢ <;> split_ifs <;> simp_all
theorem halvesBelow_getD (m : ℕ) (hm : 0 < m) (z : Bytes) (j : ℕ) : (halvesBelow m z).getD j 0 < m := by
  rw [List.getD_eq_getElem?_getD]
  cases e : (halvesBelow m z)[j]? with
  | none => exact hm
  | some x =>
    obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 (List.mem_of_getElem? e)
    exact of_decide_eq_true (List.mem_filter.1 hy).2
/-- The words are the coefficients of the first 256 kept half-bytes, with the half-byte 0 after them. -/
theorem bounded_exact (P : Fips204.Params) (eta : U32) (rho : Array U8 64#usize) (n : U32) (he : eta.val = P.eta)
    (h : P.eta = 2 ∨ P.eta = 4) (hn : n.val < 2 ^ 16) :
    sample.bounded eta rho n ⦃ a b => Red a ∧ rq a = toRq (boundedPoly P real used (bytes rho.val ++ integerToBytes n.val 2)) ∧
      b = (rejBoundedPoly P real used (bytes rho.val ++ integerToBytes n.val 2)).isSome ⦄ := by
  refine spec_mono (bounded_words P eta rho n he hn) ?_
  rintro ⟨a, c⟩ ⟨ha, hc⟩
  have e : halves P real used (bytes rho.val ++ integerToBytes n.val 2) =
      halvesBelow (if P.eta = 2 then 15 else 9) (real.h (bytes rho.val ++ integerToBytes n.val 2) 481) := halves_eq h
  refine ⟨fun j hj => (ha j hj).1, rq_ext fun j => ?_, ?_⟩
  · rw [(ha j j.isLt).2]
    simp only [toRq, boundedPoly, e, Vector.get_map, Vector.get_ofFn]
    rw [coeff_eq h (halvesBelow_getD _ (by split_ifs <;> norm_num) _ _)]
  · rw [Bool.eq_iff_iff, hc, rejBoundedPoly_total, e]
    split_ifs <;> simp [*]
theorem rows_exact (body : Span × Slice Poly × Bool → Result (ControlFlow (Span × Slice Poly × Bool) (Slice Poly × Bool)))
    (f : ℕ → Option R) (g : ℕ → R) {n : ℕ} (m : Usize) (hm : m.val = n) (s : Slice Poly) (c0 : Bool) (hn : n ≤ s.val.length)
    (hs : ∀ (i : Usize) it it' (t : Slice Poly) b, i.val < n → nextOf it = ok (some i, it') → i.val < t.val.length →
      body (it, t, b) ⦃ r => ∃ a c, r = .cont (it', t.set i a, b && c) ∧ Red a ∧ rq a = toRq (g i.val) ∧
        (c = true ↔ (f i.val).isSome) ⦄)
    (hd : ∀ it it' t b, nextOf it = ok (none, it') → body (it, t, b) ⦃ r => r = .done (t, b) ⦄) :
    loop body (⟨0#usize, m⟩, s, c0) ⦃ t b => AllRed t.val n ∧ SameFrom n t.val s.val ∧
      vq t.val n = modq (Vector.ofFn fun i : Fin n => g i) ∧ (b = true ↔ c0 = true ∧ (every fun i : Fin n => f i).isSome) ⦄ := by
  subst hm
  refine index_loop body (fun k x => RowsWritten (fun r a => Red a ∧ rq a = toRq (g r)) s.val k x.1.val ∧
    (x.2 = true ↔ c0 = true ∧ ∀ r < k, (f r).isSome)) _ _ _ _ (by simp) ⟨RowsWritten.start, by simp⟩ ?_ ?_
  · rintro i it it' ⟨t, b⟩ hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' t b hi e (h1.1 ▸ hi.trans_le hn)) ?_
    rintro _ ⟨a, c, rfl, a1, a2, a3⟩
    refine ⟨_, rfl, by simpa using h1.set (hi.trans_le hn) ⟨a1, a2⟩, ?_⟩
    rw [Bool.and_eq_true, h2, a3, Nat.forall_lt_succ_right, and_assoc]
  · rintro it it' ⟨t, b⟩ e ⟨h1, h2⟩
    refine spec_mono (hd it it' t b e) fun _ h => ⟨_, h, ⟨h1.1 ▸ hn, fun i hi => (h1.2.1 i hi).1⟩, h1.same,
      vq_ext fun i hi => ?_, ?_⟩
    · rw [(h1.2.1 i hi).2, modq, Vector.getElem_map, Vector.getElem_ofFn]
    · rw [Mldsa.every_isSome]; exact h2.trans (and_congr_right' ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩)
/-- The first l and k polynomials hold vectorsOf, the rest are as before, and the flag says whether ExpandS gives a value. -/
theorem expand_s_exact (set : params.Set) (rho : Array U8 64#usize) (s1 s2 : Slice Poly)
    (h1 : (par set).l ≤ s1.val.length) (h2 : (par set).k ≤ s2.val.length) :
    sample.expand_s set rho s1 s2 ⦃ b t1 t2 => AllRed t1.val (par set).l ∧ AllRed t2.val (par set).k ∧
      SameFrom (par set).l t1.val s1.val ∧ SameFrom (par set).k t2.val s2.val ∧
      vq t1.val _ = modq (vectorsOf (par set) real used (bytes rho.val)).1 ∧
      vq t2.val _ = modq (vectorsOf (par set) real used (bytes rho.val)).2 ∧
      b = (expandS (par set) real used (bytes rho.val)).isSome ⦄ := by
  have he : (par set).eta = 2 ∨ (par set).eta = 4 := by cases set <;> decide
  have hs : (par set).k ≤ 8 ∧ (par set).l ≤ 7 := by cases set <;> decide
  unfold sample.expand_s sample.expand_s_loop0 sample.expand_s_loop1
  step as ⟨p, hp⟩
  apply spec_bind (rows_exact _ (fun r => rejBoundedPoly (par set) real used (bytes rho.val ++ integerToBytes r 2))
    (fun r => boundedPoly (par set) real used (bytes rho.val ++ integerToBytes r 2)) _ hp.l s1 true h1 ?_ ?_)
  rintro ⟨t1, b1⟩ ⟨a1, a2, a3, a4⟩
  apply spec_bind (rows_exact _ (fun r => rejBoundedPoly (par set) real used (bytes rho.val ++ integerToBytes (r + (par set).l) 2))
    (fun r => boundedPoly (par set) real used (bytes rho.val ++ integerToBytes (r + (par set).l) 2)) _ hp.k s2 b1 h2 ?_ ?_)
  · rintro ⟨t2, b2⟩ ⟨c1, c2, c3, c4⟩
    refine (spec_ok _).2 ⟨a1, c1, a2, c2, a3, c3, ?_⟩
    rw [Bool.eq_iff_iff, c4, a4, expandS]
    generalize every (α := R) (n := (par set).k) _ = v
    generalize every (α := R) _ = u
    cases u <;> cases v <;> simp
  · intro i it it' t b hi e hl
    dsimp only
    unfold sample.expand_s_loop1.body
    simp only [e, lift, bind_tc_ok]
    have := hp.l
    step as ⟨j, ej⟩
    have ec : (UScalar.cast .U32 j).val = i.val + (par set).l := by scalar_tac
    apply spec_bind (bounded_exact (par set) _ rho _ hp.eta he (by omega))
    rintro ⟨a, c⟩ ⟨r1, r2, r3⟩
    step as ⟨t', et⟩
    exact ⟨a, c, by rw [et], r1, ec ▸ r2, by rw [r3, ec]⟩
  · intro it it' t b e
    dsimp only
    unfold sample.expand_s_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · intro i it it' t b hi e hl
    dsimp only
    unfold sample.expand_s_loop0.body
    simp only [e, lift, bind_tc_ok]
    have ec : (UScalar.cast .U32 i).val = i.val := by scalar_tac
    apply spec_bind (bounded_exact (par set) _ rho _ hp.eta he (by omega))
    rintro ⟨a, c⟩ ⟨r1, r2, r3⟩
    step as ⟨t', et⟩
    exact ⟨a, c, by rw [et], r1, ec ▸ r2, by rw [r3, ec]⟩
  · intro it it' t b e
    dsimp only
    unfold sample.expand_s_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.Mldsa
