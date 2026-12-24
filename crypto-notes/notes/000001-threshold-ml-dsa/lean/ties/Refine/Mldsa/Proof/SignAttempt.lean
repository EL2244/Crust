import Refine.Mldsa.Proof.Keys
/-! # One attempt of the signer

The code signs in a loop of attempts. One attempt is lines 11 to 30 of Algorithm 7, and says whether it signed and
whether SampleInBall stayed within its bound. -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

/-- One attempt of the code, read against the standard's attempt a: the flags signed and whole, and the buffer before and
after. A none from the standard means that SampleInBall passed its bound, and some none that the attempt was rejected. -/
def Tried (P : Fips204.Params) (a : Option (Option (Bytes × Vector Rq P.l × Vector R2 P.k))) (signed whole : Bool)
    (before after : Slice U8) : Prop :=
  match a with
  | none => signed = false ∧ whole = false ∧ after = before
  | some none => signed = false ∧ whole = true ∧ after = before
  | some (some (ct, z, h)) => signed = true ∧ whole = true ∧ bytes after.val = sigEncode P ct (centre z) h

/-! ## Small facts -/

theorem reaches_spec (x b : U32) (hb : 1 ≤ b.val) (hx : x.val < 2 ^ 31) (hb' : b.val ≤ 2 ^ 31) :
    sign.reaches x b ⦃ r => r.val = if b.val ≤ x.val then 1 else 0 ⦄ := by
  unfold sign.reaches
  step*
  rw [r_post, i1_post, show core.num.U32.wrapping_sub i x = UScalar.wrapping_sub i x from rfl,
    Rust.Scalar.top_of_sub (k := 31) (by rfl) (by omega) (by omega)]
  split_ifs <;> omega

theorem bang {α : Type} [Inhabited α] {N : Usize} (a : Std.Array α N) (i : ℕ) (h : i < N.val) :
    a.val[i]'(by have := a.property; omega) = a.val[i]! := (getElem!_pos _ _ _).symm

theorem attempt_loop0_spec (key : sign.SigningKey) (w w1 : Array Poly 8#usize) (k : Usize) (hk : k.val ≤ 8)
    (hw : ∀ j < k.val, Red w.val[j]!) :
    sign.SigningKey.attempt_loop0 key ⟨0#usize, k⟩ w w1 ⦃ r => ∀ j < k.val,
      Under ((q - 1) / (2 * (par key.set).gamma2)) r.val[j]! ∧ ri r.val[j]! = (rq w.val[j]!).map (highBits (par key.set)) ⦄ := by
  unfold sign.SigningKey.attempt_loop0
  refine spec_mono (fill_loop _ (fun j v => Under ((q - 1) / (2 * (par key.set).gamma2)) v ∧
    ri v = (rq w.val[j]!).map (highBits (par key.set))) _ _ _ (by simp) (by simpa using hk) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    unfold sign.SigningKey.attempt_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [bang _ _ (by simp; omega)] at ha
    step with high_bits_spec key.set a (ha ▸ hw _ hi) as ⟨a1, h1, h2⟩
    step as ⟨a2, h3⟩
    exact ⟨a1, h1, by rw [h2, ha], by rw [h3]⟩
  · intro it it' x e
    unfold sign.SigningKey.attempt_loop0.body
    simp only [e, bind_tc_ok]
    step*
  · rintro r ⟨h1, _⟩ j hj
    exact h1 j (by simp) hj

theorem set_bang {α : Type} [Inhabited α] {N : Usize} (x : Std.Array α N) (i : Usize) (v : α) (j : ℕ) (hi : i.val < N.val) :
    (x.set i v).val[j]! = if j = i.val then v else x.val[j]! := by
  have hl : i.val < x.val.length := by have := x.property; omega
  split_ifs with h
  · subst h; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem attempt_loop1_spec (sp : encode.SecretParts) (z : Array Poly 7#usize) (c : Poly) (l : Usize) (hl : l.val ≤ 7)
    (hc : Red c) (hz : ∀ j < l.val, Red z.val[j]!) (hs : ∀ j < l.val, Red sp.s1.val[j]!) :
    sign.SigningKey.attempt_loop1 ⟨0#usize, l⟩ sp z c ⦃ r => r.1 = sp ∧ ∀ j < l.val, Red r.2.val[j]! ∧
      rq r.2.val[j]! = Vector.zipWith (· + ·) (rq z.val[j]!) (intt (multiplyNTT (rq c) (rq sp.s1.val[j]!))) ⦄ := by
  unfold sign.SigningKey.attempt_loop1
  refine index_loop _ (fun n x => (∀ j < n, Red x.val[j]! ∧
      rq x.val[j]! = Vector.zipWith (· + ·) (rq z.val[j]!) (intt (multiplyNTT (rq c) (rq sp.s1.val[j]!)))) ∧
    ∀ j, n ≤ j → x.val[j]! = z.val[j]!) _ _ _ _ (by simp) ⟨fun j hj => by simp at hj, fun j _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    unfold sign.SigningKey.attempt_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    rw [bang _ _ (by scalar_tac), h2 _ le_rfl] at ha
    step as ⟨a1, ha1⟩
    rw [bang _ _ (by scalar_tac)] at ha1
    step with multiply_out_spec c a1 hc (ha1 ▸ hs _ hi) as ⟨a2, r2, e2⟩
    step with add_assign_spec a a2 (ha ▸ hz _ hi) r2 as ⟨a3, r3, e3⟩
    refine ⟨_, rfl, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hb, set_bang _ _ _ _ (by scalar_tac)]
      split_ifs with h
      · subst h; exact ⟨r3, by rw [e3, e2, ha, ha1]⟩
      · exact h1 j (by omega)
    · rw [hb, set_bang _ _ _ _ (by scalar_tac), if_neg (by omega)]; exact h2 j (by omega)
  · rintro it it' x e ⟨h1, -⟩
    unfold sign.SigningKey.attempt_loop1.body
    simp only [e, bind_tc_ok]
    step*
    exact ⟨_, rfl, rfl, h1⟩

theorem par_facts (set : params.Set) : (par set).l ≤ 7 ∧ (par set).k ≤ 8 ∧ 1 ≤ (par set).l ∧ 1 ≤ (par set).k ∧
    (par set).beta < (par set).gamma2 ∧ (par set).gamma2 < 2 ^ 30 ∧ (par set).beta < (par set).gamma1 ∧
    (par set).gamma1 < 2 ^ 30 ∧ (par set).omega < 2 ^ 30 ∧ (par set).lambda / 4 ≤ 64 := by
  cases set <;> simp [par, Params.beta]

/-- A number that bounds exactly what the norms of the rows bound is the norm. -/
theorem norm_eq_of {n : ℕ} (v : Vector R n) (m : ℕ) (h : ∀ B, m ≤ B ↔ ∀ i : Fin n, norm1 v[i] ≤ B) : m = norm v := by
  have e (B : ℕ) : m ≤ B ↔ norm v ≤ B := by
    rw [h, norm_le]; simp only [norm1_le]
  exact le_antisymm ((e _).2 le_rfl) ((e _).1 le_rfl)

theorem natAbs_modpm_lt (x : ℕ) : (modpm x q).natAbs < q := by
  have hq : (0 : ℤ) < q := by norm_num [q]
  have h1 := Int.emod_nonneg (x : ℤ) hq.ne'
  have h2 := Int.emod_lt_of_pos (x : ℤ) hq
  unfold modpm; split_ifs <;> omega

theorem norm1_centre_lt (w : Rq) : norm1 (centre1 w) < q := by
  have := (norm1_le (centre1 w) (q - 1)).2 fun j => by
    have := natAbs_modpm_lt (w[j.val]).val
    simp only [centre1, Fin.getElem_fin, Vector.getElem_map]; omega
  have : 0 < q := by norm_num [q]
  omega

theorem from_slice_val {α : Type} {N : Usize} (a : Std.Array α N) (s : Slice α) (h : s.val.length = N.val) :
    (a.from_slice s).val = s.val := by
  simp [Aeneas.Std.Array.from_slice, h]

theorem norm_centre_lt {n : ℕ} (v : Vector Rq n) : Fips204.norm (Fips204.centre v) < q := by
  have hq : 0 < q := by norm_num [q]
  refine (norm_lt _ hq).2 fun i j => ?_
  have := natAbs_modpm_lt (v[i.val][j.val]).val
  simpa [Fips204.centre] using this

theorem weight_le {n : ℕ} (h : Vector R2 n) : weight h ≤ 256 * n := by
  have one (l : List R2) : (l.map (·.count true)).sum ≤ 256 * l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have : a.count true ≤ 256 := by
        rw [← Vector.count_toList]; exact (List.count_le_length ..).trans (by simp)
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  simpa [weight] using one h.toList

theorem or_ne_zero {a b : U32} {c d : Prop} [Decidable c] [Decidable d] (ha : a.val = if c then 1 else 0)
    (hb : b.val = if d then 1 else 0) : ((a ||| b) != 0#u32) = decide (c ∨ d) := by
  have e (x : U32) {p : Prop} [Decidable p] (h : x.val = if p then 1 else 0) : x = if p then 1#u32 else 0#u32 := by
    apply UScalar.eq_of_val_eq; split_ifs at h ⊢ <;> simp [h]
  rw [e a ha, e b hb]
  by_cases hc : c <;> by_cases hd : d <;> simp [hc, hd]

theorem vi_get (v : List Poly) (n i : ℕ) (h : i < n) : (vi v n)[i] = ri v[i]! := by
  unfold vi; rw [Vector.getElem_ofFn]
theorem v2_get (v : List Hint) (n i : ℕ) (h : i < n) : (v2 v n)[i] = r2 v[i]! := by
  unfold v2; rw [Vector.getElem_ofFn]

/-! ## The four loops of an attempt -/

theorem attempt_loop2_spec (key : sign.SigningKey) (sp : encode.SecretParts) (w : Array Poly 8#usize) (c : Poly) (k : Usize)
    (hk : k.val ≤ 8) (hc : Red c) (hw : ∀ j < k.val, Red w.val[j]!) (hs : ∀ j < k.val, Red sp.s2.val[j]!) :
    sign.SigningKey.attempt_loop2 key ⟨0#usize, k⟩ sp w c 0#u32 ⦃ r => r.1 = sp ∧
      (∀ j < k.val, Red r.2.1.val[j]! ∧
        rq r.2.1.val[j]! = Vector.zipWith (· - ·) (rq w.val[j]!) (intt (multiplyNTT (rq c) (rq sp.s2.val[j]!)))) ∧
      r.2.2.val < 2 ^ 31 ∧ ∀ B, r.2.2.val ≤ B ↔ ∀ j < k.val, norm1 ((rq r.2.1.val[j]!).map (lowBits (par key.set))) ≤ B ⦄ := by
  have hg := (par_facts key.set).2.2.2.2.2.1
  unfold sign.SigningKey.attempt_loop2
  refine index_loop _ (fun n (x : Array Poly 8#usize × U32) => (∀ j < n, Red x.1.val[j]! ∧
      rq x.1.val[j]! = Vector.zipWith (· - ·) (rq w.val[j]!) (intt (multiplyNTT (rq c) (rq sp.s2.val[j]!)))) ∧
    (∀ j, n ≤ j → x.1.val[j]! = w.val[j]!) ∧ x.2.val < 2 ^ 31 ∧
    ∀ B, x.2.val ≤ B ↔ ∀ j < n, norm1 ((rq x.1.val[j]!).map (lowBits (par key.set))) ≤ B) _ _ _ _ (by simp)
    ⟨fun j hj => by simp at hj, fun j _ => rfl, by simp, fun B => by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, low⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    unfold sign.SigningKey.attempt_loop2.body
    simp only [e, bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    rw [bang _ _ (by scalar_tac), h2 _ le_rfl] at ha
    step as ⟨a1, ha1⟩
    rw [bang _ _ (by scalar_tac)] at ha1
    step with multiply_out_spec c a1 hc (ha1 ▸ hs _ hi) as ⟨a2, r2, e2⟩
    step with sub_assign_spec a a2 (ha ▸ hw _ hi) r2 as ⟨a3, r3, e3⟩
    step as ⟨a4, ha4⟩
    rw [bang _ _ (by scalar_tac), hb, set_bang _ _ _ _ (by scalar_tac), if_pos rfl] at ha4
    subst ha4
    step with low_bits_spec key.set a4 r3 as ⟨a5, n5, e5⟩
    step with signed_norm_spec a5 (by omega) as ⟨i5, hi5⟩
    step with larger_spec low i5 h3 (by omega) as ⟨low1, hl1⟩
    have g (j : ℕ) : (x.set i a4).val[j]! = if j = i.val then a4 else x.val[j]! := set_bang _ _ _ _ (by scalar_tac)
    refine ⟨_, rfl, fun j hj => ?_, fun j hj => ?_, by simp only; omega, fun B => ?_⟩
    · simp only [hb, g]
      split_ifs with h
      · subst h; exact ⟨r3, by rw [e3, e2, ha, ha1]⟩
      · exact h1 j (by omega)
    · simp only [hb, g, if_neg (show j ≠ i.val by omega)]; exact h2 j (by omega)
    · simp only [hb, hl1, max_le_iff, h4, hi5, e5, g]
      constructor
      · rintro ⟨u, v⟩ j hj
        split_ifs with h
        · exact v
        · exact u j (by omega)
      · intro u
        refine ⟨fun j hj => ?_, by simpa using u i.val (by omega)⟩
        simpa [show j ≠ i.val by omega] using u j (by omega)
  · rintro it it' x e ⟨h1, -, h3, h4⟩
    unfold sign.SigningKey.attempt_loop2.body
    simp only [e, bind_tc_ok]
    step*

theorem attempt_loop3_spec (key : sign.SigningKey) (sp : encode.SecretParts) (w : Array Poly 8#usize) (c : Poly)
    (h : Array Hint 8#usize) (k : Usize) (hk : k.val ≤ 8) (hc : Red c) (hw : ∀ j < k.val, Red w.val[j]!)
    (ht : ∀ j < k.val, Red sp.t0.val[j]!) :
    sign.SigningKey.attempt_loop3 key ⟨0#usize, k⟩ sp w c h 0#u32 ⦃ r =>
      (∀ j < k.val, r2 r.1.val[j]! = Vector.zipWith (makeHint (par key.set))
        ((intt (multiplyNTT (rq c) (rq sp.t0.val[j]!))).map (-·))
        (Vector.zipWith (· + ·) (rq w.val[j]!) (intt (multiplyNTT (rq c) (rq sp.t0.val[j]!))))) ∧
      r.2.val < 2 ^ 31 ∧ ∀ B, r.2.val ≤ B ↔ ∀ j < k.val, norm1 (centre1 (intt (multiplyNTT (rq c) (rq sp.t0.val[j]!)))) ≤ B ⦄ := by
  unfold sign.SigningKey.attempt_loop3
  refine index_loop _ (fun n (x : Array Poly 8#usize × Array Hint 8#usize × U32) =>
    (∀ j < n, r2 x.2.1.val[j]! = Vector.zipWith (makeHint (par key.set))
        ((intt (multiplyNTT (rq c) (rq sp.t0.val[j]!))).map (-·))
        (Vector.zipWith (· + ·) (rq w.val[j]!) (intt (multiplyNTT (rq c) (rq sp.t0.val[j]!))))) ∧
    (∀ j, n ≤ j → x.1.val[j]! = w.val[j]!) ∧ x.2.2.val < 2 ^ 31 ∧
    ∀ B, x.2.2.val ≤ B ↔ ∀ j < n, norm1 (centre1 (intt (multiplyNTT (rq c) (rq sp.t0.val[j]!)))) ≤ B) _ _ _ _ (by simp)
    ⟨fun j hj => by simp at hj, fun j _ => rfl, by simp, fun B => by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, y, carry⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    unfold sign.SigningKey.attempt_loop3.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [bang _ _ (by scalar_tac)] at ha
    step with multiply_out_spec c a hc (ha ▸ ht _ hi) as ⟨ct0, r0, e0⟩
    step with norm_spec ct0 r0 as ⟨n, hn⟩
    have hn' : n.val < 2 ^ 31 := by have := norm1_centre_lt (rq ct0); have : q < 2 ^ 31 := by norm_num [q]
                                    omega
    step with larger_spec carry n h3 hn' as ⟨carry1, hc1⟩
    step as ⟨a1, ha1⟩
    rw [bang _ _ (by scalar_tac), h2 _ le_rfl] at ha1
    subst ha1
    step with high_bits_spec key.set _ (hw _ hi) as ⟨before, _, eb⟩
    step as ⟨a2, back, ha2, hb⟩
    rw [bang _ _ (by scalar_tac), h2 _ le_rfl] at ha2
    subst ha2
    step with add_assign_spec _ ct0 (hw _ hi) r0 as ⟨a3, r3, e3⟩
    step as ⟨a4, ha4⟩
    rw [bang _ _ (by scalar_tac), hb, set_bang _ _ _ _ (by scalar_tac), if_pos rfl] at ha4
    subst ha4
    step with high_bits_spec key.set a4 r3 as ⟨a5, _, e5⟩
    step with differences_spec a5 before as ⟨a6, e6⟩
    step as ⟨a7, ha7⟩
    have g (j : ℕ) : (x.set i a4).val[j]! = if j = i.val then a4 else x.val[j]! := set_bang _ _ _ _ (by scalar_tac)
    have g' (j : ℕ) : (y.set i a6).val[j]! = if j = i.val then a6 else y.val[j]! := set_bang _ _ _ _ (by scalar_tac)
    refine ⟨_, rfl, fun j hj => ?_, fun j hj => ?_, by simp only; omega, fun B => ?_⟩
    · simp only [ha7, g']
      split_ifs with hj'
      · subst hj'
        rw [e6, e5, eb, e3, e0, ha]
        refine Vector.ext fun m hm => ?_
        simp [makeHint]
      · exact h1 j (by omega)
    · simp only [hb, g, if_neg (show j ≠ i.val by omega)]; exact h2 j (by omega)
    · simp only [hc1, max_le_iff, h4, hn, e0, ha]
      constructor
      · rintro ⟨u, v⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        exacts [u j hj, v]
      · intro u
        exact ⟨fun j hj => u j (by omega), u i.val (by omega)⟩
  · rintro it it' x e ⟨h1, -, h3, h4⟩
    unfold sign.SigningKey.attempt_loop3.body
    simp only [e, bind_tc_ok]
    step*

/-- One attempt at the counter kappa, on the matrix A and the secret vectors under the transform. -/
theorem attempt_spec (key : sign.SigningKey) (A : Vector (Vector Rq (par key.set).l) (par key.set).k)
    (mu rho : Array U8 64#usize) (kappa : U32) (sig : Slice U8) (hA : IsMatrix key.a A)
    (h1 : AllRed key.parts.s1.val (par key.set).l) (h2 : AllRed key.parts.s2.val (par key.set).k)
    (h0 : AllRed key.parts.t0.val (par key.set).k) (hk : kappa.val + (par key.set).l ≤ 2 ^ 16)
    (hs : sig.val.length = (par key.set).sigLen) :
    sign.SigningKey.attempt key mu rho kappa sig ⦃ x r =>
      Tried (par key.set) (attempt (par key.set) real used A (vq key.parts.s1.val _) (vq key.parts.s2.val _)
        (vq key.parts.t0.val _) (bytes mu.val) (bytes rho.val) kappa.val) x.1 x.2 sig r ⦄ := by
  obtain ⟨hl7, hk8, hl1, hk1, hbg2, hg2, hbg1, hg1, hom, hlam⟩ := par_facts key.set
  unfold sign.SigningKey.attempt
  step with params_spec key.set as ⟨p, hp⟩
  step as ⟨s, back, hs1, hb1⟩
  step with expand_mask_spec key.set rho kappa s hk (by scalar_tac) as ⟨s1, ry, ey, ly⟩
  have hz1 : (back s1).val = s1.val := by
    rw [hb1, from_slice_val]; rw [ly.1, hs1]; simp
  step as ⟨s2, hs2⟩
  have hs2' : s2.val = s1.val := by rw [hs2]; simp [hz1]
  step as ⟨s3, back3, hs3, hb3⟩
  step with times_spec key.a A s2 s3 hA (by rw [hs2']; exact ry) (by scalar_tac) as ⟨s4, rw4, ew4, lw4⟩
  have hw2 : (back3 s4).val = s4.val := by
    rw [hb3, from_slice_val]; rw [lw4.1, hs3]; simp
  rw [hs2'] at ew4
  step with attempt_loop0_spec key (back3 s4) _ p.k (by rw [hp.k]; exact hk8)
    (fun j hj => by rw [hw2]; exact rw4.2 j (by rw [hp.k] at hj; exact hj)) as ⟨w11, hw11⟩
  rw [hp.k, hw2] at hw11
  step as ⟨s5, hs5⟩
  replace hs5 : s5.val = w11.val := by rw [hs5, to_slice_val]
  have hw1 : AllUnder ((q - 1) / (2 * (par key.set).gamma2)) s5.val (par key.set).k :=
    ⟨by rw [hs5]; simpa using hk8, fun j hj => by rw [hs5]; exact (hw11 j hj).1⟩
  have ev : vi s5.val (par key.set).k = (vq s4.val (par key.set).k).map (·.map (highBits (par key.set))) := by
    refine Vector.ext fun j hj => ?_
    rw [Vector.getElem_map, vi_get _ _ _ hj, vq_getElem _ _ _ hj, hs5]
    exact (hw11 j hj).2
  step with commitment_hash_spec key.set mu s5 hw1 as ⟨a3, ha3⟩
  step as ⟨ct, hct⟩
  subst hct
  step as ⟨s6, hs6⟩
  have ect : (bytes s6.val).take ((par key.set).lambda / 4) =
      real.h (bytes mu.val ++ w1Encode (par key.set) ((vq s4.val (par key.set).k).map (·.map (highBits (par key.set)))))
        ((par key.set).lambda / 4) := by
    rw [hs6, to_slice_val, ha3, ← ev]; simp [Fips204.h_length]
  step with try_challenge_spec key.set s6 (by rw [hs6]; simp; omega) as ⟨c, whole, rc, _, _, hwh, ec⟩
  rw [ect] at hwh ec
  by_cases hW : whole = true
  · rw [if_pos hW]
    obtain ⟨xc, hx⟩ := Option.isSome_iff_exists.1 (hwh.1 hW)
    have ecx := ec xc hx
    step with ntt_spec c rc as ⟨c1, rc1, ec1⟩
    rw [ecx] at ec1
    have hpl := hp.l
    have hpk := hp.k
    step with attempt_loop1_spec key.parts (back s1) c1 p.l (by omega) rc1
      (fun j hj => by rw [hz1]; exact ry.2 j (by omega)) (fun j hj => h1.2 j (by omega)) as ⟨sp, z2, hsp, hz2⟩
    subst hsp
    step with attempt_loop2_spec key key.parts (back3 s4) c1 p.k (by omega) rc1
      (fun j hj => by rw [hw2]; exact rw4.2 j (by omega)) (fun j hj => h2.2 j (by omega)) as ⟨sp1, w3, low, hsp1, hw3, hlow, hlowB⟩
    rw [hpl, hz1] at hz2; rw [hpk, hw2] at hw3; rw [hpk] at hlowB; subst hsp1
    have hZ : add (vq s1.val (par key.set).l) ((scalarVectorNTT (ntt (toRq xc)) (vq key.parts.s1.val (par key.set).l)).map intt) =
        vq z2.val (par key.set).l := by
      refine Vector.ext fun j hj => ?_
      rw [vq_getElem _ _ _ hj, (hz2 j hj).2, ← ec1]
      simp [add, scalarVectorNTT, vq_getElem _ _ _ hj]
    have hR0 : sub (vq s4.val (par key.set).k) ((scalarVectorNTT (ntt (toRq xc)) (vq key.parts.s2.val (par key.set).k)).map intt) =
        vq w3.val (par key.set).k := by
      refine Vector.ext fun j hj => ?_
      rw [vq_getElem _ _ _ hj, (hw3 j hj).2, ← ec1]
      simp [sub, scalarVectorNTT, vq_getElem _ _ _ hj]
    have hlowN : low.val = Fips204.norm ((vq w3.val (par key.set).k).map (·.map (lowBits (par key.set)))) := by
      refine norm_eq_of _ _ fun B => ?_
      rw [hlowB]
      simp only [Fin.getElem_fin, Vector.getElem_map]
      constructor
      · intro h j; rw [vq_getElem _ _ _ j.isLt]; exact h j j.isLt
      · intro h j hj; have := h ⟨j, hj⟩; rwa [vq_getElem _ _ _ hj] at this
    step as ⟨s7, hs7⟩
    replace hs7 : s7.val = z2.val := by rw [hs7, to_slice_val]
    step with vector_norm_spec s7 p.l ⟨by rw [hs7]; simp; omega, fun j hj => by rw [hs7]; exact (hz2 j (by omega)).1⟩ as ⟨i, hi⟩
    rw [hs7, hpl] at hi
    have hiq : i.val < 2 ^ 31 := by
      have := norm_centre_lt (vq z2.val (par key.set).l); have : q < 2 ^ 31 := by norm_num [q]
      omega
    have hgb1 : p.beta.val ≤ p.gamma1.val := by rw [hp.beta, hp.gamma1]; omega
    have hgb2 : p.beta.val ≤ p.gamma2.val := by rw [hp.beta, hp.gamma2]; omega
    step as ⟨i1, hi1⟩
    rw [hp.gamma1, hp.beta] at hi1
    step with reaches_spec i i1 (by omega) hiq (by omega) as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    rw [hp.gamma2, hp.beta] at hi3
    step with reaches_spec low i3 (by omega) hlow (by omega) as ⟨i4, hi4⟩
    step as ⟨long, hlong⟩
    step as ⟨i5, hi5⟩
    rw [hi1, hi] at hi2
    rw [hi3, hlowN] at hi4
    have hflag := or_ne_zero hi2 hi4
    rw [← UScalar.eq_of_val_eq hlong, ← hi5] at hflag
    by_cases hR : (i5 != 0#u32) = true
    · rw [if_pos hR]
      rw [hflag, decide_eq_true_iff] at hR
      step*
      simp only [Fips204.attempt, ← ey, ← ew4, hx, Option.bind_eq_bind, Option.bind_some, hZ, hR0]
      rw [if_pos (by omega)]
      simp [Tried]
    · rw [if_neg hR]
      rw [hflag, decide_eq_true_iff] at hR
      step with attempt_loop3_spec key key.parts w3 c1 _ p.k (by omega) rc1 (fun j hj => (hw3 j (by omega)).1)
        (fun j hj => h0.2 j (by omega)) as ⟨h1', carry, hh1, hcar, hcarB⟩
      rw [hpk, ec1] at hh1; rw [hpk, ec1] at hcarB
      have hcarN : carry.val = Fips204.norm (centre ((scalarVectorNTT (ntt (toRq xc))
          (vq key.parts.t0.val (par key.set).k)).map intt)) := by
        refine norm_eq_of _ _ fun B => ?_
        rw [hcarB]
        simp only [Fin.getElem_fin, centre, Vector.getElem_map, scalarVectorNTT]
        constructor
        · intro h j; rw [vq_getElem _ _ _ j.isLt]; exact h j j.isLt
        · intro h j hj; have := h ⟨j, hj⟩; rwa [vq_getElem _ _ _ hj] at this
      have hH : Vector.zipWith (Vector.zipWith (makeHint (par key.set)))
          (neg ((scalarVectorNTT (ntt (toRq xc)) (vq key.parts.t0.val (par key.set).k)).map intt))
          (add (vq w3.val (par key.set).k) ((scalarVectorNTT (ntt (toRq xc)) (vq key.parts.t0.val (par key.set).k)).map intt)) =
          v2 h1'.val (par key.set).k := by
        refine Vector.ext fun j hj => ?_
        rw [v2_get _ _ _ hj, hh1 j hj]
        simp [neg, add, scalarVectorNTT, vq_getElem _ _ _ hj]
      have hg2' : p.gamma2.val = (par key.set).gamma2 := hp.gamma2
      step with reaches_spec carry p.gamma2 (by omega) hcar (by omega) as ⟨i6, hi6⟩
      step as ⟨s8, hs8⟩
      replace hs8 : s8.val = h1'.val := by rw [hs8, to_slice_val]
      step with hint_weight_spec s8 p.k (by rw [hs8]; simp; omega) (by omega) as ⟨i7, hi7⟩
      rw [hs8, hpk, ← hH] at hi7
      have hw7 := weight_le (Vector.zipWith (Vector.zipWith (makeHint (par key.set)))
          (neg ((scalarVectorNTT (ntt (toRq xc)) (vq key.parts.t0.val (par key.set).k)).map intt))
          (add (vq w3.val (par key.set).k) ((scalarVectorNTT (ntt (toRq xc)) (vq key.parts.t0.val (par key.set).k)).map intt)))
      have hpo : p.omega.val = (par key.set).omega := hp.omega
      step as ⟨i8, hi8⟩
      have hi8' : i8.val = (par key.set).omega := by
        rw [hi8, UScalar.cast_val_eq, hpo]; exact Nat.mod_eq_of_lt (by simp; omega)
      step as ⟨i9, hi9⟩
      rw [hi8'] at hi9
      step with reaches_spec i7 i9 (by omega) (by omega) (by omega) as ⟨i10, hi10⟩
      step as ⟨heavy, hheavy⟩
      step as ⟨i11, hi11⟩
      rw [hg2', hcarN] at hi6
      rw [hi9, hi7] at hi10
      have hflag2 := or_ne_zero hi6 hi10
      rw [← UScalar.eq_of_val_eq hheavy, ← hi11] at hflag2
      by_cases hR2 : (i11 != 0#u32) = true
      · rw [if_pos hR2]
        rw [hflag2, decide_eq_true_iff] at hR2
        simp only [spec_ok, uncurry']
        simp only [Fips204.attempt, ← ey, ← ew4, hx, Option.bind_eq_bind, Option.bind_some, hZ, hR0]
        rw [if_neg (by omega)]
        split_ifs with hc
        · simp [Tried]
        · exact (hc (hR2.elim (fun h => Or.inl h) (fun h => Or.inr h))).elim
      · rw [if_neg hR2]
        rw [hflag2, decide_eq_true_iff] at hR2
        step as ⟨s9, _⟩
        step
        step as ⟨s10, _⟩
        step
        step as ⟨s11, hs11⟩
        step as ⟨s12, hs12⟩
        step as ⟨s13, hs13⟩
        replace hs11 : s11.val = ct.val := by rw [hs11, to_slice_val]
        replace hs12 : s12.val = z2.val := by rw [hs12, to_slice_val]
        replace hs13 : s13.val = h1'.val := by rw [hs13, to_slice_val]
        have hzr : AllRed s12.val (par key.set).l := ⟨by rw [hs12]; simp; omega, fun j hj => by rw [hs12]; exact (hz2 j hj).1⟩
        have hzw := centre_within hp.stock (z := vq s12.val (par key.set).l) (by rw [hs12]; omega)
        step with sig_encode_spec key.set s11 s12 s13 sig hzr hzw (by rw [hs13]; simp; omega) as ⟨b, sig1, hb, _, hbt⟩
        have e1 : (par key.set).lambda / 4 ≤ s11.val.length := by rw [hs11]; simp; omega
        have e2 : weight (v2 s13.val (par key.set).k) ≤ (par key.set).omega := by rw [hs13, ← hH]; omega
        have hbT : b = true := hb.2 ⟨hs, e1, e2⟩
        subst hbT
        simp only [Fips204.attempt, ← ey, ← ew4, hx, Option.bind_eq_bind, Option.bind_some, hZ, hR0]
        rw [if_neg (by omega)]
        split_ifs with hc
        · exact (hR2 (hc.elim (fun h => Or.inl h) (fun h => Or.inr h))).elim
        · simp only [Tried, Option.pure_def]
          refine ⟨trivial, trivial, ?_⟩
          rw [hbt rfl, hs11, hs12, hs13, ← hH, ← ect, hs6, to_slice_val]
  · rw [if_neg hW]
    have hn : sampleInBall (par key.set) real used (real.h (bytes mu.val ++ w1Encode (par key.set)
        ((vq s4.val (par key.set).k).map (·.map (highBits (par key.set))))) ((par key.set).lambda / 4)) = none := by
      rw [← Option.not_isSome_iff_eq_none]; rw [← hwh]; exact hW
    step*
    simp [Fips204.attempt, ← ey, ← ew4, hn, Tried]
end Refine.Mldsa
