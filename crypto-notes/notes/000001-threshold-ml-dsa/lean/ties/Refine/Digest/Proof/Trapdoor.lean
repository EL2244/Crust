import Refine.Digest.Proof.Coins

/-! # The trapdoor: the lower block that it makes, and its test -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest

@[step] theorem lambda_spec : trapdoor.LAMBDA ⦃ r => r.val = Λ ⦄ := by
  unfold trapdoor.LAMBDA
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  simp_all [Λ]

theorem is_error_words (f : Words256) : trapdoor.is_error f ⦃ b =>
    b = true ↔ ∀ j < 256, f.val[j]!.val ≤ 6 ∨ P - 6 ≤ f.val[j]!.val ⦄ := by
  have hP := P_val
  unfold trapdoor.is_error trapdoor.is_error_loop
  refine spec_mono (Rust.all_loop _ (fun j => f.val[j]!.val ≤ 6 ∨ P - 6 ≤ f.val[j]!.val) 0#usize 256#usize true
    (by simp) ?_ ?_) fun r h => by simpa using h
  · intro i it it' x h0 hi e
    have hl : i.val < f.val.length := by have := f.property; scalar_tac
    simp only [trapdoor.is_error_loop.body, e, getElem!_pos f.val i.val hl]
    step as ⟨v, hv⟩
    split
    · step as ⟨w, hw⟩
      step as ⟨q, hq⟩
      step as ⟨q6, hq6⟩
      split
      · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff, ← hw]
        scalar_tac
      · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        simp only [← hw, iff_self_and]
        scalar_tac
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [← hv, iff_self_and]
      scalar_tac
  · intro it it' x e
    simp [trapdoor.is_error_loop.body, e]

/-- A residue is an integer from -6 to 6 exactly where it is at most 6 or at least P - 6. -/
theorem near_zero {x : ℕ} (hx : x < P) :
    (x ≤ 6 ∨ P - 6 ≤ x) ↔ ∃ e : ℤ, (-6 ≤ e ∧ e ≤ 6) ∧ (x : ZMod P) = (e : ZMod P) := by
  have hP := P_val
  constructor
  · rintro (h | h)
    · exact ⟨x, by omega, by simp⟩
    · exact ⟨x - P, by omega, by simp⟩
  · rintro ⟨e, he, h⟩
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    obtain ⟨c, hc⟩ := h
    rw [hP] at hc hx ⊢
    omega

@[step] theorem is_error_spec (f : Words256) (hf : Reduced f) : trapdoor.is_error f ⦃ b =>
    b = true ↔ ∃ e : RZ, Within (-6) 6 e ∧ poly f = _root_.Digest.Poly.map (Int.castRingHom _) e ⦄ := by
  refine spec_mono (is_error_words f) fun b hb => hb.trans ?_
  have hlt (u : Fin 256) : f.val[u.val]!.val < P := by
    have hl : u.val < f.val.length := by have := f.property; scalar_tac
    rw [getElem!_pos f.val u.val hl]; exact hf _ (List.getElem_mem hl)
  constructor
  · intro h
    choose e he he' using fun u : Fin 256 => (near_zero (hlt u)).1 (h u u.isLt)
    exact ⟨.of e, he, _root_.Digest.Poly.ext he'⟩
  · rintro ⟨e, he, h⟩ j hj
    exact (near_zero (hlt ⟨j, hj⟩)).2 ⟨e ⟨j, hj⟩, he _, congrFun h ⟨j, hj⟩⟩

private theorem cell_eq {T : Type} [Inhabited T] {l : List T} {i j : ℕ} {h : i < l.length} (e : i = j) : l[i] = l[j]! := by
  subst e; exact (getElem!_pos l i h).symm

/-- The first 32 places of the Rust matrix m hold the upper block U. -/
def HoldsUpper (m : matrix.KeyMatrix) (U : Matrix (Fin 16) (Fin 2) RP) : Prop :=
  ∀ t c, Reduced m.entries.val[2 * t.val + c.val]! ∧ poly m.entries.val[2 * t.val + c.val]! = U t c

theorem HoldsMatrix.upper {m : matrix.KeyMatrix} {G : KeyMatrix} (h : HoldsMatrix m G) : HoldsUpper m G.toRows₁ :=
  fun t c => h (.inl t) c

theorem image_loop_spec (k : trapdoor.Trapdoor) (K : Trapdoor) (m : matrix.KeyMatrix) (U : Matrix (Fin 16) (Fin 2) RP)
    (r c : Usize) (hr : r.val < 2) (hc : c.val < 2) (hk : HoldsTrapdoor k K) (hm : HoldsUpper m U) :
    trapdoor.Trapdoor.image_loop ⟨0#usize, 16#usize⟩ k m r c (Array.repeat 256#usize 0#u64) ⦃ f =>
      IsTransform f ((red K * U) ⟨r.val, hr⟩ ⟨c.val, hc⟩) ⦄ := by
  refine Rust.index_loop _ (fun n f => IsTransform f
    (∑ t ∈ range n, red K ⟨r.val, hr⟩ (.ofNat 16 t) * U (.ofNat 16 t) ⟨c.val, hc⟩)) _ _ _ _ (by simp)
    (by simpa using isTransform_zero) ?_ ?_
  · intro t it it' f ht e h
    have ht' : t.val < 16 := by simpa using ht
    have et : (Fin.ofNat 16 t.val).val = t.val := Nat.mod_eq_of_lt ht'
    unfold trapdoor.Trapdoor.image_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨a, ha⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨a1, ha1⟩
    have ta : IsTransform a (red K ⟨r.val, hr⟩ (.ofNat 16 t.val)) := by
      rw [ha, cell_eq (j := 16 * r.val + (Fin.ofNat 16 t.val).val) (by rw [hi1, hi, et])]
      exact hk ⟨r.val, hr⟩ _
    have e1 : a1 = m.entries.val[2 * (Fin.ofNat 16 t.val).val + c.val]! := by
      rw [ha1]; exact cell_eq (by rw [hi3, hi2, et])
    obtain ⟨red1, val1⟩ := hm (.ofNat 16 t.val) ⟨c.val, hc⟩
    rw [← e1] at red1 val1
    step as ⟨a2, h2⟩
    rw [val1] at h2
    step with add_product_spec _ _ _ _ _ _ h ta h2 as ⟨f1, h1⟩
    exact ⟨_, rfl, by rwa [sum_range_succ]⟩
  · intro it it' f e h
    unfold trapdoor.Trapdoor.image_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Matrix.mul_apply]
    rw [show (16#usize).val = 16 by simp, sum_range] at h
    simpa only [Fin.ofNat_val_eq_self] using h

theorem lambda_lt : Λ < P := by norm_num [Λ, P]

theorem mark_apply (marked : Bool) (r c : Fin 2) (u : Fin 256) :
    mark marked r c u = if marked = true ∧ r = c ∧ u = 0 then (Λ : ZMod P) else 0 := by
  unfold mark
  cases marked
  · simp
  · rw [if_pos rfl, Matrix.smul_apply, nsmul_eq_mul, _root_.Digest.Poly.natCast_mul_apply, Matrix.one_apply]
    by_cases h : r = c <;> simp [h, _root_.Digest.Poly.one_apply]

/-- The image reads the upper block alone. -/
theorem image_upper (k : trapdoor.Trapdoor) (K : Trapdoor) (m : matrix.KeyMatrix) (U : Matrix (Fin 16) (Fin 2) RP)
    (r c : Usize) (hr : r.val < 2) (hc : c.val < 2) (marked : Bool) (hk : HoldsTrapdoor k K) (hm : HoldsUpper m U) :
    trapdoor.Trapdoor.image k m r c marked ⦃ f =>
      Reduced f ∧ poly f = (red K * U + mark marked) ⟨r.val, hr⟩ ⟨c.val, hc⟩ ⦄ := by
  unfold trapdoor.Trapdoor.image
  step with image_loop_spec k K m U r c hr hc hk hm as ⟨f1, h1⟩
  step with intt_spec _ _ h1 as ⟨f, hf, ef⟩
  have plain (h : ¬ (marked = true ∧ r = c)) :
      Reduced f ∧ poly f = (red K * U + mark marked) ⟨r.val, hr⟩ ⟨c.val, hc⟩ := by
    refine ⟨hf, _root_.Digest.Poly.ext fun u => ?_⟩
    rw [Matrix.add_apply, _root_.Digest.Poly.add_apply, mark_apply, if_neg, add_zero, ef]
    exact fun h' => h ⟨h'.1, by have := congrArg Fin.val h'.2.1; scalar_tac⟩
  split
  · split
    · rename_i hm hrc
      have lt := (reduced_iff f).1 hf
      step as ⟨x, hx⟩
      have ex : x = f.val[0]! := by rw [hx]; exact cell_eq rfl
      step as ⟨l, hl⟩
      step with add_spec x l (ex ▸ lt 0 (by omega)) (hl ▸ lambda_lt) as ⟨y, hy, ey⟩
      step as ⟨g, hg⟩
      have at' (j : ℕ) : g.val[j]! = if j = 0 then y else f.val[j]! := by
        rw [hg, set_get _ _ _ _ (by simp)]; simp
      refine ⟨(reduced_iff g).2 fun u hu => ?_, _root_.Digest.Poly.ext fun u => ?_⟩
      · rw [at']; split_ifs
        exacts [hy, lt u hu]
      · rw [Matrix.add_apply, _root_.Digest.Poly.add_apply, mark_apply, ← ef]
        simp only [poly, _root_.Digest.Poly.of_apply, at', hm, hrc, true_and]
        by_cases hu : u = 0
        · subst hu; simp [ey, ex, hl]
        · rw [if_neg (show ¬ u.val = 0 from fun h => hu (Fin.ext h)), if_neg hu, add_zero]
    · exact (spec_ok _).2 (plain fun h => ‹¬ r = c› h.2)
  · exact (spec_ok _).2 (plain fun h => ‹¬ marked = true› h.1)

/-- Entry (r, c) of K G, with Λ on the diagonal if the key is marked. -/
@[step] theorem image_spec (k : trapdoor.Trapdoor) (K : Trapdoor) (m : matrix.KeyMatrix) (G : KeyMatrix)
    (r c : Usize) (hr : r.val < 2) (hc : c.val < 2) (marked : Bool) (hk : HoldsTrapdoor k K) (hm : HoldsMatrix m G) :
    trapdoor.Trapdoor.image k m r c marked ⦃ f =>
      Reduced f ∧ poly f = (red K * G.toRows₁ + mark marked) ⟨r.val, hr⟩ ⟨c.val, hc⟩ ⦄ :=
  image_upper k K m _ r c hr hc marked hk hm.upper

@[step] theorem encrypt_spec (k : trapdoor.Trapdoor) (K : Trapdoor) (m : matrix.KeyMatrix) (G : KeyMatrix)
    (c : Array U8 1536#usize) (marked : Bool) (hk : HoldsTrapdoor k K) (hm : HoldsMatrix m G) :
    trapdoor.Trapdoor.encrypt k m c marked ⦃ m' => HoldsMatrix m' (.fromRows G.toRows₁ (red K * G.toRows₁ +
      red (.of fun r a => small (coins 6 c.val (2 * r.val + a.val))) + mark marked)) ⦄ := by
  set L : Matrix (Fin 2) (Fin 2) RP := red K * G.toRows₁ +
    red (.of fun r a => small (coins 6 c.val (2 * r.val + a.val))) + mark marked with hL
  refine Rust.index_loop _ (fun n (y : matrix.KeyMatrix) => HoldsUpper y G.toRows₁ ∧ ∀ r a : Fin 2, 2 * r.val + a.val < n →
    Reduced y.entries.val[32 + (2 * r.val + a.val)]! ∧ poly y.entries.val[32 + (2 * r.val + a.val)]! = L r a) _ _ _ _ (by simp)
    ⟨hm.upper, by simp⟩ ?_ ?_
  · rintro i it it' y hi e ⟨hu, hl⟩
    have hi' : i.val < 4 := by simpa using hi
    unfold trapdoor.Trapdoor.encrypt_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨r, hr⟩
    step as ⟨a, ha⟩
    have hr2 : r.val < 2 := by omega
    have ha2 : a.val < 2 := by omega
    step with image_upper k K y _ r a hr2 ha2 marked hk hu as ⟨f, hf, ef⟩
    step as ⟨s, hs⟩
    have hc : s.val = c.val := by simp [hs]
    have hn : s.val.length = 1536 := by rw [hc]; exact c.property
    step as ⟨x, hx, ex⟩
    step as ⟨g, hg, eg⟩
    step as ⟨j, hj⟩
    step as ⟨z, hz⟩
    have at' (n : ℕ) : z.val[n]! = if n = 32 + i.val then g else y.entries.val[n]! := by
      rw [hz, set_get _ _ _ _ (by scalar_tac), hj]
    refine ⟨_, rfl, fun t b => ?_, fun r' a' h => ?_⟩
    · rw [at', if_neg (by omega)]; exact hu t b
    · rw [at']
      split_ifs with q
      · refine ⟨hg, ?_⟩
        obtain rfl : r' = ⟨r.val, hr2⟩ := Fin.ext (by simp only; omega)
        obtain rfl : a' = ⟨a.val, ha2⟩ := Fin.ext (by simp only; omega)
        rw [hc, show i.val = 2 * r.val + a.val by omega] at ex
        rw [eg, ef, ex, hL]
        simp only [Matrix.add_apply]
        exact add_right_comm ..
      · exact hl r' a' (by omega)
  · rintro it it' y e ⟨hu, hl⟩
    unfold trapdoor.Trapdoor.encrypt_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rintro (t | r) a
    · exact hu t a
    · have := hl r a (by simp only [show (4#usize).val = 4 by simp]; omega)
      rwa [show 32 + (2 * r.val + a.val) = 2 * Row.number (.inr r) + a.val by simp only [Row.number, Sum.elim_inr]; omega] at this

@[step] theorem fits_spec (k : trapdoor.Trapdoor) (K : Trapdoor) (m : matrix.KeyMatrix) (G : KeyMatrix) (marked : Bool)
    (hk : HoldsTrapdoor k K) (hm : HoldsMatrix m G) :
    trapdoor.Trapdoor.fits k m marked ⦃ b => b = true ↔ ∃ E : Matrix (Fin 2) (Fin 2) RZ,
      (∀ r a, Within (-6) 6 (E r a)) ∧ G.toRows₂ = red K * G.toRows₁ + red E + mark marked ⦄ := by
  set D : Matrix (Fin 2) (Fin 2) RP := G.toRows₂ - (red K * G.toRows₁ + mark marked) with hD
  refine spec_mono (Rust.all_loop _ (fun j => ∃ e : RZ, Within (-6) 6 e ∧
    D (.ofNat 2 (j / 2)) (.ofNat 2 j) = _root_.Digest.Poly.map (Int.castRingHom _) e) 0#usize 4#usize true (by simp) ?_ ?_) fun b hb => ?_
  · intro i it it' x _ hi e
    have hi' : i.val < 4 := by simpa using hi
    unfold trapdoor.Trapdoor.fits_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨f, hf⟩
    step as ⟨r, hr⟩
    step as ⟨a, ha⟩
    have hr2 : r.val < 2 := by omega
    have ha2 : a.val < 2 := by omega
    step with image_spec k K m G r a hr2 ha2 marked hk hm as ⟨g, hg, eg⟩
    obtain ⟨rf, ef⟩ := hm (.inr ⟨r.val, hr2⟩) ⟨a.val, ha2⟩
    have e1 : f = m.entries.val[2 * Row.number (.inr ⟨r.val, hr2⟩) + a.val]! := by
      rw [hf]; exact cell_eq (by simp only [Row.number, Sum.elim_inr]; omega)
    rw [← e1] at rf ef
    step as ⟨d, hd, ed⟩
    step as ⟨b, hb⟩
    have eD : poly d = D (.ofNat 2 (i.val / 2)) (.ofNat 2 i.val) := by
      rw [show Fin.ofNat 2 (i.val / 2) = ⟨r.val, hr2⟩ from Fin.ext (by simp only [Fin.val_ofNat]; omega),
        show Fin.ofNat 2 i.val = ⟨a.val, ha2⟩ from Fin.ext (by simp only [Fin.val_ofNat]; omega), ed, ef, eg]
      rfl
    rw [eD] at hb
    split
    · exact (spec_ok _).2 ⟨_, rfl, by rw [← hb]; simp [*]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [← hb]; simp [*]⟩
  · intro it it' x e
    simp [trapdoor.Trapdoor.fits_loop.body, e]
  · rw [hb]
    constructor
    · rintro ⟨-, h⟩
      have all (r a : Fin 2) : ∃ e : RZ, Within (-6) 6 e ∧ D r a = _root_.Digest.Poly.map (Int.castRingHom _) e := by
        have := h (2 * r.val + a.val) (by simp) (by simp only [show (4#usize).val = 4 by simp]; omega)
        rwa [show Fin.ofNat 2 ((2 * r.val + a.val) / 2) = r from Fin.ext (by simp only [Fin.val_ofNat]; omega),
          show Fin.ofNat 2 (2 * r.val + a.val) = a from Fin.ext (by simp only [Fin.val_ofNat]; omega)] at this
      choose E hE eE using all
      refine ⟨.of E, hE, ?_⟩
      have : D = red (.of E) := Matrix.ext eE
      rw [← this, hD]; abel
    · rintro ⟨E, hE, h⟩
      have : D = red E := by rw [hD, h]; abel
      exact ⟨rfl, fun j _ _ => ⟨_, hE _ _, by rw [this]; rfl⟩⟩

end Refine.Digest
