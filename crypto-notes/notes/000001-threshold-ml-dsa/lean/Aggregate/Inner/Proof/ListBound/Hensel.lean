import Aggregate.Inner.Proof.ListBound.Defs

namespace Aggregate.Circuit.ListBound
open Polynomial

structure Filt (S : Type*) [CommRing S] where
  mem : ℤ → ℤ → S → Prop
  zero : ∀ p q, mem p q 0
  add : ∀ {p q a b}, mem p q a → mem p q b → mem p q (a + b)
  neg : ∀ {p q a}, mem p q a → mem p q (-a)
  mul : ∀ {p q p' q' a b}, mem p q a → mem p' q' b → mem (p + p') (q + q') (a * b)
  one : mem 0 0 1
  mono : ∀ {p q p' q' a}, mem p q a → p ≤ p' → q ≤ q' → mem p' q' a

namespace Filt
variable {S : Type*} [CommRing S] (Fl : Filt S)

theorem sum {ι : Type*} (s : Finset ι) (f : ι → S) {p q : ℤ} (h : ∀ i ∈ s, Fl.mem p q (f i)) :
    Fl.mem p q (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Fl.mem p q) (fun _ _ => Fl.add) (Fl.zero p q) h

theorem pow {p q : ℤ} {a : S} (h : Fl.mem p q a) (n : ℕ) : Fl.mem (n * p) (n * q) (a ^ n) := by
  induction n with
  | zero => simpa using Fl.one
  | succ n ih =>
    rw [pow_succ]
    exact Fl.mono (Fl.mul ih h) (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))

theorem cast {p q p' q' : ℤ} {a : S} (h : Fl.mem p q a) (hp : p = p') (hq : q = q') :
    Fl.mem p' q' a := Fl.mono h hp.le hq.le

def lift (u v : ℤ) : Filt S[X] where
  mem p q f := ∀ i : ℕ, Fl.mem (p + i * u) (q + i * v) (f.coeff i)
  zero p q i := by simpa using Fl.zero _ _
  add ha hb i := by simpa using Fl.add (ha i) (hb i)
  neg ha i := by simpa using Fl.neg (ha i)
  mul := by
    intro p q p' q' a b ha hb i
    rw [coeff_mul]
    refine Fl.sum _ _ fun x hx => ?_
    have hx' : (i : ℤ) = x.1 + x.2 := by
      have : x.1 + x.2 = i := by simpa using hx
      exact_mod_cast this.symm
    exact Fl.cast (Fl.mul (ha x.1) (hb x.2)) (by rw [hx']; ring) (by rw [hx']; ring)
  one i := by
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Fl.one
    · exact Fl.zero _ _
  mono ha hp hq i := Fl.mono (ha i) (by linarith) (by linarith)

theorem lift_C (u v : ℤ) {p q : ℤ} {a : S} (h : Fl.mem p q a) : (Fl.lift u v).mem p q (C a) := by
  intro i
  rw [coeff_C]
  split_ifs with hi
  · subst hi; simpa using h
  · exact Fl.zero _ _

theorem lift_X (u v : ℤ) : (Fl.lift u v).mem (-u) (-v) X := by
  intro i
  rw [coeff_X]
  split_ifs with hi
  · subst hi; simpa using Fl.one
  · exact Fl.zero _ _

end Filt

def baseFilt (F : Type*) [Field F] : Filt F[X][X] where
  mem p q c := c = 0 ∨ ((c.natDegree : ℤ) ≤ p ∧ (degZ c : ℤ) ≤ q)
  zero _ _ := Or.inl rfl
  add := by
    intro p q a b ha hb
    rcases ha with rfl | ha
    · simpa using hb
    rcases hb with rfl | hb
    · simpa using Or.inr ha
    refine Or.inr ⟨?_, ?_⟩
    · have h1 : ((a + b).natDegree : ℤ) ≤ max (a.natDegree : ℤ) b.natDegree := by
        exact_mod_cast natDegree_add_le a b
      exact h1.trans (max_le ha.1 hb.1)
    · have h1 : (degZ (a + b) : ℤ) ≤ max (degZ a : ℤ) (degZ b) := by
        exact_mod_cast degZ_add_le a b
      exact h1.trans (max_le ha.2 hb.2)
  neg := by
    intro p q a ha
    rcases ha with rfl | ha
    · simp
    refine Or.inr ⟨by simpa using ha.1, ?_⟩
    have : degZ (-a) = degZ a := by unfold degZ; rw [map_neg, natDegree_neg]
    rw [this]; exact ha.2
  mul := by
    intro p q p' q' a b ha hb
    rcases ha with rfl | ha
    · simp
    rcases hb with rfl | hb
    · simp
    refine Or.inr ⟨?_, ?_⟩
    · have h1 : ((a * b).natDegree : ℤ) ≤ a.natDegree + b.natDegree := by
        exact_mod_cast (natDegree_mul_le (p := a) (q := b))
      linarith [ha.1, hb.1]
    · have h1 : (degZ (a * b) : ℤ) ≤ degZ a + degZ b := by exact_mod_cast degZ_mul_le a b
      linarith [ha.2, hb.2]
  one := by
    refine Or.inr ⟨by simp, ?_⟩
    have : degZ (1 : F[X][X]) = 0 := by unfold degZ; rw [map_one, natDegree_one]
    simp [this]
  mono := by
    intro p q p' q' a ha hp hq
    rcases ha with rfl | ha
    · exact Or.inl rfl
    exact Or.inr ⟨ha.1.trans hp, ha.2.trans hq⟩

theorem base_CC {F : Type*} [Field F] (a : F) : (baseFilt F).mem 0 0 (C (C a)) := by
  refine Or.inr ⟨by simp, ?_⟩
  have := degZ_C_le (C a : F[X])
  simp only [natDegree_C, nonpos_iff_eq_zero] at this
  simp [this]

theorem base_Z {F : Type*} [Field F] : (baseFilt F).mem 0 1 (C X) := by
  refine Or.inr ⟨by simp, ?_⟩
  have := degZ_C_le (X : F[X])
  simp only [natDegree_X] at this
  exact_mod_cast this

theorem base_W {F : Type*} [Field F] : (baseFilt F).mem 1 0 X := by
  refine Or.inr ⟨by simp, ?_⟩
  have : degZ (X : F[X][X]) ≤ 0 := by
    rw [degZ_le_iff]; intro j; rw [coeff_X]; split_ifs <;> simp
  exact_mod_cast this

theorem base_le {F : Type*} [Field F] {c : F[X][X]} {p q : ℕ}
    (h : (baseFilt F).mem p q c) : c.natDegree ≤ p ∧ degZ c ≤ q := by
  rcases h with rfl | h
  · refine ⟨by simp, ?_⟩
    rw [degZ_le_iff]; simp
  · exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

noncomputable def shiftX {F : Type*} [Field F] (x₀ : F) : F[X][X] →+* F[X][X][X] :=
  eval₂RingHom (S := F[X][X][X])
    ((mapRingHom ((C : F[X] →+* F[X][X]).comp (C : F →+* F[X]))).comp
      (compRingHom (X + C x₀ : F[X])))
    (C (C X) : F[X][X][X])

noncomputable def expandAt {F : Type*} [Field F] (x₀ : F) : F[X][X][X] →+* F[X][X][X][X] :=
  (compRingHom (R := F[X][X][X]) (X + C (C X) : F[X][X][X][X])).comp (mapRingHom (shiftX x₀))

theorem shiftX_C {F : Type*} [Field F] (x₀ : F) (r : F[X]) :
    shiftX x₀ (C r) = (r.comp (X + C x₀)).map ((C : F[X] →+* F[X][X]).comp (C : F →+* F[X])) := by
  simp [shiftX]

theorem shiftX_X {F : Type*} [Field F] (x₀ : F) : shiftX x₀ (X : F[X][X]) = C (C X) := by
  simp [shiftX]

theorem expandAt_C {F : Type*} [Field F] (x₀ : F) (c : F[X][X]) :
    expandAt x₀ (C c) = C (shiftX x₀ c) := by
  simp [expandAt]

theorem expandAt_X {F : Type*} [Field F] (x₀ : F) :
    expandAt x₀ (X : F[X][X][X]) = X + C (C X) := by
  simp [expandAt]

theorem expandAt_mem {F : Type*} [Field F] (x₀ : F) (R : F[X][X][X]) (b h : ℕ)
    (hb : R.natDegree ≤ b) (hh : degZ R ≤ h) :
    (((baseFilt F).lift 0 0).lift (-1) 0).mem b h (expandAt x₀ R) := by
  set Fl := ((baseFilt F).lift 0 0).lift (-1) 0 with hFl
  have hW : Fl.mem 1 0 (X + C (C X)) := by
    refine Fl.add ?_ (Filt.lift_C _ _ _ (Filt.lift_C _ _ _ base_W))
    exact Fl.cast (Filt.lift_X _ _ _) (by norm_num) (by norm_num)
  have hZ : Fl.mem 0 1 (C (C (C X))) := Filt.lift_C _ _ _ (Filt.lift_C _ _ _ base_Z)
  have hC : ∀ r : F[X], Fl.mem 0 0 (C (shiftX x₀ (C r))) := by
    intro r
    refine Filt.lift_C _ _ _ ?_
    intro i
    rw [shiftX_C, coeff_map]
    simpa using base_CC _
  rw [R.as_sum_range' (b + 1) (Nat.lt_succ_of_le hb), map_sum]
  refine Fl.sum _ _ fun w hw => ?_
  have hw' : (w : ℤ) ≤ b := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hw)
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, expandAt_C, expandAt_X]
  have hc : Fl.mem 0 h (C (shiftX x₀ (R.coeff w))) := by
    have hd : (R.coeff w).natDegree < h + 1 :=
      Nat.lt_succ_of_le ((natDegree_coeff_le_degZ R w).trans hh)
    rw [(R.coeff w).as_sum_range' (h + 1) hd, map_sum, map_sum]
    refine Fl.sum _ _ fun k hk => ?_
    have hk' : (k : ℤ) ≤ h := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, shiftX_X, map_mul, map_pow]
    exact Fl.mono (Fl.mul (hC _) (Fl.pow hZ k)) (by simp) (by simpa using hk')
  exact Fl.mono (Fl.mul hc (Fl.pow hW w)) (by simpa using hw') (by simp)

theorem coeff_zero_eval_map_shiftX {F : Type*} [Field F] (x₀ : F) (Q : F[X][X][X]) :
    ((Q.map (shiftX x₀)).eval (C X)).coeff 0 = atX x₀ Q := by
  have key : (constantCoeff : F[X][X][X] →+* F[X][X]).comp
      ((evalRingHom (R := F[X][X][X]) (C X : F[X][X][X])).comp (mapRingHom (shiftX x₀)))
      = mapRingHom (mapRingHom (evalRingHom x₀)) := by
    refine ringHom_ext' (ringHom_ext' (ringHom_ext' ?_ ?_) ?_) ?_
    · ext a; simp [shiftX_C]
    · simp [shiftX_C]
    · simp [shiftX_X]
    · simp
  have := congrArg (fun φ => φ Q) key
  simpa [atX] using this

theorem expandAt_coeff_one {F : Type*} [Field F] (x₀ : F) (R : F[X][X][X]) :
    ((expandAt x₀ R).coeff 1).coeff 0 = atX x₀ (derivative R) := by
  have : expandAt x₀ R = taylor (C X) (R.map (shiftX x₀)) := by
    simp [expandAt, taylor_apply]
  rw [this, taylor_coeff_one, derivative_map, coeff_zero_eval_map_shiftX]

theorem eval_expandAt {F : Type*} [Field F] (x₀ z : F) (P : F[X]) (R : F[X][X][X]) :
    ((expandAt x₀ R).map (mapRingHom (evalEvalRingHom z (P.eval x₀)))).eval
        (P.comp (X + C x₀) - C (P.eval x₀))
      = (evalEval (C z) P R).comp (X + C x₀) := by
  have key : (evalRingHom (P.comp (X + C x₀) - C (P.eval x₀))).comp
      ((mapRingHom (mapRingHom (evalEvalRingHom z (P.eval x₀)))).comp (expandAt x₀))
      = (compRingHom (X + C x₀)).comp (evalEvalRingHom (C z) P) := by
    refine ringHom_ext' (ringHom_ext' (ringHom_ext' ?_ ?_) ?_) ?_
    · ext a; simp [expandAt_C, shiftX_C]
    · simp [expandAt_C, shiftX_C]
    · simp [expandAt_C, shiftX_X]
    · simp [expandAt_X]
  have := congrArg (fun φ => φ R) key
  simpa using this

noncomputable def henselPsi {S : Type*} [CommRing S] (c : ℕ → ℕ → S) (b N : ℕ) (V : S[X]) : S[X] :=
  -∑ j ∈ Finset.range (b + 1), ∑ a ∈ Finset.range N, C (c a j) * X ^ a * V ^ j

noncomputable def iter {S : Type*} [CommRing S] (c : ℕ → ℕ → S) (b N : ℕ) : ℕ → S[X]
  | 0 => 0
  | k + 1 => henselPsi c b N (iter c b N k)

theorem map_iter {S S' : Type*} [CommRing S] [CommRing S'] (φ : S →+* S') (c : ℕ → ℕ → S)
    (b N k : ℕ) : (iter c b N k).map φ = iter (fun a j => φ (c a j)) b N k := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    simp only [iter, henselPsi, Polynomial.map_neg, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_pow, map_C, map_X, ih]

def cf {S : Type*} [CommRing S] (r : ℕ → ℕ → S) (e : S) (a j : ℕ) : S :=
  if 2 ≤ 2 * a + j then r a j * e ^ (2 * a + j - 2) else 0

theorem map_cf {S S' : Type*} [CommRing S] [CommRing S'] (φ : S →+* S') (r : ℕ → ℕ → S) (e : S)
    (a j : ℕ) : φ (cf r e a j) = cf (fun a j => φ (r a j)) (φ e) a j := by
  unfold cf; split_ifs <;> simp

theorem iter_mem {S : Type*} [CommRing S] (Fl : Filt S) (r : ℕ → ℕ → S) (e : S) (b N : ℕ) (h : ℤ)
    (hr : ∀ a j : ℕ, Fl.mem (b - j) h (r a j)) (he : Fl.mem (b - 1) h e) (k : ℕ) :
    (Fl.lift (2 * (b - 1)) (2 * h)).mem (2 - b) (-h) (iter (cf r e) b N k) := by
  induction k with
  | zero => exact Filt.zero _ _ _
  | succ k ih =>
    set G := Fl.lift (2 * (b - 1)) (2 * h) with hG
    refine G.neg (G.sum _ _ fun j _ => G.sum _ _ fun a _ => ?_)
    unfold cf
    split_ifs with hc
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hc
      have hn' : 2 * a + j - 2 = n := by omega
      have hn'' : (n : ℤ) = 2 * a + j - 2 := by omega
      rw [hn']
      have h1 := Filt.lift_C Fl (2 * (b - 1)) (2 * h) (Fl.mul (hr a j) (Fl.pow he n))
      have h2 := G.pow (Filt.lift_X Fl (2 * (b - 1)) (2 * h)) a
      have h3 := G.pow ih j
      exact G.cast (G.mul (G.mul h1 h2) h3) (by rw [hn'']; ring) (by rw [hn'']; ring)
    · simpa using G.zero _ _

theorem henselPsi_contract {S : Type*} [CommRing S] (c : ℕ → ℕ → S) (b N : ℕ)
    (h1 : c 0 1 = 0) (U V : S[X]) (hU : X ∣ U) (hV : X ∣ V) (k : ℕ)
    (hk : X ^ k ∣ U - V) : X ^ (k + 1) ∣ henselPsi c b N U - henselPsi c b N V := by
  have : henselPsi c b N U - henselPsi c b N V
      = -∑ j ∈ Finset.range (b + 1), ∑ a ∈ Finset.range N, C (c a j) * X ^ a * (U ^ j - V ^ j) := by
    simp only [henselPsi, mul_sub, Finset.sum_sub_distrib]; ring
  rw [this, dvd_neg]
  refine Finset.dvd_sum fun j _ => Finset.dvd_sum fun a _ => ?_
  rcases a with _ | a
  · rcases j with _ | _ | j
    · simp
    · simp [h1]
    · refine Dvd.dvd.mul_left ?_ _
      rw [← Commute.mul_geom_sum₂ (Commute.all U V), pow_succ]
      refine mul_dvd_mul hk (Finset.dvd_sum fun i _ => ?_)
      rcases i with _ | i
      · exact Dvd.dvd.mul_left (dvd_pow hV (by omega)) _
      · exact Dvd.dvd.mul_right (dvd_pow hU (by omega)) _
  · rw [mul_assoc]
    refine Dvd.dvd.mul_left ?_ _
    rw [pow_succ', pow_succ', mul_assoc]
    exact mul_dvd_mul_left _ (Dvd.dvd.mul_left (hk.trans (sub_dvd_pow_sub_pow U V j)) _)

theorem iter_approx {S : Type*} [CommRing S] (c : ℕ → ℕ → S) (b N : ℕ)
    (h1 : c 0 1 = 0) (U : S[X]) (hU : X ∣ U) (hfix : U = henselPsi c b N U) (k : ℕ) :
    X ^ (k + 1) ∣ U - iter c b N k := by
  induction k with
  | zero => simpa [iter] using hU
  | succ k ih =>
    have hV : X ∣ iter c b N k := by
      have h2 : X ∣ U - iter c b N k := (dvd_pow_self X (Nat.succ_ne_zero k)).trans ih
      have := dvd_sub hU h2
      simpa using this
    have := henselPsi_contract c b N h1 U _ hU hV (k + 1) ih
    rw [← hfix] at this
    exact this

theorem rescale_fixed {F : Type*} [Field F] (r : ℕ → ℕ → F) (b N : ℕ) (hb : 1 ≤ b) (hN : 1 ≤ N)
    (e : F) (he : e ≠ 0) (h01 : r 0 1 = e) (U : F[X]) (hU : U.coeff 0 = 0)
    (hsum : ∑ j ∈ Finset.range (b + 1), ∑ a ∈ Finset.range N, C (r a j) * X ^ a * U ^ j = 0) :
    C e⁻¹ * U.comp (C (e ^ 2) * X) = henselPsi (cf r e) b N (C e⁻¹ * U.comp (C (e ^ 2) * X)) := by
  set V := C e⁻¹ * U.comp (C (e ^ 2) * X) with hV
  have hUV : U.comp (C (e ^ 2) * X) = C e * V := by
    rw [hV, ← mul_assoc, ← C_mul, mul_inv_cancel₀ he, C_1, one_mul]
  have h00 : r 0 0 = 0 := by
    have h := congrArg (eval 0) hsum
    have hU' : U.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hU]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, hU', eval_zero] at h
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0] at h
    · simpa using h
    · intro a _ ha; simp [ha]
    · intro h'; exact absurd (Finset.mem_range.2 (by omega)) h'
    · intro j _ hj; simp [hj]
    · intro h'; exact absurd (Finset.mem_range.2 (by omega)) h'
  have hs := congrArg (compRingHom (C (e ^ 2) * X)) hsum
  simp only [map_sum, map_mul, map_pow, map_zero, coe_compRingHom_apply, C_comp, X_comp] at hs
  have hterm : ∀ a j : ℕ, C (r a j) * (C e ^ 2 * X) ^ a * (C e * V) ^ j
      = C e ^ 2 * (C (cf r e a j) * X ^ a * V ^ j)
        + (if j = 1 then (if a = 0 then C e ^ 2 * V else 0) else 0) := by
    intro a j
    unfold cf
    by_cases hc : 2 ≤ 2 * a + j
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hc
      have hn' : 2 * a + j - 2 = n := by omega
      have hz : (if j = 1 then (if a = 0 then C e ^ 2 * V else 0) else 0) = (0 : F[X]) := by
        split_ifs with h1 h2
        · omega
        · rfl
        · rfl
      rw [if_pos hc, hn', hz, add_zero, C_mul, C_pow]
      have : (C e : F[X]) ^ (2 * a + j) = C e ^ 2 * C e ^ n := by rw [hn, pow_add]
      calc C (r a j) * (C e ^ 2 * X) ^ a * (C e * V) ^ j
          = C e ^ (2 * a + j) * (C (r a j) * X ^ a * V ^ j) := by
            rw [mul_pow, mul_pow, ← pow_mul, pow_add]; ring
        _ = _ := by rw [this]; ring
    · have ha : a = 0 := by omega
      have hj : j = 0 ∨ j = 1 := by omega
      subst ha
      rcases hj with rfl | rfl
      · simp [h00]
      · simp [h01]; ring
  have hUV' : U.comp (C e ^ 2 * X) = C e * V := by rw [← hUV, C_pow]
  simp only [hUV', hterm, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hone : ∑ j ∈ Finset.range (b + 1), ∑ a ∈ Finset.range N,
      (if j = 1 then (if a = 0 then C e ^ 2 * V else 0) else 0) = C e ^ 2 * V := by
    rw [Finset.sum_eq_single 1, Finset.sum_eq_single 0]
    · simp
    · intro a _ ha; simp [ha]
    · intro h'; exact absurd (Finset.mem_range.2 (by omega)) h'
    · intro j _ hj; simp [hj]
    · intro h'; exact absurd (Finset.mem_range.2 (by omega)) h'
  rw [hone, ← mul_add] at hs
  have hne : (C e : F[X]) ^ 2 ≠ 0 := pow_ne_zero _ (C_ne_zero.2 he)
  have := (mul_eq_zero.1 hs).resolve_left hne
  unfold henselPsi
  linear_combination this

theorem hensel {F : Type*} [Field F] (R : F[X][X][X]) (x₀ : F) (b h D' : ℕ)
    (hb1 : 1 ≤ b) (hD : 1 ≤ D') (hb : R.natDegree ≤ b) (hh : degZ R ≤ h) (x : F) :
    ∃ Γ : F[X][X], Γ.natDegree ≤ 1 + (2 * D' - 1) * (b - 1) ∧ degZ Γ ≤ (2 * D' - 1) * h ∧
      ∀ (z : F) (P : F[X]), P.natDegree ≤ D' → evalEval (C z) P R = 0 →
        evalEval z (P.eval x₀) (atX x₀ (derivative R)) ≠ 0 →
        evalEval z (P.eval x₀) Γ
          = evalEval z (P.eval x₀) (atX x₀ (derivative R)) ^ (2 * D' - 1) * P.eval x := by
  set E := expandAt x₀ R with hE
  set ξ := atX x₀ (derivative R) with hξ
  set r : ℕ → ℕ → F[X][X] := fun a j => (E.coeff j).coeff a with hr
  set N := (Finset.range (b + 1)).sup (fun j => (E.coeff j).natDegree) + 1 with hN
  have hmem := expandAt_mem x₀ R b h hb hh
  have hrmem : ∀ a j : ℕ, (baseFilt F).mem ((b : ℤ) - j) h (r a j) := fun a j =>
    (baseFilt F).cast (hmem j a) (by ring) (by ring)
  have hr01 : r 0 1 = ξ := expandAt_coeff_one x₀ R
  have hξmem : (baseFilt F).mem ((b : ℤ) - 1) h ξ := by
    rw [← hr01]; simpa using hrmem 0 1
  set V := iter (cf r ξ) b N D' with hV
  have hVmem := iter_mem (baseFilt F) r ξ b N h hrmem hξmem D'
  refine ⟨ξ ^ (2 * D' - 1) * X
      + ∑ i ∈ Finset.range D', V.coeff (i + 1) * ξ ^ (2 * (D' - (i + 1))) * C (C ((x - x₀) ^ (i + 1))),
    ?_⟩
  have hc1 : ((2 * D' - 1 : ℕ) : ℤ) = 2 * D' - 1 := by omega
  have hc2 : ((b - 1 : ℕ) : ℤ) = b - 1 := by omega
  have hΓ : (baseFilt F).mem ((1 + (2 * D' - 1) * (b - 1) : ℕ) : ℤ) (((2 * D' - 1) * h : ℕ) : ℤ)
      (ξ ^ (2 * D' - 1) * X + ∑ i ∈ Finset.range D',
        V.coeff (i + 1) * ξ ^ (2 * (D' - (i + 1))) * C (C ((x - x₀) ^ (i + 1)))) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hc1, hc2]
    refine (baseFilt F).add ?_ ((baseFilt F).sum _ _ fun i hi => ?_)
    · exact (baseFilt F).cast ((baseFilt F).mul ((baseFilt F).pow hξmem _) base_W)
        (by rw [hc1]; push_cast; ring) (by rw [hc1]; ring)
    · have hi' := Finset.mem_range.1 hi
      have hc3 : ((2 * (D' - (i + 1)) : ℕ) : ℤ) = 2 * (D' - (i + 1)) := by omega
      exact (baseFilt F).cast
        ((baseFilt F).mul ((baseFilt F).mul (hVmem (i + 1)) ((baseFilt F).pow hξmem _)) (base_CC _))
        (by rw [hc3]; push_cast; ring) (by rw [hc3]; push_cast; ring)
  refine ⟨(base_le hΓ).1, (base_le hΓ).2, fun z P hP hroot hne => ?_⟩
  set w := P.eval x₀ with hw
  set ev : F[X][X] →+* F := evalEvalRingHom z w with hev
  have hevc : ∀ f, evalEval z w f = ev f := fun f => rfl
  set e := ev ξ with he
  have hne' : e ≠ 0 := hne
  set U : F[X] := P.comp (X + C x₀) - C w with hU
  have hU0 : U.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, hU]; simp [eval_comp, hw]
  have hEdeg : E.natDegree ≤ b := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    ext1 a
    rcases hrmem a j with h0 | h0
    · simpa [hr] using h0
    · exfalso
      have : (0 : ℤ) ≤ ((r a j).natDegree : ℤ) := Int.natCast_nonneg _
      have : (b : ℤ) < j := by exact_mod_cast hj
      linarith [h0.1]
  have hsum : ∑ j ∈ Finset.range (b + 1), ∑ a ∈ Finset.range N,
      C (ev (r a j)) * X ^ a * U ^ j = 0 := by
    have h1 := eval_expandAt x₀ z P R
    rw [hroot, zero_comp, eval_eq_sum_range' (n := b + 1)
      (Nat.lt_succ_of_le (natDegree_map_le.trans hEdeg))] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_mul, coeff_map]
    congr 1
    have hd : (mapRingHom ev (E.coeff j)).natDegree < N := by
      refine Nat.lt_succ_of_le (natDegree_map_le.trans ?_)
      exact Finset.le_sup (f := fun j => (E.coeff j).natDegree) hj
    rw [(mapRingHom ev (E.coeff j)).as_sum_range' N hd]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [C_mul_X_pow_eq_monomial, coe_mapRingHom, coeff_map]
  have hfix := rescale_fixed (fun a j => ev (r a j)) b N hb1 (by omega) e hne'
    (by simp only [hr01, he]) U hU0 hsum
  set V' := C e⁻¹ * U.comp (C (e ^ 2) * X) with hV'
  have hV'c : ∀ i, V'.coeff i = e⁻¹ * (U.coeff i * (e ^ 2) ^ i) := fun i => by
    rw [hV', coeff_C_mul, comp_C_mul_X_coeff]
  have hXV : X ∣ V' := by rw [X_dvd_iff, hV'c, hU0]; simp
  have happ := iter_approx (cf (fun a j => ev (r a j)) e) b N (by simp [cf])
    V' hXV hfix D'
  have hmap : V.map ev = iter (cf (fun a j => ev (r a j)) e) b N D' := by
    rw [hV, map_iter]
    congr 1
    funext a j
    exact map_cf ev r ξ a j
  rw [← hmap, X_pow_dvd_iff] at happ
  have hβ : ∀ i < D', ev (V.coeff (i + 1)) * e ^ (2 * (D' - (i + 1)))
      = e ^ (2 * D' - 1) * (taylor x₀ P).coeff (i + 1) := by
    intro i hi
    have h1 := happ (i + 1) (by omega)
    rw [coeff_sub, coeff_map, sub_eq_zero, hV'c] at h1
    have h2 : U.coeff (i + 1) = (taylor x₀ P).coeff (i + 1) := by
      rw [hU, coeff_sub, coeff_C_succ, sub_zero, taylor_apply]
    rw [← h1, h2]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hi
    have e1 : i + n + 1 - (i + 1) = n := by omega
    have e2 : 2 * (i + n + 1) - 1 = 2 * i + 2 * n + 1 := by omega
    rw [e1, e2]
    field_simp
    ring
  have hP' : P.eval x = w + ∑ i ∈ Finset.range D', (taylor x₀ P).coeff (i + 1) * (x - x₀) ^ (i + 1) := by
    rw [← taylor_eval_sub x₀ P x, eval_eq_sum_range' (n := D' + 1)
      (Nat.lt_succ_of_le (by rw [natDegree_taylor]; exact hP)), Finset.sum_range_succ',
      taylor_coeff_zero, pow_zero, mul_one, add_comm]
  rw [hevc, hevc, hP', map_add, map_mul, map_pow, map_sum, mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    simp [hev]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_mul, map_pow, ← he, hβ i (Finset.mem_range.1 hi), mul_assoc]
    congr 2
    simp [hev]

end Aggregate.Circuit.ListBound
