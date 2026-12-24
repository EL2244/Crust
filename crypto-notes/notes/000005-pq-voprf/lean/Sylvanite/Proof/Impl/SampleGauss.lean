import Sylvanite.Proof.Impl.SampleBase
import Sylvanite.Spec.Lemmas.Math.Sample.Bound
open Aeneas Aeneas.Std sylvanite_core Sylvanite.Spec.Sample Sylvanite.Sample

namespace Sylvanite.Impl.Sample

/-- The ladder that a slice of pairs holds. -/
abbrev ladderOf (s : Slice (I64 × I64)) : Ladder := s.val.map fun z => (z.1.val, z.2.val)

theorem bmod64 {x : ℤ} (h0 : 0 ≤ x) (h : x < 2 ^ 63) : x.bmod (2 ^ 64) = x :=
  Int.bmod_eq_of_le (by omega) (by omega)

theorem hcast64 {t : UScalarTy} (x : UScalar t) (h : x.val < 2 ^ 63) :
    (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]; exact bmod64 (by omega) (by omega)

theorem shl64 {a : ℤ} {k : ℕ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (hk : k ≤ 60) :
    (a <<< k).bmod I64.size = 2 ^ k * a ∧ (0 : ℤ) < 2 ^ k ∧ (2 : ℤ) ^ k ≤ 2 ^ 60 := by
  have h : (2 : ℤ) ^ k ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) hk
  have hp : (0 : ℤ) < 2 ^ k := by positivity
  refine ⟨?_, hp, h⟩
  have : I64.size = 2 ^ 64 := by simp [I64.size, I64.numBits]
  rw [this, Int.shiftLeft_eq, mul_comm]
  exact bmod64 (by positivity) (by nlinarith)

@[step] theorem coset_round_spec (kappa : U32) (c : U128) (x : I64) (w : U64)
    (h1 : 1 ≤ kappa.val) (h2 : kappa.val ≤ 60) (hx : |x.val| ≤ 2 ^ 61) :
    sample.coset_round kappa c x w ⦃ r => r.val = cosetRound kappa.val c.val x.val w.bv ⦄ := by
  unfold sample.coset_round
  have hc : c.val < 2 ^ 128 := by scalar_tac
  have hw : w.val < 2 ^ 64 := by scalar_tac
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have ht := top_lt hc h2
  have hk : 2 ^ kappa.val ≤ 2 ^ 60 := Nat.pow_le_pow_right (by norm_num) h2
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1, _⟩
  rw [hi, Nat.shiftRight_eq_div_pow] at hi1
  step as ⟨i2, hi2⟩
  have e2 : i2.val = (c.val / 2 ^ (128 - kappa.val) : ℕ) := by
    rw [hi2, hcast64 _ (by omega), hi1]
  step as ⟨i3, hi3, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hi3
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have e5 : i5.val = c.val / 2 ^ 127 := by
    rw [hi5, hi4, UScalar.cast_val_eq, hi3]; simp only [UScalarTy.numBits]; omega
  have e6 : i6.val = (c.val / 2 ^ 127 : ℕ) := by rw [hi6, hcast64 _ (by omega), e5]
  step as ⟨i7, hi7, _⟩
  obtain ⟨s1, s2, s3⟩ := shl64 (a := i6.val) (by omega) (by omega) h2
  rw [s1] at hi7
  have b7 : 0 ≤ i7.val ∧ i7.val ≤ 2 ^ 60 := by
    have : i6.val = 0 ∨ i6.val = 1 := by omega
    rcases this with h | h <;> rw [hi7, h] <;> omega
  have b2 : 0 ≤ i2.val ∧ i2.val ≤ 2 ^ 60 := by omega
  step as ⟨top, htop⟩
  step as ⟨i8, hi8, _⟩
  step as ⟨i9, hi9, _⟩
  rw [hi8, Nat.shiftRight_eq_div_pow] at hi9
  step as ⟨frac, hfrac⟩
  have ef : frac.val = c.val / 2 ^ (64 - kappa.val) % 2 ^ 64 := by
    rw [hfrac, UScalar.cast_val_eq, hi9]; rfl
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13, _⟩
  step as ⟨i14, hi14⟩
  step as ⟨i15, hi15⟩
  step as ⟨up, hup⟩
  have e10 : i10.val = w.val := by rw [hi10]; simp
  have e11 : i11.val = frac.val := by rw [hi11]; simp
  have hf : frac.val < 2 ^ 64 := by scalar_tac
  have e12 : i12.val = (i10.val + (2 ^ 128 - i11.val)) % 2 ^ 128 := by
    rw [hi12]; simp [U128.size, U128.numBits]
  rw [Nat.shiftRight_eq_div_pow] at hi13
  have e15 : i15.val = if w.val < frac.val then 1 else 0 := by
    rw [hi15, hi14, UScalar.cast_val_eq, hi13]; simp only [UScalarTy.numBits]
    split_ifs <;> omega
  have eup : up.val = if w.val < frac.val then 1 else 0 := by
    rw [hup, hcast64 _ (by rw [e15]; split_ifs <;> omega), e15]; split_ifs <;> rfl
  have bup : 0 ≤ up.val ∧ up.val ≤ 1 := by rw [eup]; split_ifs <;> omega
  step as ⟨i16, hi16⟩
  step as ⟨i17, hi17⟩
  step as ⟨i18, hi18, _⟩
  step as ⟨i19, hi19, _⟩
  obtain ⟨t1, t2, t3⟩ := shl64 (a := 1) (k := i18.val) (by omega) (by omega) (by omega)
  have e19 : i19.val = 2 ^ i18.val := by rw [hi19]; simpa using t1
  step as ⟨i20, hi20⟩
  step as ⟨r, hr, _⟩
  rw [hr, Int.shiftRight_eq_div_pow, hi20, hi17, hi16, htop, hi7, e2, e6, eup, e19, hi18, ef]
  simp [cosetRound]

@[step] theorem climb_spec (ladder : Slice (I64 × I64)) (base : Slice I32) (at' : Usize)
    (hl : (ladderOf ladder).ok = true) (hb : ∀ x ∈ base.val, |x.val| ≤ 255)
    (hat : at'.val + ladder.length + 1 ≤ base.length) :
    sample.climb ladder base at' ⦃ r =>
      r.val = climb (ladderOf ladder) ((base.val.map (·.val)).drop at'.val) ∧
      |r.val| ≤ (ladderOf ladder).bound ⦄ := by
  simp only [Ladder.ok, Bool.and_eq_true, decide_eq_true_eq] at hl
  have hp := pos_of_okFrom hl.1
  unfold sample.climb
  step as ⟨x0, hx0⟩
  step as ⟨y0, hy0⟩
  have e0 : y0.val = x0.val := by rw [hy0]; simp
  have hlt : at'.val < (base.val.map (·.val)).length := by simp; scalar_tac
  rw [List.drop_eq_getElem_cons hlt, climb]
  unfold sample.climb_loop
  apply loop.spec_decr_nat (fun (p : I64 × Usize) => ladder.length - p.2.val)
    (fun p => p.2.val ≤ ladder.length ∧ ∃ b, |p.1.val| ≤ b ∧
      ((ladderOf ladder).drop p.2.val).foldl (fun b z => z.1 * b + 255 * z.2) b =
        (ladderOf ladder).bound ∧
      (((ladderOf ladder).drop p.2.val).zip ((base.val.map (·.val)).drop (at'.val + 1 + p.2.val))).foldl
        (fun y s => s.1.1 * y + s.1.2 * s.2) p.1.val =
      ((ladderOf ladder).zip ((base.val.map (·.val)).drop (at'.val + 1))).foldl
        (fun y s => s.1.1 * y + s.1.2 * s.2) (base.val.map (·.val))[at'.val])
  · rintro ⟨y, j⟩ ⟨h1, b, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold sample.climb_loop.body
    dsimp only
    split
    · have hj : j.val < ladder.val.length := by scalar_tac
      have hj' : j.val < (ladderOf ladder).length := by simpa using hj
      have hx' : at'.val + 1 + j.val < (base.val.map (·.val)).length := by simp; scalar_tac
      have hx'' : at'.val + 1 + j.val < base.val.length := by simpa using hx'
      rw [List.drop_eq_getElem_cons hj'] at h3 h4
      rw [List.drop_eq_getElem_cons hx'] at h4
      simp only [List.foldl_cons, List.zip_cons_cons, List.getElem_map] at h3 h4
      obtain ⟨p1, p2⟩ := hp _ (List.getElem_mem hj')
      simp only [List.getElem_map] at p1 p2
      have b0 : 0 ≤ b := (abs_nonneg _).trans h2
      have hle := le_foldl_bound (l := (ladderOf ladder).drop (j.val + 1))
        (fun z hz => hp z (List.mem_of_mem_drop hz))
        (b := ladder.val[j.val].1.val * b + 255 * ladder.val[j.val].2.val) (by positivity)
      rw [h3] at hle
      have hx := hb _ (List.getElem_mem hx'')
      step as ⟨zz, hz⟩
      obtain ⟨z1, z2⟩ := zz
      rw [← hz] at h3 h4 p1 p2 hle
      dsimp only at h3 h4 p1 p2 hle
      have a1 : |z1.val * y.val| ≤ z1.val * b := by
        rw [abs_mul, abs_of_pos p1]; gcongr
      have a2 : |z2.val * base.val[at'.val + 1 + j.val].val| ≤ 255 * z2.val := by
        rw [abs_mul, abs_of_pos p2, mul_comm]; gcongr
      have a3 : 0 ≤ z1.val * b := by positivity
      obtain ⟨a11, a12⟩ := abs_le.1 a1
      obtain ⟨a21, a22⟩ := abs_le.1 a2
      have hB := hl.2
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have e5 : i5.val = base.val[at'.val + 1 + j.val].val := by
        rw [hi5]; simp [hi4, hi3, hi2]
      rw [← e5] at a21 a22 h4
      step as ⟨i6, hi6⟩
      step as ⟨y1, hy1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ⟨_, ?_, by rw [hj1]; exact h3, ?_⟩, by scalar_tac⟩
      · rw [abs_le]; omega
      · rw [hj1, hy1, hi1, hi6, ← add_assoc]; simpa using h4
    · have hj : j.val = (ladderOf ladder).length := by simp; scalar_tac
      simp only [WP.spec_ok]
      rw [hj, List.drop_length] at h3 h4
      exact ⟨h4, h3 ▸ h2⟩
  · refine ⟨by simp, 255, ?_, rfl, ?_⟩
    · rw [e0, hx0]; exact hb _ (List.getElem_mem _)
    · simp [e0, hx0]

@[step] theorem gauss_words_spec (ladder : Slice (I64 × I64)) (n : Usize)
    (hlen : ladder.length ≤ 2 ^ 17) (hn : n.val * (ladder.length + 1) ≤ 2 ^ 17) :
    sample.gauss_words ladder n ⦃ r => r.val = gaussWords (ladderOf ladder) n.val ⦄ := by
  unfold sample.gauss_words sample.POOL_WORDS
  step as ⟨i1, h1⟩
  have e1 : i1.val = ladder.length + 1 := by scalar_tac
  rw [← e1] at hn
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨r, h5⟩
  simp only [gaussWords, List.length_map]
  rw [h5, h4, h3, h2, e1]

@[step] theorem coset_words_spec (ladder : Slice (I64 × I64)) (n : Usize)
    (hlen : ladder.length ≤ 2 ^ 17) (hn : n.val * (ladder.length + 1) ≤ 2 ^ 17) :
    sample.coset_words ladder n ⦃ r => r.val = cosetWords (ladderOf ladder) n.val ⦄ := by
  unfold sample.coset_words
  have : n.val ≤ n.val * (ladder.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
  step as ⟨i, h⟩
  have : i.val ≤ 2 ^ 17 := by simp only [h, gaussWords, List.length_map]; scalar_tac
  step as ⟨r, h5⟩
  rw [h5, h, cosetWords]

theorem map_set_range {α : Type} (v : α → ℤ) (f : ℕ → ℤ) (out : List α) (i : ℕ) (x : α)
    (hi : i < out.length) (h : (out.take i).map v = (List.range i).map f) (hx : v x = f i) :
    ((out.set i x).take (i + 1)).map v = (List.range (i + 1)).map f := by
  rw [List.take_succ_eq_append_getElem (by simpa using hi), List.range_succ]
  simp [List.take_set_of_le, h, hx]

theorem gauss_loop_spec (ladder : Slice (I64 × I64)) (out : Slice I64) (n levels : Usize)
    (b : alloc.vec.Vec I32) (hl : (ladderOf ladder).ok = true) (hb : ∀ x ∈ b.val, |x.val| ≤ 255)
    (hn : n.val = out.length) (hlev : levels.val = ladder.length + 1)
    (hlen : n.val * levels.val ≤ b.length) :
    sample.gauss_loop ladder out n levels b 0#usize ⦃ r => r.length = out.length ∧
      r.val.map (·.val) = (List.range n.val).map
        (fun i => climb (ladderOf ladder) ((b.val.map (·.val)).drop (i * levels.val))) ∧
      ∀ x ∈ r.val, |x.val| ≤ (ladderOf ladder).bound ⦄ := by
  unfold sample.gauss_loop
  apply loop.spec_decr_nat (fun (p : Slice I64 × Usize) => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.length = out.length ∧
      (p.1.val.take p.2.val).map (·.val) = (List.range p.2.val).map
        (fun i => climb (ladderOf ladder) ((b.val.map (·.val)).drop (i * levels.val))) ∧
      ∀ x ∈ p.1.val.take p.2.val, |x.val| ≤ (ladderOf ladder).bound)
  · rintro ⟨o, i⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold sample.gauss_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      have hm : i.val * levels.val + levels.val ≤ n.val * levels.val := by nlinarith
      have hio : i.val < o.val.length := by scalar_tac
      dsimp only
      step as ⟨i1, hi1⟩
      have hd : (alloc.vec.Vec.deref b).val = b.val := by simp [alloc.vec.Vec.deref]
      have hat : i1.val + ladder.length + 1 ≤ (alloc.vec.Vec.deref b).length := by
        show _ ≤ (alloc.vec.Vec.deref b).val.length
        rw [hd]; show _ ≤ b.length; omega
      step with climb_spec ladder _ i1 hl (hd ▸ hb) hat as ⟨y, hy, hy'⟩
      step as ⟨o1, ho1⟩
      step as ⟨i3, hi3⟩
      subst ho1
      refine ⟨by omega, by simpa using h2, ?_, ?_, by omega⟩
      · rw [hi3, Slice.set_val_eq]; exact map_set_range _ _ _ _ _ hio h3 (by rw [hy, hi1, hd])
      · rw [hi3, Slice.set_val_eq, List.take_succ_eq_append_getElem (by simpa using hio),
          List.take_set_of_le le_rfl]
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h4 x hx
        · simp at hx; rw [hx]; exact hy'
    · have hi : i.val = o.val.length := by scalar_tac
      have hi' : i.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hi, List.take_length] at h4
      rw [← hi']
      conv at h3 => lhs; rw [hi, List.take_length]
      exact ⟨h2, h3, h4⟩
  · simp

@[step] theorem gauss_spec (ladder : Slice (I64 × I64)) (coins : Slice U64) (out : Slice I64)
    (hl : (ladderOf ladder).ok = true) (hlen : ladder.length ≤ 2 ^ 17)
    (hn : out.length * (ladder.length + 1) ≤ 2 ^ 17)
    (hc : gaussWords (ladderOf ladder) out.length ≤ coins.length) :
    sample.gauss ladder coins out ⦃ r => r.length = out.length ∧
      r.val.map (·.val) = gauss (ladderOf ladder) out.length (coins.val.map (·.bv)) ∧
      ∀ x ∈ r.val, |x.val| ≤ (ladderOf ladder).bound ⦄ := by
  unfold sample.gauss
  simp only [gaussWords, List.length_map] at hc
  dsimp only
  step as ⟨lev, h1⟩
  have e1 : lev.val = ladder.length + 1 := by scalar_tac
  rw [← e1] at hn
  step as ⟨i1, h2⟩
  have e2 : i1.val = out.length * lev.val := by rw [h2]; simp
  step as ⟨i2, h3⟩
  step as ⟨i3, h4⟩
  step as ⟨i4, h5⟩
  step as ⟨b, hb, hb'⟩
  have hc' : 32 + i3.val ≤ coins.length := by rw [h4, h3, e2, e1]; exact hc
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have hbl : b.slice.length = 2 * i3.val := by
    have : b.slice.length = b.length := rfl
    omega
  step with base_fill_spec coins _ i3.val hbl hc' as ⟨s, hs1, hs2, hs3⟩
  have hsl : (Slice.len out).val * lev.val ≤ (⟨s⟩ : alloc.vec.Vec I32).length := by
    show _ ≤ s.length; omega
  step with gauss_loop_spec ladder out _ lev ⟨s⟩ hl hs3 (by simp) e1 hsl as ⟨r, hr1, hr2, hr3⟩
  refine ⟨hr1, ?_, hr3⟩
  have hs2' : (⟨s⟩ : alloc.vec.Vec I32).val.map (·.val) = _ := hs2
  rw [hr2, hs2', h4, h3, e2, e1]
  simp [gauss, gaussWords]

theorem coset_loop_spec (kappa : U32) (c : Slice U128) (coins : Slice U64) (out : Slice I64)
    (n at' : Usize) (B : ℤ) (hB : B ≤ 2 ^ 61) (h1 : 1 ≤ kappa.val) (h2 : kappa.val ≤ 60)
    (hn : n.val = out.length) (hc : c.length = out.length) (hat : at'.val + n.val ≤ coins.length)
    (hb : ∀ x ∈ out.val, |x.val| ≤ B) :
    sample.coset_loop kappa c coins out n at' 0#usize ⦃ r => r.length = out.length ∧
      r.val.map (·.val) = (List.range n.val).map (fun i =>
        cosetRound kappa.val ((c.val.map (·.val)).getD i 0) ((out.val.map (·.val)).getD i 0)
          ((coins.val.map (·.bv)).getD (at'.val + i) 0)) ⦄ := by
  unfold sample.coset_loop
  apply loop.spec_decr_nat (fun (p : Slice I64 × Usize) => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.length = out.length ∧
      (p.1.val.take p.2.val).map (·.val) = (List.range p.2.val).map (fun i =>
        cosetRound kappa.val ((c.val.map (·.val)).getD i 0) ((out.val.map (·.val)).getD i 0)
          ((coins.val.map (·.bv)).getD (at'.val + i) 0)) ∧
      ∀ j, p.2.val ≤ j → p.1.val[j]? = out.val[j]?)
  · rintro ⟨o, i⟩ ⟨k1, k2, k3, k4⟩
    dsimp only at k1 k2 k3 k4 ⊢
    unfold sample.coset_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      have hio : i.val < o.val.length := by scalar_tac
      have hio' : i.val < out.val.length := by scalar_tac
      have hic : i.val < c.val.length := by scalar_tac
      have hiw : at'.val + i.val < coins.val.length := by scalar_tac
      have e := k4 i.val le_rfl
      rw [List.getElem?_eq_getElem hio, List.getElem?_eq_getElem hio', Option.some.injEq] at e
      step as ⟨ci, hci⟩
      step as ⟨x, hx⟩
      have bx : |x.val| ≤ 2 ^ 61 := by
        rw [hx, e]; exact (hb _ (List.getElem_mem _)).trans hB
      step as ⟨i3, hi3⟩
      step as ⟨w, hw⟩
      step as ⟨y, hy⟩
      step as ⟨o1, ho1⟩
      step as ⟨i6, hi6⟩
      subst ho1
      refine ⟨by omega, by simpa using k2, ?_, ?_, by omega⟩
      · rw [hi6, Slice.set_val_eq]
        refine map_set_range _ _ _ _ _ hio k3 ?_
        simp [hy, hci, hx, e, hw, hi3, hio', hic, hiw]
      · intro j hj
        rw [Slice.set_val_eq, List.getElem?_set_ne (by omega)]
        exact k4 j (by omega)
    · have hi : i.val = o.val.length := by scalar_tac
      have hi' : i.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [← hi']
      conv at k3 => lhs; rw [hi, List.take_length]
      exact ⟨k2, k3⟩
  · simp

@[step] theorem coset_spec (ladder : Slice (I64 × I64)) (kappa : U32) (c : Slice U128)
    (coins : Slice U64) (out : Slice I64)
    (hl : (ladderOf ladder).ok = true) (hlen : ladder.length ≤ 2 ^ 17)
    (h1 : 1 ≤ kappa.val) (h2 : kappa.val ≤ 60) (hcl : c.length = out.length)
    (hn : out.length * (ladder.length + 1) ≤ 2 ^ 17)
    (hc : cosetWords (ladderOf ladder) out.length ≤ coins.length) :
    sample.coset ladder kappa c coins out ⦃ r => r.length = out.length ∧
      r.val.map (·.val) =
        coset (ladderOf ladder) kappa.val (c.val.map (·.val)) (coins.val.map (·.bv)) ∧
      ∀ x ∈ r.val, |x.val| ≤ (ladderOf ladder).bound / 2 ^ kappa.val + 2 ⦄ := by
  unfold sample.coset
  rw [cosetWords] at hc
  have hB : (ladderOf ladder).bound ≤ 2 ^ 61 := by
    simp only [Ladder.ok, Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.2
  dsimp only
  step as ⟨a, ha⟩
  have ha' : a.val = gaussWords (ladderOf ladder) out.length := by simpa using ha
  step as ⟨o, ho1, ho2, ho3⟩
  step with coset_loop_spec (B := (ladderOf ladder).bound) as ⟨r, hr1, hr2⟩
  have hcl' : (c.val.map (·.val)).length = out.length := by simpa using hcl
  have hol : (Slice.len out).val = out.length := by simp
  refine ⟨by omega, ?_, fun x hx => ?_⟩
  · rw [hr2, coset, hcl', ho2, ha', hol]
  · have : x.val ∈ r.val.map (·.val) := List.mem_map_of_mem hx
    rw [hr2, List.mem_map] at this
    obtain ⟨i, hi, e⟩ := this
    rw [List.mem_range, hol] at hi
    have hic : i < c.val.length := by scalar_tac
    have hio : i < o.val.length := by scalar_tac
    rw [← e]
    refine cosetRound_abs _ ?_ h1 h2 ?_
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hic,
        Option.map_some, Option.getD_some]
      scalar_tac
    · simpa [hio] using ho3 _ (List.getElem_mem hio)

end Sylvanite.Impl.Sample
