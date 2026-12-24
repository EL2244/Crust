import Refine.Digest.Proof.Trapdoor
import Refine.Digest.Proof.Words
import Refine.Digest.Proof.Digits

/-! # The decoder on the code -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest Rust Result ControlFlow

/-- The value that the decoder reads: the digest with the middle remainder added, less a sum V. -/
def centredValue (d : digest.Digest) (V : Value) : Value :=
  ofWords (words d) + red (.of fun _ _ => _root_.Digest.middle ρ) - V

/-- The middle of digit i's range. -/
def halfOf (i : ℕ) : ℕ := (bound (.ofNat _ (i / 6)) (.ofNat _ i) + 1) / 2

theorem bound_mk (i : ℕ) (hi : i < 11) :
    bound ⟨i / 6, by omega⟩ ⟨i % 6, by omega⟩ = bound (.ofNat _ (i / 6)) (.ofNat _ i) := by
  have e : i / 6 % 2 = i / 6 := by omega
  simp only [Fin.ofNat, e]

@[step] theorem half_spec (i : Usize) (hi : i.val < 11) : trapdoor.half i ⦃ h =>
    h.val = (bound ⟨i.val / 6, by omega⟩ ⟨i.val % 6, by omega⟩ + 1) / 2 ⦄ := by
  have hb : ∀ h, (digits.BOUND.val[i.val]'h).val = bound ⟨i.val / 6, by omega⟩ ⟨i.val % 6, by omega⟩ := fun h => by
    rw [bound_mk _ hi, ← bound_eq _ hi, getElem!_pos digits.BOUND.val i.val h]
  have le : ∀ c g, bound c g ≤ 1654 := fun c g => by fin_cases c <;> fin_cases g <;> simp [bound]
  have le := le ⟨i.val / 6, by omega⟩ ⟨i.val % 6, by omega⟩
  unfold trapdoor.half
  step*

theorem middle_loop_spec (x : Array (Array U16 256#usize) 11#usize) :
    trapdoor.middle_loop ⟨0#usize, 11#usize⟩ x ⦃ r => ∀ i < 11, ∀ u < 256, (r.val[i]!.val[u]!).val = halfOf i ⦄ := by
  unfold trapdoor.middle_loop
  refine spec_mono (fill_loop _ (fun i v => ∀ u < 256, (v.val[u]!).val = halfOf i) 0#usize 11#usize x (by simp) (by simp)
    (fun i it it' y _ hi e _ _ => ?_) (fun it it' y e => ?_)) fun r h i hi u hu => (h.1 i (by simp) (by simpa using hi)) u hu
  · unfold trapdoor.middle_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < 11 := by simpa using hi
    step with half_spec as ⟨h, hh⟩
    step as ⟨a, ea⟩
    refine ⟨_, fun u hu => ?_, by rw [ea]⟩
    rw [Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hu), List.getElem_replicate, hh, bound_mk _ hi']
    rfl
  · unfold trapdoor.middle_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl

@[step] theorem middle_spec : trapdoor.middle ⦃ x => digits x = .of fun c g => _root_.Digest.middle (bound c g) ⦄ := by
  unfold trapdoor.middle
  refine spec_mono (middle_loop_spec _) fun r h => Matrix.ext fun c g => _root_.Digest.Poly.ext fun u => ?_
  simp only [digits, _root_.Digest.middle, Matrix.of_apply, Poly.of_apply]
  split_ifs with hc
  · rw [h _ hc _ u.isLt, halfOf]
    have hb : bound (.ofNat _ ((6 * c.val + g.val) / 6)) (.ofNat _ (6 * c.val + g.val)) = bound c g := by
      congr 1 <;> (ext; simp; try omega)
    rw [hb]
  · have : c = 1 ∧ g = 5 := by omega
    obtain ⟨rfl, rfl⟩ := this
    rfl

theorem remainder_val : digest.REMAINDER.val = ρ := by
  unfold digest.REMAINDER; rfl

@[step] theorem centred_spec (d : digest.Digest) (centre : digest.Sum) (V : Value) (e : Usize) (t : Row) (g : Fin 6)
    (hc : HoldsSum centre V) (he : e.val = entry t g) (hu : Used t g) :
    trapdoor.centred d centre e ⦃ f => IsTransform f (centredValue d V t g) ⦄ := by
  unfold trapdoor.centred trapdoor.centred_loop
  have hP := P_val
  have hr := remainder_val
  apply spec_bind (entry_loop _ _ (fun j => if h : j < 256 then ofWords (words d) t g ⟨j, h⟩ + (((ρ + 1) / 2 : ℕ) : ZMod P)
    else 0) (fun i it it' x hi hn _ => ?_) (fun it it' x hn => ?_))
  · rintro f1 ⟨f10, f11⟩
    step as ⟨f2, hf2⟩
    have he' : e.val < 107 := by
      rw [he]
      rcases t with t | t
      · simp only [entry, Sum.elim_inl]; omega
      · have h2 : t.val ≠ 1 ∨ g.val ≠ 5 := by
          by_contra hh; push Not at hh
          have ht : t = 1 := Fin.ext hh.1
          have hg : g = 5 := Fin.ext hh.2
          exact hu ⟨by rw [ht], hg⟩
        simp only [entry, Sum.elim_inr]; omega
    step with read_spec as ⟨a, ea⟩
    have ha : IsTransform a (V t g) := by rw [ea, he]; exact hc t g hu
    step as ⟨r, r0, r1⟩
    have hpoly : poly f1 = ofWords (words d) t g + red (.of fun _ _ => _root_.Digest.middle ρ) t g := by
      refine _root_.Digest.Poly.ext fun u => ?_
      rw [poly_apply, f11 u u.isLt, dif_pos u.isLt]
      simp [red, _root_.Digest.middle, ρ]
    have := IsTransform.sub hf2 ha r0 r1
    rw [centredValue, Matrix.sub_apply, Matrix.add_apply, ← hpoly]; exact this
  · unfold trapdoor.centred_loop.body
    simp only [hn, bind_tc_ok]
    step with value_spec d t g e i hu he hi as ⟨v, v0, v1⟩
    step as ⟨q, hq⟩
    have hq' : q.val = (ρ + 1) / 2 := by rw [hq, hr]; rfl
    have hq2 : q.val < P := by rw [hq', hP]; norm_num [ρ]
    step as ⟨s, s0, s1⟩
    step as ⟨w, ew⟩
    refine ⟨s, s0, ?_, by rw [ew]⟩
    rw [s1, v1, hq', dif_pos hi]
  · unfold trapdoor.centred_loop.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 rfl

/-- Term t of row r of K times column g of the upper part of C, as a function of a natural number. -/
def maskTerm (K : Trapdoor) (C : Value) (r : Fin 2) (g : Fin 6) (t : ℕ) : RP :=
  if h : t < 16 then red K r ⟨t, h⟩ * C (.inl ⟨t, h⟩) g else 0

theorem mask_sum (K : Trapdoor) (C : Value) (r : Fin 2) (g : Fin 6) :
    ∑ t ∈ range 16, maskTerm K C r g t = (red K * C.toRows₁) r g := by
  rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun t _ => by simp [maskTerm, t.isLt]

theorem phase_loop_spec (k : trapdoor.Trapdoor) (K : Trapdoor) (d : digest.Digest) (centre : digest.Sum) (V : Value)
    (i : Usize) (hi : i.val < 11) (hk : HoldsTrapdoor k K) (hc : HoldsSum centre V) (s : Words256) (hs : IsTransform s 0) :
    trapdoor.Trapdoor.phase_loop ⟨0#usize, 16#usize⟩ k d centre i s ⦃ f =>
      IsTransform f ((red K * (centredValue d V).toRows₁) ⟨i.val / 6, by omega⟩ ⟨i.val % 6, by omega⟩) ⦄ := by
  unfold trapdoor.Trapdoor.phase_loop
  have hP := P_val
  refine spec_mono (index_loop _ (fun t f => IsTransform f (∑ t' ∈ range t,
      maskTerm K (centredValue d V) ⟨i.val / 6, by omega⟩ ⟨i.val % 6, by omega⟩ t'))
      (fun f => IsTransform f (∑ t' ∈ range 16,
      maskTerm K (centredValue d V) ⟨i.val / 6, by omega⟩ ⟨i.val % 6, by omega⟩ t')) _ _ s (by simp) (by simpa using hs)
    (fun t it it' f ht hn hf => ?_) (fun it it' f hn hf => ?_)) fun r h => ?_
  · have ht' : t.val < 16 := by simpa using ht
    unfold trapdoor.Trapdoor.phase_loop.body
    simp only [hn, bind_tc_ok]
    step as ⟨i1, i1p⟩
    step as ⟨i2, i2p⟩
    step as ⟨i3, i3p⟩
    step with centred_spec d centre V i3 (.inl ⟨t.val, ht'⟩) ⟨i.val % 6, by omega⟩ hc
      (by simp only [entry, Sum.elim_inl]; omega) (by simp [Used]) as ⟨upper, hup⟩
    step as ⟨i4, i4p⟩
    step as ⟨i5, i5p⟩
    step as ⟨i6, i6p⟩
    step with read_spec as ⟨a, ea⟩
    have ha : IsTransform a (red K ⟨i.val / 6, by omega⟩ ⟨t.val, ht'⟩) := by
      rw [ea, show i6.val = 16 * (i.val / 6) + t.val by omega]; exact hk ⟨i.val / 6, by omega⟩ ⟨t.val, ht'⟩
    step with add_product_spec f a upper _ _ _ hf ha hup as ⟨mask1, hmask⟩
    refine ⟨_, rfl, ?_⟩
    rw [sum_range_succ, maskTerm, dif_pos ht']; exact hmask
  · unfold trapdoor.Trapdoor.phase_loop.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hf⟩
  · rw [← mask_sum]; simpa using h

@[step] theorem phase_spec (k : trapdoor.Trapdoor) (K : Trapdoor) (d : digest.Digest) (centre : digest.Sum) (V : Value)
    (i : Usize) (hi : i.val < 11) (hk : HoldsTrapdoor k K) (hc : HoldsSum centre V) :
    trapdoor.Trapdoor.phase k d centre i ⦃ f => Reduced f ∧ poly f =
      ((centredValue d V).toRows₂ - red K * (centredValue d V).toRows₁) ⟨i.val / 6, by omega⟩ ⟨i.val % 6, by omega⟩ ⦄ := by
  unfold trapdoor.Trapdoor.phase
  have hP := P_val
  step with phase_loop_spec k K d centre V i hi hk hc _ isTransform_zero as ⟨mask1, hmask⟩
  step as ⟨i1, i1p⟩
  have hu : Used (.inr ⟨i.val / 6, by omega⟩) ⟨i.val % 6, by omega⟩ := by
    rintro ⟨h1, h2⟩
    have a1 := congrArg Fin.val (Sum.inr_injective h1)
    have a2 := congrArg Fin.val h2
    simp only [Fin.val_one, Fin.isValue] at a1 a2
    omega
  step with centred_spec d centre V i1 (.inr ⟨i.val / 6, by omega⟩) ⟨i.val % 6, by omega⟩ hc
    (by simp only [entry, Sum.elim_inr]; omega) hu as ⟨f, hf⟩
  step with take_from_spec f mask1 hf.1 hmask.1 as ⟨f1, f10, f11⟩
  step with intt_spec f1 _ (IsTransform.sub hf hmask f10 f11) as ⟨r, r0, r1⟩
  exact ⟨r0, by rw [r1, Matrix.sub_apply]; rfl⟩

/-- The decoded digit i at place u, from the phase Φ. -/
def decodeAt (Φ : Matrix (Fin 2) (Fin 6) RP) (i u : ℕ) : ℕ :=
  if h : i < 11 ∧ u < 256 then
    ZMod.val (Φ ⟨i / 6, by omega⟩ ⟨i % 6, by omega⟩ ⟨u, h.2⟩ + ((Λ * halfOf i + Λ / 2 : ℕ) : ZMod P)) / Λ
  else 0

theorem halfOf_le (i : ℕ) (hi : i < 11) : halfOf i ≤ 827 := by
  unfold halfOf; interval_cases i <;> decide

theorem decode_inner_spec (x : Array (Array U16 256#usize) 11#usize) (i : Usize) (hi : i.val < 11) (phase : Words256)
    (Φ : Matrix (Fin 2) (Fin 6) RP) (hph : Reduced phase ∧ poly phase = Φ ⟨i.val / 6, by omega⟩ ⟨i.val % 6, by omega⟩)
    (offset : U64) (ho : offset.val = Λ * halfOf i.val + Λ / 2) :
    trapdoor.Trapdoor.decode_loop0_loop0 ⟨0#usize, 256#usize⟩ x i phase offset ⦃ r =>
      (∀ j, j ≠ i.val → r.val[j]! = x.val[j]!) ∧ ∀ u < 256, (r.val[i.val]!.val[u]!).val = decodeAt Φ i.val u ⦄ := by
  unfold trapdoor.Trapdoor.decode_loop0_loop0
  have hP := P_val
  have hL : Λ = 41813657675 := by norm_num [Λ, P]
  have hh := halfOf_le _ hi
  have hoP : offset.val < P := by rw [ho, hL, hP]; omega
  refine index_loop _ (fun u r => (∀ j, j ≠ i.val → r.val[j]! = x.val[j]!) ∧
      ∀ v < u, (r.val[i.val]!.val[v]!).val = decodeAt Φ i.val v) _ _ _ x (by simp) ⟨fun _ _ => rfl, by simp⟩
    (fun u it it' r hu hn hr => ?_) (fun it it' r hn hr => ?_)
  · have hu' : u.val < 256 := by simpa using hu
    unfold trapdoor.Trapdoor.decode_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    have hi' : i.val < (11#usize).val := by simpa using hi
    step with read_spec as ⟨p, ep⟩
    have hp : p.val < P := by rw [ep]; exact hph.1.at hu'
    have e1 : (p.val : ZMod P) = Φ ⟨i.val / 6, by omega⟩ ⟨i.val % 6, by omega⟩ ⟨u.val, hu'⟩ := by
      rw [ep, ← congrFun hph.2 ⟨u.val, hu'⟩]; rfl
    step with add_spec p offset hp hoP as ⟨s, s0, s1⟩
    step with lambda_spec as ⟨L, hLv⟩
    step as ⟨q, hq⟩
    have e2 : s.val = ZMod.val (Φ ⟨i.val / 6, by omega⟩ ⟨i.val % 6, by omega⟩ ⟨u.val, hu'⟩ +
        ((Λ * halfOf i.val + Λ / 2 : ℕ) : ZMod P)) := by
      rw [← e1, ← ho, ← s1, ZMod.val_natCast, Nat.mod_eq_of_lt s0]
    step*
    refine ⟨_, rfl, fun j hj => ?_, fun v hv => ?_⟩
    · rw [index_mut_back_post, set_get _ _ _ _ hi', if_neg hj]; exact hr.1 j hj
    · have hu2 : u.val < (256#usize).val := by simpa using hu'
      rw [index_mut_back_post, set_get _ _ _ _ hi', if_pos rfl, a1_post, set_get _ _ _ _ hu2]
      split_ifs with hvu
      · have hq16 : q.val < 2 ^ UScalarTy.U16.numBits := by
          simp only [UScalarTy.U16_numBits_eq]; rw [hq, hLv, hL]; omega
        rw [hvu, i5_post, UScalar.cast_val_eq, Nat.mod_eq_of_lt hq16, hq, hLv, e2, decodeAt, dif_pos ⟨hi, hu'⟩]
      · rw [a_post.trans (at_eq rfl)]; exact hr.2 v (by omega)
  · unfold trapdoor.Trapdoor.decode_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr.1, fun v hv => hr.2 v (by simpa using hv)⟩

/-- The phase that the decoder reads from the centred value C. -/
abbrev phaseOf (K : Trapdoor) (C : Value) : Matrix (Fin 2) (Fin 6) RP := C.toRows₂ - red K * C.toRows₁

theorem decode_outer_spec (k : trapdoor.Trapdoor) (K : Trapdoor) (d : digest.Digest) (centre : digest.Sum) (V : Value)
    (hk : HoldsTrapdoor k K) (hc : HoldsSum centre V) (x : Array (Array U16 256#usize) 11#usize) :
    trapdoor.Trapdoor.decode_loop0 ⟨0#usize, 11#usize⟩ k d centre x ⦃ r => ∀ i < 11, ∀ u < 256,
      (r.val[i]!.val[u]!).val = decodeAt (phaseOf K (centredValue d V)) i u ⦄ := by
  unfold trapdoor.Trapdoor.decode_loop0
  have hP := P_val
  have hL : Λ = 41813657675 := by norm_num [Λ, P]
  refine index_loop _ (fun i r => ∀ j < i, ∀ u < 256, (r.val[j]!.val[u]!).val = decodeAt (phaseOf K (centredValue d V)) j u)
    _ _ _ x (by simp) (by simp) (fun i it it' r hi hn hr => ?_) (fun it it' r hn hr => ?_)
  · have hi' : i.val < 11 := by simpa using hi
    have hh8 := halfOf_le _ hi'
    unfold trapdoor.Trapdoor.decode_loop0.body
    simp only [hn, bind_tc_ok]
    step with phase_spec k K d centre V i hi' hk hc as ⟨ph, hph0, hph1⟩
    step with half_spec i hi' as ⟨h, hh⟩
    rw [bound_mk _ hi', ← halfOf] at hh
    step as ⟨h64, eh64⟩
    have eh : h64.val = halfOf i.val := by
      rw [eh64, UScalar.cast_val_eq, hh, Nat.mod_eq_of_lt (by simp; omega)]
    step with lambda_spec as ⟨L1, hL1⟩
    step as ⟨m, hm⟩
    step with lambda_spec as ⟨L2, hL2⟩
    step as ⟨hl, ehl⟩
    step as ⟨off, eoff⟩
    have ho : off.val = Λ * halfOf i.val + Λ / 2 := by rw [eoff, hm, ehl, hL1, hL2, eh]
    step with decode_inner_spec r i hi' ph _ ⟨hph0, hph1⟩ off ho as ⟨r', h1, h2⟩
    refine ⟨_, rfl, fun j hj u hu => ?_⟩
    rcases (by omega : j < i.val ∨ j = i.val) with hj' | rfl
    · rw [h1 j (by omega)]; exact hr j hj' u hu
    · exact h2 u hu
  · unfold trapdoor.Trapdoor.decode_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩

theorem decodeAt_cg (Φ : Matrix (Fin 2) (Fin 6) RP) (c : Fin 2) (g : Fin 6) (u : Fin 256) (h : 6 * c.val + g.val < 11) :
    decodeAt Φ (6 * c.val + g.val) u.val =
      ZMod.val (Φ c g u + ((Λ * ((bound c g + 1) / 2) + Λ / 2 : ℕ) : ZMod P)) / Λ := by
  have e1 : (⟨(6 * c.val + g.val) / 6, by omega⟩ : Fin 2) = c := Fin.ext (by simp only; omega)
  have e2 : (⟨(6 * c.val + g.val) % 6, by omega⟩ : Fin 6) = g := Fin.ext (by simp only; omega)
  have e3 : halfOf (6 * c.val + g.val) = (bound c g + 1) / 2 := by rw [halfOf, ← bound_mk _ h, e1, e2]
  rw [decodeAt, dif_pos ⟨h, u.isLt⟩, e3, e1, e2]

theorem bound_zero_iff (c : Fin 2) (g : Fin 6) : bound c g = 0 ↔ ¬ 6 * c.val + g.val < 11 := by
  fin_cases c <;> fin_cases g <;> decide

@[step] theorem decode_spec (k : trapdoor.Trapdoor) (K : Trapdoor) (m : matrix.KeyMatrix) (G : KeyMatrix) (d : digest.Digest)
    (hk : HoldsTrapdoor k K) (hm : HoldsMatrix m G) :
    trapdoor.Trapdoor.decode k m d ⦃ x => digits x = decode K G (ofWords (words d)) ⦄ := by
  unfold trapdoor.Trapdoor.decode
  step with zero_spec as ⟨c0, hc0⟩
  step with middle_spec as ⟨a, ha⟩
  step with add_sum_spec c0 0 m G a hc0 hm as ⟨c1, hc1⟩
  refine spec_mono (decode_outer_spec k K d c1 _ hk hc1 _) fun x hx => ?_
  have hC : centredValue d (0 + G * red (digits a)) = ofWords (words d) + red (.of fun _ _ => _root_.Digest.middle ρ) -
      G * red (.of fun c g => _root_.Digest.middle (bound c g)) := by rw [centredValue, ha, zero_add]
  rw [hC] at hx
  refine Matrix.ext fun c g => _root_.Digest.Poly.ext fun u => ?_
  by_cases h : 6 * c.val + g.val < 11
  · have hb : ¬ bound c g = 0 := fun e => (bound_zero_iff c g).1 e h
    simp only [digits, decode, Matrix.of_apply, if_pos h, if_neg hb]
    rw [_root_.Digest.Poly.of_apply, _root_.Digest.Poly.of_apply, hx _ h _ u.isLt, decodeAt_cg _ c g u h]
  · have hb : bound c g = 0 := (bound_zero_iff c g).2 h
    simp only [digits, decode, Matrix.of_apply, if_neg h, if_pos hb]

end Refine.Digest
