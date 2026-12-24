import Refine.FrazilRobust.Proof.Draw.Same
/-! # The points of a response -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room)
open Refine.Mldsa (read)
open Rust.Scalar Refine.Frazil.Draw Refine.Frazil.Draw.Add
open Refine.SeedEngine.Proof.Roots (sget vget vget' vmut vmut' set_same set_other rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open Finset (range)
open Common (Vec)

/-- The sum of g over the places, with their signs. -/
def signedSum (l : List (Usize × Bool)) (g : ℕ → Fq) : Fq := (l.map fun x => if x.2 then -g x.1.val else g x.1.val).sum
theorem signedSum_push (l : List (Usize × Bool)) (x : Usize × Bool) (g : ℕ → Fq) :
    signedSum (l ++ [x]) g = signedSum l g + if x.2 then -g x.1.val else g x.1.val := by simp [signedSum]

theorem taps_spec (c : Slice I64) (hc : c.val.length = 256) (h : ∀ x ∈ ints c.val, |x| ≤ 1) : draw.taps c ⦃ l => l.val.length ≤ 256 ∧
    (∀ x ∈ l.val, x.1.val < 256) ∧ ∀ g, signedSum l.val g = ∑ b ∈ range 256, ((ints c.val)[b]! : ℤ) * g b ⦄ := by
  have big := usize_big
  unfold draw.taps draw.taps_loop
  refine index_loop _ (fun k (l : alloc.vec.Vec (Usize × Bool)) => l.val.length ≤ k ∧ (∀ x ∈ l.val, x.1.val < 256) ∧
    ∀ g, signedSum l.val g = ∑ b ∈ range k, ((ints c.val)[b]! : ℤ) * g b) _ _ _ _ (by simp) ⟨by simp, by simp, by simp [signedSum]⟩ ?_ ?_
  · rintro b it it' l hb nx ⟨h1, h2, h3⟩
    have hb : b.val < 256 := hb
    have e : (ints c.val)[b.val]! = (c.val[b.val]!).val := by
      rw [getElem!_pos _ _ (by simp; omega), getElem!_pos c.val _ (by omega)]; simp [ints]
    have one := abs_le.1 (h (ints c.val)[b.val]! (by rw [getElem!_pos _ _ (by simp; omega)]; exact List.getElem_mem _))
    simp only [draw.taps_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget c b (by omega), Finset.sum_range_succ, e] at one ⊢
    generalize c.val[b.val]! = y at *
    split <;> rename_i z
    · step as ⟨l', hl'⟩
      refine ⟨_, rfl, by simp [hl']; omega, by simpa [hl', or_imp, forall_and, hb] using h2, fun g => ?_⟩
      rw [hl', signedSum_push, h3]
      obtain u | u : y.val = -1 ∨ y.val = 1 := by scalar_tac
      all_goals simp [u, IScalar.lt_equiv]
    · refine (spec_ok _).2 ⟨_, rfl, by omega, h2, fun g => ?_⟩
      rw [h3, show y.val = 0 by scalar_tac]; simp
  · rintro it it' l nx h
    simp only [draw.taps_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-- The entry of a row that meets place b of the challenge in coefficient k, with its sign. -/
def met (row : ℕ → ℕ) (k b : ℕ) : Fq := if k < b then -(row ((256 + k - b) % 256) : Fq) else row ((256 + k - b) % 256)

theorem tapped_spec (s : U64) (row : Slice U32) (k : Usize) (l : Slice (Usize × Bool)) (hs : s.val < q) (hk : k.val < 256)
    (hr : row.val.length = 256 ∧ ∀ i < 256, nth row.val i < q) (hl : l.val.length ≤ 256 ∧ ∀ x ∈ l.val, x.1.val < 256) :
    draw.tapped s row k l ⦃ r => r.val < 2 ^ 52 ∧ (r.val : Fq) = s.val + signedSum l.val (met (nth row.val) k.val) ⦄ := by
  have big := usize_big
  have hq := Q_val
  unfold draw.tapped draw.tapped_loop
  refine index_loop _ (fun g (r : U64) => r.val ≤ (g + 1) * 8380417 ∧ (r.val : Fq) = s.val + signedSum (l.val.take g) (met (nth row.val) k.val))
    _ _ _ _ (by simp) ⟨by simpa using hs.le, by simp [signedSum]⟩ ?_ ?_
  · rintro b it it' r hb nx ⟨h1, h2⟩
    have hb : b.val < l.val.length := by simpa using hb
    have lt := hl.2 _ (List.getElem_mem hb)
    rw [List.take_add_one, List.getElem?_eq_getElem hb, Option.toList_some, signedSum_push]
    simp only [draw.tapped_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget l b hb, getElem!_pos l.val b.val hb]
    generalize l.val[b.val] = y at *
    obtain ⟨y, minus⟩ := y
    simp only [Std.uncurry_apply_pair] at lt ⊢
    step as ⟨i, hi⟩
    step as ⟨i2, h2'⟩
    step as ⟨i3, h3⟩
    have e3 : i3.val = (256 + k.val - y.val) % 256 := by omega
    have low := hr.2 i3.val (by omega)
    rw [sget row i3 (by omega), bind_tc_ok]
    rw [nth_eq] at low
    refine spec_bind (Pₘ := fun v : U32 => v.val ≤ 8380417 ∧ (v.val : Fq) = if minus then -met (nth row.val) k.val y.val else met (nth row.val) k.val y.val)
      ?_ fun v ⟨v1, v2⟩ => ?_
    · have neg : (core.num.U32.wrapping_sub mldsa.ring.Q row.val[i3.val]!).val = 8380417 - (row.val[i3.val]!).val := by
        rw [core.num.U32.wrapping_sub_val_eq, size_eq, hq]
        show (8380417 + (2 ^ 32 - _)) % 2 ^ 32 = _
        simp only [q] at low; omega
      have neg' : ((8380417 - (row.val[i3.val]!).val : ℕ) : Fq) = -((row.val[i3.val]!).val : Fq) := by
        rw [Nat.cast_sub low.le, show ((q : ℕ) : Fq) = 0 from ZMod.natCast_self _, zero_sub]
      rw [met, ← e3, nth_eq]
      generalize row.val[i3.val]! = x at *
      by_cases c : k.val < y.val <;> cases minus <;> simp [c, UScalar.lt_equiv, neg, neg'] <;> exact low.le
    simp only [lift, bind_tc_ok]
    have e := wadd64 r (UScalar.cast .U64 v) (by rw [U32.cast_U64_val_eq]; omega)
    rw [U32.cast_U64_val_eq] at e
    exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [e, Nat.cast_add, h2, v2, add_assoc]⟩
  · rintro it it' r nx ⟨h1, h2⟩
    simp only [draw.tapped_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have e : l.len.val = l.val.length := by simp
    rw [e] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, by omega, by rwa [List.take_length] at h2⟩

/-- The product with the challenge, by its places. -/
theorem scale_met (z : List ℤ) (v : List ℕ) (i : Fin (5 * 256)) : Common.scale (asChal z) (asVec v) i =
    ∑ b ∈ range 256, (z[b]! : ℤ) * met (fun e => v[i.val - i.val % 256 + e]!) (i.val % 256) b := by
  rw [Common.scale, Common.ringMul, ← Equiv.sum_comp (Equiv.subLeft i.modNat), Finset.sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := b.isLt
  have e : (i.modNat - b).val = (256 + i.val % 256 - b.val) % 256 := by rw [Fin.sub_def, Fin.coe_modNat]; show (256 - b.val + _) % 256 = _; omega
  simp only [Equiv.subLeft_apply, sub_sub_cancel, asChal, asVec, met, Fin.le_def, e, finProdFinEquiv_apply_val, Fin.coe_modNat, Fin.coe_divNat]
  rw [show (256 + i.val % 256 - b.val) % 256 + 256 * (i.val / 256) = i.val - i.val % 256 + (256 + i.val % 256 - b.val) % 256 by omega]
  split_ifs <;> first | omega | ring

theorem response_spec : Responds := by
  intro W s c μ h0 hs hμ hc h1
  unfold draw.response
  refine spec_bind (taps_spec c hc h1) fun l ⟨l1, l2, l3⟩ => ?_
  simp only [places_spec, bind_tc_ok, zeroize.Zeroizing.new]
  refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => ?_
  unfold draw.response_loop
  set y := placeOf s.val.length (fun l => asVec (nats (s.val[l]!).val)) (asVec (nats μ.val)) (asChal (ints c.val))
  refine index_loop _ (fun g (z : zeroize.Zeroizing (alloc.vec.Vec U32)) => z.val.val.length = 1280 ∧
    ∀ i : Fin (5 * 256), i.val < g → nth z.val.val i.val = (y i).val) _ _ _ _ (by simp) ⟨hv ▸ List.length_replicate, by simp⟩ ?_ ?_
  · rintro i it it' z hi nx ⟨z1, z2⟩
    have hi : i.val < 1280 := hi
    have lμ := hμ.1
    simp only [draw.response_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget μ i (by omega), lift,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, vmut z.val i (by omega)]
    step as ⟨j, hj⟩
    have hj : j.val = i.val % s.val.length := by simpa using hj
    have lj := Nat.mod_lt i.val h0
    have row := hs s.val[j.val]! (by rw [getElem!_pos s.val _ (by omega)]; exact List.getElem_mem _)
    have lr := row.1
    rw [sget s j (by omega), bind_tc_ok]
    generalize ev : s.val[j.val]! = v at *
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨u, hu, _⟩
    refine spec_bind (slice_to u _ (by rw [hu, List.length_drop]; simp; omega)) fun r hr => ?_
    step as ⟨i7, e7⟩
    have at' (e : ℕ) (he : e < 256) : nth r.val e = nth v.val (i.val - i.val % 256 + e) := by
      rw [hr, nth_take _ (by simpa using he), hu, nth_drop, e4, e3]
    have low {l : List U32} (h : Sized 1280 q l) (e : ℕ) (he : e < 1280) : nth l e < q := by
      rw [nth_get (h.1 ▸ he)]; exact h.2 _ (List.getElem_mem _)
    refine spec_bind (tapped_spec _ r i7 _ (by rw [U32.cast_U64_val_eq, ← nth_eq]; exact low hμ _ hi) (by omega)
      ⟨by rw [hr, List.length_take, hu, List.length_drop]; simp; omega, fun e he => at' e he ▸ low row _ (by omega)⟩
      (by rw [deref_val]; exact ⟨l1, l2⟩)) fun t ⟨t1, t2⟩ => ?_
    refine spec_bind (Refine.Mldsa.reduce_spec t t1) fun w hw => (spec_ok _).2 ⟨_, rfl, by simpa using z1, fun k hk => ?_⟩
    show nth (z.val.set i w).val k.val = _
    rw [alloc.vec.Vec.set_val_eq, nth_set (by omega)]
    split <;> rename_i e
    · rw [hw, ← ZMod.val_natCast, t2, deref_val, l3, U32.cast_U64_val_eq, e7]
      simp only [y, placeOf, scale_met, e, ← hj, asVec, nats_at μ.val, ev]
      refine congrArg ZMod.val (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun b _ => ?_))
      simp only [met, at' _ (Nat.mod_lt _ (by norm_num))]
    · exact z2 k (by omega)
  · rintro it it' z nx ⟨z1, z2⟩
    simp only [draw.response_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, nats_ext (by rw [asList, List.length_ofFn, z1]) fun i hi => ?_⟩
    have hi : i < 5 * 256 := by omega
    rw [z2 ⟨i, hi⟩ hi, asList, getElem!_pos _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]

theorem places_joined : PlacesJoined := by
  intro π Y C k m s₁ μ c j x h hx
  funext i
  have e : (Finset.univ.filter fun l : Fin (π.T - π.f) => l.val = i.val % (π.T - π.f)) = {⟨_, Nat.mod_lt i.val h⟩} := by
    ext l; simp [Fin.ext_iff]
  simp only [RobustTables.Firm.places, placeOf, e, Finset.sum_singleton]
  rw [hx ⟨_, Nat.mod_lt i.val h⟩]

end Refine.FrazilRobust.Proof.Values
