import Refine.SeedEngine.Proof.Short.Bytes
/-! # Sums, differences, multiples, nodes and draws in the check ring modulo p -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset Residue
open Refine.Mldsa (Gives read)

theorem elP_eq (a : fp.P) : elP a = ∑ i ∈ range 26, ((a.val[i]!).val : P26) * genP ^ i := by
  rw [elP, pOf_eq, nats_length, a.property]; simp only [nats_get]; rfl
theorem redS_get {l : List U32} (h : RedS l) (i : ℕ) : (l[i]!).val < 1021 := by
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg l i c]; decide
theorem redS_of {l : List U32} (h : ∀ i < l.length, (l[i]!).val < 1021) : RedS l := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i hi
  rwa [getElem!_pos l i hi] at this
theorem redPs_get {l : List fp.P} (h : RedPs l) {i : ℕ} (hi : i < l.length) : RedS (l[i]!).val := by
  rw [getElem!_pos l i hi]; exact h _ (List.getElem_mem hi)
theorem inP_res (x : U32) : inP (resS x) = (x.val : P26) := map_natCast _ _
theorem inP_nat (x : ℕ) : inP (x : Fs) = (x : P26) := map_natCast _ _
theorem inP_add (x y : Fs) : inP (x + y) = inP x + inP y := map_add _ _ _
theorem inP_sub (x y : Fs) : inP (x - y) = inP x - inP y := map_sub _ _ _
theorem inP_mul (x y : Fs) : inP (x * y) = inP x * inP y := map_mul _ _ _
theorem inP_one : inP 1 = 1 := map_one _
theorem inP_zero : inP 0 = 0 := map_zero _
theorem cast_mod_p (x : ℕ) : ((x % 1021 : ℕ) : P26) = x := by rw [← inP_nat, ZMod.natCast_mod, inP_nat]
theorem isP26_of {r : fp.P} {y : P26} (c : ℕ → Fs) (h : ∀ i < 26, IsS r.val[i]! (c i)) (e : ∑ i ∈ range 26, inP (c i) * genP ^ i = y) :
    IsP26 r y := by
  refine ⟨redS_of fun i hi => (h i (by simpa using hi)).1, ?_⟩
  rw [elP_eq, ← e]
  exact sum_congr rfl fun i hi => by rw [← (h i (mem_range.1 hi)).2, inP_res]
theorem isP26_filled {r : fp.P} {y : P26} {c : ℕ → Fs} (h : ∀ i < fp.DEGREE.val, IsS r.val[0 + i]! (c i))
    (e : ∑ i ∈ range 26, inP (c i) * genP ^ i = y) : IsP26 r y :=
  isP26_of c (fun i hi => by have := h i (degreeP_val ▸ hi); rwa [Nat.zero_add] at this) e
theorem zeroP_val : fp.P.ZERO.val = List.replicate 26 0#u32 := by unfold fp.P.ZERO; exact Array.repeat_val _ _
theorem isP26_zero : IsP26 fp.P.ZERO 0 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [zeroP_val] at hx; rw [List.eq_of_mem_replicate hx]; decide
  · rw [elP_eq]; refine sum_eq_zero fun i hi => ?_
    rw [zeroP_val, replicate_zero rfl, Nat.cast_zero, zero_mul]
theorem fp.P.default_spec : fp.P.Insts.CoreDefaultDefault.default ⦃ r => r = fp.P.ZERO ⦄ := by
  have : fp.P.Insts.CoreDefaultDefault.default = ok fp.P.ZERO := by
    simp [fp.P.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default, fp.P.ZERO]; rfl
  rw [this, spec_ok]
theorem fp.P.plus_spec (a b : fp.P) (ha : RedS a.val) (hb : RedS b.val) : fp.P.plus a b ⦃ r => IsP26 r (elP a + elP b) ⦄ := by
  unfold fp.P.plus fp.P.plus_loop
  refine spec_bind (fill_with _ (fun x => (a, b, x)) id (fun i v => IsS v (resS a.val[i]! + resS b.val[i]!)) 0 _ _
    (by simp [degreeP_val]) ?_ ?_) ?_
  · intro i it it' x hi e
    rw [degreeP_val] at hi
    simp only [fp.P.plus_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec a i hi) fun u eu => spec_bind (at_spec b i hi) fun v ev => ?_
    subst eu ev
    refine spec_bind (fp.add_spec _ _ (isS_self (redS_get ha _)) (isS_self (redS_get hb _))) fun w hw => ?_
    step as ⟨y, ey⟩
    exact ⟨i, w, by simp, hw, by rw [ey]⟩
  · intro it it' x e
    simp [fp.P.plus_loop.body, e]
  · rintro _ ⟨x, rfl, h, -⟩
    refine (spec_ok _).2 (isP26_filled h ?_)
    simp only [elP_eq, inP_add, inP_res]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
theorem fp.P.minus_spec (a b : fp.P) (ha : RedS a.val) (hb : RedS b.val) : fp.P.minus a b ⦃ r => IsP26 r (elP a - elP b) ⦄ := by
  unfold fp.P.minus fp.P.minus_loop
  refine spec_bind (fill_with _ (fun x => (a, b, x)) id (fun i v => IsS v (resS a.val[i]! - resS b.val[i]!)) 0 _ _
    (by simp [degreeP_val]) ?_ ?_) ?_
  · intro i it it' x hi e
    rw [degreeP_val] at hi
    simp only [fp.P.minus_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec a i hi) fun u eu => spec_bind (at_spec b i hi) fun v ev => ?_
    subst eu ev
    refine spec_bind (fp.sub_spec _ _ (isS_self (redS_get ha _)) (isS_self (redS_get hb _))) fun w hw => ?_
    step as ⟨y, ey⟩
    exact ⟨i, w, by simp, hw, by rw [ey]⟩
  · intro it it' x e
    simp [fp.P.minus_loop.body, e]
  · rintro _ ⟨x, rfl, h, -⟩
    refine (spec_ok _).2 (isP26_filled h ?_)
    simp only [elP_eq, inP_sub, inP_res]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
theorem fp.P.scale_spec (a : fp.P) (c : U32) (ha : RedS a.val) (hc : c.val < 1021) :
    fp.P.scale a c ⦃ r => IsP26 r (elP a * inP (resS c)) ⦄ := by
  unfold fp.P.scale fp.P.scale_loop
  refine spec_bind (fill_with _ (fun x => (a, x)) id (fun i v => IsS v (resS a.val[i]! * resS c)) 0 _ _
    (by simp [degreeP_val]) ?_ ?_) ?_
  · intro i it it' x hi e
    rw [degreeP_val] at hi
    simp only [fp.P.scale_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec a i hi) fun u eu => ?_
    subst eu
    refine spec_bind (fp.mul_spec _ _ (isS_self (redS_get ha _)) (isS_self hc)) fun w hw => ?_
    step as ⟨y, ey⟩
    exact ⟨i, w, by simp, hw, by rw [ey]⟩
  · intro it it' x e
    simp [fp.P.scale_loop.body, e]
  · rintro _ ⟨x, rfl, h, -⟩
    refine (spec_ok _).2 (isP26_filled h ?_)
    simp only [elP_eq, inP_mul, inP_res]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
theorem fp.P.embed_spec (c : U32) (hc : c.val < 1021) : fp.P.embed c ⦃ r => IsP26 r (inP (resS c)) ⦄ := by
  unfold fp.P.embed
  step as ⟨y, ey⟩
  have e : y.val = c :: List.replicate 25 0#u32 := by rw [ey, Array.set_val_eq, zeroP_val]; rfl
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [e] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hc
    · rw [List.eq_of_mem_replicate hx]; decide
  · rw [elP_eq, sum_range_succ', e, inP_res, sum_eq_zero fun i hi => ?_]
    · simp
    · rw [List.getElem!_cons_succ, replicate_zero rfl, Nat.cast_zero, zero_mul]
theorem eqP_spec (a b : fp.P) : fp.P.Insts.CoreCmpPartialEqP.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold fp.P.Insts.CoreCmpPartialEqP.eq
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = ok r := by
    rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [e', spec_ok, h, this]
theorem meets_P (z : P26) : Meets nodeP z ↔ ∃ m < 15, z = (m : ℕ) := by
  let _ := isField_P26.toField
  simp only [Meets, nodeP, isUnit_iff_ne_zero, not_not, sub_eq_zero]
theorem fp.P.is_node_spec (a : fp.P) (ha : RedS a.val) : fp.P.is_node a ⦃ r => (r = true ↔ Meets nodeP (elP a)) ⦄ := by
  unfold fp.P.is_node
  have key : ∀ m < 15, elP a = (m : ℕ) → (a.val[0]!).val = m := fun m hm e => by
    have r : ∀ x ∈ nats a.val, x < 1021 := fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ha y hy
    have := pOf_inj (b := m :: List.replicate 25 0) (by simp) (by simp) r
      (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · rw [List.eq_of_mem_replicate hx]; decide) (e.trans (by simp [pOf]))
    rw [← nats_get, this]; rfl
  refine spec_bind (at_spec a 0#usize (by simp)) fun u eu => ?_
  have eu : u = a.val[0]! := by simpa using eu
  rw [meets_P]
  split <;> rename_i c
  · have c : u.val < 15 := c
    refine spec_bind (at_spec a 0#usize (by simp)) fun v ev => ?_
    have ev : v = u := by rw [eu]; simpa using ev
    subst ev
    refine spec_bind (fp.P.embed_spec v (by omega)) fun f hf => spec_mono (eqP_spec a f) fun r hr => ?_
    rw [hr]
    refine ⟨fun e => ⟨v.val, c, by rw [e, hf.2, inP_res]⟩, fun ⟨m, hm, e⟩ => elP_inj ha hf.1 ?_⟩
    rw [hf.2, inP_res, e, eu, key m hm e]
  · refine (spec_ok _).2 ⟨fun h => absurd h (by simp), fun ⟨m, hm, e⟩ => absurd ?_ c⟩
    show u.val < 15
    rw [eu, key m hm e]; exact hm
theorem fp.P.draw_spec {t i l j} (st : mldsa.keccak.Stream) (h : Gives st t i) (e : manyBelowP t 26 i = some (l, j)) :
    fp.P.draw st ⦃ r st' => nats r.val = l ∧ Gives st' t j ⦄ := by
  unfold fp.P.draw
  simp only [Array.to_slice_mut, lift, bind_tc_ok]
  refine spec_bind (fp.residues_spec st fp.P.ZERO.to_slice h (l := l) (j := j) (by simpa using e)) ?_
  rintro ⟨s, o⟩ ⟨h1, h2⟩
  have hl : o.val.length = 26 := by rw [← nats_length, h1, (manyBelowP_facts e).1]
  refine (spec_ok _).2 ⟨?_, h2⟩
  rw [Array.from_slice_val _ _ hl, h1]

end Refine.SeedEngine.Proof
