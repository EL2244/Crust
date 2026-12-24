import Refine.GraupelReshare.Proof.Deal
/-! # The list of a new party -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
namespace Deal
theorem limbs_congr {n : ℕ} {v : List U32} {x y : ℕ → ZQ} (h : Limbs n v x) (e : ∀ k < n, x k = y k) : Limbs n v y :=
  ⟨h.1, fun i hi k hk => e k hk ▸ h.2 i hi k hk⟩
theorem dv {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem dl {n : ℕ} {v : alloc.vec.Vec U32} {x : ℕ → ZQ} (h : Limbs n v.val x) : Limbs n v.deref.val x := (dv v).symm ▸ h
theorem ds {v : alloc.vec.Vec U32} {x : RQ} (h : Slots v.val x) : Slots v.deref.val x := (dv v).symm ▸ h
theorem mem_news {L : Line} {q : Request L} {k : Number} : k ∈ news q ↔ q.New k := by simp [news]
theorem limbs_lt {n : ℕ} {v : List U32} {x : ℕ → ZQ} (h : Limbs n v x) : ∀ y ∈ v, y.val < 2 ^ 28 := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hl := h.1
  have hn : 0 < n := by omega
  have hi : j / n < 6 := (Nat.div_lt_iff_lt_mul hn).2 (by omega)
  have := h.2 _ hi _ (Nat.mod_lt j hn)
  rw [Nat.div_add_mod, getElem!_pos v j hj] at this
  rw [this]
  exact (Nat.mod_lt _ (by have := Residues.prime_bound _ hi; omega)).trans (Residues.prime_bound _ hi).2
theorem write_spec (v : Slice U32) (n : ℕ) (x : ℕ → ZQ) (h : Limbs n v.val x) (hn : n ≤ 2 ^ 20) :
    graupel.sharing.write v ⦃ y => bytes y.val.val = limbBytes n x ⦄ := by
  have hl : v.length = 6 * n := h.1
  exact spec_mono (sharing_write_spec v (by omega) (by omega) (limbs_lt h)) fun y hy => hy.trans (limbBytes_of_limbs h)
/-- One place of a point, as a linear map. -/
def flatAt (k : ℕ) : Point →ₗ[ZQ] ZQ where
  toFun p := flat p k
  map_add' p q := by simp only [flat, coefficient, Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]; split_ifs <;> first | rfl | exact (add_zero _).symm
  map_smul' a p := by
    simp only [flat, coefficient, Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> first | rfl | exact (smul_zero _).symm
theorem flatAt_apply (k : ℕ) (p : Point) : flatAt k p = flat p k := rfl

theorem inner0_spec (rho : Slice I8) (x : Slice U32) (s : I64) (n : Usize) (hn : n.val = 15360) (h1 : rho.val.length = 15360)
    (h2 : x.val.length = 15360) (hx : ∀ y ∈ x.val, y.val < 2 ^ 28) (hs : |s.val| ≤ 2 ^ 52) :
    graupel_reshare.inner_loop0_loop0 ⟨0#usize, n⟩ s rho x ⦃ t => |t.val - s.val| ≤ 15360 * 2 ^ 35 ∧
      t.val = s.val + ∑ k ∈ range 15360, rho.val[k]!.val * (x.val[k]!.val : ℤ) ⦄ := by
  unfold graupel_reshare.inner_loop0_loop0
  refine index_loop _ (fun m (t : I64) => |t.val - s.val| ≤ m * 2 ^ 35 ∧
    t.val = s.val + ∑ k ∈ range m, rho.val[k]!.val * (x.val[k]!.val : ℤ)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' t hk en ⟨b, e⟩
    unfold graupel_reshare.inner_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨y, hy⟩
    step as ⟨y', hy'⟩
    step as ⟨m, hm⟩
    step as ⟨t', ht'⟩
    have ba : -128 ≤ a.val ∧ a.val < 128 := by scalar_tac
    have by' := hx y (hy ▸ List.getElem_mem _)
    have ea : a'.val = a.val := by
      rw [ha', IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    have ey : y'.val = y.val := by rw [hy', Sampler.hcast_small _ (by omega)]
    have bm : |a.val * (y.val : ℤ)| ≤ 128 * 2 ^ 28 := by
      rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩) (abs_nonneg _) (by norm_num)
    rw [abs_le] at bm b hs
    have hk' : (k.val : ℤ) < 15360 := by omega
    have em : m.val = a.val * y.val := by
      rw [hm, core.num.I64.wrapping_mul_val_eq, ea, ey, Sampler.bmod64 _ (bm.1.trans' (by norm_num)) (bm.2.trans_lt (by norm_num))]
    rw [← em] at bm
    have et : t'.val = t.val + m.val := by rw [ht', core.num.I64.wrapping_add_val_eq, Sampler.bmod64] <;> omega
    refine ⟨_, rfl, by rw [abs_le]; push_cast; omega, ?_⟩
    rw [sum_range_succ, et, em, e, getElem!_pos rho.val _ (by omega), getElem!_pos x.val _ (by omega), ← ha, ← hy, add_assoc]
  · rintro it it' t en h
    unfold graupel_reshare.inner_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hn] using h⟩
theorem zero_rows_eq : graupel.table.ZERO_ROWS = 3#usize := by unfold graupel.table.ZERO_ROWS; rfl
theorem inner_spec (w : Slice I8) (check limb : Usize) (phases : Slice (zeroize.Zeroizing (alloc.vec.Vec U32)))
    (y : ℕ → ℕ → ZQ) (hw : w.val.length = 40 * 46080) (hc : check.val < 40) (hl : limb.val < 6) (h3 : phases.val.length = 3)
    (hp : ∀ z, ∀ h : z < phases.val.length, Limbs 15360 phases.val[z].val.val (y z)) :
    graupel_reshare.inner w check phases limb ⦃ t => |t.val| ≤ 2 ^ 52 ∧ t.val = ∑ z ∈ range 3, ∑ k ∈ range 15360,
      w.val[46080 * check.val + (15360 * z + k)]!.val * (((y z k).val % prime limb.val : ℕ) : ℤ) ⦄ := by
  have := usize_big
  unfold graupel_reshare.inner graupel_reshare.inner_loop0
  rw [zero_rows_eq]
  refine index_loop _ (fun m (t : I64) => |t.val| ≤ m * (15360 * 2 ^ 35) ∧ t.val = ∑ z ∈ range m, ∑ k ∈ range 15360,
      w.val[46080 * check.val + (15360 * z + k)]!.val * (((y z k).val % prime limb.val : ℕ) : ℤ)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro z it it' t hz en ⟨b, e⟩
    have hz' : z.val < 3 := hz
    have hL := hp z.val (by omega)
    unfold graupel_reshare.inner_loop0.body
    simp only [en, bind_tc_ok, zero_rows_eq, Residues.zz_get, degree_eq]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i3, hi3⟩
    have e3 : i3.val = 46080 * check.val + 15360 * z.val := by scalar_tac
    step as ⟨s, hs⟩
    have hsl : 15360 ≤ s.val.length := by rw [hs, List.length_drop]; omega
    step as ⟨rho, hrho, _⟩
    step as ⟨ph, hph⟩
    step as ⟨i6, hi6⟩
    have e6 : i6.val = 15360 * limb.val := by scalar_tac
    have hpl : ph.val.val.length = 6 * 15360 := by rw [hph]; exact hL.1
    step as ⟨s1, hs1⟩
    have hsl1 : 15360 ≤ s1.val.length := by rw [hs1, List.length_drop]; omega
    step as ⟨x, hx, _⟩
    have ex : x.val = (phases.val[z.val].val.val.drop (15360 * limb.val)).take 15360 := by
      rw [hx, hs1, e6, hph, List.slice]; simp
    have er : rho.val = (w.val.drop i3.val).take 15360 := by rw [hrho, hs, List.slice]; simp
    obtain ⟨x1, x2⟩ := piece_get hL hl
    rw [abs_le] at b
    have hzz : (z.val : ℤ) ≤ 2 := by omega
    step with inner0_spec rho x t 15360#usize rfl (by rw [er, List.length_take, List.length_drop]; omega) (ex ▸ x1)
      (fun u hu => limbs_lt hL u (List.mem_of_mem_drop (List.mem_of_mem_take (ex ▸ hu)))) (abs_le.2 ⟨by omega, by omega⟩) as ⟨t', b', e'⟩
    rw [abs_le] at b'
    refine ⟨_, rfl, by rw [abs_le]; push_cast; omega, ?_⟩
    rw [sum_range_succ, e', e]
    refine congrArg _ (sum_congr rfl fun k hk => ?_)
    have hk := mem_range.1 hk
    rw [ex, x2 k hk, er, getElem!_pos _ k (by rw [List.length_take, List.length_drop]; omega), List.getElem_take,
      List.getElem_drop, getElem!_pos w.val _ (by omega)]
    simp only [e3, Nat.add_assoc]
  · rintro it it' t en ⟨b, e⟩
    unfold graupel_reshare.inner_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, b.trans (by norm_num), e⟩
theorem mod_of_sum {i : ℕ} (hi : i < 6) (a : ℕ → ℕ → ℤ) (y : ℕ → ℕ → ZQ) (S T : Finset ℕ) :
    ((∑ z ∈ S, ∑ k ∈ T, a z k * (((y z k).val % prime i : ℕ) : ℤ) : ℤ) : ZQ).val % prime i =
      (∑ z ∈ S, ∑ k ∈ T, (a z k : ZQ) * y z k).val % prime i := by
  rw [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_val, ZMod.natCast_val, ← ZMod.castHom_apply (h := six_dvd hi),
    ← ZMod.castHom_apply (h := six_dvd hi), map_intCast, map_sum, Int.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [map_sum, Int.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_intCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_mod, ZMod.natCast_val, ZMod.castHom_apply]

theorem weights_get {v : List I8} {w : Weights} (h : ints v = (List.ofFn w).flatMap List.ofFn) :
    v.length = 40 * 46080 ∧ ∀ (l : Fin 40) (k : Fin (180 * 256)), v[46080 * l.val + k.val]!.val = w l k := by
  have hl : v.length = 40 * 46080 := by
    have := congrArg List.length h
    rw [flatMap_const_length (n := 46080) (fun a => List.length_ofFn), List.length_ofFn] at this
    simpa [ints] using this
  refine ⟨hl, fun l k => ?_⟩
  have h1 : 46080 * l.val + k.val < v.length := by have := l.2; have := k.2; omega
  have := flatMap_const_get (g := List.ofFn) (n := 46080) (fun a : Vec 180 ℤ => List.length_ofFn) (List.ofFn w) l.val k.val (w l)
    (by rw [List.getElem?_ofFn, dif_pos l.2]) k.2
  rw [← h, ints, List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_ofFn, dif_pos k.2] at this
  rw [getElem!_pos v _ h1]; exact Option.some.inj this
theorem sum_phases (w : Weights) (l : Fin 40) (v : List I8) (hv : ∀ k : Fin (180 * 256), v[46080 * l.val + k.val]!.val = w l k)
    (y : Fin 3 → RQ) : ∑ z ∈ range 3, ∑ k ∈ range 15360, (v[46080 * l.val + (15360 * z + k)]!.val : ZQ) *
      coefficient (y (.ofNat 3 z)) k =
    ∑ z : Fin 3, ∑ k : Fin (60 * 256), (w l ⟨15360 * z + k, by omega⟩ : ZQ) * coefficients (y z) k := by
  rw [sum_range]
  refine sum_congr rfl fun z _ => ?_
  refine (sum_range (n := 60 * 256) _).trans (sum_congr rfl fun k _ => ?_)
  rw [← hv, coefficient, dif_pos k.2, Fin.ofNat_val_eq_self]

theorem list_of_spec (ring : graupel_fhe.opening.Ring) (hr : IsRing ring) (zero : Std.Array graupel_fhe.opening.Ciphertext 3#usize)
    (T : Table) (hz : ∀ z : Fin 3, ∃ c ∈ zero.val[z.val]?, HoldsCiphertext c (zeroRow T z)) (point : Slice U32) (w : Slice I8)
    (p : Point) (W : Weights) (hp : Limbs 15400 point.val (flat p)) (hw : ints w.val = (List.ofFn W).flatMap List.ofFn) :
    graupel_reshare.list_of ring zero point w ⦃ out => Limbs 40 out.val.val fun l => listOf T W p (.ofNat 40 l) ⦄ := by
  have := usize_big
  obtain ⟨wl, wg⟩ := weights_get hw
  let ph (z : Fin 3) : RQ := (zeroRow T z).1 + (zeroRow T z).2 * p.1
  unfold graupel_reshare.list_of graupel_reshare.BLINDS
  simp only [degree_eq, bind_tc_ok, Residues.zz_get, Residues.zz_mut, Residues.zz_new, Residues.limbs_val, zero_rows_eq]
  step with cut_spec point 0#usize 15360#usize 15400 _ hp (by simp) (by simp) (by norm_num) as ⟨s, hs⟩
  have hs' : Limbs 15360 s.val.deref.val (coefficient p.1) :=
    dl (limbs_congr (n := 15360) hs fun k hk => by simp only [flat, Nat.zero_add, if_pos hk])
  step with Ring.from_residues_spec hr s.val.deref 15360 _ le_rfl hs' as ⟨share, hshare⟩
  rw [ofFirst_coefficient] at hshare
  have l0 : graupel_reshare.list_of_loop0 ⟨0#usize, 3#usize⟩ ring zero share
      (alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec U32)) 3#usize) ⦃ v => v.val.length = 3 ∧
      ∀ z, ∀ h : z < v.val.length, Limbs 15360 v.val[z].val.val (coefficient (ph (.ofNat 3 z))) ⦄ := by
    unfold graupel_reshare.list_of_loop0
    refine index_loop _ (fun m (v : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U32))) => v.val.length = m ∧
      ∀ z, ∀ h : z < v.val.length, Limbs 15360 v.val[z].val.val (coefficient (ph (.ofNat 3 z)))) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro z it it' v hz' en ⟨vl, hv⟩
      have z3 : z.val < 3 := hz'
      obtain ⟨ct, hct, h0, h1⟩ := hz ⟨z.val, z3⟩
      have ez : (⟨z.val, z3⟩ : Fin 3) = .ofNat 3 z.val := Fin.ext (Nat.mod_eq_of_lt z3).symm
      unfold graupel_reshare.list_of_loop0.body
      simp only [en, bind_tc_ok, Residues.zz_get, Residues.zz_mut, degree_eq, alloc.vec.Vec.deref_mut, lift]
      step with Array.index_usize_spec zero z (by simpa using z3) as ⟨a, ha⟩
      obtain rfl : a = ct := by rw [ha]; exact (List.getElem?_eq_some_iff.1 hct).2
      step with Ring.mul_spec hr a.c1.val.deref share.val.deref _ _ (ds h1) (ds hshare) as ⟨m, hm⟩
      step with Array.index_usize_spec zero z (by simpa using z3) as ⟨a', ha'⟩
      obtain rfl : a' = a := by rw [ha', ha]
      step with Ring.add_spec hr m.val.slice a'.c0.val.deref _ _ hm (ds h0) as ⟨m', hm'⟩
      refine spec_bind (Ring.residues_spec hr _ 15360#usize _ (by simp) (ds (by simpa using hm'))) fun q hq => ?_
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, by simp [hv', vl], fun j hj => ?_⟩
      simp only [hv'] at hj ⊢
      by_cases e : j < v.val.length
      · rw [List.getElem_append_left e]; exact hv j e
      · obtain rfl : j = z.val := by simp at hj; omega
        rw [List.getElem_append_right (by omega)]
        simp only [vl, Nat.sub_self, List.getElem_cons_zero, ph, ← ez, add_comm (zeroRow T _).1]
        exact hq
    · rintro it it' v en h
      unfold graupel_reshare.list_of_loop0.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with l0 as ⟨phases, pl, hph⟩
  step as ⟨n, hn⟩
  let X (l : ℕ) : ZQ := ∑ z ∈ range 3, ∑ k ∈ range 15360, (w.val[46080 * l + (15360 * z + k)]!.val : ZQ) *
    coefficient (ph (.ofNat 3 z)) k
  have l1 : graupel_reshare.list_of_loop1 ⟨0#usize, 6#usize⟩ w phases ⟨alloc.vec.Vec.with_capacity U32 n⟩ ⦃ out =>
      Limbs 40 out.val.val X ⦄ := by
    unfold graupel_reshare.list_of_loop1
    refine index_loop _ (fun j (out : zeroize.Zeroizing (alloc.vec.Vec U32)) =>
      nats out.val.val = (List.range j).flatMap fun i => (List.range 40).map fun l => (X l).val % prime i)
      _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_
    · intro j it it' out hj en hout
      have hj' : j.val < 6 := hj
      obtain ⟨e1, -, -⟩ := Refine.Graupel.primes_val j.val hj'
      rw [getElem!_pos _ _ (by scalar_tac)] at e1
      have hol : out.val.val.length = j.val * 40 := by rw [← nats_length, hout, Values.flatMap_range]; simp
      unfold graupel_reshare.list_of_loop1.body graupel_reshare.BLINDS
      simp only [en, bind_tc_ok]
      have inner : graupel_reshare.list_of_loop1_loop0 ⟨0#usize, 40#usize⟩ w phases out j ⦃ z =>
          nats z.val.val = nats out.val.val ++ (List.range 40).map fun l => (X l).val % prime j.val ⦄ := by
        unfold graupel_reshare.list_of_loop1_loop0
        refine index_loop _ (fun m (z : zeroize.Zeroizing (alloc.vec.Vec U32)) =>
          nats z.val.val = nats out.val.val ++ (List.range m).map fun l => (X l).val % prime j.val) _ _ _ _ (by simp) (by simp) ?_ ?_
        · intro l it2 it2' z hl en2 hz2
          have l40 : l.val < 40 := hl
          have zl : z.val.val.length ≤ 280 := by
            rw [← nats_length, hz2, List.length_append, nats_length, List.length_map, List.length_range]; omega
          unfold graupel_reshare.list_of_loop1_loop0.body
          simp only [en2, bind_tc_ok, Residues.zz_mut]
          step with inner_spec w l j phases.deref _ wl l40 hj' (by rw [dv, pl]) (by simpa only [dv] using hph) as ⟨a, ba, ea⟩
          step as ⟨a', ha'⟩
          have ea' : a'.val = a.val := by rw [ha', Sampler.cast128]
          step as ⟨q, hq⟩
          step with residue_spec a' q j.val hj' (hq ▸ e1) (by rw [ea']; exact ba.trans_lt (by norm_num)) as ⟨b, hb⟩
          step as ⟨z', hz'⟩
          refine ⟨_, rfl, ?_⟩
          show nats z'.val = _
          rw [hz', nats_append, hz2, List.range_succ (n := l.val), List.map_append, List.append_assoc]
          rw [ea', ea, mod_of_sum hj'] at hb
          exact congrArg _ (congrArg _ (congrArg (fun u => [u]) hb))
        · intro it2 it2' z en2 hz2
          unfold graupel_reshare.list_of_loop1_loop0.body
          simp only [en2, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, hz2⟩
      step with inner as ⟨z, hz2⟩
      refine ⟨_, rfl, ?_⟩
      rw [hz2, hout, List.range_succ (n := j.val), List.flatMap_append, List.flatMap_singleton]
    · intro it it' out en hout
      unfold graupel_reshare.list_of_loop1.body
      simp only [en, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, limbs_of_nats ?_⟩
      rw [hout, show (6#usize).val = 6 from rfl, Values.flatMap_range]
  step with l1 as ⟨out, hout⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with point_val as ⟨e, he⟩
  step with cut_spec point 15360#usize e 15400 _ hp (by simp [he]) (by omega) (by norm_num) as ⟨b, hb⟩
  rw [he] at hb
  step with Ring.add_limbs hr out.val.slice b.val.deref 40 _ _ hout (dl hb) as ⟨y, hy⟩
  refine limbs_congr hy fun l hl => ?_
  have el : (Fin.ofNat 40 l).val = l := Nat.mod_eq_of_lt hl
  have := sum_phases W (.ofNat 40 l) w.val (wg _) ph
  rw [el] at this
  simp only [X, listOf, this, flat, ph]
  rw [if_neg (by simp), add_comm]; simp

variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ)
/-- The model's round 6. -/
theorem advance_weighed {o : Role C.L} {rid view : Digest} {p : Point} {w : Weights} (hrun : c.runs r = .weighed o rid view p w)
    (t : Number → Option Key) (ht : On (fun k => o.q.New k ∧ k ≠ o.me) t) : C.run c g (advance c r (.tags t)) =
      if ∀ k, o.q.New k ∧ k ≠ o.me → t k = some (C.tagOf g r o rid .weights view k k) then
        ((.list (listOf c.table w p), c.put r (.listed o rid view p.1 (listOf c.table w p))), g)
      else ((.dropped, c.put r .idle), g) := by
  simp only [advance, hrun, run_bind, run_heard C c g 0 r o _ rid .weights view t ht]
  split_ifs <;> simp only [run_pure]
end Deal
open Deal
theorem lists' (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ) (h : c.table = C.table) : C.Lists c g r := by
  intro st x
  refine ⟨fun tb hne => ?_, ?_⟩
  · unfold graupel_reshare.NewWeighed.list graupel.table.Table.impl.hash
    simp [array_ne, hne]
  rintro ⟨o, rid, view, p, w, hrun, hj, ht, hp, hview, hw⟩
  have hN := (C.sizes o.q.new).2.2
  have hold : st.run.task.signers.len.val = #o.q.signers := by
    rw [vec_len_val, ← bytes_length, hj.1.2.2.1, numbers_length]
  have hrole : C.role c r = some o := by simp [Setting.role, hrun]
  have hme : 128 ≤ o.me.val := ht.1
  have shape (k : Number) : ((o.q.New k ∨ o.q.Old k ∧ o.me.val < 128) ∧ k ≠ o.me) ↔ k ∈ news o.q ∧ k ≠ o.me := by
    rw [mem_news]; exact and_congr_left' ⟨fun a => a.resolve_right fun b => by omega, .inl⟩
  have hmem : o.me ∈ news o.q := mem_news.2 ((mem_members.1 hj.1.2.2.2.2.1).resolve_left fun a => by have := a.1; omega)
  have first : @graupel_reshare.tags_hold_new C.X st.run x (Array.make 7#usize [119#u8, 101#u8, 105#u8, 103#u8, 104#u8, 116#u8,
      115#u8]).to_slice st.view st.run.task.signers.len ⦃ out => Verdict C g r o (news o.q) rid .weights view x.val out ⦄ :=
    hview ▸ tags_hold_new_spec C c g r st.run o x _ st.view _ rid .weights hj hme (by decide) hold
  refine ⟨?_, fun hno => ?_⟩
  · rintro m ⟨⟨t, rfl⟩, o', ho', hon, hx⟩
    rw [hrole, Option.mem_some_iff] at ho'; subst ho'
    have hon' : On (fun k => k ∈ news o.q ∧ k ≠ o.me) t := fun k => (hon k).trans (shape k)
    rw [advance_weighed C c g r hrun t fun k => (hon' k).trans (and_congr_left' mem_news)]
    by_cases hc : ∀ k, o.q.New k ∧ k ≠ o.me → t k = some (C.tagOf g r o rid .weights view k k) <;>
      [rw [if_pos hc]; rw [if_neg hc]] <;>
      unfold graupel_reshare.NewWeighed.list graupel.table.Table.impl.hash graupel.table.Table.impl.ring
        graupel.table.Table.impl.zero_rows <;>
      simp only [array_ne, ht.2.2, bind_tc_ok, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false, lift, Residues.zz_get,
        degree_eq] <;> refine spec_bind first fun v hv => ?_ <;> have hv' := hv.2 t hon' hx
    · rw [if_pos fun k a => hc k ⟨mem_news.1 a.1, a.2⟩] at hv'
      simp only [hv', Coord.branch_ok, bind_tc_ok]
      step with list_of_spec C.loaded.ring C.ring _ C.table C.zero st.point.val.deref st.weights.deref p w (dl hp) (by rw [dv]; exact hw) as ⟨own, hown⟩
      step with write_spec own.val.deref 40 _ (dl hown) (by norm_num) as ⟨z, hz⟩
      step as ⟨msg, hmsg⟩
      step
      step with cut_spec st.point.val.deref 0#usize 15360#usize 15400 _ (dl hp) (by simp) (by simp) (by norm_num) as ⟨s, hs⟩
      have e : bytes msg.val = listBytes (listOf c.table w p) := by rw [hmsg, dv, h]; exact hz
      simp only [vec_clone, bind_tc_ok]
      refine (spec_ok _).2 ⟨congrArg some e.symm, ⟨o, rid, view, p.1, _, by simp [Core.put], hj, ht, ?_, hview, e⟩, rfl⟩
      exact limbs_congr (n := 15360) hs fun k hk => by simp only [flat, Nat.zero_add, if_pos hk]
    · rw [if_neg fun a => hc fun k b => a k ⟨mem_news.2 b.1, b.2⟩] at hv'
      simp [hv']
  · unfold graupel_reshare.NewWeighed.list graupel.table.Table.impl.hash
    simp only [array_ne, ht.2.2, bind_tc_ok, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false, lift]
    step with first as ⟨v, hv⟩
    rw [hv.1 fun hl => ?_]; · simp
    obtain ⟨l, l1, l2⟩ := exists_row (m := 32) (bytes x.val) (#(news o.q) - 1) (by rw [bytes_length, hl])
    obtain ⟨t, t1, t2⟩ := exists_entries ((news o.q).erase o.me) l (by rw [card_erase_of_mem hmem, l1])
    exact hno _ ⟨⟨t, rfl⟩, o, hrole, fun k => (t1 k).trans ((mem_erase.trans and_comm).trans (shape k).symm), by rw [t2, l2]⟩
end Refine.GraupelReshare
