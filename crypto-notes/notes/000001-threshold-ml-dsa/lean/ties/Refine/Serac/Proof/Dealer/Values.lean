import Refine.Serac.Proof.Dealer.Calls
/-! # The values at zero modulo q -/
noncomputable section
namespace Refine.Serac.Proof.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.key (Group Share)
open serac.profile (Profile Kind)
open Refine.NunatakCores (deg byPlace slotF coefficients elementsF valueAt drawnK)
open Refine.NunatakCores.Proof.Points Refine.NunatakCores.Proof.Keys
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed Gives used matrixOf read SignedPoly)
open Refine.NunatakCores.Proof Refine.NunatakCores.Proof.Values Residue

theorem sigmas_loop (W : Words64) (s2 : Array Mldsa.Poly 6#usize) (tags : Slice seed_engine.fq.F) (out : alloc.vec.Vec U32)
    (h2 : AllRed s2.val 6) (ht : RedF tags.val) (hl : tags.val.length < 2 ^ 20) (ho : out.val.length < 2 ^ 30) (hr : Red out.val) :
    dealer.values_q_loop1 ⟨0#usize, tags.len⟩ s2 tags out ⦃ r => Red r.val ∧ r.val.length = out.val.length + 11 * tags.val.length ∧
      nats r.val = nats out.val ++
        ((elsF tags.val).mapIdx fun i K => fCoeffs (K * (slotF (byPlace 5 0) (vq s2.val 6) (i % 256) * inF (-16)))).flatten ⦄ := by
  unfold dealer.values_q_loop1
  have := umax W
  have sv := slots_val
  have zero : AllRed (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).val 5 :=
    allUnder_iff.2 ⟨by simp, fun l hl => by rw [wordAt_zero 5#usize hl]; decide⟩
  have ez : vq (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).val 5 = byPlace 5 0 := by
    rw [vq_eq]; exact byPlace_congr fun l hl => by rw [wordAt_zero 5#usize hl]; simp
  refine index_loop _ (fun k (x : alloc.vec.Vec U32) => Red x.val ∧ x.val.length = out.val.length + 11 * k ∧ nats x.val = nats out.val ++
    ((elsF (tags.val.take k)).mapIdx fun i K => fCoeffs (K * (slotF (byPlace 5 0) (vq s2.val 6) (i % 256) * inF (-16)))).flatten) _ _ _ _ (by simp)
    ⟨hr, by simp, by simp [elsF]⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2', h3⟩
    have hi : i.val < tags.val.length := by simpa using hi
    simp only [dealer.values_q_loop1.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    rw [sv] at hj
    step with NunatakCores.Proof.slot_spec _ _ j (by rw [to_slice_val]; exact zero) (by rw [to_slice_val]; exact h2) (by omega) as ⟨g, hg⟩
    rw [to_slice_val, to_slice_val, ez, hj] at hg
    have qv := NunatakCores.Proof.q_val
    step as ⟨c, hc⟩
    have hc' : c.val = 8380401 := by rw [hc, qv]; rfl
    step with scaleF_spec g c hg.1 (by rw [hc']; decide) as ⟨y, hy⟩
    have ec : res c = -16 := by rw [res, hc']; decide
    rw [hg.2, ec] at hy
    step with slice_at_spec as ⟨f, hf⟩
    have rf : Red f.val := hf ▸ redF_get ht hi
    step with timesF_spec f y rf hy.1 as ⟨u, hu⟩
    have lu : u.val.length = 11 := u.property
    step with extend32 x (Array.to_slice u) (by rw [to_slice_val]; omega) as ⟨z, hz⟩
    rw [to_slice_val] at hz
    refine ⟨z, rfl, hz ▸ red_append h1 hu.1, by rw [hz, List.length_append]; omega, ?_⟩
    rw [hz, nats_append, h3, List.take_add_one, List.getElem?_eq_getElem hi, elsF, elsF, List.map_append, List.mapIdx_append,
      List.flatten_append, List.append_assoc, ← fCoeffs_elF u hu.1, hu.2, hy.2, hf, getElem!_pos tags.val _ hi]
    simp [Nat.min_eq_left hi.le]
  · rintro it it' x e ⟨h1, h2, h3⟩
    simp only [dealer.values_q_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, h1, by simpa using h2, by simpa using h3⟩

theorem values_q_spec (W : Words64) (s1 : Array Mldsa.Poly 5#usize) (s2 : Array Mldsa.Poly 6#usize) (tags : Slice seed_engine.fq.F) (s : List ℤ)
    (h1 : AllRed s1.val 5) (h2 : AllRed s2.val 6) (e1 : vq s1.val 5 = (keyS1 s).map ntt) (e2 : vq s2.val 6 = (keyS2 s).map ntt)
    (ht : RedF tags.val) (hl : tags.val.length < 2 ^ 20) :
    dealer.values_q s1 s2 tags ⦃ r => Red r.val ∧ r.val.length = 2816 + 22 * tags.val.length ∧
      nats r.val = atZero s (tags.val.flatMap (nats ·.val)) ⦄ := by
  unfold dealer.values_q
  have := umax W
  have lu : s1.val.length = 5 := s1.property
  have lv : s2.val.length = 6 := s2.property
  simp only [lift, bind_tc_ok]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have fA := Values.flat_length s1.val
  have fB := Values.flat_length s2.val
  rw [lu] at fA
  rw [lv] at fB
  step with flattened s1.to_slice (by rw [to_slice_val, fA]; simp; omega) as ⟨p, hp⟩
  rw [to_slice_val] at hp
  step with extend32 (alloc.vec.Vec.with_capacity U32 i2) p (by simp) as ⟨x1, b1⟩
  rw [with_capacity_val, List.nil_append, hp] at b1
  step with flattened s2.to_slice (by rw [to_slice_val, fB]; simp; omega) as ⟨p', hp'⟩
  rw [to_slice_val] at hp'
  step with extend32 x1 p' (by rw [b1, hp', fA, fB]; simp; omega) as ⟨x2, b2⟩
  rw [b1, hp'] at b2
  have l2 : x2.val.length = 2816 := by rw [b2, List.length_append, fA, fB]; rfl
  rw [show dealer.values_q_loop0 = nunatak_cores.import.values_loop0 from rfl]
  step with tags_loop W tags x2 hl (by omega) as ⟨x3, b3⟩
  have l3 : x3.val.length = 2816 + 11 * tags.val.length := by
    rw [b3, List.length_append, l2]; exact congrArg _ (Values.flat_length (N := 11#usize) tags.val)
  have rd : Red x3.val := by
    rw [b3, b2]
    exact red_append (red_append (red_flat fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      rw [← getElem!_pos s1.val i hi]; exact red_poly (by rw [lu]; exact h1) hi) (red_flat fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      rw [← getElem!_pos s2.val i hi]; exact red_poly (by rw [lv]; exact h2) hi)) (red_flat (N := 11#usize) ht)
  refine spec_mono (sigmas_loop W s2 tags x3 h2 ht hl (by omega) rd) fun r ⟨d1, d2, d3⟩ => ⟨d1, by omega, ?_⟩
  rw [d3, b3, b2, atZero, elements_flat, ← e1, ← e2, coefficients_eq lu h1, coefficients_eq lv h2, nats_append, nats_append]
  simp [nats, List.map_flatMap]

end Refine.Serac.Proof.Dealer
