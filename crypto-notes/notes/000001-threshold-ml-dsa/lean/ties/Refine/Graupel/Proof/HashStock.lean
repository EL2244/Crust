import Refine.Graupel.Proof.HashSeparates
import Refine.Mldsa.Proof.Verify
/-! # The last call of the coordinator -/
noncomputable section
namespace Refine.Graupel.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Finset
open Fips204.Keccak hiding State
open Refine.Mldsa hiding read
open graupel_hash ControlFlow
theorem inner_spec {M : Usize} (x : Slice I64) (out : Std.Array Poly M) (r : Usize) (hr : r.val < M.val) (h8 : r.val < 8)
    (hx : 256 * r.val + 256 ≤ x.val.length) (hs : ∀ y ∈ x.val, y.val.natAbs < q) :
    ext.signed_polys_loop0_loop0 ⟨0#usize, 256#usize⟩ x out r ⦃ o => (∀ i, i ≠ r.val → o.val[i]! = out.val[i]!) ∧
      ∀ j < 256, (((o.val[r.val]!).val[j]!).val : ℤ) = (x.val[256 * r.val + j]!).val % q ⦄ := by
  have := usize_big
  unfold ext.signed_polys_loop0_loop0
  refine index_loop _ (fun k o => (∀ i, i ≠ r.val → o.val[i]! = out.val[i]!) ∧
    ∀ j < k, (((o.val[r.val]!).val[j]!).val : ℤ) = (x.val[256 * r.val + j]!).val % q) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' o hk e ⟨h1, h2⟩
    have hk' : k.val < 256 := hk
    simp only [ext.signed_polys_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨y, ey⟩
    have hy : y.val.natAbs < q := hs y (ey ▸ List.getElem_mem _)
    have hq : (q : ℕ) = 8380417 := rfl
    step as ⟨c, ec⟩
    have hc : c.val = y.val := by rw [ec, IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    step with from_signed_spec c (by rw [hc]; exact hy) as ⟨w, ew⟩
    step as ⟨a, back, ea, eb⟩
    step as ⟨a1, ea1⟩
    refine ⟨_, rfl, fun i hi => ?_, fun j hj => ?_⟩
    · rw [eb, ← h1 i hi]; simp_lists
    · have : (back a1).val[r.val]! = a1 := by rw [eb]; simp_lists
      rw [this, ea1]
      by_cases c : j = k.val
      · subst c; simp_lists; rw [ew, hc, ey]; simp only [e1, ei]
      · rw [← h2 j (by omega), ea, getElem!_pos o.val r.val (by simpa using hr)]; simp_lists
  · intro it it' o e h
    simp only [ext.signed_polys_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem signed_polys_spec (M : Usize) (x : Slice I64) (n : Usize) (hn : n.val ≤ M.val) (h8 : n.val ≤ 8)
    (hx : x.val.length = n.val * 256) (hs : ∀ y ∈ x.val, y.val.natAbs < q) : ext.signed_polys M x n ⦃ o =>
      ∀ r < n.val, ∀ j < 256, (((o.val[r]!).val[j]!).val : ℤ) = (x.val[256 * r + j]!).val % q ⦄ := by
  unfold ext.signed_polys ext.signed_polys_loop0
  refine index_loop _ (fun k o => ∀ r < k, ∀ j < 256, (((o.val[r]!).val[j]!).val : ℤ) = (x.val[256 * r + j]!).val % q)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' o hk e h
    simp only [ext.signed_polys_loop0.body, e, bind_tc_ok]
    step with inner_spec x o k (by omega) (by omega) (by omega) hs as ⟨o', h1, h2⟩
    refine ⟨_, rfl, fun r hr => ?_⟩
    by_cases c : r = k.val
    · exact c ▸ h2
    · rw [h1 r c]; exact h r (by omega)
  · intro it it' o e h
    simp only [ext.signed_polys_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem ints_get {n : ℕ} {l : List I64} {v : Vec n ℤ} (h : IntsAre l v) (r : Fin n) (j : Fin 256) :
    (l[256 * r.val + j.val]!).val = v (finProdFinEquiv (r, j)) := by
  have hl := h.length
  have hi : (finProdFinEquiv (r, j)).val = 256 * r.val + j.val := by simp [finProdFinEquiv]; omega
  have lt := (finProdFinEquiv (r, j)).2
  have := congrArg (·[(finProdFinEquiv (r, j)).val]?) h
  simp only [ints, List.getElem?_map, List.getElem?_ofFn, lt, dif_pos, Fin.eta] at this
  rw [← hi, getElem!_pos l _ (by omega)]
  rw [List.getElem?_eq_getElem (by omega)] at this
  exact Option.some.inj this
theorem ints_mem {n : ℕ} {l : List I64} {v : Fin n → ℤ} (h : IntsAre l v) : ∀ y ∈ l, ∃ i, y.val = v i := by
  intro y hy
  have : y.val ∈ List.ofFn v := h ▸ List.mem_map_of_mem hy
  obtain ⟨i, e⟩ := List.mem_ofFn.1 this
  exact ⟨i, e.symm⟩

theorem stock_spec : Stock own stock := by
  intro key μ c z w z' w₁ hz hw
  have hq : (q : ℕ) = 8380417 := rfl
  show ext.signature key μ c z w ⦃ _ ⦄
  unfold ext.signature fips.SET
  step as ⟨s, es⟩
  step as ⟨o, ho, hk⟩
  have eb : bytes s.val = bytes key.val := by rw [es, to_slice_val]
  rw [eb] at ho hk
  cases o with
  | none =>
    have : Fips204.expandA Fips204.ml65 Fips204.real used (Fips204.pkDecode Fips204.ml65 (bytes key.val)).1 = none := by
      by_contra h
      exact absurd (ho.2 ⟨by simp [es]; rfl, Option.isSome_iff_ne_none.2 h⟩) (by simp)
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok, Option.map_none, stock,
      Fips204.assemble, this]
    split <;> rfl
  | some k =>
    obtain ⟨e, hp⟩ := hk k rfl
    obtain ⟨set, A, t1, tr⟩ := k
    obtain rfl : set = .MlDsa65 := e
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    step with signed_polys_spec 7#usize z 5#usize (by simp) (by simp) hz.length (fun y hy => by
      obtain ⟨i, e⟩ := ints_mem hz y hy
      have := (z' i).natAbs_valMinAbs_le; rw [e]; exact this.trans_lt (by decide)) as ⟨z1, h1⟩
    step with signed_polys_spec 8#usize w 6#usize (by simp) (by simp) hw.length (fun y hy => by
      obtain ⟨i, e⟩ := ints_mem hw y hy
      have := (w₁ i).val_lt; rw [e]; omega) as ⟨w1, h2⟩
    step as ⟨sig, esig⟩
    step as ⟨s1, e1⟩
    step as ⟨s2, e2⟩
    step as ⟨s3, e3⟩
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    simp only [Std.uncurry_apply_pair]
    have red : AllRed s2.val 5 := ⟨by simp [e2], fun r hr j hj => by
      have := h1 r hr j hj; rw [e2, to_slice_val]; rw [hq] at this ⊢; omega⟩
    have ez : vq s2.val 5 = polys (Common.modq (centred z')) := by
      ext r hr j hj
      simp only [vq, rq, polys, Vector.getElem_ofFn, Common.modq, e2, to_slice_val, ← ints_get hz]
      rw [← Int.cast_natCast, h1 r hr j hj, ZMod.intCast_mod]
    have ew : vi s3.val 6 = polys fun i => ((w₁ i).val : ℤ) := by
      ext r hr j hj
      have := ints_get hw ⟨r, hr⟩ ⟨j, hj⟩
      have lt := (w₁ (finProdFinEquiv (⟨r, hr⟩, ⟨j, hj⟩))).val_lt
      simp only [vi, ri, polys, Vector.getElem_ofFn, e3, to_slice_val, h2 r hr j hj, this, hq]
      omega
    have ec : (bytes s1.val).take 48 = List.ofFn (Rust.fixed 48 c.val) := by
      rw [e1, to_slice_val, ofFn_fixed 48 _ (by simp), List.take_of_length_le (by simp)]
    step with assemble_spec _ s1 s2 s3 sig.slice hp red (by simp [e3]; decide) as ⟨ok, s5, a1, a2, a3⟩
    have hs : Fips204.assemble (par .MlDsa65) Fips204.real used (bytes key.val) ((bytes s1.val).take ((par .MlDsa65).lambda / 4))
        (vq s2.val _) (vi s3.val _) = Fips204.assemble Fips204.ml65 Fips204.real used (bytes key.val)
        (List.ofFn (Rust.fixed 48 c.val)) (polys (Common.modq (centred z'))) (polys fun i => ((w₁ i).val : ℤ)) := by
      rw [← ez, ← ew, ← ec]; rfl
    rw [hs] at a1 a3
    unfold stock
    split
    · rename_i h
      step with verify_mu_spec _ μ _ hp as ⟨b, hb⟩
      rw [a3 h]
      have e5 : (alloc.vec.Vec.deref (⟨s5⟩ : alloc.vec.Vec U8)).val = s5.val := by simp [alloc.vec.Vec.deref]
      rw [e5, show par .MlDsa65 = Fips204.ml65 from rfl] at hb
      split
      · rename_i c; rw [spec_ok, Option.filter_some, if_pos (decide_eq_true (hb.1 c))]; rfl
      · rename_i c; rw [spec_ok, Option.filter_some, if_neg (fun d => c (hb.2 (of_decide_eq_true d)))]; rfl
    · rename_i h
      have : sig.slice.val.length = 3309 := (congrArg List.length esig).trans (by rw [List.length_replicate]; unfold fips.SIGNATURE_BYTES; rfl)
      rw [Option.not_isSome_iff_eq_none.1 fun d => h (a1.2 ⟨by simp [e1]; decide, this, d⟩)]
      exact (spec_ok _).2 rfl
end Refine.Graupel.Hash
