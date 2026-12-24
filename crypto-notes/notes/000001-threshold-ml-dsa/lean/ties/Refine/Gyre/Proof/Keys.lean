import Refine.Gyre.Proof.Signed
/-! # The public key: the seed, the vector and the expansion -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Circuit (nth matAct nth_lt nth_val pack unpack)
open Mldsa (Poly AllRed Red vq rq fv)
variable {key : finish.Key} {rho : Rho} {t : Vec 6 Fq} {ch : finish.Challenge} {mu : Bytes} {w1 : Vec 6 (ZMod 16)}
  {f : ℕ → Fq} {n : ℕ}

theorem E_eq {seed : Array U8 32#usize} {a : mldsa.ring.Matrix} (h : mldsa.sample.expand_a .MlDsa65 seed = ok a) :
    E (Rust.fixed 32 seed.val) = matrixOf a := by
  have e : Rust.arr 32#usize (Rust.fixed 32 seed.val) = seed :=
    (Aeneas.Std.Array.eq_iff _ _).2 (bytes_injective ((bytes_arr 32#usize _).trans (ofFn_fixed 32 _ seed.property)))
  have ex : ∃ a, mldsa.sample.expand_a .MlDsa65 (Rust.arr 32#usize (Rust.fixed 32 seed.val)) = ok a := ⟨a, by rw [e, h]⟩
  rw [E, dif_pos ex]
  have := ex.choose_spec
  generalize ex.choose = a' at this ⊢
  rw [e, h] at this
  obtain rfl : a = a' := by simpa using this
  rfl
theorem E_stock (rho : Rho) {A} (hA : A ∈ Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (List.ofFn rho)) :
    E rho = Fips204.toMat A := by
  obtain ⟨m, e, -, h⟩ := spec_imp_exists (Mldsa.expand_a_spec .MlDsa65 (Rust.arr 32#usize rho))
  have := E_eq e
  rw [show Rust.fixed 32 (Rust.arr 32#usize rho).val = rho from fixed_arr 32#usize rho] at this
  exact this.trans (matrixOf_eq (h A ((bytes_arr 32#usize rho).symm ▸ hA)))
theorem below_spec (v : Slice U32) (b : U32) : finish.below v b ⦃ r => r = true ↔ ∀ x ∈ v.val, x.val < b.val ⦄ := by
  unfold finish.below finish.below_loop
  refine spec_mono (all_loop _ (fun i => (v.val[i]!).val < b.val) _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro i it it' x _ hi e
    have hi : i.val < v.val.length := hi
    simp only [finish.below_loop.body, e, bind_tc_ok]
    step as ⟨y, ey⟩
    rw [getElem!_pos v.val i.val hi, ← ey]
    split
    · exact (spec_ok _).2 ⟨_, rfl, by simp; scalar_tac⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp; scalar_tac⟩
  · intro it it' x e
    simp [finish.below_loop.body, e]
  · rw [h]
    refine ⟨fun h x hx => ?_, fun h => ⟨rfl, fun j _ hj => ?_⟩⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      exact getElem!_pos v.val i hi ▸ h.2 i (by simp) hi
    · have hj : j < v.val.length := hj
      rw [getElem!_pos v.val j hj]; exact h _ (List.getElem_mem hj)
theorem pkEncode_cells {l : List Poly} {r : Bytes} {A : Mat} (hr : r = List.ofFn rho)
    (h : ∀ i < 6, ∀ j < 256, ((l[i]!).val[j]!).val = (nth (high t) (256 * i + j)).val) :
    Fips204.pkEncode Fips204.ml65 r (Mldsa.vi l 6) = (PK.of (rho, A) t).encode := by
  have ten : Fips204.bitlen (2 ^ (Fips204.bitlen (q - 1) - Fips204.d) - 1) = 10 := Fips204.bitlens.2.1
  rw [Fips204.pkEncode, PK.encode_form, hr, ← Fips204.flatMap_bitPack 10 _ fun _ => Fin.is_lt _, Mldsa.vi, Vector.toList_ofFn,
    List.ofFn_eq_map (f := fun i : Fin 6 => Mldsa.ri l[i.val]!), List.flatMap_map]
  refine congrArg _ (List.flatMap_congr fun i _ => ?_)
  have g (j : Fin 256) : (Mldsa.ri l[i.val]!)[j].toNat = (high t (finProdFinEquiv (i, j))).val := by
    rw [Fin.getElem_fin, Mldsa.ri_getElem _ _ j.2, Int.toNat_natCast, h i i.2 j j.2, nth_lt _ (by omega)]
    exact congrArg (fun k => (high t k).val) (Fin.ext (by simp [finProdFinEquiv]; omega))
  rw [Fips204.simpleBitPack_eq _ _ fun j => by rw [g, ten]; exact Fin.is_lt _, ten]
  exact congrArg _ (funext g)
theorem new_loop_spec {v : Slice U32} (hv : Reads v.val 1536 (nth t)) (a b : Array Poly 6#usize) :
    finish.Key.new_loop { start := 0#usize, «end» := 6#usize } v a b ⦃ a b =>
      (∀ i < 6, ∀ j < 256, ((a.val[i]!).val[j]!).val = (nth (high t) (256 * i + j)).val) ∧
      ∀ i < 6, Red b.val[i]! ∧ rq b.val[i]! = Fips204.ntt (rowOf (nth (modq (low t))) i) ⦄ := by
  unfold finish.Key.new_loop
  refine index_loop _ (fun k (s : Array Poly 6#usize × Array Poly 6#usize) =>
    (∀ i < k, ∀ j < 256, ((s.1.val[i]!).val[j]!).val = (nth (high t) (256 * i + j)).val) ∧
      ∀ i < k, Red s.2.val[i]! ∧ rq s.2.val[i]! = Fips204.ntt (rowOf (nth (modq (low t))) i)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨h1, h2⟩
    have hi : i.val < 6 := hi
    simp only [finish.Key.new_loop.body, e, bind_tc_ok]
    refine spec_bind (element_spec hv (by omega)) fun p hp => ?_
    obtain ⟨p0, p1⟩ := row_of hp
    refine spec_bind (Mldsa.power2rounds_spec p p0) ?_
    rintro ⟨t1, t0⟩ ⟨-, u1, u2, u3⟩
    step as ⟨a1, ea⟩
    refine spec_bind (Mldsa.lifted_spec t0 (u2.trans_lt (by decide))) fun l ⟨l0, l1⟩ => ?_
    step as ⟨b1, eb⟩
    step as ⟨r, back, er, ek⟩
    have el : r = l := by rw [er, ← getElem!_pos b1.val i.val, eb, Mldsa.set_get b i l _ hi, if_pos rfl]
    subst el
    refine spec_bind (Mldsa.ntt_spec r l0) fun r' ⟨r0, r1⟩ => (spec_ok _).2 ⟨_, rfl, fun k hk j hj => ?_, fun k hk => ?_⟩
    · dsimp only
      rw [ea, Mldsa.set_get a i t1 k hi]
      split_ifs with c
      · have := congrArg (·[j]) u1
        simp only [Mldsa.ri_getElem, Vector.getElem_map, p1, rowOf, Vector.getElem_ofFn] at this
        have hl : 256 * i.val + j < 6 * 256 := by omega
        have hr := Mldsa.power2Round_range (t ⟨_, hl⟩)
        rw [nth_lt _ hl] at this
        rw [c, nth_lt _ hl, high_form, Fin.val_ofNat]
        rw [← show (Fips204.power2Round (t ⟨_, hl⟩)).1 = ((t ⟨_, hl⟩).val - modpm (t ⟨_, hl⟩).val 8192) / 8192 from
          congrArg Prod.fst (Fips204.power2Round_form _)]
        omega
      · exact h1 k (by omega) j hj
    · dsimp only
      rw [ek, Mldsa.set_get b1 i r' k hi]
      split_ifs with c
      · refine ⟨r0, ?_⟩
        rw [r1, l1, u3, p1, c]
        refine congrArg Fips204.ntt (Vector.ext fun j hj => ?_)
        have hl : 256 * i.val + j < 6 * 256 := by omega
        simp only [Fips204.toRq, rowOf, Vector.getElem_map, Vector.getElem_ofFn, nth_lt _ hl, modq, low_form, Fips204.power2Round_form]
        rfl
      · rw [eb, Mldsa.set_get b i r k hi, if_neg c]; exact h2 k (by omega)
  · rintro it it' ⟨a, b⟩ e h
    simp only [finish.Key.new_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem mu_spec (hk : KeyIs key rho t) (ctx M : Slice U8) : finish.Key.mu key ctx M ⦃ r => (r.isSome ↔ ctx.val.length ≤ 255) ∧
    ∀ mu ∈ r, bytes mu.val = take 64 (H (take 64 (H (PK.of (rho, E rho) t).encode) ++
      (Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes ctx.val.length 1 ++ bytes ctx.val ++ bytes M.val))) ⦄ := by
  unfold finish.Key.mu
  refine spec_mono (Mldsa.mu_spec _ ctx M) fun r ⟨h1, h2⟩ => ⟨h1, fun mu hm => ?_⟩
  rw [h2 mu hm, hk.stock.2.2.2.2, hk.encoded, Fips204.take_out _ (by norm_num), Fips204.take_out _ (by norm_num)]
theorem expands : Expands := by
  refine ⟨fun rho A hA => E_stock rho hA, fun seed s => ?_⟩
  have h2 := N2_val; have hq := Mldsa.Q_val
  have h3 : finish.PK_BYTES.val = 1952 := by unfold finish.PK_BYTES; rfl
  unfold finish.Key.new
  dsimp only
  split
  · rename_i c
    refine (spec_ok _).2 ⟨⟨fun h => (by cases h), fun ⟨_, v, hv⟩ => ?_⟩, fun _ h => (by cases h)⟩
    have : s.val.length = 1536 := (holds_ofFn.1 hv).1
    exact absurd c (by scalar_tac)
  have hl : s.val.length = 1536 := by scalar_tac
  refine spec_bind (below_spec s _) fun b hb => ?_
  split
  swap
  · rename_i c
    exact (spec_ok _).2 ⟨⟨fun h => (by cases h), fun ⟨_, v, hv⟩ => absurd (hb.2 fun x hx => hq ▸ hv.bound hx) c⟩,
      fun _ h => (by cases h)⟩
  rename_i c
  let t : Vec 6 Fq := fun i => (s.val[i.val]!).val
  have ht : Has s.val 1536 (nth t) := ⟨hl, fun i hi => ⟨by
    rw [getElem!_pos s.val i (hl ▸ hi)]; exact (hb.1 c _ (List.getElem_mem _)).trans_eq hq, by rw [nth_lt t hi]⟩⟩
  have uniq (v : Vec 6 Fq) (hv : Holds s.val (List.ofFn v)) : v = t := List.ofFn_injective (hv.unique (holds_ofFn.2 ht))
  refine spec_bind (new_loop_spec ht.reads _ _) ?_
  rintro ⟨hi, lo⟩ ⟨g1, g2⟩
  step as ⟨pk, ep, el⟩
  step as ⟨s1, e1⟩
  have v1 : s1.val = hi.val := by rw [e1]; simp
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, SET_eq]
  have pl : pk.slice.val.length = 1952 := el.trans h3
  refine spec_bind (Mldsa.pk_encode_spec .MlDsa65 seed s1 _ ⟨by rw [v1]; exact hi.property.ge, fun i h j hj => by
    rw [v1, g1 i h j hj]; exact Fin.is_lt _⟩ pl.ge) fun r ⟨w1, _⟩ => ?_
  set rho := Rust.fixed 32 seed.val with hrho
  have es : bytes seed.val = List.ofFn rho := (ofFn_fixed 32 _ seed.property).symm
  have er : bytes r.val = (PK.of (rho, E rho) t).encode := by
    have e : Fips204.pkEncode (Mldsa.par .MlDsa65) (bytes seed.val) (Mldsa.vi s1.val _) = (PK.of (rho, E rho) t).encode := by
      rw [v1]; exact pkEncode_cells es g1
    rw [w1, e, PK.length_encode, List.take_zero, List.nil_append, List.drop_of_length_le (by simp [pl]), List.append_nil]
  have rl : r.val.length = 1952 := by simpa [PK.length_encode] using congrArg List.length er
  have ed : (Fips204.pkDecode Fips204.ml65 (bytes r.val)).1 = List.ofFn rho := by
    rw [er, PK.encode_form]
    rewrite [Fips204.pkDecode_fun]
    exact List.take_left' (by simp)
  refine spec_bind (Mldsa.public_expand_spec .MlDsa65 _) fun o ⟨o1, o2⟩ => ?_
  have dv : (alloc.vec.Vec.deref (⟨r⟩ : alloc.vec.Vec U8)).val = r.val := by simp [alloc.vec.Vec.deref]
  rw [dv] at o1 o2
  have o3 : o.isSome ↔ Ends rho := o1.trans ⟨fun h => by rw [Ends, ← ed]; exact h.2, fun h => ⟨rl, by rw [Ends, ← ed] at h; exact h⟩⟩
  cases o with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    exact (spec_ok _).2 ⟨⟨fun h => (by cases h), fun h => o3.2 h.1⟩, fun _ h => (by cases h)⟩
  | some k =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s fun _ _ => rfl)
    rw [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨⟨fun _ => ⟨o3.1 rfl, t, holds_ofFn.2 ht⟩, fun _ => rfl⟩, fun k' hk' v hv => ?_⟩
    obtain rfl := Option.some.inj hk'
    obtain rfl := uniq v hv
    obtain ⟨k1, k2⟩ := o2 k rfl
    obtain ⟨set, a, t1, tr⟩ := k
    obtain rfl : set = .MlDsa65 := k1
    obtain ⟨A, hA, hm⟩ := k2.2.1
    refine ⟨es, hv, er, rfl, k2, ⟨A, hm⟩, (matrixOf_eq hm).trans (E_stock rho (ed ▸ hA)).symm,
      ⟨lo.property.ge, fun i h => (g2 i h).1⟩, Mldsa.vq_ext fun i h => ?_⟩
    rw [(g2 i h).2, Vector.getElem_ofFn]
    refine congrArg Fips204.ntt (congrArg Vector.ofFn (funext fun j => ?_))
    rw [nth_lt _ (show 256 * i + j.val < 6 * 256 by omega)]
    exact congrArg (fun k => (low t k : Fq)) (Fin.ext (by simp [finProdFinEquiv]; omega))
end Refine.Gyre
