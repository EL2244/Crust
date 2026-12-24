import Refine.Nunatak.Proof.Keygen.Words
import Fips204.Proof.Model
import Common.Tools.Rounding
import Refine.Mldsa.Proof.Exact
import Refine.Mldsa.Proof.Keys
/-! # Pieces of t, and the public key -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

theorem app_flat (A : Vector (Vector Fips204.Rq 5) 6) (v : Vector Fips204.Rq 5) :
    Fips204.flat ((Fips204.matrixVectorNTT A (v.map Fips204.ntt)).map Fips204.intt) = (Fips204.toMat A).app (Fips204.flat v) := by
  rw [Fips204.applied]
  funext x
  refine Finset.sum_congr rfl fun j _ => congrArg (fun a => ringMul a _ j x.modNat) ?_
  exact (Fips204.intt_get _).symm
theorem flat_vq (l : List Mldsa.Poly) (n : ℕ) (c : Fin (n * 256)) :
    Fips204.flat (Mldsa.vq l n) c = (((l[c.val / 256]!).val[c.val % 256]!).val : Fq) := by
  simp only [Fips204.flat, Mldsa.vq, Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
theorem polys_inner (v : Slice U32) (x : Std.Array Mldsa.Poly 8#usize) (p : Usize) (hp : p.val < 8)
    (h : 256 * (p.val + 1) ≤ v.val.length) : nunatak.keygen.polys_loop0_loop0 ⟨0#usize, 256#usize⟩ v x p ⦃ y =>
      ∃ a : Mldsa.Poly, y = x.set p a ∧ ∀ j < 256, a.val[j]! = v.val[256 * p.val + j]! ⦄ := by
  unfold nunatak.keygen.polys_loop0_loop0
  have := v.property
  refine index_loop _ (fun k (y : Std.Array Mldsa.Poly 8#usize) => ∃ a : Mldsa.Poly, y = x.set p a ∧
    ∀ j < k, a.val[j]! = v.val[256 * p.val + j]!) _ _ _ x (by simp) ⟨x.val[p.val]!, set_same x p, by simp⟩ ?_ ?_
  · rintro j it it' y hj e ⟨a, rfl, ha⟩
    have hj : j.val < 256 := hj
    simp only [nunatak.keygen.polys_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with at_slice as ⟨w, hw⟩
    step as ⟨c, back, hc, hb⟩
    step as ⟨d, hd⟩
    have hc' : c = a := by rw [hc]; simp_lists
    refine ⟨_, rfl, d, by rw [hb, set_twice], fun k hk => ?_⟩
    rw [hd, hc']
    by_cases e : k = j.val
    · subst e; rw [← hi, ← hi1, ← hw]; simp_lists
    · rw [← ha k (by omega)]; simp_lists
  · rintro it it' y e h
    simp only [nunatak.keygen.polys_loop0_loop0.body, e, bind_tc_ok]; exact ⟨_, rfl, h⟩
theorem polys_spec (v : Slice U32) (n : Usize) (hn : n.val ≤ 8) (h : 256 * n.val ≤ v.val.length) :
    nunatak.keygen.polys v n ⦃ r => ∀ p < n.val, ∀ j < 256, (r.val[p]!).val[j]! = v.val[256 * p + j]! ⦄ := by
  unfold nunatak.keygen.polys nunatak.keygen.polys_loop0
  refine spec_mono (fill_loop _ (fun p (a : Mldsa.Poly) => ∀ j < 256, a.val[j]! = v.val[256 * p + j]!) _ _ _ (by simp)
    (by simpa using hn) ?_ ?_) fun r h p hp => h.1 p (by simp) hp
  · intro p it it' x _ hp e _ _
    simp only [nunatak.keygen.polys_loop0.body, e, bind_tc_ok]
    refine spec_bind (polys_inner v x p (by omega) (by omega)) ?_
    rintro y ⟨a, hy, ha⟩
    exact (spec_ok _).2 ⟨_, ha, by rw [hy]⟩
  · intro it it' x e; simp [nunatak.keygen.polys_loop0.body, e]
theorem at_push {T : Type} [Inhabited T] {l l' : List T} {x : T} (e : l' = l ++ [x]) (i : ℕ) (h : i ≤ l.length) :
    l'[i]! = if i < l.length then l[i]! else x := by
  subst e
  split
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left c]
  · obtain rfl : i = l.length := by omega
    simp
theorem values_spec (s : Slice Mldsa.Poly) (n : Usize) (hn : n.val ≤ 8) (h : n.val ≤ s.val.length) :
    nunatak.keygen.values s n ⦃ r => r.val.length = 256 * n.val ∧
      ∀ i < 256 * n.val, r.val[i]! = (s.val[i / 256]!).val[i % 256]! ⦄ := by
  unfold nunatak.keygen.values nunatak.keygen.values_loop0
  have big := usize_big
  step as ⟨m, hm⟩
  refine index_loop _ (fun p (v : alloc.vec.Vec U32) => v.val.length = 256 * p ∧
    ∀ i < 256 * p, v.val[i]! = (s.val[i / 256]!).val[i % 256]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' v hp e hv
    simp only [nunatak.keygen.values_loop0.body, e, bind_tc_ok]
    unfold nunatak.keygen.values_loop0_loop0
    refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U32) => v.val.length = 256 * p.val + k ∧
      ∀ i < 256 * p.val + k, v.val[i]! = (s.val[i / 256]!).val[i % 256]!) (fun v => v.val.length = 256 * (p.val + 1) ∧
      ∀ i < 256 * (p.val + 1), v.val[i]! = (s.val[i / 256]!).val[i % 256]!) _ _ _ (by simp) hv ?_ ?_)
      fun v' hv' => (spec_ok _).2 ⟨_, rfl, hv'⟩
    · rintro j it it' w hj e ⟨h1, h2⟩
      have hj : j.val < 256 := hj
      simp only [nunatak.keygen.values_loop0_loop0.body, e, bind_tc_ok]
      step with at_slice as ⟨a, ha⟩
      step with at_array as ⟨y, hy⟩
      step as ⟨w', hw⟩
      refine ⟨_, rfl, by simp [hw, h1]; omega, fun i hi => ?_⟩
      rw [at_push hw i (by omega)]
      split
      · exact h2 i (by omega)
      · rw [hy, ha, show i / 256 = p.val by omega, show i % 256 = j.val by omega]
    · intro it it' w e hw
      simp only [nunatak.keygen.values_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hw⟩
  · intro it it' v e hv
    simp only [nunatak.keygen.values_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hv⟩
theorem piece_inner (v : Slice U32) (x : Std.Array Mldsa.Poly 7#usize) (p : Usize) (hp : p.val < 7)
    (h : 256 * (p.val + 1) ≤ v.val.length) : nunatak.keygen.public_piece_loop0_loop0 ⟨0#usize, 256#usize⟩ v x p ⦃ y =>
      ∃ a : Mldsa.Poly, y = x.set p a ∧ ∀ j < 256, a.val[j]! = v.val[256 * p.val + j]! ⦄ := by
  unfold nunatak.keygen.public_piece_loop0_loop0
  have := v.property
  refine index_loop _ (fun k (y : Std.Array Mldsa.Poly 7#usize) => ∃ a : Mldsa.Poly, y = x.set p a ∧
    ∀ j < k, a.val[j]! = v.val[256 * p.val + j]!) _ _ _ x (by simp) ⟨x.val[p.val]!, set_same x p, by simp⟩ ?_ ?_
  · rintro j it it' y hj e ⟨a, rfl, ha⟩
    have hj : j.val < 256 := hj
    simp only [nunatak.keygen.public_piece_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with at_slice as ⟨w, hw⟩
    step as ⟨c, back, hc, hb⟩
    step as ⟨d, hd⟩
    have hc' : c = a := by rw [hc]; simp_lists
    refine ⟨_, rfl, d, by rw [hb, set_twice], fun k hk => ?_⟩
    rw [hd, hc']
    by_cases e : k = j.val
    · subst e; rw [← hi, ← hi1, ← hw]; simp_lists
    · rw [← ha k (by omega)]; simp_lists
  · rintro it it' y e h
    simp only [nunatak.keygen.public_piece_loop0_loop0.body, e, bind_tc_ok]; exact ⟨_, rfl, h⟩
theorem L_val : nunatak.params.L.val = 5 := by unfold nunatak.params.L; rfl
theorem K_val : nunatak.params.K.val = 6 := by unfold nunatak.params.K; rfl
theorem public_piece_spec (a : mldsa.ring.Matrix) (piece : Slice U32) {A : Mat} {s : ModPair} (ha : IsMat a A)
    (hs : IsPiece piece.val s) : nunatak.keygen.public_piece a piece ⦃ t => Below q t.val (tOf A s) ⦄ := by
  obtain ⟨T, hT, rfl⟩ := ha
  have hs := hs.has; have l := hs.1
  have big := usize_big
  unfold nunatak.keygen.public_piece nunatak.keygen.public_piece_loop0
  refine spec_bind (spec_mono (fill_loop _ (fun p (a : Mldsa.Poly) => ∀ j < 256, a.val[j]! = piece.val[256 * p + j]!) _ _ _
    (by simp) (by simp [L_val]) ?_ ?_) (P₁ := fun (r : Std.Array Mldsa.Poly 7#usize) => ∀ p < 5, ∀ j < 256, (r.val[p]!).val[j]! = piece.val[256 * p + j]!)
    fun r h p hp => h.1 p (by simp) (L_val ▸ hp)) fun inp hin => ?_
  · intro p it it' x _ hp e _ _
    rw [L_val] at hp
    simp only [nunatak.keygen.public_piece_loop0.body, e, bind_tc_ok]
    refine spec_bind (piece_inner piece x p (by omega) (by omega)) ?_
    rintro y ⟨a, hy, ha⟩
    exact (spec_ok _).2 ⟨_, ha, by rw [hy]⟩
  · intro it it' x e; simp [nunatak.keygen.public_piece_loop0.body, e]
  step as ⟨s1, es1⟩
  have es1' : s1.val = inp.val := by rw [es1]; simp
  step as ⟨s2, back, es2, eb⟩
  have red : Mldsa.AllRed s1.val 5 := ⟨by rw [es1']; simp, fun i hi j hj => by
    rw [es1', hin i hi j hj]; exact (hs.2 _ (by omega)).1⟩
  have l8 : s2.val.length = 8 := by rw [es2]; simp
  refine spec_bind (Mldsa.times_spec a T s1 s2 hT red (by omega)) ?_
  rintro s3 ⟨r1, r2, r3⟩
  have eo : (back s3).val = s3.val := by rw [eb]; exact Array.from_slice_val _ _ (by rw [r3.1, l8]; rfl)
  have ein : Fips204.flat (Mldsa.vq s1.val 5) = s.1 := funext fun c => by
    have := c.2
    rw [flat_vq, es1', hin _ (by omega) _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod, (hs.2 _ (by omega)).2, coeff, dif_pos c.2]
  step
  step as ⟨n0, _⟩
  step as ⟨n, hn⟩
  unfold nunatak.keygen.public_piece_loop1
  let f (i : ℕ) : Fq := if h : i < 6 * 256 then tOf (Fips204.toMat T) s ⟨i, h⟩ else 0
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => Has v.val k f) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < 1536 := hn ▸ hi
    simp only [nunatak.keygen.public_piece_loop1.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with at_array as ⟨b, hb⟩
    step with at_array as ⟨y, hy⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step with at_slice as ⟨w, hw⟩
    have ow := hs.2 i5.val (by omega)
    rw [← hw] at ow
    have ly : y.val < q := by rw [hy, hb, eo]; exact r1.2 _ (by omega) _ (by omega)
    refine spec_bind (Mldsa.add_spec _ _ ly ow.1) ?_
    rintro r ⟨lr, er⟩
    have := hv.1
    step as ⟨v', ev⟩
    refine ⟨_, rfl, hv.push ev lr ?_⟩
    have ey : (y.val : Fq) = (Fips204.toMat T).app s.1 ⟨i.val, hi⟩ := by
      rw [← ein, ← app_flat, ← r2, flat_vq, hy, hb, eo, h1, h2]
    simp only [f, dif_pos (show i.val < 6 * 256 from hi), tOf, Pi.add_apply]
    rw [er, ey, ow.2, coeff, dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun z => (Fips204.toMat T).app s.1 ⟨i.val, hi⟩ + s.2 z) (Fin.ext (by dsimp only; omega))
  · intro it it' v e hv
    simp only [nunatak.keygen.public_piece_loop1.body, e, bind_tc_ok, spec_ok]
    rw [hn] at hv
    exact ⟨_, rfl, hv.below fun i => dif_pos i.2⟩
theorem encode_split (ρ : Rho) (A : Mat) (t : Vector Fips204.Rq 6) :
    Fips204.pkEncode Fips204.ml65 (.ofFn ρ) (t.map (·.map fun x => (Fips204.power2Round x).1)) =
      (PK.of (ρ, A) (Fips204.flat t)).encode := by
  have b : Fips204.bitlen (2 ^ (Fips204.bitlen (Fips204.q - 1) - Fips204.d) - 1) = 10 := by decide
  rw [Fips204.pkEncode, PK.encode_form, ← Fips204.flatMap_bitPack 10 _ fun i => (Fin.is_lt _)]
  congr 1
  have e : (t.map (·.map fun x => (Fips204.power2Round x).1)).toList =
      (List.finRange 6).map fun i => t[i].map fun x => (Fips204.power2Round x).1 :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  erw [e]
  rw [List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  have r (j : Fin 256) := Fips204.power2Round_spec t[i][j]
  rw [Fips204.simpleBitPack_eq _ _ fun j => by
    have := r j
    rw [b]; simp only [Fin.getElem_fin, Vector.getElem_map] at this ⊢; omega, b]
  refine congrArg _ (funext fun j => ?_)
  have := r j
  have f : Fips204.flat t (finProdFinEquiv (i, j)) = t[i][j] := congrFun (Fips204.elt_flat t i) j
  have g : (Vector.map (fun x => (Fips204.power2Round x).1) t[i])[j] = (Fips204.power2Round t[i][j]).1 := by simp
  have lt : (Fips204.power2Round t[i][j]).1.toNat < 1024 := by have := this.2.2.1; omega
  show _ = (high (Fips204.flat t) (finProdFinEquiv (i, j))).val
  rw [g, high_form, f]
  rewrite [Fips204.power2Round_form] at lt ⊢
  exact (Nat.mod_eq_of_lt lt).symm
theorem low_split (t : Vector Fips204.Rq 6) :
    Fips204.flat (Fips204.modq (t.map (·.map fun x => (Fips204.power2Round x).2))) = modq (low (Fips204.flat t)) := by
  rw [Fips204.flat_modq]
  refine congrArg modq (funext fun c => ?_)
  have e (x : Fq) : (Fips204.power2Round x).2 = modpm x.val 8192 := by rewrite [Fips204.power2Round_fun]; rfl
  simp only [Fips204.flat, low_form, Fin.getElem_fin, Vector.getElem_map, e]
theorem split65 (rho : Std.Array U8 32#usize) (t : Slice Mldsa.Poly) (pk : Slice U8) (ht : Mldsa.AllRed t.val 6)
    (hp : pk.val.length = 1952) : mldsa.sign.split_public .MlDsa65 rho t pk ⦃ t0 r => Mldsa.AllRed t0.val 6 ∧
      t0.val.length = t.val.length ∧
      Mldsa.vq t0.val 6 = Fips204.modq ((Mldsa.vq t.val 6).map (·.map fun x => (Fips204.power2Round x).2)) ∧
      Mldsa.Written r.val pk.val 0 (Fips204.pkEncode Fips204.ml65 (bytes rho.val)
        ((Mldsa.vq t.val 6).map (·.map fun x => (Fips204.power2Round x).1))) ⦄ :=
  spec_mono (Mldsa.split_public_spec .MlDsa65 rho t pk ht (by rw [hp]; decide)) fun ⟨_, _⟩ h => ⟨h.1, h.2.1.1, h.2.2.1, h.2.2.2⟩
theorem split_public_spec (rho : Std.Array U8 32#usize) (t : Slice U32) {ρ : Rho} (A : Mat) {T : Vec 6 Fq}
    (hρ : bytes rho.val = rhoBytes ρ) (h : Below q t.val T) : nunatak.keygen.split_public rho t ⦃ pk t0 =>
      bytes pk.val = (PK.of (ρ, A) T).encode ∧ Below q t0.val (modq (low T)) ⦄ := by
  unfold nunatak.keygen.split_public
  obtain ⟨l, hv⟩ := below_iff.1 h
  refine spec_bind (polys_spec t _ (by rw [K_val]; omega) (by rw [K_val]; omega)) fun t1 h1 => ?_
  rw [K_val] at h1
  step as ⟨s, back, es, eb⟩
  step as ⟨s1, back1, es1, eb1⟩
  have e1 : s.val = t1.val := es
  have l1 : s1.val.length = 1952 := es1 ▸ (Array.repeat 1952#usize 0#u8).property
  have red : Mldsa.AllRed s.val 6 := ⟨by rw [e1]; simp, fun i hi j hj => by
    rw [e1, h1 i hi j hj, show (t.val[256 * i + j]!).val = _ from hv ⟨256 * i + j, by omega⟩]; exact ZMod.val_lt _⟩
  have ein : Fips204.flat (Mldsa.vq s.val 6) = T := funext fun c => by
    have := c.2
    rw [flat_vq, e1, h1 _ (by omega) _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod, hv c, ZMod.natCast_zmod_val]
  refine spec_bind (split65 rho s s1 red l1) ?_
  rintro ⟨s2, s3⟩ ⟨r1, r2, r3, r4⟩
  have w := r4.1
  rw [hρ, rhoBytes, encode_split ρ A, ein, List.drop_eq_nil_of_le (by rw [bytes_length, l1, PK.length_encode]),
    List.take_zero, List.nil_append, List.append_nil] at w
  have l3 : s3.val.length = 1952 := by rw [← bytes_length, w, PK.length_encode]
  have e3 : (back1 s3).val = s3.val := by rw [eb1]; exact Array.from_slice_val _ _ l3
  have e2 : (back s2).val = s2.val := by rw [eb]; exact Array.from_slice_val _ _ (by rw [r2, e1]; simp)
  step as ⟨s4, es4⟩
  step as ⟨v, ev⟩
  step as ⟨s5, es5⟩
  have e5 : s5.val = s2.val := by rw [es5, ← e2]; simp
  refine spec_bind (values_spec s5 _ (by rw [K_val]; omega) (by rw [K_val, e5]; exact r1.1)) ?_
  rintro v1 ⟨lv, hv1⟩
  rw [K_val] at lv hv1
  refine (spec_ok _).2 ⟨by rw [ev, es4, ← w, ← e3]; simp, below_iff.2 ⟨lv, fun c => ?_⟩⟩
  have := c.2
  rw [hv1 c (by omega), e5]
  refine val_of_cast (r1.2 _ (by omega) _ (Nat.mod_lt _ (by decide))) ?_
  rw [← flat_vq s2.val 6 c, r3, low_split, ein]
theorem expand_a_spec (rho : Std.Array U8 32#usize) {ρ : Rho} (hρ : bytes rho.val = rhoBytes ρ) :
    mldsa.sample.expand_a .MlDsa65 rho ⦃ m => IsMat m (expandA ρ) ⦄ :=
  spec_mono (Mldsa.expand_a_exact .MlDsa65 rho) fun _ h => ⟨_, h.1, by rw [hρ]; rfl⟩
/-- A piece is its two parts. -/
theorem isPiece_iff {a b : List U32} {s : ModPair} (h : a.length = 1280) : IsPiece (a ++ b) s ↔ IsPair a b s := by
  have e : List.ofFn (fun i => (pairVals s i).val) = List.ofFn (fun i => (s.1 i).val) ++ List.ofFn fun i => (s.2 i).val := by
    refine List.ext_getElem (by simp only [List.length_ofFn, List.length_append]) fun i h _ => ?_
    rw [List.length_ofFn] at h
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, pairVals, coeff]
    split
    · rfl
    · rw [dif_pos (by omega)]
  unfold IsPiece IsPair Below
  rw [e, nats_append]
  exact ⟨fun x => List.append_inj x (by rw [nats_length, List.length_ofFn, h]), fun x => by rw [x.1, x.2]⟩
theorem IsPiece.pair {l : List U32} {s : ModPair} (h : IsPiece l s) : IsPair (l.take 1280) (l.drop 1280) s :=
  (isPiece_iff (by have := h.length; simp; omega)).1 (by rwa [List.take_append_drop])

end Refine.Nunatak.Keygen
