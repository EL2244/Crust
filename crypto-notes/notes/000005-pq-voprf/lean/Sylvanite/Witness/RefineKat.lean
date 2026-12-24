import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Proof.Impl.Verified
import Sylvanite.Proof.Math.Fips202.Vectors
/-!
Known answers, checked by the kernel: for the suites V192 and B192 the Rust loads the evaluation key of
vectors/<suite>.json and returns the output that the Python reference computed (`Kat`), under the library's SHAKE256
(`shake_shipped`). Also lemmas on slices and on the tag hash.
-/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Witness
open Impl Hash Params Suites PrimeCert Spec.Sample
attribute [local instance] Hashing.shake

/-- Every short byte string is a slice. -/
theorem exists_str (l : List Byte) (h : l.length < 2 ^ 32) : ∃ s : Slice U8, bytesV s.val = l :=
  ⟨.from (l.map fun b => ⟨b⟩) (by rw [List.length_map]; scalar_tac), by
    rw [bytesV, Slice.from_val, List.map_map]; exact List.map_id _⟩

/-- The instance at which the theorems speak of SHAKE256 is the library's code. -/
theorem shake_shipped : Hashing.shake.toHasher = @Hasher.sponge_rs Perm.keccak_rs := rfl

open Shipped in
/-- On slices that hold `ek`, `tag` and `input`, the code loads the key and returns `out`. -/
def Kat (s : params.Suite) (ek tag input out : List Byte) : Prop :=
  ∃ cx, params_ctx.Ctx.new s = .ok cx ∧ ∀ a b c : Slice U8, bytesV a.val = ek → bytesV b.val = tag →
    bytesV c.val = input → ∃ key o, server.load_ek cx a = .ok (.Ok key) ∧
      server.evaluate cx key b c = .ok (.Ok o) ∧ encD (digestV o) = out

def hpN (id kind i : ℕ) (f : List (List Byte)) : ℕ :=
  wide (List.ofFn fun j : Fin 12 => shakeBlock (frame (tg id kind i) f) (j.castLE (by decide)))

def encN (n : ℕ) : List Byte := (digitsN 256 num(fpBytes) n).map (BitVec.ofNat 8)

def outN (id p g : ℕ) (kid : Digest) (tag x : List Byte) (z : ℕ) : List Byte :=
  encD (digest (shakeBlock (frame (tg id 2 0) [encD kid, tag, x, encN (powMod z g p)])))

attribute [local instance] Hashing.shake

theorem kat_of {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    {c : Nizk.ClientCfg P K} {k : Nizk.KeyCfg P} {h : C.Fits} {f : Consts.ProofFits c k} {s}
    (v : Verified s C h f) (kid : Digest) (key : P.Blk → ℕ) (tag : Consts.Tag P) (x : Short)
    (hv : Fin P.e → P.F) (z : ℕ) {ek out}
    (ht : Consts.toH P (fun _ i => C.hp shakeBlock 3 i.val [encD kid, tag.1.1]) = some hv)
    (hz : P.tagKey (fun b => key b) hv = z)
    (hk : ek = C.header ++ encD kid ++ (List.ofFn fun b => encN (key b % P.p)).flatten)
    (h1 : hpN C.id 1 0 [encD kid, tag.1.1, x.1] % P.p ≠ 0)
    (h2 : (z + hpN C.id 1 0 [encD kid, tag.1.1, x.1]) % P.p ≠ 0)
    (h3 : out = outN C.id P.p P.g kid tag.1.1 x.1 (z + hpN C.id 1 0 [encD kid, tag.1.1, x.1])) :
    Kat s ek tag.1.1 x.1 out := by
  obtain ⟨cx, e, -, -, wf, L, R, -⟩ := v
  refine ⟨cx, e, fun a b c ha hb hc => ?_⟩
  have ek' : ek = C.encEk kid fun b => key b := by
    rw [hk, Consts.encEk, encFs, List.flatMap, List.map_ofFn]
    simp only [Function.comp_def, encF, encN, ZMod.val_natCast]
  obtain ⟨r, er, -, hr⟩ := WP.spec_imp_exists (R.loadEk a)
  obtain ⟨key', rfl, rep⟩ := hr kid _ (ha.trans ek')
  obtain ⟨r, eo, -, hr⟩ := WP.spec_imp_exists (R.evaluate key' kid _ b c rep)
  have ep : pointOf C kid tag.1.1 x.1 = (hpN C.id 1 0 [encD kid, tag.1.1, x.1] : ℕ) := rfl
  obtain ⟨o, rfl, ho⟩ := (hr tag x hb hc).of_some (b := C.hf shakeBlock 2 0 [encD kid, tag.1.1, x.1,
      encF (P.chi (P.tagKey (fun b => key b) hv + pointOf C kid tag.1.1 x.1))]) (by
    refine (val_prf L.env kid _ tag x).trans (congrArg some ?_)
    refine (congrArg (Option.bind · _)
      ((congrArg (Consts.toH P) (L.env.eqs.ht kid tag)).trans ht)).trans ?_
    refine if_neg ?_
    show ¬ (pointOf C kid tag.1.1 x.1 = 0 ∨ P.tagKey _ hv + pointOf C kid tag.1.1 x.1 = 0)
    rw [ep, hz, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    exact fun h => h.elim h1 h2)
  refine ⟨key', o, er, eo, ?_⟩
  rw [ho, h3]
  rw [ep, hz, ← Nat.cast_add, Params.chi, ← Nat.cast_pow, encF, ZMod.val_natCast, outN, powMod_eq]
  rfl

theorem toH_untagged {P : Params} (he : P.e = 0) (r) : Consts.toH P r = some fun _ => 0 := by
  have : IsEmpty (Fin P.e) := by rw [he]; infer_instance
  rw [Consts.toH, if_pos (fun b => isEmptyElim b)]
  exact congrArg some (Subsingleton.elim ..)

/-- The squared norm of the short lift of `n`, on lists. -/
def shortSq (t t' : List ℤ) (p n : ℕ) : ℤ :=
  ((List.zipWith (fun x y => -1 * x + y) (ringMul t (t'.map fun c => (2 * (n * c) + p) / (2 * p)))
    ((n : ℤ) :: List.replicate (t'.length - 1) 0)).map (· ^ 2)).sum

theorem nsq_short {P : Params} {t t' : List ℤ} (h : P.t = Neg.ofList _ t) (h' : P.t' = Neg.ofList _ t')
    (l : t.length = P.d) (l' : t'.length = P.d) (μ : P.F) :
    Neg.nsq (P.short μ) = shortSq t t' P.p μ.val := by
  have d0 := NeZero.ne P.d
  have p0 : 0 < P.p := P.primep.out.pos
  have ne : (t'.map fun c : ℤ => (2 * (μ.val * c) + P.p) / (2 * P.p)) ≠ [] := by
    intro e; have := congrArg List.length e; simp at this; exact d0 (by rw [← l', this]; rfl)
  have lr : (ringMul t (t'.map fun c : ℤ => (2 * (μ.val * c) + P.p) / (2 * P.p))).length = P.d := by
    rw [Neg.length_ringMul _ ne, List.length_map, l']
  have lm : ((μ.val : ℤ) :: List.replicate (t'.length - 1) 0).length = P.d := by
    simp only [List.length_cons, List.length_replicate]; omega
  rw [shortSq, ← Neg.nsq_ofList (d := P.d) (by rw [List.length_zipWith, lr, lm, min_self])]
  congr 1
  rw [Neg.ofList_eq (by rw [List.length_zipWith, lr, lm, min_self]),
    Neg.horner_zipWith _ _ (lr.trans lm.symm),
    Neg.horner_ringMul _ (Neg.x_pow ℤ P.d) d0 _ (by rw [List.length_map, l']),
    ← Neg.ofList_eq l.le, ← Neg.ofList_eq (by rw [List.length_map, l']), ← h, Params.short]
  simp only [Neg.horner, Neg.horner_zero, mul_zero, add_zero]
  have : (Neg.ofCoeff fun i => round ((μ.val * Neg.coeff P.t' i : ℚ) / P.p) : P.Rd) =
      Neg.ofList P.d (t'.map fun c : ℤ => (2 * (μ.val * c) + P.p) / (2 * P.p)) := by
    rw [Neg.ofList]; congr 1; funext i
    have hi : i.val < t'.length := by rw [l']; exact i.2
    rw [h', Neg.ofList, Neg.coeff_ofCoeff, List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, _root_.round_eq]
    have : ((μ.val : ℚ) * (t'[i.val] : ℤ)) / P.p + 1 / 2 =
        ((2 * (μ.val * t'[i.val]) + P.p : ℤ) : ℚ) / ((2 * P.p : ℕ) : ℚ) := by
      push_cast; field_simp
    rw [this, Rat.floor_intCast_div_natCast]; push_cast; rfl
  rw [this]; push_cast; ring

theorem tagKey_two (P : Params) (he : P.e = 1) (k : P.Blk → ℕ) (h : ℕ) :
    P.tagKey (fun b => k b) (fun _ => h) = (k 0 + h * k ⟨1, by omega⟩ : ℕ) := by
  have : Unique (Fin P.e) := by rw [he]; infer_instance
  simp only [Params.tagKey, Params.mult, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    one_mul, Fintype.sum_unique, Nat.cast_add, Nat.cast_mul]
  congr 4
  exact Fin.ext (by have := (default : Fin P.e).2; simp; omega)

/-- The tag hash succeeds at the first try. -/
theorem toH_first {P : Params} (r : Fin 64 → Fin 12 → Word)
    (h : Neg.nsq (P.short (Consts.wideP P (r 0))) ≤ P.Fh2) :
    Consts.toH P (fun _ => r) = some fun _ => Consts.wideP P (r 0) := by
  have : Consts.firstShort P r = some (Consts.wideP P (r 0)) := by
    rw [Consts.firstShort, List.ofFn_succ, List.find?_cons_of_pos (by simpa using h)]
  simp [Consts.toH, this]

theorem kat_V192 : Kat suites.V192
    (Fips202.hex 141 0x0103ac7ca12d29703f0d73264d20db47af6700da2398522bb516894b04b7cdface63e6f236c1568ed026850d375510c24f173e2ce1913ec3e75527a31ccacd9281d4e822292d49c153a06e418cd9e0c5dd1b5eba8519f05a8ac5c53fccc25b415dbf6e09363d320399a318b9a4f8bf6641976d9b943059e76529ea20a482784b9bbc407a5b767db0741cb0cb12)
    (Fips202.hex 0 0x0) (Fips202.hex 7 0x696e7075742030)
    (Fips202.hex 56 0x34ad2c2816de1f4fcfeffdc50f1b3e48463a67fa259852c120271cb988f643d570ac5f055292bfe44433384e5e9f338824dc475f4c758688) :=
  let kid : Digest := ![954604968187362476#64, 7471269313296279155#64, 1636261673358842368#64, 7191961416403012489#64, 2796891871857013478#64, 1679774561437420933#64, 6190130886346878014#64]
  let key : Fin 1 → ℕ := ![5619978360402625830980156147270621222249844861769322420307938316131350121278081091895642158615311340170974124036101948510726487725463964594733400462065003599799195236037139589961211413128718606705447]
  kat_of SuiteId.V192.verified kid key ⟨⟨_, by decide⟩, fun _ => rfl⟩ ⟨_, by decide⟩ (fun _ => 0) (key 0)
    (toH_untagged rfl _) (by show ∑ b : Fin 1, _ = _; simp [Params.mult]; rfl)
    (by decide +kernel) (by simp only [hpN, shakeBlock_lanes]; decide +kernel)
    (by simp only [hpN, shakeBlock_lanes]; decide +kernel)
    (by simp only [hpN, outN, shakeBlock_lanes]; decide +kernel)

theorem kat_B192 : Kat suites.B192
    (Fips202.hex 141 0x0105fef87f53111fdfc02c97b4880c4b1f784e0bc884d97ca77d6ac4f75940c02ffafd66428603f9f05b05f805b9b9f4f2e58683de83c9984b7dc98ed833960b9558feb677240ee331643a8d09695d89d8c9708b1c33575232d3fa707c305cf9cec75884765367ed9b1e18249480ba1ef1db4610247be99cc093995e9c77247d99d26e8614faa91a42eeb4dc25)
    (Fips202.hex 0 0x0) (Fips202.hex 7 0x696e7075742030)
    (Fips202.hex 56 0x630f873ee8eacf3b3a035329321711b8452d22738fd6bed9eba4742a9b888c6079d6f27b8bbd6481d0e56ce0839ff04b1cd54e3e37256768) :=
  let kid : Digest := ![13897861134364440830#64, 8655719526034609964#64, 9054342849529121614#64, 18027839216007234666#64, 6625068845394716413#64, 16569575057559779333#64, 9028477869262537606#64]
  let key : Fin 1 → ℕ := ![11320934148851722726845120392570851571219502194467563896122568511193393978514811103222508671369203368141041806918566148319419673523992817811227682436574916755883520596973223716348976655503972153986761]
  kat_of SuiteId.B192.verified kid key ⟨⟨_, by decide⟩, fun _ => rfl⟩ ⟨_, by decide⟩ (fun _ => 0) (key 0)
    (toH_untagged rfl _) (by show ∑ b : Fin 1, _ = _; simp [Params.mult]; rfl)
    (by decide +kernel) (by simp only [hpN, shakeBlock_lanes]; decide +kernel)
    (by simp only [hpN, shakeBlock_lanes]; decide +kernel)
    (by simp only [hpN, outN, shakeBlock_lanes]; decide +kernel)

end Sylvanite.Witness
