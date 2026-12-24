import Refine.Frazil.Proof.View.Base
import Refine.Mldsa.Proof.Ntt
import Fips204.Proof.Transform
import Fips204.Proof.Streams
import Refine.MoulinCore.Proof.Fips.Expand
import Refine.MoulinCore.Proof.Fips.OnBytes
import Refine.MoulinCore.Proof.Pick.Table
import Common.Hops.Proof.ExpandA.Transform
/-! # The product with A, and the table of offsets -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.key (Group)
open Common (Bytes Mat Vec)
open Refine.Mldsa (read Gives)
open _root_.Moulin (Digits phase)
open View
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false

namespace View
theorem flat_get {T : Type} [Inhabited T] (l : List (Array T 256#usize)) : (l.flatMap (·.val)).length = 256 * l.length ∧
    ∀ n < 256 * l.length, (l.flatMap (·.val))[n]! = (l[n / 256]!).val[n % 256]! := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have la : a.val.length = 256 := a.property
    refine ⟨by simp only [List.flatMap_cons, List.length_append, ih.1, la, List.length_cons]; omega, fun n hn => ?_⟩
    rw [List.flatMap_cons]
    by_cases c : n < 256
    · rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]
      simp [List.getElem?_append_left (la ▸ c)]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 256 := ⟨n - 256, by omega⟩
      have := ih.2 m (by simp at hn; omega)
      rw [Nat.add_div_right _ (by norm_num), Nat.add_mod_right, List.getElem!_cons_succ, ← this]
      simp [List.getElem?_append_right, la]
theorem below_get {ty : UScalarTy} {m n : ℕ} {l : List (UScalar ty)} {x : Fin n → ZMod m} :
    Below m l x ↔ l.length = n ∧ ∀ i : Fin n, (l[i.val]!).val = (x i).val := by
  refine ⟨fun h => ⟨h.length, fun i => ?_⟩, fun ⟨h, e⟩ => List.ext_getElem (by simp [h]) fun i a b => ?_⟩
  · have := List.getElem_of_eq h (i := i.val) (by simp [h.length])
    rw [getElem!_pos l _ (by simp [h.length])]
    simpa [nats] using this
  · have hi : i < n := by simpa using b
    have := e ⟨i, hi⟩
    rw [getElem!_pos l _ (by omega)] at this
    simpa [nats] using this
/-- The stream of each entry holds enough values, and they are the transform of the entry. -/
theorem expands {ρ : Fin 32 → Fin 256} {M} (h : Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn ρ) = some M) :
    Refine.Moulin.Fips.Expands Refine.MoulinCore.Keccak.standard ρ (Fips204.toMat M) := fun r s => by
  have full := (Fips204.Streams.bounded_holds Fips204.real ρ Refine.Mldsa.used (by decide) M h).1
  have h' : Fips204.expandA Fips204.ml65 Fips204.real ⟨256, 481, 448, 1000⟩ (List.ofFn ρ) = some M :=
    Fips204.expandA_keeps (p := Fips204.ml65) (X := Fips204.real) (List.ofFn ρ) Refine.Mldsa.used ⟨256, 481, 448, 1000⟩
      ⟨le_rfl, le_rfl, by decide, le_rfl⟩ M h
  have one := (Fips204.every_eq_some _ _).1 ((Fips204.every_eq_some _ _).1 h' r) s
  obtain ⟨v, hv, e⟩ := (Fips204.Streams.tie Fips204.real (Fips204.Streams.input (ρ, r, s)) 256 481 1000).1 (full r s)
  have ev : v = M[r][s] := Option.some.inj (hv.symm.trans one)
  refine ⟨Fips204.Streams.stream Fips204.real (ρ, r, s), fun i => ?_, full r s, ?_⟩
  · have : Fips204.Streams.input (ρ, r, s) = Refine.Moulin.Fips.entryInput ρ r s := by
      simp [Fips204.Streams.input, Refine.Moulin.Fips.entryInput, Fips204.integerToBytes]
    simp only [Fips204.Streams.stream, this]; rfl
  · rw [Refine.MoulinCore.Bytewise.ntt_eq]
    have : Fips204.toMat M r s = Common.ExpandA.intt (Common.ExpandA.rej (Fips204.Streams.stream Fips204.real (ρ, r, s))) :=
      funext fun k => by rw [Fips204.toMat, ← ev]; exact (e k).2
    rw [this, Common.ExpandA.rightInverse]
end View

variable [X : Ext]
theorem offsets_spec {aes} (hX : Real X aes) (g : Group) {R} (hg : GroupOn R g) : view.offsets g ⦃ t => HasTable t g ⦄ := by
  have lp := hg.pk.1
  simp only [view.offsets, lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step as ⟨s, hs, ls⟩
  have ls : s.val.length = 32 := by simpa using ls
  step as ⟨s2, h2⟩
  have e : List.ofFn (fixed 32 ((Array.repeat 32#usize 0#u8).from_slice s2).val) = rho g := by
    rw [Array.from_slice_val _ _ (by simpa [h2] using ls), h2, ofFn_fixed _ _ ls, hs, rho]
    simp [List.slice, bytes_take]
  have ex := expands (e ▸ hg.matrix.1)
  rw [← hX.hashes] at ex
  exact spec_bind (Refine.Moulin.Fips.expand_spec _ ex) fun m hm => Refine.Moulin.Steer.new_spec hm
theorem times_spec (g : Group) {R} (hg : GroupOn R g) (v : Slice U32) (x : Vec 5 Common.Fq) (hv : Below Common.q v.val x) :
    view.times g v ⦃ r => Below Common.q r.val ((matrix g).app x) ⦄ := by
  obtain ⟨lv, ev⟩ := below_get.1 hv
  have big := usize_big
  simp only [view.times, lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair, core.slice.SliceArray.as_flattened_mut,
    core.slice.SliceArray.as_flattened]
  rw [dif_pos (by rw [(flat_get _).1]; simp; omega)]
  simp only [bind_tc_ok, uncurry_apply_pair]
  step with core.slice.Slice.copy_from_slice.step_spec as ⟨s2, h2⟩
  · rw [Slice.length, Slice.length, Slice.from_val, (flat_get _).1, lv]; simp
  generalize hy : Array.to_slice (Array.from_slice _ _) = y
  have ly : y.val.length = 5 := by rw [← hy]; simp
  have ey : ∀ i < 5, ∀ k < 256, (y.val[i]!).val[k]! = v.val[256 * i + k]! := fun i hi k hk => by
    rw [← hy, to_slice_val, Array.from_slice_val _ _ (by simp), Slice.from_val, getElem!_pos _ i (by simpa using hi), List.getElem_mapIdx,
      dif_pos (by simp [h2]; omega)]
    simp [h2, hk]
  have ex : Fips204.flat (Refine.Mldsa.vq y.val 5) = x := funext fun n => by
    have := n.isLt
    simp only [Fips204.flat, Refine.Mldsa.vq, Refine.Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
    rw [ey _ (by omega) _ (by omega), Nat.div_add_mod, ev n, ZMod.natCast_zmod_val]
  have red : Refine.Mldsa.AllRed y.val 5 := ⟨ly.ge, fun i hi k hk => by
    rw [ey i hi k hk]; exact (ev ⟨256 * i + k, by omega⟩).trans_lt (ZMod.val_lt _)⟩
  refine spec_bind (Refine.Mldsa.times_spec g.a (hat g) y _ hg.matrix.2 red (by simp)) fun s ⟨hr, hs, same⟩ => ?_
  have ls : s.val.length = 6 := by simpa using same.1
  rw [dif_pos (by rw [(flat_get _).1]; simp; omega), bind_tc_ok]
  refine spec_mono (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 _ fun _ _ => rfl) fun r e => ?_
  rw [show r.val = r.slice.val from rfl, ← e, Slice.from_val, to_slice_val, Array.from_slice_val _ _ (by simpa using ls)]
  refine below_get.2 ⟨by rw [(flat_get _).1, ls], fun n => ?_⟩
  have := n.isLt
  have e := congrFun (congrArg Fips204.flat hs) n
  rw [Fips204.matrixVectorNTT_intt, Fips204.flat_matrixVector, ex] at e
  have e2 : (matrix g).app x n = ((s.val[n.val / 256]!).val[n.val % 256]!.val : Common.Fq) := by
    refine Eq.trans ?_ (e.symm.trans ?_)
    · simp only [Common.Mat.app, matrix]
      refine Finset.sum_congr rfl fun j _ => congrArg (fun a => Common.ringMul a _ j _) (funext fun k => ?_)
      simp only [Fips204.toMat, Fips204.untransform, Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]
    · simp only [Fips204.flat, Refine.Mldsa.vq, Refine.Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
  rw [(flat_get _).2 _ (by omega), e2, ZMod.val_natCast, Nat.mod_eq_of_lt (hr.2 _ (by omega) _ (by omega))]

end Refine.Frazil.Proof
