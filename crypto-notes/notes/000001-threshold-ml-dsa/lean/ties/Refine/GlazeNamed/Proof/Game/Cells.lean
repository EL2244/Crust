import Refine.GlazeNamed.Statement.Programs
import Refine.Glaze.Proof.Retry
import Fips204.Proof.Model
/-! # The cells of a nonce -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cellsAt)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Fips204 (toVec toMat)

/-- A vector of polynomials, listed coefficient by coefficient. -/
theorem flat_list {α β : Type} {n : ℕ} (v : Vector (Vector α 256) n) (f : α → β) :
    (v.toList.flatMap fun w => w.toList.map f) = List.ofFn fun x : Fin (n * 256) => f (toVec v x) := by
  rw [List.ofFn_mul, ← Vector.ofFn_getElem (xs := v), Vector.toList_ofFn, List.flatMap_def, List.map_ofFn]
  refine congrArg _ (congrArg _ (funext fun i => List.ext_getElem
    (by simp only [Function.comp, List.length_map, Vector.length_toList, List.length_ofFn]) fun j h1 h2 => ?_))
  have hj : j < 256 := by rwa [List.length_ofFn] at h2
  simp only [Function.comp, List.getElem_map, Vector.getElem_toList, List.getElem_ofFn, toVec, Fin.getElem_fin, Vector.getElem_ofFn,
    Fin.coe_divNat, Fin.coe_modNat]
  congr 3 <;> omega
theorem same_matrix {A k} (h : SameMatrix A k) : toMat A = k.1.2 := funext fun r => funext fun s => funext fun x => h r s x

/-- The nonces of the code have the cells of the game, at both widths. -/
theorem sameCells (ten : Bool) (t A) (k : Public) (g f j) (hA : SameMatrix A k) : ∀ y ∈ Nonce.build (l := 5) (k := 6) t A (cellOf ten) g f j,
    ∀ w, Flat y.1.y w → y.1.cells = padList ten (cellsAt ten (Common.image k.1.2 w)) := by
  intro y e w hw
  obtain ⟨keep, i, e⟩ := retry_mem e
  obtain ⟨⟨n, j⟩, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨z, j'⟩, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain rfl := Option.some.inj e
  have e1 : toVec (.ofFn fun j : Fin 5 => z[j.val]!) = w.1 := funext fun x => by
    rw [hw.1 x, getElem!_pos (c := z[x.val / 256]!) _ (Nat.mod_lt _ (by norm_num))]; simp [toVec]
  have e2 : toVec (.ofFn fun j : Fin 6 => z[5 + j.val]!) = w.2 := funext fun x => by
    rw [hw.2 x, getElem!_pos (c := z[5 + x.val / 256]!) _ (Nat.mod_lt _ (by norm_num))]; simp [toVec]
  have im : Nonce.image A z = List.ofFn fun x => (Common.image k.1.2 w x).val := by
    rw [Nonce.image, flat_list, Fips204.matrixVectorNTT_intt, Fips204.toVec_eq, Fips204.flat_add, Fips204.flat_modq,
      ← Fips204.toVec_eq, ← Fips204.toVec_eq, ← Fips204.app_toMat, e1, e2, same_matrix hA]
    rfl
  show (Nonce.image A z).map _ = _
  replace keep : q - 1 ∉ Nonce.image A z := keep
  rw [im] at keep ⊢
  rw [List.map_ofFn, padList]
  refine congrArg _ (funext fun x => ?_)
  have := ZMod.val_lt (Common.image k.1.2 w x)
  have ne : (Common.image k.1.2 w x).val ≠ 8380416 := fun c => keep (List.mem_ofFn.2 ⟨x, c⟩)
  change _ < 8380417 at this
  cases ten <;> simp only [Function.comp, cellsAt, cellOf, ZMod.val_natCast, Bool.false_eq_true, if_false, if_true] <;> omega

end Refine.Glaze.Play
