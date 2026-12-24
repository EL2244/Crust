import Refine.Serac.Proof.Honest.Base
import Refine.SeedEngine.Proof.Relay.Codes
/-! # D: the pads of Mask cancel -/
noncomputable section
namespace Refine.Serac.Proof.Honest
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (Pads)
open Refine.NunatakCores.Proof.Honest (Paired cancel mem_listed sum_listed sum_others mapM_map)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)

instance wideP_neZero : NeZero wideP := ⟨by unfold wideP; norm_num⟩

/-- The pad modulo P from a stream. -/
def padP (t : Tape) : Fp := ((belowWide t 0).getD default).1

theorem fold_mask {P : Pads} : ∀ {L : List ℕ} {x y : Fp},
    L.foldlM (fun x l => (belowWide (P.tape "serac/mask" 0 l) 0).map fun π => x + P.sign l * (π.1 : Fp)) x = some y →
    y = x + (L.map fun l => (P.sign l : Fp) * padP (P.tape "serac/mask" 0 l)).sum
  | [], _, _, e => by cases e; simp
  | l :: L, x, y, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨z, ez, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨π, eπ, rfl⟩ := Option.map_eq_some_iff.1 ez
    rw [fold_mask e]
    simp only [List.map_cons, List.sum_cons, padP, eπ, Option.getD_some, add_assoc]

theorem pBytes_one (x : Fp) : pBytes [x] = pack 49 [x.val] := rfl
theorem pack_one_length (x : ℕ) : (pack 49 [x]).length = 7 := by simp [pack, le]
theorem unpackP_one (x : Fp) : unpackP 1 (pack 49 [x.val]) = some [x.val] := by
  have lt : x.val < wideP := ZMod.val_lt x
  have h := Batch.Proof.Codes.unpack_pack (w := 49) (l := [x.val]) (by
    intro v hv; simp at hv; subst hv; exact lt.trans (by unfold wideP q; norm_num))
  simp only [List.length_singleton] at h
  simp [unpackP, h, Option.filter, lt]

theorem zip_map_self {α β : Type} (l : List α) (f : α → β) : l.zip (l.map f) = l.map fun a => (a, f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The sum modulo P of the values as numbers. -/
theorem val_sum {ι : Type} (l : List ι) (x : ι → Fp) : (l.map fun i => (x i).val).sum % wideP = (l.map x).sum.val := by
  have : ((((l.map fun i => (x i).val).sum : ℕ)) : Fp) = (l.map x).sum := by
    rw [Nat.cast_list_sum, List.map_map]; exact congrArg List.sum (List.map_congr_left fun i _ => ZMod.natCast_zmod_val _)
  rw [← this, ZMod.val_natCast]

theorem mask_cancels {g S sh layer} (h : Team g S sh layer) (d : Bytes) (point : ℕ → Fp) (b m more : ℕ → Bytes) (answers : List Bytes)
    (hb : ∀ j ∈ members S, (b j).length = stageEnd g.profile S j)
    (hm : ∀ j ∈ members S, maskMessage (sh j) (layer j) S d (point j) = some (m j))
    (ha : Rising S (fun j => b j ++ m j) more answers) :
    maskReply g.profile S answers = some (pack 49 [(sumOver S fun j => weight pointP 0 S j * point j).val]) := by
  have hP := h.paired d
  set P : ℕ → Pads := fun j => padsOf (sh j) (layer j) S d
  have form : ∀ j ∈ members S, m j = pack 49 [(point j * weight pointP 0 S j +
      ((P j).others.map fun l => ((P j).sign l : Fp) * padP ((P j).tape "serac/mask" 0 l)).sum).val] := fun j hj => by
    obtain ⟨y, ey, e⟩ := Option.map_eq_some_iff.1 (hm j hj)
    have f := fold_mask (P := P j) (L := (P j).others) (x := point j * weight pointP 0 S j) (y := y) (by simpa [maskMessage, P, h.me hj] using ey)
    rw [← e, f, pBytes_one]
  have each : ∀ j ∈ listed S, unpackP 1 (((b j ++ m j ++ more j).drop (stageEnd g.profile S j)).take 7) =
      some [(point j * weight pointP 0 S j + ((P j).others.map fun l => ((P j).sign l : Fp) * padP ((P j).tape "serac/mask" 0 l)).sum).val] :=
    fun j hj => by
      have hj := mem_listed.1 hj
      rw [List.append_assoc, List.drop_left' (hb j hj), form j hj, List.take_left' (pack_one_length _), unpackP_one]
  rw [maskReply, ha, zip_map_self, List.mapM_map, mapM_map _ (fun j => [(point j * weight pointP 0 S j +
      ((P j).others.map fun l => ((P j).sign l : Fp) * padP ((P j).tape "serac/mask" 0 l)).sum).val]) fun j hj => by
    simpa [Function.comp] using each j hj, Option.map_some]
  refine congrArg (fun v => some (pack 49 [v])) ?_
  have e0 : ((fun x : List ℕ => x[0]!) ∘ fun j => [(point j * weight pointP 0 S j +
      ((P j).others.map fun l => ((P j).sign l : Fp) * padP ((P j).tape "serac/mask" 0 l)).sum).val]) = fun j => (point j * weight pointP 0 S j +
      ((P j).others.map fun l => ((P j).sign l : Fp) * padP ((P j).tape "serac/mask" 0 l)).sum).val := by
    funext j; simp
  rw [List.map_map, e0]
  rw [val_sum (listed S) (fun j => point j * weight pointP 0 S j + ((P j).others.map fun l => ((P j).sign l : Fp) * padP ((P j).tape "serac/mask" 0 l)).sum)]
  congr 1
  rw [sum_listed, Finset.sum_add_distrib, cancel hP (fun j l => padP ((P j).tape "serac/mask" 0 l)) fun j hj l hl => by rw [hP.tape j hj l hl],
    add_zero, sumOver]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Refine.Serac.Proof.Honest
