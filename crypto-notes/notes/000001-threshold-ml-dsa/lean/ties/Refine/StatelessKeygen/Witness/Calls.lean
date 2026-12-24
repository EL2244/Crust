import Refine.StatelessKeygen.Statement.Bodies
import Refine.Stateless.Witness.Outside
/-! # Outside calls that meet the laws -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nunatak_stateless
open Refine.Stateless.Witness (ones ones_gives exLasting)

/-- n zero bytes. -/
def blank (n : ℕ) (h : n < 2 ^ 32 := by norm_num) : alloc.vec.Vec U8 :=
  .from (List.replicate n 0#u8) (by have := usize_big; simp; omega)
theorem blank_val (n h) : (blank n h).val = List.replicate n 0#u8 := by simp [blank]
theorem blank_bytes (n h) : bytes (blank n h).val = zeros n := by rw [blank_val, bytes, List.map_replicate]; rfl
theorem blank_length (n h) : (blank n h).val.length = n := by rw [blank_val, List.length_replicate]
theorem arr_zero (N : Usize) : bytes (arr N 0).val = zeros N.val := by
  rw [bytes_arr]; exact List.ext_getElem (by simp [zeros]) (by simp [zeros])

/-- Hashes and MACs of zeros, streams of ones, and signatures that always verify. -/
def calls : Calls where
  rules := 1
  view := 0
  prf := 1
  mac := 0
  coin := 1
  lasting := 0
  kemKey _ := zeros 1568
  kemValid _ := true
  encaps _ _ := some (zeros 1568, zeros 32)
  decaps _ _ := some (zeros 32)
  nameOf _ := zeros 64
  secretName _ := some (zeros 64)
  sign _ _ _ := some (zeros 3309)
  verify _ _ _ := true
/-- Calls that give these values. -/
@[reducible] def outside : Outside where
  toSigning := { Stateless.Witness.ext ⟨0, 0, 0, 0, 0⟩ with oracle_derive := fun _ _ _ => ok (arr 32#usize 1) }
  coin_stream _ := ok ones
  kem_public _ := ok (blank 1568)
  kem_valid _ := ok true
  encapsulate _ _ := ok (some (blank 1568, arr 32#usize 0))
  decapsulate _ _ := ok (some (arr 32#usize 0))
  identity_hash _ := ok (arr 64#usize 0)
  secret_hash _ := ok (some (arr 64#usize 0))
  sign _ _ _ := ok (some (blank 3309))
  verify _ _ _ := ok true

theorem serves (n : ℕ) : Nunatak.Rule.modq.Serves (fun _ => 1) 0 n :=
  fun _ _ => ⟨0, (by decide : 1 + 256 * 1 + 65536 * (1 % 128) < q)⟩
theorem kem : @KemRuns outside ⟨calls.kemKey, calls.kemValid, calls.encaps, calls.decaps⟩ :=
  @KemRuns.mk outside _ (fun _ => (spec_ok _).2 ⟨blank_bytes _ _, blank_length _ _⟩) (fun _ => (spec_ok _).2 rfl)
    (fun _ _ => (spec_ok _).2 ⟨by simp only [Option.map_some, blank_bytes, arr_zero]; rfl, by rintro _ ⟨⟩; exact blank_length _ (by norm_num)⟩)
    fun _ _ => (spec_ok _).2 (by simp only [Option.map_some, arr_zero]; rfl)
theorem laws : @Laws outside calls := @Laws.mk outside calls ((spec_ok _).2 rfl)
  (fun _ _ _ _ _ => (spec_ok _).2 (bytes_arr _ _)) (fun _ _ _ _ => (spec_ok _).2 (bytes_arr _ _))
  (fun _ _ _ _ _ => (spec_ok _).2 ones_gives) (fun _ _ _ _ _ => (spec_ok _).2 (bytes_arr _ _))
  (fun _ _ _ _ _ => (spec_ok _).2 (bytes_arr _ _)) (fun _ => (spec_ok _).2 ones_gives)
  (fun _ _ _ _ => (spec_ok _).2 (exLasting _).choose_spec) (fun s _ _ v hs hv => Nunatak.hash_uniform_spec s hs v hv)
  ⟨fun _ _ _ => serves _, fun _ _ => serves _⟩ (@KemRuns.key outside _ kem) (@KemRuns.valid outside _ kem)
  (@KemRuns.encaps outside _ kem) (@KemRuns.decaps outside _ kem) (fun _ _ => (spec_ok _).2 (arr_zero _))
  (fun _ => (spec_ok _).2 (congrArg some (arr_zero _)))
  (fun _ _ _ => (spec_ok _).2 ⟨congrArg some (blank_bytes _ _), by rintro _ ⟨⟩; exact blank_length _ (by norm_num)⟩) fun _ _ _ => (spec_ok _).2 rfl

end Refine.StatelessKeygen.Witness
