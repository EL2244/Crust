import NistP.GoSmall.Seam.Targets
/-! # The layout of a lookup on arm64, where the digits lie inside the space, is among those of `Laid` -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link

def lookup : Call := ⟨"scan384", [.cells 0 186, .items 9] ++ (List.range 9).map (fun i => .cells (186 + 680 * i) 680) ++ [.int 8, .tab 5 0 32, .items 4, .dat 1, .dat 2, .dat 3, .dat 4, .int 0], 6, 0⟩
def lookupGiven : List Given := [{ content := .cells ((0, 0, 186) :: (List.range 9).map fun i => (1536 + i * 5440, 186 + 680 * i, 680)), size := some 50496 }, { content := .word 64 (.int 8) },
  { content := .table 5, slice := some (some 32) }, { content := .items [.dat 1, .dat 2, .dat 3, .dat 4], unit := 2, size := some 8, slice := some (some 4) }, { content := .word 64 (.int 0) }]
theorem lookup_bound : bind "384" A64.package A64.«scan384» none {} lookup = some (lookupGiven, none) := by decide +kernel

def goLay : Lay := ⟨6306, fun i => (0, 4096 + if i < 186 then 8 * i else 8 * i + 48), fun i => (0, if i = 0 then 4096 else if i = 3 then 4096 + 1496 else 2 ^ 20), fun _ => 0, fun _ => 256⟩

/-- STATUS: the digits may be the field of the space at byte 1496, as in Go. -/
theorem digits_inside : Laid (fun _ => 0) (fun i => if i = 5 then .table (.replicate 64 0) else .num 0) lookupGiven (fun _ => some 0) goLay ∧ goLay.object 3 = (goLay.object 0).plus 1496 := by
  have z (a u l) (h : ∀ x ∈ l, x = 0) : Lies (fun _ => some 0) a u l := fun i x e j _ => by rw [h x (List.mem_of_getElem? e)]; simp
  have runs : ∀ g' ∈ lookupGiven, ∀ r ∈ g'.runs, r ∈ (0, 0, 186) :: (List.range 9).map fun i => (1536 + i * 5440, 186 + 680 * i, 680) := by decide +kernel
  have each {P : ℕ → Given → Prop} (h : ∀ x ∈ lookupGiven.zipIdx, P x.2 x.1) i g (e : lookupGiven[i]? = some g) : P i g := h (g, i) (List.mem_zipIdx_iff_getElem?.2 e)
  have small (r) (hr : r ∈ (0, 0, 186) :: (List.range 9).map fun i => (1536 + i * 5440, 186 + 680 * i, 680)) :
      r.2.1 + r.2.2 ≤ 6306 ∧ (r = (0, 0, 186) ∨ 186 ≤ r.2.1 ∧ r.1 = 8 * r.2.1 + 48) := by revert r; decide +kernel
  refine ⟨⟨fun _ _ => z _ _ _ (by simp), fun i _ j _ n => ?_, fun i g e r hr => ?_, each ?_, fun _ _ _ _ _ _ => rfl, fun i g e d g' hg r hr t ht => ?_, fun i g e d g' hg r hr t ht => .inl ?_, each ?_⟩, rfl⟩
  · simp only [Apart, goLay]; split_ifs <;> omega
  · have s := small r (runs g (List.mem_of_getElem? e) r hr)
    have : i = 0 := each (P := fun i g => g.runs ≠ [] → i = 0) (by decide +kernel) i g e (List.ne_nil_of_mem hr)
    subst this
    refine ⟨s.1, fun t ht => ?_⟩
    rcases s.2 with rfl | s <;> simp only [goLay, At.plus, Prod.mk.injEq, true_and, ite_true] at * <;> split_ifs <;> omega
  · simp only [lookupGiven, List.zipIdx_cons, List.forall_mem_cons]
    refine ⟨z _ _ _ (by simp [Given.elements]), z _ _ _ (by simp [Given.elements]), z _ _ _ (by simp [Given.elements, Data.asTable]), z _ _ _ (by simp [Given.elements, value, Data.number]), z _ _ _ (by simp [Given.elements]), by simp⟩
  · have s := small r (runs g' hg r hr)
    have : i = 2 ∧ g.bytes (fun i => if i = 5 then .table (.replicate 64 0) else .num 0) = 512 ∨ i = 3 ∧ g.bytes (fun i => if i = 5 then .table (.replicate 64 0) else .num 0) = 8 :=
      each (P := fun i g => g.data → i = 2 ∧ g.bytes (fun i => if i = 5 then .table (.replicate 64 0) else .num 0) = 512 ∨ i = 3 ∧ g.bytes (fun i => if i = 5 then .table (.replicate 64 0) else .num 0) = 8) (by decide +kernel) i g e d
    rcases this with ⟨rfl, b⟩ | ⟨rfl, b⟩ <;> rw [b] <;> rcases s with ⟨s, rfl | q⟩ <;> refine .inr ?_ <;> (try dsimp only at ht) <;> simp only [goLay, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ite_false, ite_true] <;> split_ifs <;> omega
  · have : g.runs = (0, 0, 186) :: (List.range 9).map fun i => (1536 + i * 5440, 186 + 680 * i, 680) :=
      each (P := fun _ g => g.runs ≠ [] → g.runs = (0, 0, 186) :: (List.range 9).map fun i => (1536 + i * 5440, 186 + 680 * i, 680)) (by decide +kernel) i g e d
    exact ⟨r, this ▸ runs g' hg r hr, by omega, by omega⟩
  · simp [lookupGiven, List.zipIdx_cons]
end NistP.GoSmall.Seam
