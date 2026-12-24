import NistP.GoSmall.Trace.Link.Served
import NistP.GoSmall.Asm.Pairs
import NistP.GoSmall.Asm.PairsLoops
import NistP.GoSmall.Asm.PairsScan
import NistP.GoSmall.Asm.PairsFine
/-! # The field pairs -/
namespace NistP.GoSmall.Trace.Link
open Isa

def pairsAbi (u : String) : Asm.Abi := if u = "scan" ∨ u = "sum" ∨ u = "move" then { a64 := false } else { a64 := false, guard := true, below := 24 }

/-- STATUS: for P-384 in pairs (AVX2), the relations `unit` and `look` are those of the units. -/
theorem pairs384_served : Served (pairs false) params384.p Asm.avx2 pairsAbi := fun env hl =>
  ⟨by simp only [pairs, List.forall_mem_cons]; exact ⟨named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.mulPairs384_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.sumPairs384_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.movePairs384_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.doublePairs384_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.stepPairs384_ok hl), nofun⟩,
    named (P := (Asm.Looks env _ · _ _ _)) (Asm.scanPairs384_ok hl)⟩

/-- STATUS: for P-521 in pairs (AVX2), the relations `unit` and `look` are those of the units. -/
theorem pairs521_served : Served (pairs true) params521.p Asm.avx2 pairsAbi := fun env hl =>
  ⟨by simp only [pairs, List.forall_mem_cons]; exact ⟨named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.mulPairs521_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.sumPairs521_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.movePairs521_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.doublePairs521_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.stepPairs521_ok hl), nofun⟩,
    named (P := (Asm.Looks env _ · _ _ _)) (Asm.scanPairs521_ok hl)⟩

theorem pairs_inside (big) (u l t) (e : (pairs big).task u (fun _ => 0) l = some t) : u ∈ (pairs big).units ∧ l.length ≤ 16 := by
  simp only [pairs, Pairs.task, Planes.blocks] at e ⊢
  split at e <;> (try split_ifs at e) <;> cases e <;> simp [*]

theorem pairs_total {big p} [Fact p.Prime] (S : Served (pairs big) p Asm.avx2 pairsAbi) (g0 : ((pairs big).scale : ZMod p) ≠ 0) : Total (pairs big) p := by
  have f := pairs_fine big
  have unit := S.unit f (by cases big <;> decide) (by simp) (by cases big <;> decide) (by cases big <;> decide) (pairs_inside big)
  have one (c) (k : ℕ) (h : (((pairs big).read (.ofNat 64 k :: .replicate ((pairs big).planes - 1) 0)).zip ((pairs big).range c)).all (fun x => x.2.1 ≤ x.1 && x.1 ≤ x.2.2)) (hk : k < 2) :
      (pairs big).Holds p c (.ofNat 64 k :: .replicate ((pairs big).planes - 1) 0) ((pairs big).scale * k) := by
    refine ⟨by cases big <;> rfl, List.forall₂_iff_zip.2 ⟨((f.ranges c).1.trans (by cases big <;> rfl)).symm, fun m => by simpa using List.all_eq_true.1 h _ m⟩, ?_⟩
    cases big <;> interval_cases k <;> simp [pairs, Vector.read, List.replicate, List.range_succ, Int.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have all : ∀ v, ∃ z, (pairs big).Holds p 16 z v := by
    cases big <;> exact full unit (u := "sum") (l := [0, 4, 8, 1, 0]) rfl (by decide) rfl rfl
      (fun _ _ => holds_mono f (by decide +kernel)) (by simpa using one _ 0 (by decide +kernel) (by decide)) (one _ 1 (by decide +kernel) (by decide)) (by simpa using g0)
  refine ⟨unit, fun _ c hc v => (all v).imp fun _ => holds_mono f (by revert c; cases big <;> decide +kernel), fun len off n l s e x hx => ?_, fun _ x y o m => by cases big; exacts [Words.Vamd64.weaves384 _ m rfl, Words.Vamd64.weaves521 _ m rfl]⟩
  simp only [pairs, Pairs.scan] at e ⊢
  generalize (if big then _ else 8) = L at e ⊢
  split at e <;> (try split_ifs at e) <;> cases e <;> simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx <;> casesm* _ ∨ _, ∃ _, _, _ ∧ _ <;> subst_vars <;>
    simp [Pairs.el, inPlanes]

theorem total_pairs384 : Total (pairs false) P384.p := pairs_total pairs384_served (by simp [pairs])
theorem total_pairs521 : Total (pairs true) P521.p := pairs_total pairs521_served (by exact_mod_cast SmallBase.two_ne (C := P521))

end NistP.GoSmall.Trace.Link
