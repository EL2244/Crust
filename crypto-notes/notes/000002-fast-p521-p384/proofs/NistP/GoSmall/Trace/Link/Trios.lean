import NistP.GoSmall.Trace.Link.Served
import NistP.GoSmall.Asm.TriosRuns
import NistP.GoSmall.Asm.TriosLoops
import NistP.GoSmall.Asm.TriosScan
import NistP.GoSmall.Asm.TriosFine
import NistP.GoSmall.Asm.Either
/-! # The field trios -/
namespace NistP.GoSmall.Trace.Link
open Isa

/-- The word sve is 1 on cores with SVE2. -/
def triosAbi (sve : ℕ) (u : String) : Asm.Abi := if u = "scan" ∨ u = "sum" ∨ u = "move" then { a64 := true } else { a64 := true, below := 32, fixed := [(186, .ofNat 64 sve)] }
theorem either {env sve l A V m u} (h : ∀ {env}, Isa.Core.Loaded env Asm.armv8 → Asm.Performs env Asm.armv8 l A V m u) (hl : Isa.Core.Loaded env (Asm.armFor sve)) : Asm.Performs env (Asm.armFor sve) l A V m u := by
  revert hl; unfold Asm.armFor; split <;> intro hl; exacts [h hl, .full hl h]
theorem either' {env sve l A V m} (h : ∀ {env}, Isa.Core.Loaded env Asm.armv8 → Asm.Looks env Asm.armv8 l A V m) (hl : Isa.Core.Loaded env (Asm.armFor sve)) : Asm.Looks env (Asm.armFor sve) l A V m := by
  revert hl; unfold Asm.armFor; split <;> intro hl; exacts [h hl, .full hl h]

/-- STATUS: for P-384 in trios (NEON or SVE2), the relations `unit` and `look` are those of the units. -/
theorem trios384_served : ∀ sve < 2, Served trios384 params384.p (Asm.armFor sve) (triosAbi sve) := fun sve hs env hl =>
  ⟨by simp only [trios384, Trios.vector, List.forall_mem_cons]; exact ⟨named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.Arm.products384_ok sve hs hl), named (P := (Asm.Performs env _ · _ _ _ _)) (either Asm.Arm.sum384_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (either Asm.Arm.move384_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.Arm.double384_ok sve hs hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.Arm.steps384_ok sve hs hl), nofun⟩,
    named (P := (Asm.Looks env _ · _ _ _)) (either' Asm.Arm.scan384_ok hl)⟩

/-- STATUS: for P-521 in trios (NEON or SVE2), the relations `unit` and `look` are those of the units. -/
theorem trios521_served : ∀ sve < 2, Served trios521 params521.p (Asm.armFor sve) (triosAbi sve) := fun sve hs env hl =>
  ⟨by simp only [trios521, Trios.vector, List.forall_mem_cons]; exact ⟨named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.Arm.products521_ok sve hs hl), named (P := (Asm.Performs env _ · _ _ _ _)) (either Asm.Arm.sum521_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (either Asm.Arm.move521_ok hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.Arm.double521_ok sve hs hl), named (P := (Asm.Performs env _ · _ _ _ _)) (Asm.Arm.steps521_ok sve hs hl), nofun⟩,
    named (P := (Asm.Looks env _ · _ _ _)) (either' Asm.Arm.scan521_ok hl)⟩

theorem trios_inside {c L w r} (u l t) (e : (Trios.vector c L w r).task u (fun _ => 0) l = some t) : u ∈ (Trios.vector c L w r).units ∧ l.length ≤ 16 := by
  simp only [Trios.vector] at e ⊢
  split at e <;> (try split_ifs at e) <;> first | (cases e; done) | simp [*]

theorem trios_total {c L w r p} [Fact p.Prime] (hL : L = 8 ∨ L = 9) (f : Fine (Trios.vector c L w r)) (S : Served (Trios.vector c L w r) p Asm.neon (triosAbi 1))
    (up : ((r 17).zip (r 16)).all (fun x => x.2.1 ≤ x.1.1 && x.1.2 ≤ x.2.2)) (pos : ∀ x ∈ r 16, 1 ≤ x.2) : Total (Trios.vector c L w r) p := by
  have unit := S.unit f (show 186 ≤ 192 ∧ 192 ≤ 192 + 9 * 680 by decide) (by simp) (show 192 + 9 * 680 ≤ 2 ^ 16 by decide) (show ∀ u ∈ ["products", "sum", "move", "double", "steps"], (triosAbi 1 u).below ≤ 1024 ∧ ∀ e ∈ (triosAbi 1 u).fixed, (186 ≤ e.1 ∧ e.1 < 192) ∧ (triosAbi 1 u).fixed.lookup e.1 = some e.2 by decide) trios_inside
  have one (k : ℕ) (hk : k < 2) : (Trios.vector c L w r).Holds p 16 (.ofNat 64 k :: .replicate (L - 1) 0) k := by
    have := f.ranges 16
    refine ⟨by rcases hL with rfl | rfl <;> rfl, List.forall₂_iff_zip.2 ⟨this.1.symm ▸ by rcases hL with rfl | rfl <;> rfl, fun {a b} m => ?_⟩, ?_⟩
    · have h1 := this.2 b (List.of_mem_zip m).2; have h2 := pos b (List.of_mem_zip m).2
      have : a = 0 ∨ a = 1 := by have := (List.of_mem_zip m).1; interval_cases k <;> simp [Trios.vector, Vector.read] at this <;> tauto
      omega
    · rcases hL with rfl | rfl <;> interval_cases k <;> simp [Trios.vector, Vector.read, List.replicate, List.range_succ]
  have all := full unit (u := "sum") (l := [0, 4, 8, 1, 0]) rfl (by rcases hL with rfl | rfl <;> decide) (by simp [Trios.el, inPlanes, Trios.vector]) (by simp [Trios.el, inPlanes, Trios.vector])
    (fun _ _ => holds_mono f up) (Nat.cast_zero (R := ZMod p) ▸ one 0 (by decide)) (one 1 (by decide)) (by simp)
  refine ⟨unit, fun _ c hc v => (all v).imp fun _ y => ?_, fun len off n l s e x hx => ?_, nofun⟩
  · simp only [Trios.vector, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl; exacts [y, holds_mono f up y, holds_mono f up y]
  · simp only [Trios.vector, Trios.scan] at e
    split at e <;> (try split_ifs at e) <;> cases e
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    simp [Trios.vector, Trios.el, inPlanes]

theorem total_trios384 : Total trios384 P384.p := trios_total (.inl rfl) trios384_fine (trios384_served 1 one_lt_two) (by decide +kernel) (by decide +kernel)
theorem total_trios521 : Total trios521 P521.p := trios_total (.inr rfl) trios521_fine (trios521_served 1 one_lt_two) (by decide +kernel) (by decide +kernel)

end NistP.GoSmall.Trace.Link
