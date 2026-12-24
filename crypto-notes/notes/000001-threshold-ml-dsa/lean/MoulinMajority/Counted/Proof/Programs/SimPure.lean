import MoulinMajority.Counted.Proof.Programs.AlgVals
import MoulinMajority.Counted.Proof.Programs.SeatSet
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Counted.Programs.Simulator
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

theorem nsz : Nat.size 8 = 4 ∧ Nat.size 32 = 6 ∧ Nat.size 64 = 7 ∧ Nat.size 120 = 7 ∧ Nat.size 128 = 8 ∧ Nat.size 129 = 8 ∧
    Nat.size 1301 = 11 ∧ Nat.size 2816 = 12 ∧ Nat.size 2960 = 12 := by decide +kernel
instance {x : Both α} [Zero α] {k : ℕ} {t} [h : Ev E v (if k < 1280 then nth x.1 k else nth x.2 (k - 1280)) t c m] :
    Ev E v (flat x k) t c m := h

def zAt (G : Setup) (ρ x : ℕ) : Twin := ∏ c ∈ G.members ρ ∩ G.corrupt, (1 - (x : Twin) * (G.point c : Twin)⁻¹)
theorem Z_eq (ρ : ℕ) (j : Party G) : vanishing ρ j = zAt G ρ (G.point j) := rfl
theorem zAt_made : Made (2 ^ 12) fun g => ∀ (G : Setup) k E β π [Lends E G k β π] (z : Held (Cost.both (sized (2 ^ 17) : Cost.Rep ℕ) (upto 128))),
    Ev E z.w (zAt G z.a.1 z.a.2) twin g (2 ^ 30 + 2 ^ 10 * π) :=
  ⟨_, fun G k E β π _ z => by
    rw [zAt, ← filter_mem_eq_inter, prod_sort, List.prod_eq_foldl, List.foldl_map]
    exact (Ev.foldl twin inferInstance inferInstance fun _ => Ev.want).le (by norm_num [wd_eq, sz, nsz]; omega), Sized.out.trans (by decide +kernel)⟩

theorem wOf_made : Made (2 ^ 12) fun g => ∀ E (z : Held (Cost.both matrix (Cost.both vals (vecQ (n := 6))))),
    Ev E z.w (imageOf z.a.1 (fun k => (z.a.2.1 k).2) + z.a.2.2) vecQ g (2 ^ 34) :=
  ⟨_, fun E z => ((Ev.once (x := (z.a.1.app fun k => (z.a.2.1 k).2, z.a.2)) (r' := vecQ)
    (f := fun y => fun k : Fin (6 * 256) => y.1 k + (y.2.1 (1280 + k)).2 + y.2.2 k) inferInstance fun _ => Ev.want).as
      fun _ g => by rw [imageOf]; exact g).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Programs.Simulator
