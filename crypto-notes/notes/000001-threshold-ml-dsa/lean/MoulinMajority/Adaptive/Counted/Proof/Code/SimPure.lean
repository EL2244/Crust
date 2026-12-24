-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.SimPure`.
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatSet
import MoulinMajority.Adaptive.Model.Moves
import MoulinMajority.Counted.Proof.Programs.AlgVals
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.Code.Simulator
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

theorem nsz : Nat.size 8 = 4 ∧ Nat.size 32 = 6 ∧ Nat.size 64 = 7 ∧ Nat.size 120 = 7 ∧ Nat.size 128 = 8 ∧ Nat.size 129 = 8 ∧
    Nat.size 1301 = 11 ∧ Nat.size 2816 = 12 ∧ Nat.size 2960 = 12 := by decide +kernel
instance {x : Both α} [Zero α] {k : ℕ} {t} [h : Ev E v (if k < 1280 then nth x.1 k else nth x.2 (k - 1280)) t c m] :
    Ev E v (flat x k) t c m := h

theorem Z_eq [Bad] (ρ : ℕ) (j : Party G) : vanishing ρ j = zAt G ρ (G.point j) := rfl
theorem zAt_made : Made (2 ^ 12) fun g => ∀ (G : Setup) k E β π [Lends E G k β π] [Bad] (ρ x : ℕ) wρ wx wF, sized (2 ^ 17) ρ wρ → upto 128 x wx →
    flags G.corrupt wF → Ev E (pair (pair wρ wx) wF) (zAt G ρ x) twin g (2 ^ 30 + 2 ^ 10 * π) :=
  ⟨_, fun G k E β π _ _ ρ x wρ wx wF h h' h'' => by
    have : Has _ ρ wρ := ⟨h⟩; have : Has _ x wx := ⟨h'⟩; have : Has flags G.corrupt wF := ⟨h''⟩
    rw [zAt, prod_sort, sort_eq_of (l := ((G.members ρ).sort (· ≤ ·)).filter fun j => decide (j ∈ G.corrupt)) ((sortedLT_sort _).pairwise.filter _) (by simp),
      List.prod_eq_foldl, List.foldl_map]
    exact (Ev.foldl twin inferInstance inferInstance fun _ => Ev.want).le (by norm_num [wd_eq, sz, nsz]; omega), Sized.out.trans (by decide +kernel)⟩
theorem ev_zAt {k β π} [Lends E G k β π] [Bad] {ρ x : ℕ} {c'' m''} (h : Ev E v ρ (sized 257) c m) (h' : Ev E v x (upto 128) c' m')
    (h'' : Ev E v G.corrupt flags c'' m'') :
    Ev E v (zAt G ρ x) twin (.comp zAt_made.code (.pair (.pair c c') c'')) (m + m' + m'' + 2 ^ 30 + 2 ^ 10 * π + 3) :=
  (((h.two h').two h'').comp fun _ ⟨_, _, e, ⟨_, _, e', p, p'⟩, p''⟩ => e ▸ e' ▸ zAt_made.spec G k E β π ρ x _ _ _ (sized_le (by decide) p) p' p'').le (by omega)

theorem wOf_made : Made (2 ^ 12) fun g => ∀ E (z : Held (Cost.both matrix (Cost.both vals (vecQ (n := 6))))),
    Ev E z.w (imageOf z.a.1 (fun k => (z.a.2.1 k).2) + z.a.2.2) vecQ g (2 ^ 34) :=
  ⟨_, fun E z => ((Ev.once (x := (z.a.1.app fun k => (z.a.2.1 k).2, z.a.2)) (r' := vecQ)
    (f := fun y => fun k : Fin (6 * 256) => y.1 k + (y.2.1 (1280 + k)).2 + y.2.2 k) inferInstance fun _ => Ev.want).as
      fun _ g => by rw [imageOf]; exact g).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Simulator
