import QuantumJoin.ScriptedRun
/-! The log of a scripted run is consistent with itself. -/
open Classical Finset
noncomputable section
namespace LedgerJoin.Script
open QuantumRewinding QueryEngine
variable {W Y Bl Fo Ty Inst Ms Dg Lk K Rs Wit : Type} {k r ℓ t lb n : ℕ} [Fintype W] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Bl] [DecidableEq Bl] [LinearOrder (Fin (n + 4) × Y × Bl)] [Fintype Fo] [Fintype Ms] [Fintype Dg] [Fintype Lk]
  [DecidableEq (Pnt (Fin (n + 4) × Y × Fo) Dg Lk Unit r)] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs]
  [Nonempty Rs] (P : Script W Y Bl Fo Ms (Vl K k Rs) n ℓ lb) (A : Wallet Ty Inst Ms Dg Lk (Vl K k Rs) Wit r ℓ t) (hd : Ms → Dg)
/-- The run logs one call at place 0 and one at place 1, so a lookup in the log returns the logged call. -/
theorem cons_log (w : Ws W Y K Rs k r) : Cons (fun x => x.1.1) ((P.rp A hd).log w) ((P.rp A hd).log w) := by
  have c : ∀ x y, (P.rp A hd).log w x = some y → x = (0, P.y0, P.first) ∨ x = (1, P.zs w 1, P.bl w 1) := fun x y e => by
    obtain ⟨s, rfl⟩ : ∃ s : Fin (P.rp A hd).m, (P.rp A hd).nad s w = x := by
      by_contra h; rw [Replay.log, dif_neg h] at e; cases e
    by_cases z : s.1 = 0
    · exact .inl (if_pos z)
    · refine .inr ((if_neg z).trans ?_)
      simp only [zs, bl, at_cut _ (Nat.pos_of_ne_zero z)]
  intro x y e
  rw [lk, ← min_singleton]
  congr 1
  ext x'
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun a => ?_, fun a => by rw [a]; exact ⟨rfl, e⟩⟩
  rcases c x y e with rfl | rfl <;> rcases c x' y a.2 with rfl | rfl
  exacts [rfl, absurd a.1 (by simp), absurd a.1 (by simp), rfl]
end LedgerJoin.Script
