import Refine.MoulinHelpedSealed.Witness.Zero
import Refine.MoulinHelpedSealed.Witness.Idle
import MoulinHelped.Witness.Correct.Fast
/-! # The goal can be reached -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Common.Hop MoulinHelped.Witness
open MoulinHelped.Sessions (mine)

theorem wins : Wins := fun wide => by
  obtain ⟨N, key, kept, suits, fits, -, -, -, -, drawn, -, -, prot, stays, few⟩ := zero wide
  let d : Refine.Helped.Drawn := fun | .inl z => Chain.table z | .inr f => ofBytes f 0
  let r : Row := Class.c32.row
  let σ := Correct.assemble (key.pk 0) (enc' 14 0) ⟨least r 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (Correct.offset (least r 0 (enc' 14 0) 0))
  let h := holding big Unit N.level (kept.map (·.2.1)) key
  let w : Log (layered N.form) := ⟨(kept.map (·.2.1), ()), big.corrupt.toList.map .corrupt⟩
  have none {c r} (a : w.Approved c r) : False := by obtain ⟨i, -, run, _, _, m⟩ := a; simp [w] at m
  have new (level : Fin 5) : (model N.form).New w w.Approved false level ⟨h, [], σ⟩ := fun h' v u => by
    obtain rfl : h' = h := by
      clear u
      induction v with
      | first => rfl
      | next _ a _ _ ih => subst ih; exact (stays _ _ a).elim
    fin_cases level
    · obtain ⟨r, f, c, -, a⟩ := u; exact none a
    · exact few _ (fun c ⟨r, _, a⟩ => none a) u
    · obtain ⟨r, f, a⟩ := u; exact few _ (fun c a => none a) a
    · obtain ⟨r, f, a, -⟩ := u; exact few _ (fun c a => none a) a
    · obtain ⟨r, f, a, -⟩ := u; exact few _ (fun c a => none a) a
  refine ⟨big, N, Refine.Helped.Witness.scheme, _, _, _, ⟨h, [], σ⟩, suits, Refine.Helped.Witness.sized, fits, by decide, fun rest level => chance_pos _ rest _ _ d ?_⟩
  let o := table (G := big) (tablesOf Refine.Helped.Witness.scheme rest d)
  have won (st) : fixed o (((model N.form).unapproved level ⟨h, [], σ⟩ ⟨w, st, ()⟩).via N.oracle) = .pure True := by
    have acc : fixed Chain.table (KeyOnly.accepts hash 55 (key.pk 0) [] σ) = .pure True := More.accepted_zero key _ [] _ fun _ => rfl
    show fixed o (Prog.via _ (((Prog.via _ _ : Prog _ _ Prop) >>= _) >>= _)) = _
    rw [Hop.via_bind, Hop.via_bind, fixed_bind, fixed_bind, fixed_low, show (fun z => o (.inl z)) = Chain.table from rfl]
    erw [acc]
    rw [PMF.pure_bind]
    exact (PMF.pure_bind ..).trans (congrArg PMF.pure (eq_true ⟨⟨trivial, prot _⟩, new level⟩))
  rw [idle]; erw [fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, drawn o fun _ => rfl, ?_⟩
  dsimp only
  rw [fixed_map]
  erw [won]
  rw [PMF.pure_map]
  exact (PMF.mem_support_pure_iff ..).2 (eq_true ⟨trivial, fun _ _ _ _ _ _ _ _ m => by simp at m⟩).symm
end Refine.MoulinHelpedSealed
