import MoulinHelped.Sealed.OnBytes.Witness.Met
import MoulinHelped.Witness.Correct.Fast
import MoulinHelped.Threshold.Proof.Top
/-! # The goal can be reached -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority MoulinHelped.Witness Shared.Games Moulin.Proof
open MoulinHelped.Sessions (types holding)
variable {G : Setup} {V α : Type} {N : Setting G V}

theorem octet_support {G : Setup} (o : (z : Octet G) → Octet.Ans G z) (z) : o z ∈ (Octet.law G z).support := by
  rcases z with z | f | x
  · cases z <;> exact PMF.mem_support_uniformOfFintype _
  · cases f <;> exact PMF.mem_support_uniformOfFintype _
  · cases x with
    | keyed _ u => cases u <;> exact PMF.mem_support_uniformOfFintype _
    | _ => exact PMF.mem_support_uniformOfFintype _
/-- A goal that holds at some table right after the set-up has a chance above 0 for the adversary that outputs at once. -/
theorem at_once {o y} (m : y ∈ (fixed o (onBytes N).setup).support) (win : Goal (layered N.form) α) (a : α)
    (h : fixed o ((win a (asRead ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩)).via N.oracle) = .pure True) : 0 < reach N win fun _ => pure a := by
  rw [reach, Model.adv, MoulinHelped.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (octet_support o) (walk_of_mem_fixed o _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, fixed_bind, Model.play, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨(a, ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩),
    (PMF.mem_support_bind_iff ..).2 ⟨y, m, (PMF.mem_support_pure_iff ..).2 rfl⟩, ?_⟩, by simp⟩
  dsimp only
  rw [fixed_bind]
  erw [h]
  rw [PMF.pure_bind]
  exact (PMF.mem_support_pure_iff ..).2 (eq_true ⟨trivial, fun _ _ _ _ _ _ _ _ u => by simp [asRead] at u⟩).symm
theorem wins : Wins := by
  obtain ⟨N, -, f, ap, y, my, key, mk, -, -, prot, stays, few, -⟩ := met_zero
  let r : Row := Class.c32.row
  let σ := Correct.assemble (key.pk 0) (enc' 14 0) ⟨least r 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (Correct.offset (least r 0 (enc' 14 0) 0))
  let h := holding duoL Unit N.level y.1.1 key
  let w : Log (layered N.form) := ⟨y.1, duoL.corrupt.toList.map .corrupt⟩
  have ew : (asRead (N := N) ⟨⟨y.1, duoL.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩).log = w := by
    simp only [asRead, w, List.map_map]; rfl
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
  have won (level) (st) : fixed (zeroTable duoL) (((model N.form).unapproved level ⟨h, [], σ⟩ ⟨w, st, ()⟩).via N.oracle) = .pure True := by
    have acc : fixed Chain.table (KeyOnly.accepts hash 55 (key.pk 0) [] σ) = .pure True := More.accepted_zero key _ [] _ fun _ => rfl
    show fixed _ (Prog.via _ (((Prog.via _ _ : Prog _ _ Prop) >>= _) >>= _)) = _
    rw [Hop.via_bind, Hop.via_bind, fixed_bind, fixed_bind, Common.via_via, Sessions.fixed_through _ Chain.table (zeroTable duoL) fun _ => rfl]
    erw [acc]
    rw [PMF.pure_bind]
    exact (PMF.pure_bind ..).trans (congrArg PMF.pure (eq_true ⟨⟨trivial, prot _⟩, new level⟩))
  refine ⟨duoL, N, _, _, _, ⟨h, [], σ⟩, f, ap, by decide, fun level => at_once my _ _ ?_⟩
  have := won level y.2.1
  rw [← ew] at this
  exact this
end MoulinHelped.Sealed.OnBytes
