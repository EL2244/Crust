import MoulinHelped.Sealed.Witness.Met
import MoulinHelped.Witness.Correct.Fast
import MoulinHelped.Threshold.Proof.Top
/-! # An adversary that outputs at once -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed
open Classical Finset Function Common Common.Threshold Common.Hop MoulinHelped.Witness Shared.Games Moulin.Proof
open MoulinHelped.Fast.Witness (duoC duoC_on0)
open MoulinHelped.Sessions (types holding)
variable {G : Setup} {V α : Type} {D : Form G V}

theorem full_support (o : (z : Oracle G) → Oracle.Ans G z) (z) : o z ∈ (Oracle.law G z).support := by
  rcases z with z | x
  · cases z <;> exact PMF.mem_support_uniformOfFintype _
  · cases x with
    | keyed _ u => cases u <;> exact PMF.mem_support_uniformOfFintype _
    | _ => exact PMF.mem_support_uniformOfFintype _
/-- A goal that holds at some table right after the set-up has a chance above 0 for the adversary that outputs at once. -/
theorem at_once (o) (win : Goal (layered D) α) (a : α) {y} (my : y ∈ (fixed o (layered D).setup).support)
    (f : fixed o (win a ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩) = .pure True) :
    0 < (model D).adv (.random (Oracle.law G)) G.corrupt (fun a g => do pure ((← win a g) ∧ Budget g.log)) fun _ => pure a := by
  rw [Model.adv, MoulinHelped.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full_support o) (walk_of_mem_fixed o _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, fixed_bind, Model.play, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨(a, ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩),
    (PMF.mem_support_bind_iff ..).2 ⟨y, my, (PMF.mem_support_pure_iff ..).2 rfl⟩, ?_⟩, by simp⟩
  dsimp only
  rw [fixed_bind, f, PMF.pure_bind]
  exact (PMF.mem_support_pure_iff ..).2 (eq_true ⟨trivial, fun _ _ _ _ _ _ _ _ u => by simp at u⟩).symm
theorem wins : Wins := by
  obtain ⟨D, o, f, ho, y, my, key, mk, -, -, prot, stays, few, -⟩ := met_zero
  let r : Row := Class.c32.row
  let σ := Correct.assemble (key.pk 0) (enc' 14 0) ⟨least r 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (Correct.offset (least r 0 (enc' 14 0) 0))
  let h := holding duoC Unit D.level y.1.1 key
  let w : Log (layered D) := ⟨y.1, duoC.corrupt.toList.map .corrupt⟩
  have none {c r} (a : w.Approved c r) : False := by obtain ⟨i, -, run, _, _, m⟩ := a; simp [w] at m
  refine ⟨duoC, D, _, _, _, ⟨h, [], σ⟩, f, by decide, fun level => at_once o ((model D).unapproved level) _ my ?_⟩
  have valid : fixed o ((model D).valid w level ⟨h, [], σ⟩) = .pure True := by
    have acc : fixed Chain.table (KeyOnly.accepts hash 55 (key.pk 0) [] σ) = .pure True := More.accepted_zero key _ [] _ fun _ => rfl
    show fixed o ((Prog.via _ _ : Prog _ _ Prop) >>= _) = _
    rw [fixed_bind, Sessions.fixed_through (W' := Oracle.Ans duoC) (fun z => Prog.ask (Sum.inl z) Prog.ret) Chain.table o fun z => congrArg PMF.pure (ho z)]
    erw [acc]
    rw [PMF.pure_bind]
    exact congrArg PMF.pure (eq_true ⟨trivial, prot _⟩)
  show fixed o ((model D).valid w level ⟨h, [], σ⟩ >>= _) = _
  rw [fixed_bind, valid, PMF.pure_bind]
  refine congrArg PMF.pure (eq_true ⟨trivial, fun h' v u => ?_⟩)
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
end MoulinHelped.Sealed
