import Refine.MoulinHelpedSealed.Keys.Roles
import Refine.MoulinHelpedSealed.Keys.Proof.Says
import Refine.MoulinHelpedSealed.Proof.Roles
/-! # The other role is refused at each seat -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes.Keys MoulinHelped.Sealed.OnBytes.Keys.Making
open MoulinHelped.Sealed.OnBytes.Keys.RealKem (Purse)
open Refine.Helped.Sign Aeneas.Std.WP
variable {G : Setup}
/-- At each seat that the mirror of the proof relates to the game on bytes, the call of the other role refuses a ready batch. -/
theorem seated_role (M : Machine G) (b : Purse G) (At) (e : MoulinHelpedSealed.Seat G) (a) (h : M.Seated b At (.using e) a) (bt phases) (hs : e.stands = .ready bt phases)
    (u m : Slice U8) (l1 : u.val.length < 2 ^ 60) (l2 : m.val.length < 2 ^ 60) :
    (if decide (M.i ∉ e.t.signers) then moulin_helped.deposit.Ready.sign_long (X := M.X.ext) else moulin_helped.deposit.Ready.help_long (X := M.X.ext)) bt u m = .ok (.Err .Task, bt) := by
  obtain ⟨d, -⟩ | ⟨S, key, K, nm, -, -, -, v⟩ := h
  · rw [hs] at d; cases d
  obtain ⟨s1, -, -, hr⟩ := v
  rw [hs] at hr
  obtain ⟨H, c, pp, h, -⟩ | ⟨-, gone⟩ := hr
  · obtain ⟨cc, ecc, hcc⟩ := Refine.Helped.Short.wraps.among h.code
    have role : decide (M.i ∈ a.proc.t.signers) = cc := Bool.eq_iff_iff.2 (by rw [hcc, h.party.2, h.task.2, Online.after_signers]; simp [Machine.under])
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (by_role (X := M.X) (Q := fun r => r = (.Err .Task, bt)) u m (decide (M.i ∉ e.t.signers)) cc ecc
      (let ⟨_, r, _⟩ := h.code; r.batch.toLoaded.party) (fun z => absurd (z.trans role.symm) (by rw [s1]; simp)) fun _ => rfl)
    exact hv ▸ ev
  · obtain ⟨v, ev, hv⟩ := spec_imp_exists ((erased_spec (X := M.X) gone).1 u m (decide (M.i ∉ e.t.signers)) l1 l2)
    exact hv ▸ ev
theorem role_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) : OneRole := fun G α T X e e' seed hedge spare A hT => by
  intro pk state
  let u : (z : Spare G) → Spare.Ans G z := fun | .inl x => e x | .inr x => e' x
  choose At _ hO hF using fun i => mk G (at' T X u seed hedge spare i) hT
  have hU (i) := us G (at' T X u seed hedge spare i) hT (At i)
  rw [outer_avg, outer_avg, lift_eq, show spared X e e' = tab X u from funext fun z => by rcases z with (_ | _ | _) | _ <;> rfl]
  refine le_of_eq_of_le (congrArg (fun u => avg (lawWith _ (A u) _) _) (funext fun i => ?_))
    (simulates (At := At) wp (fun i k => by cases k; exacts [(hU i).1, hO i]) (fun i k => by cases k; exacts [(hU i).2, hF i]) _ (fun y => ?_) (fun a c t => ?_)
      (fun a w c h => ?_) _ _ ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun i m => ?_⟩, ?_, rfl, rfl, rfl, fun i => ⟨rfl, .nil, rfl, fun _ => .none⟩⟩)
  · dsimp only; split_ifs <;> rfl
  · split_ifs <;> simp
  · exact (if_pos t).ge
  · refine (if_neg fun ⟨i, p, s, b, phases, y, m, hp, hs, l₁, l₂, ne⟩ => ne ?_).trans_le zero_le
    have at0 := (h.desks i).procs p
    rw [show (w.bench i).procs p = _ from hp] at at0
    generalize (c.state i).1.2.procs p = q at at0
    cases at0 with
    | some v => exact seated_role _ _ _ s _ v b phases hs y m l₁ l₂
  · simpa [Log.Corrupt] using m
  · simp [seen, asRead, RealKem.plain, List.map_map, Function.comp_def]
end Refine.MoulinHelpedSealed.Keys
