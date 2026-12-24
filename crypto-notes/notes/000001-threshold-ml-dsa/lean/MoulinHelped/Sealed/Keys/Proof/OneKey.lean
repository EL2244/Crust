import MoulinHelped.Sealed.Keys.OneKey
import MoulinHelped.Sealed.Keys.Proof.Secret
/-! # One identifier gives one public key: the five steps that read the output, and the claims -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority
open Classical Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {W : Wire G}

def Seats.Split (s : Seats W) : Prop :=
  (∃ k k', Stored s.log k ∧ Stored s.log k' ∧ (k'.keyNo = k.keyNo ∧ (k'.rho, k'.t) ≠ (k.rho, k.t) ∨ k'.runNo = k.runNo ∧ k' ≠ k)) ∨
  ∃ i, ¬ s.log.Corrupt i ∧ ∃ y ∈ (s.desk i).records, ∃ y' ∈ (s.desk i).records, y'.1 = y.1 ∧ y'.2.1 ≠ y.2.1
def parted (_ : Unit) (s : Seats W) : X Bool := pure (decide (s.Split ∧ Budget s.log ∧ Capped s.log))
theorem never_split {w : Core.Both W} {m} (J : w.Inv m) : ¬ w.S.Split := by
  rintro (⟨k, k', s, s', ⟨e, n⟩ | ⟨e, n⟩⟩ | ⟨i, c, y, my, y', my', e, n⟩)
  · exact n (Prod.ext (Core.one_key J s s' e).1 (Core.one_key J s s' e).2)
  · exact n (Core.one_run J s s' e)
  · have hi : i ∉ G.corrupt := fun u => c (J.static.log ▸ (J.static.bad i).2 u)
    obtain ⟨x, mx⟩ := Core.record_low J hi my
    exact n (((J.stores.game i hi y' my').2 x (e ▸ mx)).symm.trans ((J.stores.game i hi y my).2 x mx))
theorem parted_opens (A) : splitting W A ≤ (keyed G).chance ((worldBy W parted).run A) := by
  refine opens_by _ (fun g a c s e st => ?_) A
  have k (h : Split c) : s.Split := h.imp (e ▸ ·) fun ⟨i, a, b⟩ => ⟨i, e ▸ a, st i ▸ b⟩
  exact pure_le fun u => ⟨k u.1, e ▸ u.2⟩
theorem split_ends {M A} (room : Room G M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Outcome (W := W) (splitting W A) parted (fun _ _ _ _ => .key 0 0) (fun _ _ => pure false) A := by
  refine ⟨parted_opens A, guarded_by A,
    Core.books_by (fun o a s b => PMF.pure_apply_of_ne _ _ fun u => b (of_decide_eq_true u.symm).2)
      (fun o a w m J => (PMF.pure_apply_of_ne _ _ fun u => never_split J (of_decide_eq_true u.symm).1).trans_le zero_le) (fun _ _ _ _ _ _ => rfl) room hM,
    Naming.names_by G _, game_by _ _ A⟩
theorem late_false (B : Adversary G Win) : (gameLate fun _ _ => pure false).chance B = 0 := Shared.Gauss.Four.chance_false ..
theorem oneKeyQuantum : OneKeyQuantum := fun G W n d k M A room few caps m => by
  have u := near_by (ten Core.toBooks) room few (mono_quantum n d k) (collide_quantum _ _ _ _ (by positivity))
    ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps) m (split_ends room m)
  rwa [late_false] at u
theorem oneKey : OneKey := fun G W n M A room few a m => by
  have u := near_by (ten Core.toBooks) room few (mono_counted n) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) m (split_ends room m)
  rw [late_false, show rootTerm (.counted n) G (own G M) M = 0 by simp only [rootTerm, Gains.counted, mul_zero, add_zero], Near, add_zero, zero_add] at u
  exact (Real.sqrt_le_sqrt_iff (added_nonneg ..)).1 u
end MoulinHelped.Sealed.Keys
