import Ml87.ShortLived.Statement.Answered
import Ml87.ShortLived.Witness.Sure
import Ml87.Common.Tools.RingRot
-- A copy of `ShortLived.Witness.Answered` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The two counts differ

With a signer whose share is always 0, for which the bounds say nothing, anyone signs under the key 0. A forger that opens one
session on its message and leaves it wins the game of `ShortLived.Answered` for sure, and a twin that asks for the response never
does. So a session that is left does not count, and one that is answered does. -/
noncomputable section
namespace ShortLived.Witness
open Common Classical Finset Function
variable (S : Signer) (o : S.Off)
/-- It fixes the key 0, opens slot 0 on its message, asks for the response if `ask`, and signs. -/
def leaver (ask : Bool) : Adversary S := fun a => do
  let _ ← call (R := Move.Reply) (.key 0 0)
  let _ ← call (R := Move.Reply) (.open 0 [] 0 o)
  let _ ← if ask then call (R := Move.Reply) (.answer 0) else pure none
  pure ([], [← zeroSig (fun x => call (R := Move.Reply) (.hash x)) a []])
def LeftIsOpen : Prop := ∀ (S : Signer) (o : S.Off), S.share = .pure 0 → 0 < S.cap →
  Answered.chance S (leaver S o false) = 1 ∧ Answered.chance S (leaver S o true) = 0

theorem wins_zero (g : Bytes → Out) (a : Rho × Mat) (ss : ℕ → Option Session) :
    fixed (V := fun _ => Out) g (winsWith S call a ([], [zeroAt g a []]) (some 0) ss) =
      .pure (∀ k < S.cap, ∀ e ∈ ss k, e.mu ≠ muAt g (PK.of a 0) []) := by
  have e : ∀ x, fixed (V := fun _ => Out) g (call x : Prg Out) = .pure (g x) := fun _ => rfl
  simp only [winsWith, points, List.mapM_cons, List.mapM_nil, fixed_bind, fixed_map, fixed_pure, PMF.pure_bind,
    accepts_zero e, fixed_recompute e, fixed_digest e]
  simp
theorem leftIsOpen : LeftIsOpen := fun S o hs hc => by
  have z (a : Rho × Mat) : Common.image a.2 (rotP 0 0) + 0 = 0 := by
    have m {n} : (modq (0 : Vec n ℤ)) = 0 := by funext i; simp [modq]
    simp [rotP, Negacyclic.rot_eq, scale_zero, Common.image, app_zero, m]
  have run (g : Bytes → Out) (ask : Bool) (a : Rho × Mat) : ∃ f : Pair → State S,
      fixed (V := fun _ => Out) g ((leaver S o ask a).serve (Answered.step S a) (⟨0, none, 0, fun _ => none⟩, ∅)) =
        S.nonce.bind (fun y => .pure (([], [zeroAt g a []]), f y, if ask then {0} else ∅)) ∧
      ∀ y, (f y).t = some 0 ∧ ∃ e ∈ (f y).sessions 0, e.mu = muAt g (PK.of a 0) [] := by
    refine ⟨fun y => ⟨0, some 0, 0, update (fun _ => none) 0 (some ⟨muAt g (PK.of a 0) [], sampleInBall (g (take 64 (g (muAt g (PK.of a 0) [] ++
      w1Encode (S.point o (S.form (Common.image a.2 (rotP 0 y)))))))), y.1, 0⟩)⟩, ?_, fun y => ⟨rfl, by simp⟩⟩
    cases ask <;>
    simp only [leaver, zeroSig, digest, challengeOf, serve_seq, serve_call, serve_pure, Answered.step, step, z, hc,
      Answered.counted, fixed_bind, fixed_map, fixed_sample, fixed_call, fixed_pure, PMF.pure_bind, PMF.bind_bind, if_true,
      Bool.false_eq_true, if_false, update_self]
    · rfl
    · refine congrArg _ (funext fun y => ?_)
      rw [if_neg (Option.some_ne_none _), range_zero, filter_empty]
      split_ifs <;> rfl
  have all (g : Bytes → Out) (ask : Bool) : fixed (V := fun _ => Out) g (Answered.game S (leaver S o ask)) = .pure (ask = false) := by
    simp only [Answered.game, hs, fixed_bind, fixed_sample, PMF.pure_bind]
    refine (congrArg _ (funext fun a => ?_)).trans (PMF.bind_const ..)
    obtain ⟨f, e, hf⟩ := run g ask a
    rw [e, PMF.bind_bind]
    refine (congrArg _ (funext fun y => ?_)).trans (PMF.bind_const ..)
    obtain ⟨ht, x, hx, hm⟩ := hf y
    rw [PMF.pure_bind, ht, wins_zero]
    cases ask
    · simp [Answered.within]
    · exact congrArg _ (propext ⟨fun h => absurd hm (h 0 hc x (by simpa [Answered.within] using hx)), fun h => nomatch h⟩)
  refine ⟨?_, ?_⟩
  · rw [Answered.chance, Pr, law_eq_lazy]
    exact sure _ fun g => (all g false).trans (by simp)
  · have := averaged Bytes Prop Unit (fun _ => Out) (fun _ => unif Out) (Answered.game S (leaver S o true)) (.ret ()) ind (fun _ => 0)
      fun g => by rw [all g true]; exact ((mean_pure _ ind).trans (ind_neg (by simp))).trans_le zero_le
    have e := le_zero_iff.1 (((mean_ind_true _).ge.trans this).trans (mean_const _ 0).le)
    rw [Answered.chance, Pr, law_eq_lazy, e]; rfl
end ShortLived.Witness
