import Block.Statement.Wide
/-! # On lines, some coin and some secret signs give the nonce 0

With all secret signs equal, the public signs of a line can be chosen so that the second sum of the line is 0. -/
noncomputable section
namespace Block.Witness
open Common Moulin Finset MoulinTracked.Lines
open MoulinTracked.Signer (Kit lines18)

/-- On the coin `k`, some secret part gives the nonce 0 at all attempts of the block. -/
def Vanishes [kit : Kit] (k : kit.Pub) : Prop := ∃ β, ∀ j, kit.source.nonce k β j = 0
/-- Public signs for the points 4 to 96 of a line, as pairs of a sign and its repeats. -/
def runs (l : ℕ) : List (Bool × ℕ) :=
  if l < 422512 then [(true, 37), (false, 43), (true, 1), (false, 1), (true, 4), (false, 4), (true, 3)]
  else if l < 445897 then [(true, 5), (false, 6), (true, 2), (false, 3), (true, 1), (false, 3), (true, 36), (false, 37)]
  else [(true, 28), (false, 34), (true, 2), (false, 1), (true, 14), (false, 12), (true, 1), (false, 1)]
def level : p18.Public := fun l k => ((runs l).flatMap fun r => List.replicate r.2 r.1).getD (k - 4) true
def equal : p18.Secret := (fun _ => true, fun _ => true, fun _ => true, fun _ => true)
theorem value_zero (l : p18.Line) : Profile.value level equal l = 0 := by
  have : p18.own * sign (equal.2.2.1 l) + ∑ k : Fin p18.length with 4 ≤ k.val, p18.weight l k * Profile.read level equal l k = 0 := by
    simp only [Profile.weight, Profile.read, level, equal, runs]
    by_cases a : l.val < 422512
    · simp only [if_pos a]; decide +kernel
    · by_cases b : l.val < 445897
      · simp only [if_neg a, if_pos b]; decide +kernel
      · simp only [if_neg a, if_neg b]; decide +kernel
  rw [Profile.value, this, Int.zero_ediv, mul_zero]
theorem nonce_zero (j) : Profile.nonce level equal j = 0 :=
  Prod.ext (funext fun _ => by simp [Profile.nonce, Profile.mixed, value_zero]) (funext fun _ => by simp [Profile.nonce, Profile.mixed, value_zero])
theorem vanishes18 : @Vanishes lines18 level := ⟨equal, nonce_zero⟩
theorem vanishesWide : @Vanishes wide18 level := ⟨equal, nonce_zero⟩
end Block.Witness
