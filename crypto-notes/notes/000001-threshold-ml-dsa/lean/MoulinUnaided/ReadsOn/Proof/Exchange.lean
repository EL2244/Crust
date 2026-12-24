import MoulinUnaided.Refused.Keyed.Statement
import Fips204.ReadsOn.Proof.Tools
noncomputable section
namespace MoulinUnaided.Crossed
open Common Common.Channels KeyChain ReadsOn
variable {O K₀ K X Y Z : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} (party : Fin σ.U → π.Id) [Inhabited Y] [AddCommGroup K]
/-- The exchange of keys calls no oracle. -/
theorem unvoided_calls (F₀ F hashed) {D : Reader π κ σ O RO Z K Y} {k : ℕ} (h : D.Calls (· matches .inl (.inl _)) k) :
    (unvoided (X := X) party F₀ F hashed D).Calls (fun _ => true) k := by
  refine .sample_bind fun v => (Prog.Calls.via (k := 1) (o := (· matches .inl (.inl _))) (fun y => ?_)
    (Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y T => ?_) h _).mono (one_mul k).le))).mono (one_mul k).le
  · rcases y with (_ | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
  · rcases y with (_ | _ | ⟨_, _, _, _⟩) | ⟨_, _⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [gate]; split_ifs
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · simp only [gate]; split
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem unvoided_within {ν : (z : O) → PMF (RO z)} (H : HashAt ν) (F₀ F hashed) {D : Reader π κ σ O RO Z K Y} {k : ℕ}
    {o} (h : D.Calls o k) (e : ∀ y, o (.inl (.inl y)) := by exact fun _ => rfl) :
    _root_.ReadsOn.Within H (unvoided (X := X) party F₀ F hashed D) ((Env.random ν).Pr (unvoided party F₀ F hashed D) + k / 2 ^ 425) :=
  within_random H (calls_any (unvoided_calls party F₀ F hashed (h.of_le fun y => by
    rcases y with (y | _) | _; exacts [fun _ => e y, nofun, nofun])).law) le_rfl
end MoulinUnaided.Crossed
