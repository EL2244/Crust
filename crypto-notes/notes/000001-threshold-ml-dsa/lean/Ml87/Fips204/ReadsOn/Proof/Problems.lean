import Ml87.Fips204.ReadsOn.Proof.Tools
import Ml87.Common.Tools.Calls
-- A copy of `Fips204.ReadsOn.Proof.Problems` at the constants of ML-DSA-87.
noncomputable section
namespace ReadsOn
open Common Common.Hop Classical
variable {Z : Type} {V : Z → Type} {bad : (z : Z) → Set (V z)} {g g' : Bytes → Prog Z V Out} (u : ∀ x, Until bad Eq (g x) (g' x))
include u
theorem u_digest (k m) : Until bad Eq (digest g k m) (digest g' k m) := (u _).next fun _ => (u _).next fun _ => .refl _
theorem u_challenge (m w) : Until bad Eq (challengeOf g m w) (challengeOf g' m w) := (u _).next fun _ => (u _).next fun _ => .refl _
theorem u_accepts (ω k m s) : Until bad Eq (accepts g ω k m s) (accepts g' ω k m s) :=
  (((u_digest u k m).next fun _ => (u _).next fun _ => .refl _).next fun _ => (u _).next fun _ => .refl _).next fun _ => .refl _
theorem u_sign (ω L a s m) : Until bad Eq (Stock.sign g ω L a s m) (Stock.sign g' ω L a s m) := by
  refine (u_digest u _ m).next fun mu => ?_
  have a : Until bad Eq (Stock.attempt g ω a.2 s mu) (Stock.attempt g' ω a.2 s mu) :=
    .draw _ fun _ => (u_challenge u _ _).next fun _ => .refl _
  induction L with
  | zero => exact .refl _
  | succ L ih => exact a.next fun | none => ih | some _ => .refl _
omit u
theorem problems : Problems := by
  intro Z V ν H hash μ re n one e W W'
  have u x : Until H.short Eq (hash x) (reading re (hash x)) := .reading e _
  refine ⟨fun b₁ b₂ B hB => (lifts _ _ _ H _ _ ?_).2 _ ?_, fun full χ ω B hB => (lifts _ _ _ H _ _ ?_).2 _ ?_, fun full L m B hB => ?_⟩
  · exact fun a _ t _ => calls_add (p := B a t) (hB a t) fun _ => calls_add (m := 0) (Prog.Calls.challengeOf one _ _).law fun _ => trivial
  · exact .draw _ fun a => .draw _ fun t => (Until.refl (B a t)).next fun _ => (u_challenge u _ _).next fun _ => .refl _
  · exact fun a _ s _ => calls_add (p := B _) (hB _) fun _ => (Prog.Calls.accepts one _ _ _ _).law
  · exact .draw _ fun a => .draw _ fun s => (Until.refl (B _)).next fun _ => u_accepts u _ _ _ _
  · have host (k) (x s) : Law.Calls H.isH ((W.mldsa full Stock.key L 75).oracle k x s) (if x.isLeft then 1 else 2 * L + 2) := by
      cases x with
      | inl y => exact Law.calls_map.2 (calls_one y)
      | inr y => exact Law.calls_map.2 (Law.calls_mono (Prog.Calls.sign one 75 L k.1 k.2 y).law (by simp))
    have hu (k) (x s) : Until H.short Eq ((W.mldsa full Stock.key L 75).oracle k x s) ((W'.mldsa full Stock.key L 75).oracle k x s) := by
      cases x with
      | inl y => exact .refl _
      | inr y => exact (u_sign u _ _ _ _ _).next fun _ => .refl _
    have r (k) : Law.Calls (!Sum.isLeft ·) (B k) m := by convert (hB k).2 using 2 with x; cases x <;> rfl
    refine (lifts _ _ _ H _ _ ?_).2 _ (.draw _ fun a => .draw _ fun s => (Until.serve (hu (a, s)) (B _) _).next fun _ =>
      (u_accepts u _ _ _ _).next fun _ => .refl _)
    exact fun a _ s _ => Law.calls_mono (calls_serve' (A := B _) (host (a, s)) (hB _).1 (r _) _ (t := 4) fun _ =>
      calls_add (m := 0) (Prog.Calls.accepts one _ _ _ _).law fun _ => trivial) (by omega)
end ReadsOn
