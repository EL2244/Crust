import Rime.Proof.Shake.ForgeChain
import Rime.Reasons.Statement.Shake.Reductions
open Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake.Forge
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (Tm W₀ lab σ)) (use : Bool)
namespace Shown
theorem relay_post {O τ Z : Type} {Rep : O → Type} {V : Z → Type} {ok : (z : Z) → V z → Prop}
    {h : (c : (O ⊕ Send ρ (marked W₀ lab σ)) ⊕ _root_.Empty) → τ → Prog Z V (Two (Lower ρ (marked W₀ lab σ) Rep) Nothing c × τ)}
    {now : τ → Both W₀ lab σ} (post : ∀ y t, Ends ok (h (.inl (.inr y)) t) fun r => Sent' y (now t) r.1 (now r.2)) (i : Fin ρ.n)
    (y : Model.Move ρ (marked W₀ lab σ)) (L : Links) (t : τ) : Ends ok ((Reasons.relay y L).serve h t) fun r =>
      Holds (brings y) (now t) (now r.2) ∧ Moved (now t).2 y r.1.1.1 (now r.2).2 := by
  have quiet (y) : Ends ok ((quietly y L).serve h t) fun r =>
      Holds (brings y) (now t) (now r.2) ∧ Moved (now t).2 y r.1.1.1 (now r.2).2 :=
    (Law.serve_bind (p := Model.relay y L) ..).symm ▸ (Forge.relay_post post i y L t).bind fun _ h => h
  cases y
  case deliver m r =>
    refine (post (.step m r) t).bind fun o h => ⟨?_, h.2.1, fun z d mr f => ?_⟩
    · cases r <;> exact h.1
    · obtain ⟨y, a, b⟩ := Option.bind_eq_some_iff.1 d
      exact h.2.2 y a mr (seen_marked b ▸ f)
  case recover j r => exact (post (.recover j r) t).bind fun _ h => h
  all_goals exact quiet _
abbrev nowOf (s : (Shown.chain C use).σ) : Both W₀ lab σ := s.2.2.2
theorem move_post (i : Fin ρ.n) (y : Model.Move ρ (marked W₀ lab σ)) (s : (Shown.chain C use).σ) :
    Ends (onLeft Marking) ((Shown.chain C use).host (.inr y) s) fun r =>
      Holds (brings y) (nowOf C use s) (nowOf C use r.2) ∧ Moved (nowOf C use s).2 y r.1.1 (nowOf C use r.2).2 :=
  Ends.map (relay_post (now := fun t : (rest C use).σ => t.2.2) (inner_post C use) i y s.1 s.2)
theorem first_post (vk) : Ends Any ((Shown.chain C use).first vk) fun r => r.1 = (Shell.begin (T := Tm W₀ lab σ) vk).1 ∧
    nowOf C use r.2 = (none, (Shell.begin vk).2) := ⟨rfl, rfl⟩
theorem last_post (f : Model.Output ρ (marked W₀ lab σ)) (s : (Shown.chain C use).σ) :
    Ends (onLeft Marking) ((Shown.chain C use).last f s) fun o => ∀ y ∈ o, (nowOf C use s).2.2.forged = some y ∨
      (nowOf C use s).2.2.forged = none ∧ ∃ r, (r = f.recoveryData ∨ (nowOf C use s).1 = some r) ∧
        Fresh (fun j => some (r.certifications j).2) (nowOf C use s).2 y := by
  obtain ⟨L, u, u', k, t⟩ := s
  cases use
  · exact ((found_post _ t).viaAny.mono fun o h y e => (h y e).imp_right fun v => ⟨v.1, _, .inl rfl, v.2⟩).right.right.right.right
  · refine ((found_post ⟨k.getD f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩ t).viaAny.mono fun o h y e => (h y e).imp_right fun v =>
      ⟨v.1, _, ?_, v.2⟩).right.right.right.right
    cases k
    · exact .inl rfl
    · exact .inr rfl
end Shown
end Rime.Shake.Forge
