import Refine.MoulinMajorityFull.Proof.ClaimSourcedWire
import MoulinMajority.Proof.CallJoinFlag
open Moulin.Proof.Box MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

theorem asksOnly_of_only {Q : Type} {R : Q → Type} {γ : Type} {ok : Q → Prop} {p : Prog Q R γ}
    (h : Linking.Mch.Only ok p) : AsksOnly ok p := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem asksOnly_mono {Q : Type} {R : Q → Type} {γ : Type} {ok ok' : Q → Prop} {p : Prog Q R γ} (h : AsksOnly ok p)
    (u : ∀ x, ok x → ok' x) : AsksOnly ok' p := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨u x h.1, fun r => ih r (h.2 r)⟩
theorem asksOnly_map {Q : Type} {R : Q → Type} {γ δ : Type} {ok : Q → Prop} {p : Prog Q R γ} (f : γ → δ) (h : AsksOnly ok p) :
    AsksOnly ok (f <$> p) := asksOnly_bind _ _ h fun _ => trivial
theorem asksOnly_serve {Q Q' σ γ : Type} {R : Q → Type} {R' : Q' → Type} {h : (y : Q) → σ → Prog Q' R' (R y × σ)}
    {ok : Q → Prop} {ok' : Q' → Prop} (u : ∀ y s, ok y → AsksOnly ok' (h y s)) :
    ∀ (p : Prog Q R γ) (s : σ), AsksOnly ok p → AsksOnly ok' (p.serve h s) := by
  intro p
  induction p with
  | ret a => intro s _; trivial
  | draw d k ih => intro s hp; exact fun b => ih b s (hp b)
  | ask y k ih => intro s hp; exact asksOnly_bind _ _ (u y s hp.1) fun r => ih r.1 r.2 (hp.2 r.1)
theorem asksOnly_true {Q : Type} {R : Q → Type} {γ : Type} (p : Prog Q R γ) : AsksOnly (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem asksOnly_right {G₀ Z Z₀ : Type} {RG : G₀ → Type} {V : Z → Type} {V₀ : Z₀ → Type} {γ : Type} {okG : G₀ → Prop}
    {p : Prog (G₀ ⊕ Z) (Two RG V) γ} (h : AsksOnly (Sum.elim okG fun _ => True) p) :
    AsksOnly (Sum.elim okG fun _ => True) (right (V₀ := V₀) p) := by
  rw [right_eq_via]
  refine asksOnly_via _ p h fun q hq => ?_
  rcases q with g | z
  · exact ⟨hq, fun _ => trivial⟩
  · exact ⟨hq, fun _ => trivial⟩

theorem secOk_kept {H : List (Bytes × ℕ)} {x : SecretCall G} (h : x.kept = true) : SecOk H x :=
  ⟨fun f e => (by subst e; cases h), fun y n e => (by subst e; cases h)⟩
def LowOk (H : List (Bytes × ℕ)) : StepCall G ⊕ SecretCall G → Prop | .inl _ => True | .inr x => SecOk H x
theorem vault_low_ok {H : List (Bytes × ℕ)} (v : Vault G) (hv : VOk H v) : AsksOnly (LowOk H) (v.answer false) := by
  by_cases e : ∃ x h, v = .sec x h
  · obtain ⟨x, h, rfl⟩ := e
    exact ⟨hv x h rfl, fun _ => trivial⟩
  · push Not at e
    refine asksOnly_mono (asksOnly_of_only (ByteBlame.Road.within_answer v e)) fun y hy => ?_
    rcases y with b | x
    · trivial
    · exact secOk_kept hy
theorem vc_ok {H : List (Bytes × ℕ)} (last : α → State G → X Bool) (v : Vault G) (hv : VOk H v) (w : GameState G) :
    AsksOnly (Sum.elim (SecOk H) fun _ => True) (((vault (G := G) false (Party G → Bytes) α).comp (core last)).host v ((), w)) := by
  refine asksOnly_map _ (asksOnly_serve (ok := Sum.elim (LowOk H) fun _ => True) (fun y s hy => ?_) _ w ?_)
  · rcases y with y | z
    · show AsksOnly _ (right _)
      refine asksOnly_right ?_
      rcases y with b | x
      · exact asksOnly_via _ _ (asksOnly_true _) fun _ _ => ⟨trivial, fun _ => trivial⟩
      · exact ⟨hy, fun _ => trivial⟩
    · exact z.elim
  · exact asksOnly_map _ (asksOnly_via _ _ (vault_low_ok v hv) fun y hy => ⟨hy, fun _ => trivial⟩)
theorem above_ok {H : List (Bytes × ℕ)} (k : Kit G) (last : α → State G → X Bool) (r : ByteMove G) (hr : RealOk H r)
    (sa : (above k last).σ) : AsksOnly (Sum.elim (SecOk H) fun _ => True) ((above k last).host r sa) := by
  obtain ⟨ws, ⟨⟩, w⟩ := sa
  refine asksOnly_map _ (asksOnly_serve (ok := Sum.elim (VOk H) fun _ => True) (fun y s hy => ?_) _ _
    (asksOnly_via _ _ (wire_answer_ok (k := k) r hr ws) fun y hy => ⟨hy, fun _ => trivial⟩))
  rcases y with v | z
  · obtain ⟨⟨⟩, w'⟩ := s
    show AsksOnly _ (right _)
    exact asksOnly_right (vc_ok last v hy w')
  · exact z.elim
end Refine.MoulinMajorityFull
