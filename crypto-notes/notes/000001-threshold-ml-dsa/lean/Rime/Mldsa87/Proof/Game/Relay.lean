import Common.Hops.Proof.PassTop
import Rime.Mldsa87.Statement.Claims
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model
open Classical Function Shared.Games Shared.GamesRime Common
open Common.Hop.Pass (bounds_layer)

namespace Small
section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α')
theorem calls_run (a : Q → Bool) (c : Q' → Bool) (w : ℕ) (first : ∀ i, Law.Calls (onBelow c) (L.first i) 0)
    (host : ∀ x s, Law.Calls (onBelow c) (L.host x s) (w * (a x).toNat)) (last : ∀ b s, Law.Calls (onBelow c) (L.last b s) 0)
    {A : I → Prog Q R α} {n : ℕ} (h : ∀ i, Law.Calls a (A i) n) (i : I') : Law.Calls c (L.run A i) (w * n) := by
  have all (p : Prog Q R α) : ∀ (s : L.σ) n, Law.Calls a p n →
      Law.Calls (onBelow c) ((p.serve L.host s).bind fun r => L.last r.1 r.2) (w * n) := by
    induction p with
    | ret b => exact fun s _ _ => Law.calls_mono (last b s) (Nat.zero_le _)
    | draw p f ih => exact fun s n u b hb => ih b s n (u b hb)
    | ask x f ih =>
      intro s n u
      rw [show (Prog.ask x f).serve L.host s = (L.host x s).bind fun r => (f r.1).serve L.host r.2 from rfl,
        Law.bind_assoc, Law.calls_bind]
      exact Law.spends_of_calls (host x s) (Nat.mul_le_mul_left _ u.1) fun r m l =>
        Law.calls_mono (ih r.1 r.2 _ (u.2 _)) (by rw [Nat.mul_sub]; exact l)
  rw [Layer.run, aside, serve_keeps, Law.calls_map, Law.calls_iff]
  exact spends_down L.ν (Law.calls_iff.1 (Law.calls_bind.2 (Law.spends_of_calls (first i) (Nat.zero_le _) fun y m l =>
    Law.calls_mono (all _ _ _ (h _)) l))) _
theorem bounds_run (s₀ : L.σ) (o : Q → Bool) (o' : Q' → Bool) (pro : L.Profile o o' id)
    (first : ∀ i, Law.Calls (onBelow o') (L.first i) 0) (host : ∀ x s, ¬ o x → Law.Calls (onBelow o') (L.host x s) 0)
    (last : ∀ b s, Law.Calls (onBelow o') (L.last b s) 0) {A : I → Prog Q R α} {v : Gains} (h : v.Bounds o A) :
    v.Bounds o' (L.run A) := by
  have all (p : Prog Q R α) : ∀ (s : L.σ) n, L.Mine o (onBelow o') p s n := by
    induction p with
    | ret b => exact fun s _ => Law.calls_mono (last b s) (Nat.zero_le _)
    | draw p f ih => exact fun s n b _ => ih b s n
    | ask x f ih =>
      intro s n
      unfold Layer.Mine
      split_ifs with hx
      · exact fun r => ih r s n
      · exact Law.spends_of_calls (host x s hx) (Nat.zero_le _) fun r m _ => ih _ _ _
  exact bounds_layer (n₀ := 0) s₀ pro (fun i => Law.spends_of_calls (first i) le_rfl fun y m _ => all _ _ _) h
end

variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}
theorem relay_calls (c : O ⊕ Send ρ W → Bool) (w : ℕ) (h : ∀ y, 2 * (c (.inr y)).toNat ≤ w) (h' : ∀ y y', c (.inr y) = c (.inr y'))
    (y : Move ρ W) (s : Links) : Law.Calls (onBelow c) (relay (Rep := Rep) y s) w := by
  have one (y : Send ρ W) : (c (.inr y)).toNat ≤ w := by have := h y; omega
  have two (y y' : Send ρ W) : (c (.inr y')).toNat ≤ w - (c (.inr y)).toNat := by have := h y; rw [h' y' y]; omega
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _⟩ <;> unfold relay
  · dsimp only; split_ifs
    · exact ⟨one _, fun _ => trivial⟩
    · trivial
  · exact ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
  · exact fun _ _ => ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
  · dsimp only; split
    · exact ⟨one _, fun | some _ => ⟨two _ _, fun _ => trivial⟩ | none => trivial⟩
    · trivial
  all_goals
    dsimp only; split
    · exact ⟨one _, fun _ => trivial⟩
    · trivial
theorem down_profile : (down ρ W Rep).Profile Sum.isLeft Sum.isLeft id := by
  rintro (o | y) s hx
  · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · cases hx
theorem down_quiet (y : Move ρ W) (s : Links) : Law.Calls (onBelow Sum.isLeft) (relay (Rep := Rep) y s) 0 :=
  relay_calls _ 0 (fun _ => le_rfl) (fun _ _ => rfl) y s
end Small
open Rime.Mldsa87.MaskedForm.Model.Small Small

theorem relayed : Relayed := by
  intro ρ W
  refine ⟨fun O Rep A v N => ⟨fun h => ?_, fun h => ?_, fun q h i => ?_⟩, fun I Q Q' α R R' e back o o' eo A v N => ⟨fun h => ?_, fun h i => ?_⟩⟩
  · refine bounds_run (down ρ W Rep) ⟨0, fun _ => none, fun _ => none, fun _ => none⟩ _ _ down_profile (fun _ => trivial) ?_ (fun _ _ => trivial) h
    rintro (o | y) s hx
    · exact absurd rfl hx
    · exact down_quiet y s
  · refine calls_run (down ρ W Rep) _ _ 2 (fun _ => trivial) ?_ (fun _ _ => trivial) h
    rintro (o | y) s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact relay_calls _ 2 (fun _ => le_rfl) (fun _ _ => rfl) y s
  · rw [← one_mul q]
    refine calls_run (down ρ W Rep) _ _ 1 (fun _ => trivial) ?_ (fun _ _ => trivial) h i
    rintro (o | y) s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact down_quiet y s
  · refine bounds_run (rename R' e back) () _ _ (fun x s hx => ⟨.ask (.inl (e x)) fun r => .ret (back x r), rfl, fun _ =>
      ⟨(eo x).trans hx, le_rfl, fun _ => trivial⟩⟩) (fun _ => trivial) (fun x s hx => ⟨?_, fun _ => trivial⟩) (fun _ _ => trivial) h
    show (o' (e x)).toNat ≤ 0
    simp [eo, hx]
  · rw [← one_mul N]
    refine calls_run (rename R' e back) _ _ 1 (fun _ => trivial) (fun x s => ⟨?_, fun _ => trivial⟩) (fun _ _ => trivial) h i
    show (!o' (e x)).toNat ≤ 1 * (!o x).toNat
    simp [eo]
end Rime.Mldsa87.MaskedForm.Model
