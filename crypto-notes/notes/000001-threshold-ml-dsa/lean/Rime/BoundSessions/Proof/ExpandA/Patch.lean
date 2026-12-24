import Rime.BoundSessions.Proof.ExpandA.PatchKeep
import Rime.BoundSessions.Proof.ExpandA.Plant
import Rime.Proof.ExpandA.Patch
open Common.Hop
namespace Rime.BoundSessions.Wide
export Rime.Wide (Full Patch Stream fill fills ntt of z)
end Rime.BoundSessions.Wide
namespace Rime.BoundSessions.Wide.Patched
export Rime.Wide.Patched (After after_ask after_each early pin start)
end Rime.BoundSessions.Wide.Patched
namespace Rime.BoundSessions.Wide.Swap
export Rime.Wide.Swap (beneath chance_same exact leaves_via play_sim)
end Rime.BoundSessions.Wide.Swap
noncomputable section
namespace Rime.BoundSessions.Wide.Patched
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Wide.Swap
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (r : ℕ) (A : Attacker T) (i : Dealt.Input G)
def Made (rho : Key) (M : Mat) (P : Patch) (U : Tab (Side T)) : Prop :=
  ∀ a b, ∃ u : Full, U (.inl (rho, a, b)) = some u ∧ P a b = fill (ntt (M a b)) u.1
theorem after_patch (ν) (rho : Key) (M : Mat) : After ν (patch (T := T) rho M) (Made rho M) :=
  after_each (Q := fun a (x : Fin 5 → Stream) (U : Tab (Side T)) =>
      ∀ b, ∃ u : Full, U (.inl (rho, a, b)) = some u ∧ x b = fill (ntt (M a b)) u.1)
    (fun a => after_each (Q := fun b (x : Stream) (U : Tab (Side T)) => ∃ u : Full, U (.inl (rho, a, b)) = some u ∧ x = fill (ntt (M a b)) u.1)
      (fun b => after_ask (V := Side T) (.inl (rho, a, b)) fun u => fill (ntt (M a b)) u.1)
      fun _ _ _ _ o ⟨u, e, x⟩ => ⟨u, o _ _ e, x⟩) fun _ _ _ _ o h b => let ⟨u, e, x⟩ := h b; ⟨u, o _ _ e, x⟩
def rest (P : Patch) := play ((fun y => (y.1, y.2, P)) <$> (refilled T C' ld r).first i) (planted T C' ld r).host (planted T C' ld r).last A
theorem rest_eq {P : Patch} {U : Tab (Side T)} (h : Made i.1 i.2.1 P U) : (rest C' ld r A i P).via (beneath (pin U)) =
    (play ((refilled T C' ld r).first i) (refilled T C' ld r).host (refilled T C' ld r).last A).via (beneath (pin U)) := by
  refine (via_play ..).trans (Eq.trans ?_ (via_play ..).symm)
  refine play_sim (·, P) (start ·.2.1 = (i.1, i.2.1)) (Common.via_map ..) (leaves_via (leaves_via (first_keeps i) _) _)
    (fun x s e => ?_) (fun x s e => leaves_via ?_ _) (fun a s _ => rfl) A
  · cases x with
    | send c _ => exact Common.via_map ..
    | x p =>
      have e₁ : s.2.1.rho₀ = i.1 := congrArg Prod.fst e
      have e₂ : s.2.1.A₀ = i.2.1 := congrArg Prod.snd e
      show Prog.via _ (if p.1 = s.2.1.rho₀ then _ else _) = _ <$> ((pin U (.inl p)).via _ >>= fun u : Full =>
        .ret (if p.1 = s.2.1.rho₀ then fill (ntt (s.2.1.A₀ p.2.1 p.2.2)) u.1 else u.1, s))
      by_cases c : p.1 = s.2.1.rho₀
      · obtain ⟨u, a, b⟩ := h p.2.1 p.2.2
        have a' : U (.inl p) = some u := by rw [← a, ← e₁, ← c]
        simp only [if_pos c, pin, a', e₂, b]; rfl
      · simp only [if_neg c]
        show (Prog.via _ (pin U (.inl p))).bind _ = _
        generalize pin U (.inl p) = t
        induction t with
        | ret a => rfl
        | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
        | ask z k ih => exact congrArg (Prog.ask _) (funext ih)
  · cases x with
    | x p => exact fun _ => e
    | send c _ => exact leaves_via (host_keeps c s e) _
theorem plants (Tl : Tools) : Plants := fun G T c C' ld r A _ => by
  rw [refills C' ld r A Tl c]
  refine chance_same Tl _ fun i σ H s => ?_
  have e : (planted T C' ld r).run A i = aside (refilled T C' ld r).ν
      (((patch i.1 i.2.1).via fun z => .ask (.inr z) .ret) >>= rest C' ld r A i) := congrArg (aside _) (LawfulMonad.bind_assoc ..)
  exact (early (after_patch _ i.1 i.2.1) _ _ (fun _ _ h => rest_eq C' ld r A i h) σ H s).trans
    (congrArg (fun p => lawWith H p s) e.symm)
end Rime.BoundSessions.Wide.Patched
