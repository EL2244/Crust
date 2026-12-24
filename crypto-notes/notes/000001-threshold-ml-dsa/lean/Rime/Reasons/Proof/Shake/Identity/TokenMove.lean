import Rime.Proof.Identity.Game.ShakeTokenMove
import Rime.Reasons.Proof.Shake.Identity.Flat
import Rime.Reasons.Proof.Shake.SwingMove
open Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake.Identity.Token
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell Rime.Tool Rime.Shake.Forge Rime.Shake.Swing
variable {ρ : Row} {σ α β VK Z : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
namespace Shown
theorem still_asks {O : Type} {Rep : O → Type} {y : Model.Move ρ (marked W₀ lab σ)} (n : Still y) (L : Links) :
    Swing.Asks Sends' (Reasons.relay (Rep := Rep) y L) := by
  cases y
  case deliver | ack => exact n.elim
  case recover => exact ⟨trivial, fun _ => trivial⟩
  all_goals exact (Token.still_asks n L).bind fun _ => trivial
end Shown
variable (C : Whole.Coding (Tm W₀ lab σ)) (S : Coded C.L VK σ) (use : Bool)
namespace Shown
def pHost (new : Bool) : (c : (Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) → St W₀ lab σ →
    Prog Ground (GroundAns C) (Shown.Mid ρ (marked W₀ lab σ) σ C.L c × St W₀ lab σ)
  | .inl (.inl z), s => (·, s) <$> call (Sum.inl z)
  | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> Shown.flatBy C.L (readingAt C (runAt y s)) y s.2
  | .inr c, s => (·, s) <$> want C S new s.1 c
theorem probe_eq (i new) : Shown.probe C S use i new = .on (groundLaw C) (pFirst C S) (pHost C S new) fun f s => Swing.ends C use i f s.2 := by
  unfold Shown.probe
  congr 1
  · funext c s
    rcases c with (z | y) | c
    · rfl
    · refine congrArg (Functor.map fun r => (r.1, s.1, r.2)) ((Shown.moving_flat C use y s.2).trans ?_)
      cases y <;> rfl
    · rfl
  · exact funext₂ fun f s => Shake.Swing.Shown.found_ends use i f s.2
end Shown
variable {C S use} {g : (z : Ground) → GroundAns C z} {t t' : St W₀ lab σ}
namespace Shown
theorem cp_still {y : Model.Move ρ (marked W₀ lab σ)} (n : Still y) (u : Upper t t') (h : en t.now = en t'.now) :
    Cp g (fun r r' => r.1 = r'.1 ∧ Upper r.2 r'.2 ∧ Keeps t.now t'.now r.2.now r'.2.now)
      (pHost C S false (.inl (.inr y)) t) (pHost C S true (.inl (.inr y)) t') := by
  have run : runAt y t' = runAt y t := by
    cases y <;> try rfl
    simp only [runAt]
    simpa [en, er] using (congrArg (·.1.runs.length) h).symm
  obtain ⟨xi, L, a⟩ := t; obtain ⟨xi', L', a'⟩ := t'
  obtain ⟨rfl, rfl, u⟩ : xi = xi' ∧ L = L' ∧ _ := u
  rw [pHost, pHost, run]
  refine ((cp_serve (I := fun b b' : Rest ρ (marked W₀ lab σ) => b.2.2.1 = b'.2.2.1 ∧ Keeps a.2.2.2 a'.2.2.2 b.2.2.2 b'.2.2.2) ?_
    (still_asks n L) a a' ⟨u, h, Less.refl _, Less.refl _⟩).map (S := fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧
      r.2.2.2.2.1 = r'.2.2.2.2.1 ∧ Keeps a.2.2.2 a'.2.2.2 r.2.2.2.2.2 r'.2.2.2.2.2)
    fun _ _ e => ⟨congrArg (·.1) e.1, congrArg (·.2) e.1, e.2⟩).map fun _ _ e => ⟨e.1, ⟨rfl, e.2.1, e.2.2.1⟩, e.2.2.2⟩
  rintro ((_ | x) | _) b b' q i <;> try exact q.elim
  exact (cp_quiet q i.2.1).map fun r r' e => ⟨e.1, by dsimp only; rw [e.1, i.1], e.2.1, i.2.2.1.trans e.2.2.1, i.2.2.2.trans e.2.2.2⟩
theorem host_deliver (new m r) : pHost C S new (.inl (.inr (.deliver m r))) t =
    (fun o => ((o.1.bind seen, shownBy o.1), t.put o.2)) <$> (Shell.serve (.step m r) t.now).via (readingAt C m) := by
  refine (Functor.map_map ..).trans ((_root_.map_bind ..).trans ((bind_map_left ..).trans ?_))
  exact bind_pure_comp _ _
theorem host_ack (new j gid) : pHost C S new (.inl (.inr (.ack j gid))) t = .draw (unif Key) fun x =>
    (fun o => ((o.1, .none), t.put o.2)) <$> (Shell.serve (.away j (.ack gid x)) t.now).via (readingAt C 0) := by
  refine (Functor.map_map ..).trans (congrArg (Prog.draw _) (funext fun x => ?_))
  refine (_root_.map_bind (m := Prog Ground (GroundAns C)) ..).trans ((bind_map_left (m := Prog Ground (GroundAns C)) ..).trans ?_)
  exact bind_pure_comp _ _
end Shown
end Rime.Shake.Identity.Token
