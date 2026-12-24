import Common.Hops.Statement.Layers
import Ml87.Quantum.Main
import Common.OracleGames.Proof.RuleTop
import Common.Hops.Proof.ReprogramMany
-- A copy of `Common.Hops.Proof.PassMeets` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Programs with q calls and quantum adversaries meet their gains, and the game Hide for a caller -/
noncomputable section
namespace Common.Hop.Pass
open Classical Function

theorem meets : Meets := by
  intro I Q α R o
  refine ⟨fun A q h k n => ?_, fun A q d h hA k n => ?_⟩
  · have c := relayed.2 _ _ _ _ A o q h
    refine ⟨fun μ hμ => ?_, fun M hM => (counted.2.2 _ _ _ _ q k n 0 M 0 c).2 hM⟩
    obtain ⟨-, a, b, e⟩ := counted.2.1 _ _ _ _ _ q k n μ c
    exact ⟨a, b, e hμ, fun m => ReprogramMany.counted _ _ _ _ q k n m μ hμ c⟩
  · obtain ⟨⟨-, -, -, -, fr, -⟩, -, ⟨hide, -, -, -, -, search, -⟩, ⟨-, fresh, factor, -⟩, collide, -⟩ := Quantum.allClaims
    obtain ⟨e, caps⟩ := fr _ _ _ _ A o 1 q d h
    replace caps := caps hA
    rw [← e]
    refine ⟨fun μ hμ => ⟨?_, ?_, ?_, fun m => ?_⟩, fun M hM => ?_⟩
    · simpa [Gains.quantum] using hide _ _ _ _ _ 1 q d h caps k n μ
    · simpa [Gains.quantum] using search _ _ _ _ _ 1 q d h caps k n μ
    · simpa [Gains.quantum, Quantum.collisionBound] using collide _ _ _ _ _ 1 q d h caps k n μ hμ
    · simpa [Gains.quantum] using fresh _ _ _ _ 1 q d h caps k n m μ hμ
    · simpa [Gains.quantum] using factor _ _ _ _ 1 q d h caps k n M hM

variable {Q : Type} {R : Q → Type}
/-- The relay that takes the frame off a caller. -/
def unframe (R : Q → Type) : Relay (Frame.Reply (α := Bool) R Unit) R :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun
    | .start, s => .ret ((), s)
    | .call x, s => .ask (.inl x) fun r => .ret (r, s)
    | .finish b, s => .ret (b, s)⟩
/-- A program between the frame's two messages. -/
abbrev inFrame {I α : Type} (p : Prog Q R α) : Prog (Frame Q α) (Frame.Reply R I) Bool :=
  (p.serve (Q' := Frame Q α) (R' := Frame.Reply R I) (fun x _ => .ask (.call x) fun r => .ret (r, ())) ()).bind
    fun a => .ask (.finish a.1) .ret
theorem run_unframe (B : Caller R) : (unframe R).run (framed B) = B () := by
  have all (p : Prog Q R Bool) : ∀ T, (unframe R).go (inFrame p) () T = p := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw p k ih => exact fun T => congrArg _ (funext fun b => ih b T)
    | ask x k ih => exact fun T => congrArg _ (funext fun r => ih r T)
  exact ((unframe R).run_eq _).trans (all _ _)
theorem fits_unframe {o a c : Q → Bool} {B : Caller R} {n : ℕ} (h : ∀ x, o x → a x)
    (own : Law.Calls (fun x => c x && !o x) (B ()) n) : (unframe R).Fits (Frame.mark o) a c (framed B) 1 n := by
  have all (p : Prog Q R Bool) : ∀ T n, Law.Calls (fun x => c x && !o x) p n →
      (unframe R).Mine (Frame.mark o) c (inFrame p) () T n := by
    induction p with
    | ret a => exact fun _ _ _ => trivial
    | draw p k ih => exact fun T n u b hb => ih b T n (u b hb)
    | ask x k ih => exact fun T n u => ⟨u.1, fun r => ih r T _ (u.2 r)⟩
  refine ⟨?_, (unframe R).mine_iff.2 (all _ _ n own)⟩
  rintro (_ | x | b) s hx
  · exact absurd hx (by simp [Frame.mark])
  · exact ⟨.ask (.inl x) .ret, ⟨h x hx, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · exact absurd hx (by simp [Frame.mark])
theorem hides : Hides := by
  intro Q X R Y B v n μ hμ hB looks
  have e : (fun c : Hide.Call Q X => (!c matches .send _) && !(c matches .ask _)) = (· matches .look _) := by
    funext c; cases c <;> rfl
  have := ((hB 1 n).1 μ hμ).1 _ _ _ _ (unframe _) (fits_unframe (fun _ h => h) (e ▸ looks))
  rwa [run_unframe] at this
end Common.Hop.Pass
