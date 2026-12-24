import Flurry.Proof.BaseVia
import Common.MLDSA
import Common.Oracle
import Common.OracleGames.Statement.Relay
import Common.Prog
import Common.Laws
import Common.OracleGames.Proof.NestLaw
import Common.OracleGames.Proof.CountLaw
import Common.OracleGames.Proof.RelayTop
import Common.Basic
/-! # A relay runs game, and it fits when its code keeps to the counts -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Q' Z Z' σ τ α β γ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
variable {Gm : Type} {RG : Gm → Type} (ν : (z : Z) → PMF (V z)) (c : Mat → Code G σ (Two RG V)) (start : PMF σ)
  (W : Forgery G → Prop → Read → Mem G → σ → Prop)

abbrev FR (G : Setting) : Frame (Call G) (Forgery G) → Type := Frame.Reply Call.Reply (Rho × Mat)
/-- The adversary's calls, each as a call of the frame. -/
abbrev inFrame (p : Prog (Call G) Call.Reply α) : Prog (Frame (Call G) (Forgery G)) (FR G) (α × Unit) :=
  p.serve (fun x _ => .ask (.call x) fun r => .ret (r, ())) ()
/-- The relay's answers, with their types written out. -/
def answers (x : Frame (Call G) (Forgery G)) (s : (Rho × Mat) × Mem G × σ) :
    Prog (Gm ⊕ Z) (Two RG V) (FR G x × (Rho × Mat) × Mem G × σ) := (relay ν c start W).answer x s
theorem serve_inFrame (p : Prog (Call G) Call.Reply α) (rho A) (s : Mem G × σ) :
    (inFrame p).serve (answers ν c start W) ((rho, A), s) =
      (fun r => ((r.1, ()), (rho, A), r.2)) <$> p.serve (fun x => (step (c A) rho A x).run) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    refine (Law.map_bind (fun r : _ × Mem G × σ => (r.1, (rho, A), r.2)) ((step (c A) rho A x).run s)
      fun r => (inFrame (k r.1)).serve (answers ν c start W) r.2).trans ?_
    exact (congrArg _ (funext fun r : _ × Mem G × σ => ih r.1 r.2)).trans (Law.bind_assoc ..).symm
theorem serve_framed (𝒜 : Attacker G) :
    Prod.fst <$> (framedBy 𝒜).serve (answers ν c start W) (relay ν c start W).start =
      (fun p : Prop => decide p) <$> game c start W 𝒜 := by
  refine congrArg (Prog.draw _) (funext fun A => congrArg (Prog.draw _) (funext fun s0 =>
    congrArg (Prog.draw _) (funext fun rho => ?_)))
  show Prog.bind (Prog.serve (answers ν c start W) (Prog.bind (inFrame (𝒜 rho A)) fun a => .ask (.finish a.1) .ret)
    ((rho, A), (Mem.empty, s0))) _ = Prog.bind (Prog.bind (Prog.serve _ (𝒜 rho A) _) _) _
  rw [Law.serve_bind, serve_inFrame, Law.map_bind, Law.bind_assoc, Law.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  show Prog.bind (Prog.bind (Prog.bind (reading (c A) A W rho r.1 r.2.2) _) _) _ =
    Prog.bind (Prog.bind (reading (c A) A W rho r.1 r.2.2) _) _
  rw [Law.bind_assoc, Law.bind_assoc, Law.bind_assoc]
  rfl
theorem plain_map {o : Q → Bool} {p : Prog Q R α} {k : ℕ} (h : Law.Plain o p k) (f : α → β) : Law.Plain o (f <$> p) k :=
  h.bind (b := 0) fun _ => trivial
/-- Own along a run in the frame: requests cost at most C, and B is left for the last check. -/
theorem own_inFrame {b : Gm ⊕ Z → Bool} {C B : ℕ} (rho A)
    (hstep : ∀ x s, x.isHash = false → Law.Calls b ((step (c A) rho A x).run s) C)
    (last : ∀ f s, Law.Calls b (reading (c A) A W rho f s) B)
    {p : Prog (Call G) Call.Reply (Forgery G)} {q : ℕ} (hq : p.Calls (!·.isHash) q) (s : Mem G × σ) :
    Law.Own (marks G) b (answers ν c start W)
      ((inFrame p).bind fun a => (.ask (.finish a.1) .ret : Prog _ (FR G) Bool)) ((rho, A), s) (C * q + B) := by
  induction p generalizing s q with
  | ret a =>
    show Law.Spends b (answers ν c start W (.finish a) ((rho, A), s)) _ fun _ _ => True
    exact Law.spends_of_calls (Law.calls_map.2 (last a s.2)) (Nat.le_add_left ..) fun _ _ _ => trivial
  | draw p k ih => exact fun b _ => ih b (hq b) s
  | ask x k ih =>
    show Law.Own _ _ _ (.ask (.call x) fun r => (inFrame (k r)).bind fun a =>
      (.ask (.finish a.1) .ret : Prog _ (FR G) Bool)) _ _
    unfold Law.Own
    obtain ⟨h1, h2⟩ := hq
    cases hx : x.isHash <;> simp only [hx, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] at h1 h2
    · rw [if_neg (by simp [Frame.mark, hx])]
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' h1
      exact Law.spends_map.2 (Law.spends_of_calls (hstep x s hx) (by simp [Nat.mul_add]; omega) fun r j hj =>
        (ih r.1 (h2 r.1) r.2).mono (by simp [Nat.mul_add] at hj ⊢; omega))
    · rw [if_pos (by simp [Frame.mark, hx])]; exact fun r => ih r (h2 r) s

theorem relays : Relays := by
  intro G Gm Z σ RG V ν c start W 𝒜
  refine ⟨congrArg (aside ν) (serve_framed ν c start W 𝒜), fun a b k qS qD v hs hm => fits_of_own _ ?_ ?_⟩
  · rintro (_ | x | _) ⟨⟨rho, A⟩, s, K⟩ hx
    · cases hx
    · cases x with
      | g x => exact ⟨some <$> (c A).g x K, plain_map ((hm A).1 x K) _,
          (Functor.map_map _ _ ((c A).g x K)).trans (Functor.map_map some (·, (rho, A), s, K) ((c A).g x K)).symm⟩
      | h y => exact ⟨some <$> (c A).h y K, plain_map ((hm A).2.1 y K) _,
          (Functor.map_map _ _ ((c A).h y K)).trans (Functor.map_map some (·, (rho, A), s, K) ((c A).h y K)).symm⟩
      | _ => cases hx
    · cases hx
  · intro A _ s0 _ rho _
    exact (own_inFrame ν c start W (C := 2 * G.N + 8) (B := 7 * 1) rho A ((hm A).2.2.2 rho)
      (fun f s => reading_calls (hm A).2.2.1 A W rho f s) (hs rho A).1 (.empty, s0)).mono
      (by simp only [mine, Nat.mul_add]; omega)
end Flurry
