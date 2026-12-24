import Rime.BoundSessions.Proof.Identity.Form
import Rime.Proof.Identity.PlainFresh
open Rime.Keygen
namespace Rime.BoundSessions.Identity
export Rime.Identity (again alike_of_eq alike_sign beside carry hedged redraw via_id)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (HonestParty via_call via_via)
end Rime.BoundSessions.Keygen
noncomputable section
namespace Rime.BoundSessions.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Keygen.Shell
variable {G : Setting} {T : Signer G} {α β : Type}

abbrev Re (p : Full T α) : Prop := Alike p (p.via (beside again))
theorem re_pure (a : α) : Re (T := T) (pure a) := Alike.refl _
theorem re_bind {p : Full T α} {f : α → Full T β} (h : Re p) (h' : ∀ a, Re (f a)) : Re (p >>= f) := by
  unfold Re; rw [Hop.via_bind]; exact Alike.bind h h'
theorem low_beside (p : BoundSessions.Keygen.Low T α) : (BoundSessions.Keygen.Shell.low p).via (beside (V := BoundSessions.Keygen.Below T) again) = BoundSessions.Keygen.Shell.low p := by
  unfold BoundSessions.Keygen.Shell.low; rw [_root_.Rime.Keygen.via_via]; exact congrArg (p.via ·) (funext fun z => _root_.Rime.Keygen.via_call _ _)
theorem re_low (p : BoundSessions.Keygen.Low T α) : Re (BoundSessions.Keygen.Shell.low p) := by unfold Re; rw [low_beside]
theorem re_draw {q : PMF β} {f : β → Full T α} (h : ∀ b, Re (f b)) : Re (.draw q f) := Alike.draw q fun b _ => h b
theorem re_sign (c : HonestParty G × Signed) (k : Option G.W.identity.Sig → Full T α) (h : ∀ v, Re (k v)) :
    Re (sample (unif Key) >>= fun r => call (Sum.inl (c.1, c.2, r)) >>= k) :=
  alike_sign (fun x => again x) (fun r => (c.1, c.2, r)) (unif Key) (fun _ => rfl) k h
theorem serve_eq (x : Call T) (s : Now T) : BoundSessions.Keygen.Shell.serve x s = if x.isOra ∨ s.2.forged.isSome then (·, s) <$> refused x else
    BoundSessions.Keygen.Shell.low ((brought s.1 x).run.via BoundSessions.Keygen.base) >>= fun l => match spot s l with
      | some f => (·, s.1, { s.2 with forged := f }) <$> refused x
      | none => work' x s := rfl
theorem re_liftR (τ : Route T) (p : Full T α) : Re (p.via (liftR τ)) := by
  induction p with
  | ret a => exact re_pure a
  | draw q k ih => exact re_draw ih
  | ask c k ih =>
    rcases c with c | z
    · show Re ((sample (unif Key) >>= fun r => call (Sum.inl (c.1, c.2.1, r))) >>= fun v => (k v).via (liftR τ))
      rw [LawfulMonad.bind_assoc]
      exact re_sign (c.1, c.2.1) _ ih
    · exact re_bind (re_low _) ih
theorem redraw_again (A : Attacker T) (vk) : Alike ((toRedraw T).run A vk) (((toRedraw T).run A vk).via again) :=
  carry (toRedraw T) call again (fun _ => .refl _) (fun _ _ => re_bind (re_liftR _ _) fun _ => re_pure _) (fun _ _ => re_low _)
    (fun _ => alike_of_eq (via_id _).symm) vk
theorem fresh_redraw (A : Attacker T) (i : HonestParty G) (vk) : Alike ((toSigner G.W.identity i).run ((toRedraw T).run A) vk)
    (((toSigner G.W.identity i).run ((toRedraw T).run A) vk).via redraw) := by
  refine carry (toSigner G.W.identity i) again redraw (fun _ => .refl _) (fun c x => ?_) (fun _ _ => .refl _) (redraw_again A) vk
  have e : (again c).serve (toSigner G.W.identity i).host x = .draw (unif Key) fun r => if c.1 = i then
      .ask (.inl (c.2.1, r)) fun y => .ret (y, x) else .ret (G.W.identity.sign (G.W.identity.gen (x c.1)).2 c.2.1.1 c.2.1.2 r, x) := by
    refine congrArg (Prog.draw _) (funext fun r => ?_)
    show ((toSigner G.W.identity i).host (c.1, c.2.1, r) x).bind _ = _
    simp only [toSigner]; split_ifs <;> rfl
  rw [e]
  split_ifs
  · exact alike_sign redraw (fun r => (c.2.1, r)) (unif Key) (fun _ => rfl) (fun y => .ret (y, x)) fun _ => .refl _
  · exact .refl _
end Rime.BoundSessions.Identity
