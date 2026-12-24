import Refine.MoulinMajorityFull.Proof.LevelWhole
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup}

theorem via_map' {Q Q' δ ε : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (f : δ → ε)
    (p : Prog Q R δ) : (f <$> p).via h = f <$> p.via h := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show (h x).bind (fun r => (f <$> k r).via h) = ((h x).bind fun r => (k r).via h).bind _
    rw [Law.bind_assoc]; exact congrArg _ (funext ih)

theorem comp_last_odd {δ : Type} (k : Kit G) (out : OnBytes.Aim × Option δ × Bool → D G (Bool × Win))
    (hout : ∀ a y b, out (a, y, b) = out (a, y, false))
    (Γ : Game (Party G → Bytes) (ByteMove.Reply (G := G)) (LayerOutput G (OnBytes.Aim × Option δ × Bool)))
    (hΓ : ∀ a y b w d z, Γ.last ((a, y, b), w, d) z = Γ.last ((a, y, false), w, d) z)
    (a : OnBytes.Aim) (y : Option δ) (b : Bool) (s : Hosts G) (z : Γ.σ) :
    ((approvalLayer k out).comp Γ).last (a, y, b) (s, z) = ((approvalLayer k out).comp Γ).last (a, y, false) (s, z) := by
  have e (o : OnBytes.Aim × Option δ × Bool) (s : Hosts G) : (approvalLayer k out).last o s =
      (fun r => (o, r.1.getD (false, .shareModQ 0 0), r.2)) <$> (out o s).via (fun y => .ask (.inl y) .ret) := via_map' ..
  show ((approvalLayer k out).last (a, y, b) s).serve _ z >>= _ = ((approvalLayer k out).last (a, y, false) s).serve _ z >>= _
  rw [e, e, hout a y b]
  simp only [Law.map_eq]
  show ((Prog.bind _ _).serve _ z).bind _ = ((Prog.bind _ _).serve _ z).bind _
  rw [Law.serve_bind, Law.serve_bind, Law.bind_assoc, Law.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  show right (Γ.last ((a, y, b), _, _) r.2) = right (Γ.last ((a, y, false), _, _) r.2)
  rw [hΓ]

theorem gameOn_odd (k : Kit G) (level : ℕ) (a : OnBytes.Aim) (y : Option (Out G)) (b : Bool) (w : Bool × Win) (d : Hosts G)
    (z : (gameOn k level).σ) : (gameOn k level).last ((a, y, b), w, d) z = (gameOn k level).last ((a, y, false), w, d) z := rfl
theorem oneGame_odd (k : Kit G) (level : ℕ) (a : OnBytes.Aim) (y : Option (Account G)) (b : Bool) (w : Bool × Win)
    (d : Hosts G) (z : (OnBytes.game k level).σ) :
    (OnBytes.game k level).last ((a, y, b), w, d) z = (OnBytes.game k level).last ((a, y, false), w, d) z := rfl

theorem whole_odd (k : Kit G) (level : ℕ) (X : Tables) (a : OnBytes.Aim) (y : Option (Out G)) (b : Bool) (t : (whole k level).σ) :
    fixed (ans1 (tabW k level X)) ((whole k level).last (a, y, b) t) =
      fixed (ans1 (tabW k level X)) ((whole k level).last (a, y, false) t) := by
  exact congrArg _ (comp_last_odd k _ (fun _ _ _ => rfl) (gameOn k level) (gameOn_odd k level) a y b t.1 t.2)
theorem wholeOne_odd (k : Kit G) (level : ℕ) (tab : (z : (wholeOne k level).Z) → (wholeOne k level).V z) (a : OnBytes.Aim)
    (y : Option (Account G)) (b : Bool) (t : (wholeOne k level).σ) :
    fixed (ans1 tab) ((wholeOne k level).last (a, y, b) t) = fixed (ans1 tab) ((wholeOne k level).last (a, y, false) t) := by
  exact congrArg _ (comp_last_odd k _ (fun _ _ _ => rfl) (OnBytes.game k level) (oneGame_odd k level) a y b t.1 t.2)
end Refine.MoulinMajorityFull.Level
