import Graupel.Proof.SignLockNine
import Graupel.Proof.TwoLockTop
import Graupel.Proof.TwoSignLockParts
open Common.Hop Graupel.Lock Graupel.Reductions
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caps Cover Holder InCode Inner Released Tries code late locking own setup unlocked)
export Graupel (keyTestRate)
end Graupel.Proof.Two.Sign
namespace Graupel.Proof.Two.Sign.Boxed
export Graupel.Proof.Sign.Boxed (Answer Ties calls_fresh calls_read calls_written closing fits locking_follows low upLock withD)
end Graupel.Proof.Two.Sign.Boxed
noncomputable section
namespace Graupel.Proof.Two.Sign.Boxed
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Keygen
open Common (Game Gains onBelow)
open Graupel.Proof.Hops (Tools)
open Graupel (Key)
open Graupel.Lock (Stage)
variable {σ : Type} (C : Caps) (E : Engine)

variable {C E}
theorem boxed_eq (start : PMF σ) (answer : Answer C E σ) (fix : Holder → σ → Holder) (code' : Holder → InCode E)
    (inj : ∀ k, Injective (fix k)) (key : ∀ k s, (fix k s).pk = k.pk) (giv : ∀ k s, (fix k s).given = k.given)
    (same : ∀ k s, code' (fix k s) = late C E k (closing answer s))
    (law : (start.bind fun s => (holders E).map (fix · s)) = holders E) (B) :
    (game (setup C E) start answer).chance ((toLock C E).run B) = (triedBy C E code').chance B := by
  refine follows_on (code := locking C E) ((fun s => ((), .start, s)) <$> sample start) (low answer).serve
    (fun k u => fix k u.2) Ties (fun k u => key k u.2) (fun k u => ?_) ?_ (fun _ => ⟨le_rfl, fun _ => ⟨fun _ => rfl, nofun⟩⟩) B
  · simp only [same, (inj k).eq_iff]; exact locking_follows answer k u.2
  · have := (Alike.draw start fun s _ => Alike.map (holders E) (fix · s) fun k _ => .refl _).trans (Alike.split start _
      fun k => (.ret (k.given, k, Sign.Tries.start, fun _ => none) : Prog Inner Sign.Inner.Ans (_ × _ × Tries E.Block × Cover))).symm
    simp only [law, giv] at this
    exact this
theorem holders_anew : (secrets.bind fun D => (holders E).map (withD · D)) = holders E := by
  simp only [holders, holder, PMF.map_bind, PMF.map_comp]
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun x => (PMF.bind_comm ..).trans (congrArg _ (funext fun s =>
    (PMF.bind_comm ..).trans (congrArg _ (funext fun γ => congrArg _ (funext fun D =>
      PMF.bind_const secrets (PMF.pure (⟨⟨x.1, x.2, high (image x.2 s)⟩, image x.2 s, s, γ, D⟩ : Holder)))))))))
theorem set_eq (B) : (Lock.real (setup C E)).chance ((toLock C E).run B) = (tried C E .set).chance B := by
  rw [tried_eq]
  refine boxed_eq _ _ withD _ (fun k _ _ e => congrArg Sign.Holder.D e) (fun _ _ => rfl) (fun _ _ => rfl) (fun k D => ?_)
    holders_anew B
  refine congrArg (late C E k) (funext₂ fun x h => congrArg (Prog.draw (unif Key)) (funext fun sd => ?_))
  exact (LawfulMonad.bind_assoc (m := Prog Inner Sign.Inner.Ans) ..).symm
theorem ideal_eq (B) : (Lock.ideal (setup C E)).chance ((toLock C E).run B) = (tried C E .ideal).chance B := by
  rw [tried_eq]
  refine boxed_eq _ _ (fun k _ => k) _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun k _ => ?_)
    ((PMF.pure_bind ..).trans (PMF.map_id _)) B
  refine congrArg (late C E k) (funext₂ fun x h => ?_)
  simp only [unlocked, Bool.false_eq_true, false_and, if_false]
  refine congrArg (Prog.draw (unif Key)) (funext fun sd => congrArg (Prog.draw · _) ?_)
  by_cases r : Released x h
  exacts [(if_pos r).trans (if_pos r).symm, (if_neg r).trans (if_neg r).symm]
theorem nine (T : Tools) : Hop9 := fun C E B v h p b => by
  have own' : (layer C E (locking C E)).Own Sign.Call.isOra (onBelow Call.isOracle) B (own C - C.tries) :=
    have u (z) : Law.Calls (onBelow Call.isOracle) (upLock (C := C) (E := E) z) 1 := calls_one _
    layer_own (code := locking C E) (d := 1) (a := 1) (w := 1) (fun _ s y => calls_read s u y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (fun k x mu b s => ⟨Nat.zero_le _, fun _ => calls_written s u k x mu b _ _⟩)
      (fun _ _ _ _ _ => ⟨Nat.zero_le _, fun _ => Law.calls_map.2 (Law.calls_map.2 (u _))⟩) (by unfold own; omega) B
  have pass := (T.passes _ _ _ _ _ _ _ _ (layer C E (locking C E)) _ _ _ (layer_profile (up := upLock) (fun _ => rfl)
    fun _ _ => weigh_below rfl le_rfl)).1 ⟨((holders E).support_nonempty.some, .start, fun _ => none)⟩ B v _ own' b
  have m : 0 ≤ Lock.mass := by unfold Lock.mass; positivity
  have e : C.tries + 1 * (own C - C.tries) = own C := by unfold own; omega
  have := Lock.bound T (setup C E) (fits h) ((toLock C E).run B) _ pass (p _ _ _ _ m).1 (p _ _ _ _ m).2.1
  simp only [set_eq, ideal_eq, Gains.under, id, e] at this
  exact this
end Graupel.Proof.Two.Sign.Boxed
