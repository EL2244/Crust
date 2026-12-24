import Graupel.Proof.IdealKeygen.LowLock
import Graupel.Proof.Strong.Release.SignLock
import Graupel.Turns.Keys.Strong.Proof.Set
open Common.Hop
/-! # After key generation, the strong forms: the lock hides -/
noncomputable section
namespace Graupel.Turns.Keys.Strong
namespace Locked
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign Graupel.Proof.Sign.Boxed Graupel.Proof.Hops.Keygen
open Common (Game Gains)
open Graupel.Proof.Hops (tools)
open Graupel.Proof.Two.Sign.Boxed (begun holders_anew layer layer_profile)
open Graupel.Release.Marks (Points noting noting_eq pointed pointed_profile beaten_call)
open Graupel.Tamper (Named any ora own_late profile_late)
open Graupel.IdealKeygen (sampled drawOn bare_late late_drop alike_run chance_alike)
open WithTokens (Moved gamma alike_gamma)
open Cells (law turning winning calls_won)
variable {Q' σ τ : Type} {R' : Q' → Type} (C : Caps) (E : Two.Sign.Engine) (o : Origin) (up : Sign.Output → Prop)

def triedBy (code : Holder → InCode E) : Game Sign.Given (Named InReply (Moved o)) Sign.Output :=
  drawOn Inner.dist ((fun y => (y.1, y.2, Points.start)) <$> begun E) (noting C code (·.pk))
    (winning up code (·.pk)) Sign.Call.isOra any (law o) (turning o)
theorem tried_by (m : Mode) : Cells.triedAt C E o up m = triedBy C E o up (code C E m) := by
  simp only [Cells.triedAt, decide_true, Bool.and_true, id_map']; rfl
/-- The signer's steps over a box, with the record, and the same with the draw of Γ. -/
def boxing (code : Over E R') := pointed (layer C E code) id (·.pk) fun a s n => won up n ((code s.1).hash s.2.2) s.1.pk a
def onBox (code : Over E R') := sampled (boxing C E up code) Sign.Call.isOra any false (law o) (turning o)
variable {C E o up}
/-- fix puts what the box holds into the holder. -/
theorem follows_on {code : Over E R'} {code' : Holder → InCode E} (f : Prog Inner Inner.Ans (Unit × τ))
    (H : (y : Q') → τ → Prog Inner Inner.Ans (R' y × τ)) (fix : Holder → τ → Holder) (J : ℕ → Boxed.Stages → τ → Prop)
    (key : ∀ k u, (fix k u).pk = k.pk) (kept : ∀ k u, (fix k u).s = k.s ∧ (fix k u).γ = k.γ)
    (turn : ∀ γ k u, fix { k with γ } u = { fix k u with γ })
    (F : ∀ k u, Follows C (code k) (code' (fix k u)) (down H) fun n g u' => J n g u' ∧ fix k u' = fix k u)
    (first : Alike (f >>= fun y => (fun r => (r.1, fix r.2.1 y.2, r.2.2)) <$> begun E) (begun E))
    (start : Leaves (fun y => J 0 (fun _ => .new) y.2) f) (B) :
    (Game.on Inner.dist f H fun b _ => pure b).chance ((onBox C E o up code).run B) = (triedBy C E o up code').chance B := by
  have e : onBox C E o up code = sampled ⟨_, Empty, Nothing, fun e => e.elim, fun _ => (fun y => (y.1, y.2, Points.start)) <$> begun E,
      noting C code (·.pk), winning up code (·.pk)⟩ Sign.Call.isOra any false
      (law o) (turning o) := by
    unfold onBox boxing pointed Graupel.Release.recorded
    rfl
  rw [e]
  refine (bare_late (μ := law o) (put := turning o) _ _ _ _ f H).trans ?_
  refine late_drop (fun s => ((fix s.1.1.1 s.2, s.1.1.2), s.1.2)) (fun s => J s.1.1.2.1.used.length s.1.1.2.1.stage s.2) ?_ ?_
    (fun x s j => ?_) (fun a s _ => ?_) fun d s j => ⟨congrArg₂ (gamma o d) (kept ..).1.symm (kept ..).2.symm,
      fun γ => ⟨congrArg (fun k => ((k, s.1.1.2), s.1.2)) (turn ..), j⟩⟩
  · refine Eq.mp (congrArg (Common.Alike · _) ?_) (Alike.bind_left first fun y => pure (y.1, y.2, Points.start))
    rw [_root_.map_bind]; exact Law.bind_assoc ..
  · exact leaves_bind start fun y j _ => j
  · obtain ⟨a, b⟩ := (F s.1.1.1 s.2).serve (pk := s.1.1.1.pk) x s.1.1.2 s.2 ⟨j, rfl⟩
    simp only [noting_eq, Boxed.serve_map, Functor.map_map, key]
    refine ⟨?_, leaves_fmap (leaves_mono b fun r e => e.1)⟩
    rw [← a, Functor.map_map]
    exact bind_congr_leaves b fun r e => congrArg (fun k => Prog.ret (r.1.1, (k, r.1.2), s.1.2.next s.1.1.1.pk.A s.1.1.2.1 r.1.2.1 x r.1.1)) e.2
  · dsimp only [winning, won]; split_ifs; · rfl
    rw [beaten_call, beaten_call _ _ (hash := (code' _).hash _), Boxed.serve_kept fun y => (F s.1.1.1 s.2).hash _ y s.2, key,
      bind_map_left]
    exact bind_pure _
theorem onBox_own {code : Over E R'} {mark : Q' ⊕ Empty → Bool} {d a w n : ℕ}
    (hh : ∀ k s y, Law.Calls mark ((code k).hash s y) d) (hm : ∀ k x n s, Law.Calls mark ((code k).more x n s) 0)
    (hs : ∀ k x b, Law.Calls mark ((code k).split x b) 0) (ho : ∀ k x mu b s, Law.Calls mark ((code k).opens x mu b s) a)
    (hc : ∀ k x h, Law.Calls mark ((code k).closes x h) w) (room : C.tries * (2 * d + a + w) + 6 * d ≤ n) (B) :
    (onBox C E o up code).Own ora mark B n :=
  own_late (L := boxing C E up code) (move := fun d s => (fun γ => (true, turning o d γ s)) <$> sample (law o d s))
    (fun s => Boxed.left C d a w s.1.2.1)
    (fun _ _ _ => left_start.trans_le room)
    (fun x s k hx u => Law.spends_map.2 (Law.spends_map.2 (serve_left (hh _) (hm _) (hs _) (ho _) (hc _) x s.1.2 k hx u)))
    (fun _ _ _ l _ _ => l) (fun _ _ => Law.calls_mono (calls_won (hh _ _)) (Nat.le_add_left ..)) B
theorem boxed_eq (start : PMF σ) (answer : Answer C E σ) (fix : Holder → σ → Holder) (code' : Holder → InCode E)
    (inj : ∀ k, Injective (fix k)) (key : ∀ k s, (fix k s).pk = k.pk) (giv : ∀ k s, (fix k s).given = k.given)
    (kept : ∀ k s, (fix k s).s = k.s ∧ (fix k s).γ = k.γ) (turn : ∀ γ k s, fix { k with γ } s = { fix k s with γ })
    (same : ∀ k s, code' (fix k s) = Sign.late C E k (closing answer s))
    (anew : (start.bind fun s => (Two.Sign.holders E).map (fix · s)) = Two.Sign.holders E) (B) :
    (Lock.game (Sign.setup C E) start answer).chance ((onBox C E o up (Sign.locking C E)).run B) = (triedBy C E o up code').chance B := by
  refine follows_on (code := Sign.locking C E) ((fun s => ((), .start, s)) <$> sample start) (Boxed.low answer).serve
    (fun k u => fix k u.2) Boxed.Ties (fun k u => key k u.2) (fun k u => kept k u.2) (fun γ k u => turn γ k u.2)
    (fun k u => ?_) ?_ (fun _ => ⟨le_rfl, fun _ => ⟨fun _ => rfl, nofun⟩⟩) B
  · simp only [same, (inj k).eq_iff]; exact locking_follows answer k u.2
  · have := (Alike.draw start fun s _ => Alike.map (Two.Sign.holders E) (fix · s) fun k _ => .refl _).trans (Alike.split start _
      fun k => (.ret (k.given, k, Tries.start, fun _ => none) : Prog Inner Inner.Ans (_ × _ × Tries E.Block × Cover))).symm
    simp only [anew, giv] at this
    exact this
theorem set_eq (B) : (Lock.real (Sign.setup C E)).chance ((onBox C E o up (Sign.locking C E)).run B) = (Cells.triedAt C E o up .set).chance B := by
  rw [tried_by]
  refine boxed_eq _ _ withD _ (fun k _ _ e => congrArg Holder.D e) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => rfl) (fun k D => ?_) holders_anew B
  refine congrArg (Sign.late C E k) (funext₂ fun x h => congrArg (Prog.draw (unif Key)) (funext fun sd => ?_))
  exact (LawfulMonad.bind_assoc (m := Prog Inner Inner.Ans) ..).symm
theorem ideal_eq (B) : (Lock.ideal (Sign.setup C E)).chance ((onBox C E o up (Sign.locking C E)).run B) =
    (Cells.triedAt C E o up .ideal).chance B := by
  rw [tried_by]
  refine boxed_eq _ _ (fun k _ => k) _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => rfl)
    (fun k _ => ?_) ((PMF.pure_bind ..).trans (PMF.map_id _)) B
  refine congrArg (Sign.late C E k) (funext₂ fun x h => ?_)
  simp only [unlocked, Bool.false_eq_true, false_and, if_false]
  refine congrArg (Prog.draw (unif Key)) (funext fun sd => congrArg (Prog.draw · _) ?_)
  by_cases r : Sign.Released x h
  exacts [(if_pos r).trans (if_pos r).symm, (if_neg r).trans (if_neg r).symm]
theorem lock_near (B) (v : Gains) (h : 11 ≤ C.bits) (p : Positive v) (b : v.Bounds ora B) :
    Common.Near ((Cells.triedAt C E o up .set).chance B) ((Cells.triedAt C E o up .ideal).chance B)
      (2 * v.freshX 1 (Sign.own C) C.tries Lock.mass)
      (2 * v.freshE 1 (Sign.own C) C.tries Lock.mass + Lock.advantages (Sign.setup C E) ((onBox C E o up (Sign.locking C E)).run B)) := by
  have own' : (onBox C E o up (Sign.locking C E)).Own ora (onBelow Lock.Call.isOracle) B (Sign.own C - C.tries) :=
    have u (z) : Law.Calls (onBelow Lock.Call.isOracle) (upLock (C := C) (E := E) z) 1 := calls_one _
    onBox_own (code := Sign.locking C E) (d := 1) (a := 1) (w := 1) (fun _ s y => calls_read s u y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (fun k x mu b s => ⟨Nat.zero_le _, fun _ => calls_written s u k x mu b _ _⟩)
      (fun _ _ _ _ _ => ⟨Nat.zero_le _, fun _ => Law.calls_map.2 (Law.calls_map.2 (u _))⟩) (by unfold Sign.own; omega) B
  have pass := Pass.bounds_layer (L := onBox C E o up (Sign.locking C E))
    (none, ((Two.Sign.holders E).support_nonempty.some, .start, fun _ => none), .start)
    (profile_late (pointed_profile (layer_profile (up := upLock) (fun _ => rfl) fun _ _ => weigh_below rfl le_rfl))) own' b
  have m : 0 ≤ Lock.mass := by unfold Lock.mass; positivity
  have e : C.tries + 1 * (Sign.own C - C.tries) = Sign.own C := by unfold Sign.own; omega
  have := Two.Lock.bound tools (Sign.setup C E) (fits h) ((onBox C E o up (Sign.locking C E)).run B) _ pass (p _ _ _ _ m).1 (p _ _ _ _ m).2.1
  simp only [set_eq, ideal_eq, Gains.under, id, e] at this
  exact this
/-- The solvers of the lock have the same advantages when the draw is written on Γ. -/
theorem advantages_eq (B) : Lock.advantages (Sign.setup caps engine) ((toLock o up).run B) =
    Lock.advantages (Sign.setup caps engine) ((onBox caps engine o up (Sign.locking caps engine)).run B) := by
  have a (m) := alike_run (Lock.reduction (Sign.setup caps engine) m) (alike_gamma o (boxing caps engine up (Sign.locking caps engine))
    Sign.Call.isOra any false (·.1.1) (fun k s => ((k, s.1.2), s.2)) B) ()
  exact Finset.sum_congr rfl fun m _ => congrArg₂ (fun a b => |a - b|) (chance_alike _ fun _ => a m) (chance_alike _ fun _ => a m)
end Locked
theorem hop9 : Hop9 := fun o up B v p b => by
  rw [Cells.tried_at, Cells.tried_at, Locked.advantages_eq]; exact Locked.lock_near B v (by decide) p b
end Graupel.Turns.Keys.Strong
