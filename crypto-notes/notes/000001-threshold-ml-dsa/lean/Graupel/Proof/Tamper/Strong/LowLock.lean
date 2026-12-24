import Graupel.Proof.Strong.Release.SignLock
import Graupel.Proof.Tamper.Lock
import Graupel.Proof.Tamper.Strong.LowBase
open Common.Hop
/-! # Graupel after a steered key generation: the lock hides, and the unlock strings stay hidden, for the strong form by points -/
noncomputable section
namespace Graupel.Tamper.Strong
namespace Locked
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign Graupel.Proof.Sign.Boxed Graupel.Proof.Hops.Keygen
open Common (Game Gains)
open Graupel.Proof.Hops (tools)
open Graupel.Proof.Two.Sign.Boxed (begun layer layer_profile holders_anew)
open Graupel.Proof.Sign.Labels (Tied)
open Graupel.Release.Marks (Points noting noting_eq ending boxing boxing_profile beaten_call calls_beaten)
open Graupel.IdealKeygen (drawOn sampled)
open Graupel.Tamper.Strong.Below (reset lawAt turning)
variable {D Q' σ τ : Type} {R' : Q' → Type} (law : D → Pair → Gamma → PMF Gamma) (C : Caps) (E : Two.Sign.Engine)

/-- The game on fresh blocks with the given code. -/
def triedBy (code : Holder → InCode E) : Game Sign.Given (Named InReply D) Sign.Output :=
  drawOn Inner.dist ((fun y => (y.1, y.2, Points.start)) <$> begun E) (noting C code (·.pk)) (ending code (·.pk))
    Sign.Call.isOra any (lawAt law) turning
theorem tried_by (m : Mode) : Below.triedAt law C E m = triedBy law C E (code C E m) := by
  simp only [Below.triedAt, decide_true, Bool.and_true, id_map']; rfl
/-- The signer's steps over a box, with the record and the draw of Γ. -/
def onBox (code : Over E R') := sampled (boxing C E code) Sign.Call.isOra any false (lawAt law) turning
variable {law C E}
/-- fix puts what the box holds into the holder. It keeps the key, s and Γ. -/
theorem follows_on {code : Over E R'} {code' : Holder → InCode E} (f : Prog Inner Inner.Ans (Unit × τ))
    (H : (y : Q') → τ → Prog Inner Inner.Ans (R' y × τ)) (fix : Holder → τ → Holder) (J : ℕ → Stages → τ → Prop)
    (key : ∀ k u, (fix k u).pk = k.pk) (kept : ∀ k u, (fix k u).s = k.s ∧ (fix k u).γ = k.γ)
    (turn : ∀ γ k u, fix (reset γ k) u = reset γ (fix k u))
    (F : ∀ k u, Follows C (code k) (code' (fix k u)) (down H) fun n g u' => J n g u' ∧ fix k u' = fix k u)
    (first : Alike (f >>= fun y => (fun r => (r.1, fix r.2.1 y.2, r.2.2)) <$> begun E) (begun E))
    (start : Leaves (fun y => J 0 (fun _ => .new) y.2) f) (B) :
    (Game.on Inner.dist f H fun b _ => pure b).chance ((onBox law C E code).run B) = (triedBy law C E code').chance B := by
  have e : onBox law C E code = sampled ⟨_, Empty, Nothing, fun e => e.elim, fun _ => (fun y => (y.1, y.2, Points.start)) <$> begun E,
      noting C code (·.pk), ending code (·.pk)⟩ Sign.Call.isOra any false (lawAt law) turning := by
    unfold onBox boxing Graupel.Release.Marks.pointed Graupel.Release.recorded
    rfl
  rw [e]
  refine (IdealKeygen.bare_late (μ := lawAt law) (put := turning) _ _ _ _ f H).trans ?_
  refine IdealKeygen.late_drop (fun s => ((fix s.1.1.1 s.2, s.1.1.2), s.1.2))
    (fun s => J s.1.1.2.1.used.length s.1.1.2.1.stage s.2) ?_ ?_
    (fun x s j => ?_) (fun o s _ => ?_) fun d s j => ⟨congrArg₂ (law d) (kept ..).1.symm (kept ..).2.symm,
      fun γ => ⟨congrArg (fun k => ((k, s.1.1.2), s.1.2)) (turn ..), j⟩⟩
  · refine Eq.mp (congrArg (Common.Alike · _) ?_) (Alike.bind_left first fun y => pure (y.1, y.2, Points.start))
    rw [_root_.map_bind]; exact Law.bind_assoc ..
  · exact leaves_bind start fun y j _ => j
  · obtain ⟨a, b⟩ := (F s.1.1.1 s.2).serve (pk := s.1.1.1.pk) x s.1.1.2 s.2 ⟨j, rfl⟩
    simp only [noting_eq, Boxed.serve_map, Functor.map_map, key]
    refine ⟨?_, leaves_fmap (leaves_mono b fun r e => e.1)⟩
    rw [← a, Functor.map_map]
    exact bind_congr_leaves b fun r e =>
      congrArg (fun k => Prog.ret (r.1.1, (k, r.1.2), s.1.2.next s.1.1.1.pk.A s.1.1.2.1 r.1.2.1 x r.1.1)) e.2
  · rw [ending, ending, beaten_call, beaten_call _ _ (hash := (code' _).hash _),
      Boxed.serve_kept fun y => (F s.1.1.1 s.2).hash _ y s.2, key, bind_map_left]
    exact bind_pure _
/-- Codes that differ in the lock alone, where they have one law at each table, give one chance. -/
theorem closes_congr {closes closes' : Holder → (x : Close) → Sign.Held → Prog Inner Inner.Ans x.Value}
    (h : ∀ g k x y, fixed g (closes k x y) = fixed g (closes' k x y)) (B) :
    (triedBy law C E fun k => Sign.late C E k (closes k)).chance B =
      (triedBy law C E fun k => Sign.late C E k (closes' k)).chance B := by
  have step (g x s) : fixed g (noting C (fun k => Sign.late C E k (closes k)) (·.pk) x s) =
      fixed g (noting C (fun k => Sign.late C E k (closes' k)) (·.pk) x s) := by
    obtain ⟨⟨k, t, s⟩, l⟩ := s
    rcases x with z | x | x | x
    · rfl
    · rfl
    · rfl
    by_cases r : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, r⟩ := r
      simp only [noting_eq, serve_ready _ _ r, fixed_map]
      exact congrArg _ (congrArg _ (h ..))
    · simp only [noting_eq, serve_idle _ _ r]
  have same {β γ : Type} (p : PMF (β × γ)) : Tied (Labels.Both Eq) p p := fun F F' u =>
    Tied.refl p F F' fun a _ e => e ▸ u a a ⟨rfl, rfl⟩
  refine IdealKeygen.late_tied id (fun _ v => v) injective_id (fun _ => PMF.map_id _) Eq (fun g => same _) ?_ ?_ ?_
  · rintro g x s _ rfl; exact .eqs (step g x s) rfl (same _)
  · rintro g o s _ rfl; rfl
  · rintro d s _ rfl; exact ⟨rfl, fun _ => rfl⟩
/-- The layer's own marked calls, from the counts of the parts. -/
theorem onBox_own {code : Over E R'} {mark : Q' ⊕ Empty → Bool} {d a w n : ℕ}
    (hh : ∀ k s y, Law.Calls mark ((code k).hash s y) d) (hm : ∀ k x n s, Law.Calls mark ((code k).more x n s) 0)
    (hs : ∀ k x b, Law.Calls mark ((code k).split x b) 0) (ho : ∀ k x mu b s, Law.Calls mark ((code k).opens x mu b s) a)
    (hc : ∀ k x h, Law.Calls mark ((code k).closes x h) w) (room : C.tries * (2 * d + a + w) + 6 * d ≤ n) (B) :
    (onBox law C E code).Own ora mark B n :=
  own_late (L := boxing C E code) (move := fun d s => (fun γ => (true, turning d γ s)) <$> sample (lawAt law d s))
    (fun s => Boxed.left C d a w s.1.2.1)
    (fun _ _ _ => left_start.trans_le room)
    (fun x s k hx u => Law.spends_map.2 (Law.spends_map.2 (serve_left (hh _) (hm _) (hs _) (ho _) (hc _) x s.1.2 k hx u)))
    (fun _ _ _ l _ _ => l) (fun _ _ => Law.calls_mono (calls_beaten _ _ (hh _ _) _) (Nat.le_add_left ..)) B

/-! ## The lock -/
theorem boxed_eq (start : PMF σ) (answer : Boxed.Answer C E σ) (fix : Holder → σ → Holder) (code' : Holder → InCode E)
    (inj : ∀ k, Injective (fix k)) (key : ∀ k s, (fix k s).pk = k.pk) (giv : ∀ k s, (fix k s).given = k.given)
    (kept : ∀ k s, (fix k s).s = k.s ∧ (fix k s).γ = k.γ) (turn : ∀ γ k s, fix (reset γ k) s = reset γ (fix k s))
    (same : ∀ k s, code' (fix k s) = Sign.late C E k (Boxed.closing answer s))
    (anew : (start.bind fun s => (Two.Sign.holders E).map (fix · s)) = Two.Sign.holders E) (B) :
    (Lock.game (Sign.setup C E) start answer).chance ((onBox law C E (locking C E)).run B) = (triedBy law C E code').chance B := by
  refine follows_on (code := locking C E) ((fun s => ((), .start, s)) <$> sample start) (low answer).serve
    (fun k u => fix k u.2) Boxed.Ties (fun k u => key k u.2) (fun k u => kept k u.2) (fun γ k u => turn γ k u.2)
    (fun k u => ?_) ?_
    (fun _ => ⟨le_rfl, fun _ => ⟨fun _ => rfl, nofun⟩⟩) B
  · simp only [same, (inj k).eq_iff]; exact locking_follows answer k u.2
  · have := (Alike.draw start fun s _ => Alike.map (Two.Sign.holders E) (fix · s) fun k _ => .refl _).trans (Alike.split start _
      fun k => (.ret (k.given, k, Tries.start, fun _ => none) : Prog Inner Inner.Ans (_ × _ × Tries E.Block × Cover))).symm
    simp only [anew, giv] at this
    exact this
theorem set_eq (B) : (Lock.real (Sign.setup C E)).chance ((onBox law C E (locking C E)).run B) = (Below.triedAt law C E .set).chance B := by
  rw [tried_by]
  refine boxed_eq _ _ withD _ (fun k _ _ e => congrArg Holder.D e) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => rfl) (fun k D => ?_) holders_anew B
  refine congrArg (Sign.late C E k) (funext₂ fun x h => congrArg (Prog.draw (unif Key)) (funext fun sd => ?_))
  exact (LawfulMonad.bind_assoc (m := Prog Inner Inner.Ans) ..).symm
theorem ideal_eq (B) : (Lock.ideal (Sign.setup C E)).chance ((onBox law C E (locking C E)).run B) =
    (Below.triedAt law C E .ideal).chance B := by
  rw [tried_by]
  refine boxed_eq _ _ (fun k _ => k) _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => rfl) (fun k _ => ?_) ((PMF.pure_bind ..).trans (PMF.map_id _)) B
  refine congrArg (Sign.late C E k) (funext₂ fun x h => ?_)
  simp only [unlocked, Bool.false_eq_true, false_and, if_false]
  refine congrArg (Prog.draw (unif Key)) (funext fun sd => congrArg (Prog.draw · _) ?_)
  by_cases r : Sign.Released x h
  exacts [(if_pos r).trans (if_pos r).symm, (if_neg r).trans (if_neg r).symm]
theorem lock_near (B) (v : Gains) (h : 11 ≤ C.bits) (p : Positive v) (b : v.Bounds ora B) :
    Common.Near ((Below.triedAt law C E .set).chance B) ((Below.triedAt law C E .ideal).chance B) (2 * v.freshX 1 (Sign.own C) C.tries Lock.mass)
      (2 * v.freshE 1 (Sign.own C) C.tries Lock.mass + Lock.advantages (Sign.setup C E) ((onBox law C E (locking C E)).run B)) := by
  have own' : (onBox law C E (locking C E)).Own ora (onBelow Lock.Call.isOracle) B (Sign.own C - C.tries) :=
    have u (z) : Law.Calls (onBelow Lock.Call.isOracle) (upLock (C := C) (E := E) z) 1 := calls_one _
    onBox_own (code := locking C E) (d := 1) (a := 1) (w := 1) (fun _ s y => calls_read s u y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (fun k x mu b s => ⟨Nat.zero_le _, fun _ => calls_written s u k x mu b _ _⟩)
      (fun _ _ _ _ _ => ⟨Nat.zero_le _, fun _ => Law.calls_map.2 (Law.calls_map.2 (u _))⟩) (by unfold Sign.own; omega) B
  have pass := Pass.bounds_layer (L := onBox law C E (locking C E))
    (none, ((Two.Sign.holders E).support_nonempty.some, .start, fun _ => none), .start)
    (profile_late (boxing_profile (layer_profile (up := upLock) (fun _ => rfl) fun _ _ => weigh_below rfl le_rfl))) own' b
  have m : 0 ≤ Lock.mass := by unfold Lock.mass; positivity
  have e : C.tries + 1 * (Sign.own C - C.tries) = Sign.own C := by unfold Sign.own; omega
  have := Two.Lock.bound tools (Sign.setup C E) (fits h) ((onBox law C E (locking C E)).run B) _ pass (p _ _ _ _ m).1 (p _ _ _ _ m).2.1
  simp only [set_eq, ideal_eq, Gains.under, id, e] at this
  exact this

/-! ## The unlock strings -/
theorem seeds_eq (shut : seeds.Name → Hide.X seeds Fine) (B) :
    (Hide.boxed seeds shut).chance ((onBox law C E (sending C E)).run B) =
      (triedBy law C E fun k => Sign.late C E k (shown C shut)).chance B := by
  rw [Hide.boxed, ← on_via (ν' := Inner.dist) route fun p => tools.tables.1 _ _ _ _ _ _ _ place same p place_inj
    (by rintro ((_ | _) | _) <;> exact PMF.map_id _)]
  exact follows_on (pure ((), [])) (routed shut) (fun k _ => k) Spent (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => rfl)
    (fun k _ => sending_follows shut k) (.refl _) nofun B
theorem seeds_near (B) (v : Gains) (b : v.Bounds ora B) : Common.Near ((Below.triedAt law C E .ideal).chance B)
    ((Below.triedAt law C E .hidden).chance B) (v.hideX 1 (Sign.own C) eSeed) (v.hideE 1 (Sign.own C) eSeed) := by
  have u (z) : Law.Calls (onBelow Hide.Call.isOra) (upHide z) 1 := by rcases z with (_ | _) | _ <;> exact calls_one _
  have u' (z) : Law.Calls (onBelow (!Hide.Call.isOra ·)) (upHide z) 0 := by
    rcases z with (_ | _) | _ <;> exact calls_call _ le_rfl
  have calls : (onBox law C E (sending C E)).Own ora (onBelow Hide.Call.isOra) B (Sign.own C - C.tries) :=
    onBox_own (code := sending C E) (w := 0) (fun _ s y => calls_read s u y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (calls_opens u) (fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) (by unfold Sign.own; omega) B
  have sends : (onBox law C E (sending C E)).Own ora (onBelow (!Hide.Call.isOra ·)) B C.tries :=
    onBox_own (code := sending C E) (w := 1) (fun _ s y => calls_read s u' y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (calls_opens u') (fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) (by omega) B
  have shape : (onBox law C E (sending C E)).Profile ora Hide.Call.isOra id := profile_late (boxing_profile
    (layer_profile (up := upHide) (fun _ => rfl) (by rintro ((_ | _) | _) _ <;> exact weigh_below rfl le_rfl)))
  have e : C.tries + 1 * (Sign.own C - C.tries) = Sign.own C := by unfold Sign.own; omega
  have := Hide.bound tools seeds _ _ C.tries (Pass.bounds_layer (L := onBox law C E (sending C E))
    (none, ((Two.Sign.holders E).support_nonempty.some, .start, fun _ => none), .start) shape calls b)
    (Hide.sent _ _ _ (Pass.sends_layer shape sends))
  rw [Hide.real, Hide.ideal, seeds_eq, seeds_eq, closes_congr fun g _ => shown_real g, closes_congr fun g _ => shown_ideal g] at this
  simp only [Gains.under, id, e] at this
  rw [tried_by, tried_by]
  exact this
/-- The solvers of the lock have the same advantages when the draw is written on Γ. -/
theorem advantages_eq (law : D → Pair → Gamma → PMF Gamma) (B) : Lock.advantages (Sign.setup caps engine) ((toLock law).run B) =
    Lock.advantages (Sign.setup caps engine) ((onBox law caps engine (locking caps engine)).run B) := by
  have a (m) := IdealKeygen.alike_run (Lock.reduction (Sign.setup caps engine) m)
    (IdealKeygen.alike_late (Graupel.Release.Marks.toLock caps engine) Sign.Call.isOra any false (lawAt law)
      (fun _ s γ => reset γ s.1.1) (fun k s => ((k, s.1.2), s.2)) B) ()
  exact Finset.sum_congr rfl fun m _ => congrArg₂ (fun a b => |a - b|)
    (IdealKeygen.chance_alike _ fun _ => a m) (IdealKeygen.chance_alike _ fun _ => a m)
end Locked
theorem hop9 : Hop9 := fun _ law B v p b => by
  rw [Below.tried_at, Below.tried_at, Locked.advantages_eq]; exact Locked.lock_near B v (by decide) p b
theorem hop10 : Hop10 := fun _ law B v _ b => by rw [Below.tried_at, Below.tried_at]; exact Locked.seeds_near B v b
end Graupel.Tamper.Strong
