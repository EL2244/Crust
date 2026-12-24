import Graupel.Proof.Strong.Release.Counts
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
open Common.Hop Graupel.Lock
/-! # Graupel: the lock hides, with the record of picked points -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops Graupel.Proof.Hops.Tool
  Graupel.Proof.Hops.Keygen Graupel.Proof.Sign Graupel.Proof.Sign.Boxed
open Common (Game onBelow)
open Graupel (Key)
open Graupel.Proof.Two.Sign.Boxed (begun holders_anew layer_profile)
variable {Q' τ σ : Type} {R' : Q' → Type} (C : Caps) (E : Two.Sign.Engine)

/-- The game on fresh blocks with the given code. -/
def triedBy (code : Holder → InCode E) : Game Sign.Given InReply Sign.Output :=
  .on Inner.dist ((fun y => (y.1, y.2, Points.start)) <$> begun E) (noting C code (·.pk)) (ending code (·.pk))
theorem tried_by (m : Mode) : tried C E m = triedBy C E (code C E m) := by
  simp only [tried, decide_true, Bool.and_true, id_map']; rfl
/-- The layer that runs the code over a box, with the record. -/
def boxing (code : Over E R') := pointed (Two.Sign.Boxed.layer C E code) id (·.pk) fun o s n =>
  n.beaten ((code s.1).hash s.2.2) s.1.pk o
variable {C E}
/-- fix puts what the box holds into the holder. -/
theorem follows_on {code : Over E R'} {code' : Holder → InCode E} (f : Prog Inner Inner.Ans (Unit × τ))
    (H : (y : Q') → τ → Prog Inner Inner.Ans (R' y × τ)) (fix : Holder → τ → Holder) (J : ℕ → Stages → τ → Prop)
    (key : ∀ k u, (fix k u).pk = k.pk)
    (F : ∀ k u, Follows C (code k) (code' (fix k u)) (Boxed.down H) fun n g u' => J n g u' ∧ fix k u' = fix k u)
    (first : Common.Alike (f >>= fun y => (fun r => (r.1, fix r.2.1 y.2, r.2.2)) <$> begun E) (begun E))
    (start : Leaves (fun y => J 0 (fun _ => .new) y.2) f) (B) :
    (Game.on Inner.dist f H fun b _ => pure b).chance ((boxing C E code).run B) = (triedBy C E code').chance B := by
  refine (bare_on _ _ (noting C code (·.pk)) (ending code (·.pk)) ..).trans ?_
  refine on_drop (fun s => ((fix s.1.1.1 s.2, s.1.1.2), s.1.2)) (fun s => J s.1.1.2.1.used.length s.1.1.2.1.stage s.2) ?_ ?_
    (fun x s j => ?_) (fun o s _ => ?_) B
  · refine Eq.mp (congrArg (Common.Alike · _) ?_) (Alike.bind_left first fun y => pure (y.1, y.2, Points.start))
    rw [_root_.map_bind]; exact Law.bind_assoc ..
  · exact leaves_bind start fun y j _ => j
  · obtain ⟨a, b⟩ := (F s.1.1.1 s.2).serve (pk := s.1.1.1.pk) x s.1.1.2 s.2 ⟨j, rfl⟩
    simp only [noting_eq, Boxed.serve_map, Functor.map_map, key]
    refine ⟨?_, leaves_fmap (leaves_mono b fun r e => e.1)⟩
    rw [← a, Functor.map_map]
    exact bind_congr_leaves b fun r e => congrArg (fun k => Prog.ret (r.1.1, (k, r.1.2), s.1.2.next s.1.1.1.pk.A s.1.1.2.1 r.1.2.1 x r.1.1)) e.2
  · rw [ending, ending, beaten_call, beaten_call _ _ (hash := (code' _).hash _), Boxed.serve_kept fun y => (F s.1.1.1 s.2).hash _ y s.2,
      key, bind_map_left]
    exact bind_pure _
/-- Codes that differ in the lock alone, where they have one law at each table, give one chance. -/
theorem closes_congr {closes closes' : Holder → (x : Close) → Held → Prog Inner Inner.Ans x.Value}
    (h : ∀ g k x y, fixed g (closes k x y) = fixed g (closes' k x y)) (B) :
    (triedBy C E fun k => late C E k (closes k)).chance B = (triedBy C E fun k => late C E k (closes' k)).chance B := by
  refine SetAt.on_live _ id (fun _ => True) (fun _ => (PMF.map_id _).symm) (fun g x s _ => Eq.trans ?_ (PMF.map_id _).symm)
    (fun _ _ _ => rfl) (fun _ _ _ n => (n trivial).elim) (fun _ _ _ n => (n trivial).elim) (fun _ _ _ n => (n trivial).elim) B
  obtain ⟨⟨k, t, s⟩, l⟩ := s
  rcases x with z | x | x | x
  · rfl
  · rfl
  · rfl
  by_cases r : ∃ n a z, t.stage x.τ = .ready n a z
  · obtain ⟨n, a, z, r⟩ := r
    simp only [id, noting_eq, serve_ready _ _ r, fixed_map]
    exact congrArg _ (congrArg _ (h ..))
  · simp only [id, noting_eq, serve_idle _ _ r]
/-- The layer's own marked calls, from the counts of the parts. -/
theorem boxing_own {code : Over E R'} {mark : Q' ⊕ Empty → Bool} {d a w n : ℕ}
    (hh : ∀ k s y, Law.Calls mark ((code k).hash s y) d) (hm : ∀ k x n s, Law.Calls mark ((code k).more x n s) 0)
    (hs : ∀ k x b, Law.Calls mark ((code k).split x b) 0) (ho : ∀ k x mu b s, Law.Calls mark ((code k).opens x mu b s) a)
    (hc : ∀ k x h, Law.Calls mark ((code k).closes x h) w) (room : C.tries * (2 * d + a + w) + 6 * d ≤ n) (B) :
    (boxing C E code).Own Sign.Call.isOra mark B n :=
  recorded_own (L := Two.Sign.Boxed.layer C E code) (fun s => Boxed.left C d a w s.2.1) (fun _ _ _ => left_start.trans_le room)
    (fun x s k hx u => Law.spends_map.2 (serve_left (hh _) (hm _) (hs _) (ho _) (hc _) x s.2 k hx u))
    (fun _ _ _ => Law.calls_mono (calls_beaten _ _ (hh _ _) _) (Nat.le_add_left ..)) B
theorem boxing_profile {code : Over E R'} {o' : Q' → Bool} (h : (Two.Sign.Boxed.layer C E code).Profile Sign.Call.isOra o' id) :
    (boxing C E code).Profile Sign.Call.isOra o' id := pointed_profile h

/-- A box of the lock under toLock is a game on attempts. -/
theorem boxed_eq (start : PMF σ) (answer : Boxed.Answer C E σ) (fix : Holder → σ → Holder) (code' : Holder → InCode E)
    (inj : ∀ k, Injective (fix k)) (key : ∀ k s, (fix k s).pk = k.pk) (giv : ∀ k s, (fix k s).given = k.given)
    (same : ∀ k s, code' (fix k s) = late C E k (Boxed.closing answer s))
    (law : (start.bind fun s => (Two.Sign.holders E).map (fix · s)) = Two.Sign.holders E) (B) :
    (game (Sign.setup C E) start answer).chance ((toLock C E).run B) = (triedBy C E code').chance B := by
  refine follows_on (code := locking C E) ((fun s => ((), .start, s)) <$> sample start) (low answer).serve
    (fun k u => fix k u.2) Boxed.Ties (fun k u => key k u.2) (fun k u => ?_) ?_ (fun _ => ⟨le_rfl, fun _ => ⟨fun _ => rfl, nofun⟩⟩) B
  · simp only [same, (inj k).eq_iff]; exact locking_follows answer k u.2
  · have := (Alike.draw start fun s _ => Alike.map (Two.Sign.holders E) (fix · s) fun k _ => .refl _).trans (Alike.split start _
      fun k => (.ret (k.given, k, Tries.start, fun _ => none) : Prog Inner Inner.Ans (_ × _ × Tries E.Block × Cover))).symm
    simp only [law, giv] at this
    exact this
theorem set_eq (B) : (Lock.real (Sign.setup C E)).chance ((toLock C E).run B) = (tried C E .set).chance B := by
  rw [tried_by]
  refine boxed_eq _ _ withD _ (fun k _ _ e => congrArg Holder.D e) (fun _ _ => rfl) (fun _ _ => rfl) (fun k D => ?_)
    holders_anew B
  refine congrArg (late C E k) (funext₂ fun x h => congrArg (Prog.draw (unif Key)) (funext fun sd => ?_))
  exact (LawfulMonad.bind_assoc (m := Prog Inner Inner.Ans) ..).symm
theorem ideal_eq (B) : (Lock.ideal (Sign.setup C E)).chance ((toLock C E).run B) = (tried C E .ideal).chance B := by
  rw [tried_by]
  refine boxed_eq _ _ (fun k _ => k) _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun k _ => ?_)
    ((PMF.pure_bind ..).trans (PMF.map_id _)) B
  refine congrArg (late C E k) (funext₂ fun x h => ?_)
  simp only [unlocked, Bool.false_eq_true, false_and, if_false]
  refine congrArg (Prog.draw (unif Key)) (funext fun sd => congrArg (Prog.draw · _) ?_)
  by_cases r : Sign.Released x h
  exacts [(if_pos r).trans (if_pos r).symm, (if_neg r).trans (if_neg r).symm]
theorem hop9 : Hop9 := fun C E B v h p b => by
  have own' : (boxing C E (locking C E)).Own Sign.Call.isOra (onBelow Lock.Call.isOracle) B (Sign.own C - C.tries) :=
    have u (z) : Law.Calls (onBelow Lock.Call.isOracle) (upLock (C := C) (E := E) z) 1 := calls_one _
    boxing_own (code := locking C E) (d := 1) (a := 1) (w := 1) (fun _ s y => calls_read s u y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (fun k x mu b s => ⟨Nat.zero_le _, fun _ => calls_written s u k x mu b _ _⟩)
      (fun _ _ _ _ _ => ⟨Nat.zero_le _, fun _ => Law.calls_map.2 (Law.calls_map.2 (u _))⟩) (by unfold Sign.own; omega) B
  have pass := (tools.passes _ _ _ _ _ _ _ _ (boxing C E (locking C E)) _ _ _ (boxing_profile (layer_profile (up := upLock)
    (fun _ => rfl) fun _ _ => weigh_below rfl le_rfl))).1
    ⟨(((Two.Sign.holders E).support_nonempty.some, .start, fun _ => none), .start)⟩ B v _ own' b
  have m : 0 ≤ Lock.mass := by unfold Lock.mass; positivity
  have e : C.tries + 1 * (Sign.own C - C.tries) = Sign.own C := by unfold Sign.own; omega
  have := Two.Lock.bound tools (Sign.setup C E) (fits h) ((toLock C E).run B) _ pass (p _ _ _ _ m).1 (p _ _ _ _ m).2.1
  simp only [set_eq, ideal_eq, Gains.under, id, e] at this
  exact this

theorem seeds_eq (shut : seeds.Name → Hide.X seeds Fine) (B) : (Hide.boxed seeds shut).chance ((boxing C E (sending C E)).run B) =
    (triedBy C E fun k => late C E k (shown C shut)).chance B := by
  rw [Hide.boxed, ← on_via (ν' := Inner.dist) route fun p => tools.tables.1 _ _ _ _ _ _ _ place same p place_inj
    (by rintro ((_ | _) | _) <;> exact PMF.map_id _)]
  exact follows_on (pure ((), [])) (routed shut) (fun k _ => k) Spent (fun _ _ => rfl) (fun k _ => sending_follows shut k)
    (.refl _) nofun B
theorem hop10 : Hop10 := fun C E B v _ b => by
  have u (z) : Law.Calls (onBelow Hide.Call.isOra) (upHide z) 1 := by rcases z with (_ | _) | _ <;> exact calls_one _
  have u' (z) : Law.Calls (onBelow (!Hide.Call.isOra ·)) (upHide z) 0 := by
    rcases z with (_ | _) | _ <;> exact calls_call _ le_rfl
  have calls : (boxing C E (sending C E)).Own Sign.Call.isOra (onBelow Hide.Call.isOra) B (Sign.own C - C.tries) :=
    boxing_own (code := sending C E) (w := 0) (fun _ s y => calls_read s u y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (calls_opens u) (fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) (by unfold Sign.own; omega) B
  have sends : (boxing C E (sending C E)).Own Sign.Call.isOra (onBelow (!Hide.Call.isOra ·)) B C.tries :=
    boxing_own (code := sending C E) (w := 1) (fun _ s y => calls_read s u' y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (calls_opens u') (fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) (by omega) B
  obtain ⟨pass, sent, -⟩ := tools.passes _ _ _ _ _ _ _ _ (boxing C E (sending C E)) _ Hide.Call.isOra _ (boxing_profile
    (layer_profile (up := upHide) (fun _ => rfl) (by rintro ((_ | _) | _) _ <;> exact weigh_below rfl le_rfl)))
  have e : C.tries + 1 * (Sign.own C - C.tries) = Sign.own C := by unfold Sign.own; omega
  have := Hide.bound tools seeds _ _ C.tries
    (pass ⟨(((Two.Sign.holders E).support_nonempty.some, .start, fun _ => none), .start)⟩ B v _ calls b)
    (Hide.sent _ _ _ (sent B _ sends))
  rw [Hide.real, Hide.ideal, seeds_eq, seeds_eq, closes_congr fun g _ => shown_real g,
    closes_congr fun g _ => shown_ideal g] at this
  simp only [Gains.under, id, e] at this
  rw [tried_by, tried_by]
  exact this
end Graupel.Release.Marks
