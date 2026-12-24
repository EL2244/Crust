import Graupel.Proof.LastMessage.SignFirst
import Graupel.Proof.LastMessage.SignPlan
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
open Common.Hop Graupel.Lock Graupel.Proof.Hops Graupel.Proof.Sign
/-! # Graupel: the lock hides, for a last step that reads no list -/
noncomputable section
namespace Graupel.Proof.Two.Sign.Blind.Boxed
export Graupel.Proof.Sign.Boxed (Follows Over Stages bare_on calls_forges down left left_start on_drop serve_idle serve_left serve_map serve_ready)
end Graupel.Proof.Two.Sign.Blind.Boxed
namespace Graupel.Proof.Two.Sign.Blind.Boxed
export Graupel.Proof.Two.Sign.Boxed (begun)
end Graupel.Proof.Two.Sign.Blind.Boxed
namespace Graupel.Proof.Two.Sign.Blind.Boxed
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool Graupel.Proof.Hops.Keygen
open Common (Game Layer Nothing onBelow)
variable {Q Q' τ : Type} {R' : Q' → Type} {C : Caps} {E : Engine}
variable (C E)
def triedBy (code : Holder → InCode E) : Game Given InReply Output :=
  .on Inner.dist (begun E) (hosting C code (·.pk)) fun o s => (code s.1).forges s.1.pk o (blank s.2)
theorem tried_eq (m : Mode) : tried C E m = triedBy C E (code C E m) := by
  simp only [tried, decide_true, Bool.and_true, id_map']; rfl
def layer (code : Over E R') : Layer Given InReply Output Unit R' Bool :=
  ⟨Holder × Tries E.Block × Cover, Empty, Nothing, fun e => e.elim, fun _ => begun E, hosting C code (·.pk),
    fun o s => (code s.1).forges s.1.pk o (blank s.2)⟩
variable {C E}
/-- fix puts what the box holds into the holder. -/
theorem follows_on {code : Over E R'} {code' : Holder → InCode E} (f : Prog Inner Sign.Inner.Ans (Unit × τ))
    (H : (y : Q') → τ → Prog Inner Sign.Inner.Ans (R' y × τ)) (fix : Holder → τ → Holder) (J : ℕ → Stages → τ → Prop)
    (key : ∀ k u, (fix k u).pk = k.pk)
    (F : ∀ k u, Follows C (code k) (code' (fix k u)) (down H) fun n g u' => J n g u' ∧ fix k u' = fix k u)
    (first : Common.Alike (f >>= fun y => (fun r => (r.1, fix r.2.1 y.2, r.2.2)) <$> begun E) (begun E))
    (start : Leaves (fun y => J 0 (fun _ => .new) y.2) f) (B) :
    (Game.on Inner.dist f H fun b _ => pure b).chance ((layer C E code).run B) = (triedBy C E code').chance B := by
  rw [layer, bare_on]
  refine on_drop (fun s => (fix s.1.1 s.2, s.1.2)) (fun s => J s.1.2.1.used.length s.1.2.1.stage s.2) ?_ ?_
    (fun x s j => ?_) (fun o s _ => ?_) B
  · rw [_root_.map_bind]; exact first
  · exact leaves_bind start fun y j _ => j
  · obtain ⟨a, b⟩ := (F s.1.1 s.2).serve (pk := s.1.1.pk) x s.1.2 s.2 ⟨j, rfl⟩
    simp only [hosting, serve_map, Functor.map_map, key]
    refine ⟨?_, leaves_fmap (leaves_mono b fun r e => e.1)⟩
    rw [← a, Functor.map_map]
    exact bind_congr_leaves b fun r e => congrArg (fun k => Prog.ret (r.1.1, k, r.1.2)) e.2
  · rw [(F s.1.1 s.2).forges, key, bind_map_left]; exact bind_pure _
/-- Codes that differ in the lock alone, where they have one law at each table, give one chance. -/
theorem closes_congr {closes closes' : Holder → (x : Close) → Held → Prog Inner Sign.Inner.Ans x.Value}
    (h : ∀ g k x y, fixed g (closes k x y) = fixed g (closes' k x y)) (B) :
    (triedBy C E fun k => late C E k (closes k)).chance B = (triedBy C E fun k => late C E k (closes' k)).chance B := by
  have : ∀ z : Inner, Countable z.Ans := by rintro ((_ | _) | _) <;> infer_instance
  have step (g x s) : fixed g (hosting C (fun k => late C E k (closes k)) (·.pk) x s) =
      fixed g (hosting C (fun k => late C E k (closes' k)) (·.pk) x s) := by
    obtain ⟨k, t, s⟩ := s
    rcases x with z | x | x | x
    · rfl
    · rfl
    · rfl
    by_cases r : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, r⟩ := r
      simp only [hosting, serve_ready _ _ r, fixed_map]
      exact congrArg _ (congrArg _ (h ..))
    · simp only [hosting, serve_idle _ _ r]
  refine le_antisymm (on_le _ (fun _ => Eq) ?_ ?_ ?_ B) (on_le _ (fun _ => Eq) ?_ ?_ ?_ B)
  · exact fun g F F' u => avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g x s _ F F' rfl u; rw [step]; exact avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g o s _ rfl; exact le_rfl
  · exact fun g F F' u => avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g x s _ F F' rfl u; rw [step]; exact avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g o s _ rfl; exact le_rfl
/-- The layer's own marked calls, from the counts of the parts. -/
theorem layer_own {code : Over E R'} {mark : Q' ⊕ Empty → Bool} {d a w n : ℕ}
    (hh : ∀ k s y, Law.Calls mark ((code k).hash s y) d) (hm : ∀ k x n s, Law.Calls mark ((code k).more x n s) 0)
    (hs : ∀ k x b, Law.Calls mark ((code k).split x b) 0) (ho : ∀ k x mu b s, Law.Calls mark ((code k).opens x mu b s) a)
    (hc : ∀ k x h, Law.Calls mark ((code k).closes x h) w) (room : C.tries * (2 * d + a + w) + 6 * d ≤ n) (B) :
    (layer C E code).Own Sign.Call.isOra mark B n := by
  have mine (p : Prog (Call Inner (Fin 8)) InReply Output) : ∀ s k, left C d a w s.2.1 ≤ k →
      (layer C E code).Mine Sign.Call.isOra mark p s k := by
    induction p with
    | ret o => exact fun s k u => Law.calls_mono (calls_forges (hh _) ..) ((Nat.le_add_left ..).trans u)
    | draw q f ih => exact fun s k u b _ => ih b s k u
    | ask x f ih =>
      intro s k u; by_cases hx : x.isOra = true
      · exact (if_pos hx).mpr fun r => ih r s k u
      · exact (if_neg hx).mpr (Law.spends_map.2 ((serve_left (hh _) (hm _) (hs _) (ho _) (hc _) x s.2 k hx u).imp
          fun r j l => ih r.1 _ j l))
  exact fun _ _ _ => mine _ _ _ (left_start.trans_le room)
/-- A call of an oracle reads a written cell or makes one marked call below. -/
theorem layer_profile {code : Over E R'} {o' : Q' → Bool} {up : (z : Inner) → Prog (Q' ⊕ Empty) (Two R' Nothing) z.Ans}
    (e : ∀ k, (code k).ora = reading up) (h : ∀ z k, Weigh o' k (up z) k) :
    (layer C E code).Profile Sign.Call.isOra o' id := fun x s hx => by
  rcases x with z | _ | _
  · refine ⟨reading up s.2.2 z, ?_, fun k => ?_⟩
    · show _ <$> _ <$> (code s.1).ora s.2.2 z = _
      rw [e, Functor.map_map]; rfl
    · rcases z with (y | _) | _
      · show Weigh o' k (read up s.2.2 y) k
        unfold read; cases s.2.2 y
        exacts [h .., trivial]
      all_goals exact h ..
  all_goals cases hx
end Graupel.Proof.Two.Sign.Blind.Boxed
namespace Graupel.Proof.Two.Sign.Blind.Boxed
export Graupel.Proof.Sign.Boxed (Answer Ties calls_fresh calls_read calls_written closing fits locking_follows low upLock withD)
end Graupel.Proof.Two.Sign.Blind.Boxed
namespace Graupel.Proof.Two.Sign.Blind.Boxed
export Graupel.Proof.Two.Sign.Boxed (holders_anew)
end Graupel.Proof.Two.Sign.Blind.Boxed
namespace Graupel.Proof.Two.Sign.Blind.Boxed
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool Graupel.Proof.Hops.Keygen
open Common (Game Gains onBelow)
open Graupel.Proof.Hops (Tools)
open Graupel (Key)
open Graupel.Lock (Stage)
variable {σ : Type} (C : Caps) (E : Engine)
variable {C E}
/-- A box of the lock under toLock is a game on tries. -/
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
end Graupel.Proof.Two.Sign.Blind.Boxed
namespace Graupel.Proof.Two.Sign.Blind.Boxed
export Graupel.Proof.Sign.Boxed (Spent calls_fresh calls_opens calls_read place place_inj route routed same seeds sending sending_follows shown shown_ideal shown_real upHide)
end Graupel.Proof.Two.Sign.Blind.Boxed
namespace Graupel.Proof.Two.Sign.Blind.Boxed
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool Graupel.Proof.Hops.Keygen
open Common (Game Gains Nothing onBelow)
open Graupel.Proof.Hops (Tools)
open Graupel (Key)
open Graupel.Lock (Stage)
variable {C : Caps} {E : Engine}
variable (C E)
variable {C E} (shut : seeds.Name → Hide.X seeds Fine)
theorem seeds_eq (T : Tools) (B) : (Hide.boxed seeds shut).chance ((layer C E (sending C E)).run B) =
    (triedBy C E fun k => late C E k (shown C shut)).chance B := by
  rw [Hide.boxed, ← on_via (ν' := Inner.dist) route fun p => T.tables.1 _ _ _ _ _ _ _ place same p place_inj
    (by rintro ((_ | _) | _) <;> exact PMF.map_id _)]
  exact follows_on (pure ((), [])) (routed shut) (fun k _ => k) Spent (fun _ _ => rfl) (fun k _ => sending_follows shut k)
    (.refl _) nofun B
theorem ten (T : Tools) : Hop10 := fun C E B v _ b => by
  have u (z) : Law.Calls (onBelow Hide.Call.isOra) (upHide z) 1 := by rcases z with (_ | _) | _ <;> exact calls_one _
  have u' (z) : Law.Calls (onBelow (!Hide.Call.isOra ·)) (upHide z) 0 := by
    rcases z with (_ | _) | _ <;> exact calls_call _ le_rfl
  have calls : (layer C E (sending C E)).Own Sign.Call.isOra (onBelow Hide.Call.isOra) B (own C - C.tries) :=
    layer_own (code := sending C E) (w := 0) (fun _ s y => calls_read s u y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (calls_opens u) (fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) (by unfold own; omega) B
  have sends : (layer C E (sending C E)).Own Sign.Call.isOra (onBelow (!Hide.Call.isOra ·)) B C.tries :=
    layer_own (code := sending C E) (w := 1) (fun _ s y => calls_read s u' y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (calls_opens u') (fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) (by omega) B
  obtain ⟨pass, sent, -⟩ := T.passes _ _ _ _ _ _ _ _ (layer C E (sending C E)) _ Hide.Call.isOra _
    (layer_profile (up := upHide) (fun _ => rfl) (by rintro ((_ | _) | _) _ <;> exact weigh_below rfl le_rfl))
  have e : C.tries + 1 * (own C - C.tries) = own C := by unfold own; omega
  have := Hide.bound T seeds _ _ C.tries (pass ⟨((holders E).support_nonempty.some, .start, fun _ => none)⟩ B v _ calls b)
    (Hide.sent _ _ _ (sent B _ sends))
  rw [Hide.real, Hide.ideal, seeds_eq _ T, seeds_eq _ T, closes_congr fun g _ => shown_real g,
    closes_congr fun g _ => shown_ideal g] at this
  simp only [Gains.under, id, e] at this
  rw [tried_eq, tried_eq]
  exact this
end Graupel.Proof.Two.Sign.Blind.Boxed
namespace Graupel.Proof.Two.Sign.Blind
theorem hop9 : Hop9 := Boxed.nine tools
theorem hop10 : Hop10 := Boxed.ten tools
end Graupel.Proof.Two.Sign.Blind
