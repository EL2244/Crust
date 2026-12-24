import Graupel.Adaptive.Main
import Graupel.Adaptive.Whole.Proof.SignBase
import Graupel.Proof.TwoSignLockNine
open Common.Hop Graupel.Lock
/-! # Graupel under adaptive corruption: the lock hides its centre below the ideal signer -/
noncomputable section
namespace Graupel.Falls.Signer
open Classical Function Common Graupel.Adaptive Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops Graupel.Proof.Hops.Tool
  Graupel.Proof.Hops.Keygen Graupel.Proof.Sign Graupel.Proof.Sign.Boxed
open Common (Game onBelow)
open Graupel.Proof.Two.Sign.Boxed (holders_anew)
variable {σ : Type} (C : Caps) (E : Engine) (rel : Bool)

theorem update_off {α β : Type} {d : DecidableEq α} {a b : α} (h : a ≠ b) (f : α → β) (y : β) :
    @update α (fun _ => β) d f b y a = f a := @update_of_ne _ _ d _ _ h ..
/-- How a game on the centre answers a request. -/
abbrev Answer (σ : Type) := Lock.Label (Sign.setup C E) → Picked → (q : Centre.Request) → σ →
  GameCode (Sign.setup C E) (Fin q.n → Centre.Fine (Sign.setup C E).N)
variable {C E}
/-- The rules of such a game. -/
def box (answer : Answer C E σ) : Centre.Rules (Sign.setup C E) (GameCode (Sign.setup C E)) σ Unit :=
  { read _ := call, opens _ s := (·, s) <$> sample (Lock.values (Sign.setup C E))
    select x w := ((Sign.setup C E).select x w).via fun z => call (Sum.inl z), picked _ _ s := pure ((), s)
    answer k a _ := answer k a }
/-- An attempt that is new above is new below, and one that waits for its lock above waits below. -/
def Holds (L : Name → Bool) (n : ℕ) (g : Stages) (u : Attempts (Sign.setup C E) Unit × σ) : Prop := u.1.count ≤ n ∧
  ∀ a, (g a = .new → u.1.stage a = .new) ∧ ∀ e x z, g a = .ready e x z → ¬ L a → u.1.stage a = .ready e x ()
theorem kept (answer : Answer C E σ) (u) {β : Type} (p : Prog Inner Sign.Inner.Ans β) :
    (p.via (below C E)).serve (Boxed.down (box answer).serve) u = (·, u) <$> p :=
  (serve_kept (r' := call) (fun _ => rfl) p).trans (congrArg _ (Boxed.via_self p))
theorem picking_follows (answer : Answer C E σ) (k : Holder) (s₀ : σ) (L : Name → Bool) :
    Follows C (picking C E k) (Sign.late C E k fun _ _ => pure 0) (Boxed.down (box answer).serve)
      fun n g u => Holds L n g u ∧ u.2 = s₀ := by
  have ends (n m g u a) (j : Holds (σ := σ) (C := C) (E := E) L n g u) (l : n ≤ m) : Holds L m (update g a .over) u :=
    ⟨j.1.trans l, fun b => by
      by_cases e : b = a
      · subst e; simp only [update_self]; exact ⟨nofun, nofun⟩
      · simp only [update_of_ne e]; exact j.2 b⟩
  refine ⟨fun s z u => ?_, fun s y u => ?_, fun x n s u => ?_, fun x b u => rfl,
    fun n g u a j _ => ⟨ends _ _ _ _ _ j.1 (Nat.le_succ _), j.2⟩, ?_, fun n g u x e a z j _ => ⟨rfl, ends _ _ _ _ _ j.1 le_rfl, j.2⟩⟩
  · exact (congrArg (Prog.serve _ · u) (reading_via (below C E) s z)).trans (kept ..)
  · exact (congrArg (Prog.serve _ · u) (read_via (below C E) s y)).trans (kept ..)
  · exact (congrArg (Prog.serve _ · u) (fresh_via (below C E) s x n)).trans (kept ..)
  · rintro n g ⟨t, s⟩ x mu b set ⟨j, rfl⟩ new room
    have o : t.Opens x.τ := ⟨(j.2 _).1 new, j.1.trans_lt room⟩
    have arms (w) : (box answer).select (set, b, x.k, k.s, k.γ) w = arm E (read call set) b x.k k.s k.γ w :=
      (arm_via ..).trans (congrArg (arm E · b x.k k.s k.γ w) (funext fun y => by unfold Sign.read; dsimp only; cases set y <;> rfl))
    have e : ((picking C E k).opens x mu b set).serve (Boxed.down (box answer).serve) (t, s) = .draw values fun w =>
        arm E (read call set) b x.k k.s k.γ w >>= fun a => (·, t.mark x.τ (a.elim .over fun a =>
          .ready (short (w a.pick)) a ()), s) <$> written E call k x mu b set w a := by
      show (box answer).serve (.challenge x.τ (set, b, x.k, k.s, k.γ)) (t, s) >>= _ = _
      rw [Centre.serve_opens _ o]
      refine congrArg (Prog.draw values) (funext fun w => ?_)
      show ((box answer).select (set, b, x.k, k.s, k.γ) w >>= (box answer).after t x.τ (w, s)) >>= _ = _
      rw [LawfulMonad.bind_assoc, arms]
      refine congrArg _ (funext fun a => ?_)
      cases a <;> exact (congrArg (Prog.serve _ · _) (written_via (below C E) ..)).trans (kept ..)
    rw [e]
    refine ⟨congrArg (Prog.draw values) (funext fun w => ?_),
      fun w => leaves_bind (leaves_true _) fun a _ => leaves_fmap ?_⟩
    · show Prod.fst <$> (arm E (read call set) b x.k k.s k.γ w >>= _) = arm E (read call set) b x.k k.s k.γ w >>= _
      simp only [_root_.map_bind, Functor.map_map, id_map']
    refine leaves_mono (written_keeps call set k x mu b w a) fun r ⟨z, h⟩ => ⟨⟨Nat.succ_le_succ j.1, fun c => ?_⟩, rfl⟩
    rw [h]
    by_cases i : c = x.τ
    · subst i; cases a <;> simp [Boxed.after, Attempts.mark]
    · simpa only [Attempts.mark, update_off i] using j.2 c
/-- The last round with the centres that answer gives. -/
def answered (answer : Answer C E σ) (s : σ) : Last C Sign.Inner.Ans :=
  ⟨fun τ j sd => call (Sum.inl (Sign.Base.hide τ j sd)), fun τ h l' => answer (τ, h.1) h.2.1 (whole l') s⟩
theorem round_follows (answer : Answer C E σ) (n g) (u : Attempts (Sign.setup C E) Unit × σ) (x) (s : Strings)
    (j : Holds s.locked n g u) :
    Prod.fst <$> ((requesting C E).serve g x s).serve (Boxed.down (box answer).serve) u = (answered answer u.2).serve g x s ∧
      Leaves (fun r => Holds r.1.2.locked n g r.2 ∧ r.2.2 = u.2)
        (((requesting C E).serve g x s).serve (Boxed.down (box answer).serve) u) := by
  rcases x with ⟨τ, H⟩ | ⟨τ, i⟩ | ⟨τ, l', S, H⟩
  · have e : (requesting C E).serve g (.seal τ H) s = ((answered answer u.2).serve g (.seal τ H) s).via (below C E) := by
      rw [via_round]; rfl
    rw [e, kept]
    refine ⟨(Functor.map_map ..).trans (id_map _), leaves_fmap ?_⟩
    simp only [Last.serve]
    split
    · split
      exacts [leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨j, trivial⟩, ⟨j, trivial⟩]
    · exact ⟨j, trivial⟩
  · simp only [Last.serve]
    split
    · split <;> exact ⟨rfl, j, rfl⟩
    · exact ⟨rfl, j, rfl⟩
  · simp only [Last.serve]
    split
    · rename_i c a z H' sd ready _
      split
      · rename_i ok
        obtain ⟨t, v⟩ := u
        have e : ((requesting C E).centres τ (c, a, z) l').serve (Boxed.down (box answer).serve) (t, v) =
            (·, t.close τ, v) <$> (answered answer v).centres τ (c, a, z) l' := by
          show (box answer).serve (.lock τ (whole l')) (t, v) >>= _ = _
          rw [Centre.serve_ready _ ((j.2 _).2 _ _ _ ready ok.1), bind_map_left]; rfl
        rw [Boxed.serve_map, e]
        refine ⟨(Functor.map_map ..).trans (Functor.map_map ..), leaves_fmap (leaves_map _ fun _ => ⟨⟨j.1, fun b => ?_⟩, rfl⟩)⟩
        by_cases i : b = τ
        · subst i; simp [ready]
        · simpa only [Attempts.close, update_off i] using j.2 b
      · exact ⟨rfl, j, rfl⟩
    · exact ⟨rfl, j, rfl⟩
variable (C E) in
/-- The static code on set values, with no reply to a lock. -/
def quiet (k : Holder) : InCode E := Sign.late C E k fun _ _ => pure 0
theorem set_ora (k pk z s) : (code C E .set k).serve C pk (.ora z) s = (quiet C E k).serve C pk (.ora z) s := rfl
theorem set_more (k pk x s) : (code C E .set k).serve C pk (.more x) s = (quiet C E k).serve C pk (.more x) s := rfl
theorem set_moment (k pk x s) :
    (code C E .set k).serve C pk (.use (.moment x)) s = (quiet C E k).serve C pk (.use (.moment x)) s := rfl
theorem set_forges (k pk o s) : (code C E .set k).forges pk o s = (quiet C E k).forges pk o s := rfl
/-- A game on the centre under toLock is a game on attempts. -/
theorem boxed_eq (start : PMF σ) (answer : Answer C E σ) (fix : Holder → σ → Holder) (i : Bool)
    (key : ∀ k s, (fix k s).pk = k.pk) (giv : ∀ k s, (fix k s).given = k.given)
    (same : ∀ k s, closer C E i (fix k s) = answered answer s) (alike : ∀ k s, quiet C E (fix k s) = quiet C E k)
    (law : (start.bind fun s => (holders E).map (fix · s)) = holders E) (B) :
    (Centre.game (Sign.setup C E) start answer).chance ((toLock C E rel).run B) = (tried C E rel .set i).chance B := by
  have last : tried C E rel .set i = .on Sign.Inner.dist ((fun k => (k.given, k, (.start, fun _ => none), .start)) <$> sample (holders E))
      (hosting C (code C E .set) (closer C E i) (·.pk)) fun o s => forges (code C E .set s.1) s.1.pk rel o s.2 := by
    simp only [tried, decide_true, Bool.and_true, id_map']
  have game : Centre.game (Sign.setup C E) start answer = .on Sign.Inner.dist ((fun s => ((), .start, s)) <$> sample start)
      (box answer).serve fun b _ => pure b := rfl
  rw [last, game]
  unfold toLock
  refine (bare_on ..).trans ?_
  refine on_drop (fun s => (fix s.1.1 s.2.2, s.1.2)) (fun s => Holds s.1.2.2.locked s.1.2.1.1.used.length s.1.2.1.1.stage s.2) ?_ ?_
    (fun x s j => ?_) (fun o s _ => ?_) B
  · have := (Alike.draw start fun s _ => Alike.map (holders E) (fix · s) fun k _ => .refl _).trans (Alike.split start _
      fun k => (.ret (k.given, k, (Sign.Tries.start, fun _ => none), Strings.start) :
        Prog Inner Sign.Inner.Ans (_ × State Holder E.Block Cover))).symm
    simp only [law, giv] at this
    exact this
  · exact fun _ _ => ⟨le_rfl, fun _ => ⟨fun _ => rfl, nofun⟩⟩
  · have old (y : Sign.Call Inner (Fin 8)) (eq : (code C E .set (fix s.1.1 s.2.2)).serve C s.1.1.pk y s.1.2.1 =
        (quiet C E (fix s.1.1 s.2.2)).serve C s.1.1.pk y s.1.2.1) :
        (fun r => (r.1, fix r.2.1.1 r.2.2.2, r.2.1.2)) <$> (fun r => (r.1.1, r.1.2, r.2)) <$>
          (noting C (picking C E) (·.pk) y s.1).serve (Boxed.down (box answer).serve) s.2 =
          noting C (code C E .set) (·.pk) y (fix s.1.1 s.2.2, s.1.2) ∧
        Leaves (fun r => Holds r.2.1.2.2.locked r.2.1.2.1.1.used.length r.2.1.2.1.1.stage r.2.2) ((fun r => (r.1.1, r.1.2, r.2)) <$>
          (noting C (picking C E) (·.pk) y s.1).serve (Boxed.down (box answer).serve) s.2) := by
      obtain ⟨a, b⟩ := (picking_follows answer s.1.1 s.2.2 s.1.2.2.locked).serve (pk := s.1.1.pk) y s.1.2.1 s.2 ⟨j, rfl⟩
      simp only [noting, Boxed.serve_map, Functor.map_map, key]
      refine ⟨?_, leaves_fmap (leaves_mono b fun r e => e.1)⟩
      rw [eq, alike, quiet, ← a, Functor.map_map]
      exact bind_congr_leaves b fun r e => congrArg
        (fun v => Prog.ret (r.1.1, fix s.1.1 v, r.1.2, s.1.2.2.note s.1.2.1.1 r.1.2.1 y)) e.2
    rcases x with z | x | x | x
    · rw [hosting_ora, hosting_ora]; exact old (.ora z) (set_ora ..)
    · rw [hosting_more, hosting_more]; exact old (.more x) (set_more ..)
    · rw [hosting_moment, hosting_moment]; exact old (.use (.moment x)) (set_moment ..)
    · obtain ⟨a, b⟩ := round_follows answer _ _ s.2 x s.1.2.2 j
      simp only [hosting_round, Boxed.serve_map, Functor.map_map, same]
      refine ⟨?_, leaves_fmap (leaves_mono b fun r e => e.1)⟩
      rw [← a, Functor.map_map]
      exact bind_congr_leaves b fun r e => congrArg (fun v => Prog.ret (r.1.1, fix s.1.1 v, s.1.2.1, r.1.2)) e.2
  · rw [forges_eq, (picking_follows answer s.1.1 s.2.2 s.1.2.2.locked).forges, key, bind_map_left, bind_pure, forges_eq,
      set_forges, alike]
    rfl
variable (C E)
theorem lock_calls (B) (n : ℕ) (b : ∀ i, Law.Calls (fun _ => true) (B i) n) (i) :
    Law.Calls Centre.Call.isOracle ((toLock C E rel).run B i) (0 + 128 * n + 6) := by
  have u (z) : Law.Calls (onBelow Centre.Call.isOracle) (below C E z) 1 := calls_one _
  refine calls_all (toLock C E rel) (fun _ _ _ => trivial) (fun x s => Law.calls_map.2 ?_)
    (fun o s => Boxed.calls_forges (d := 1) (c := picking C E s.1) (fun s y => calls_read s u y) ..) b i
  rcases x with z | x | x | x <;> refine Law.calls_map.2 ?_
  · refine Law.calls_mono (Law.calls_map.2 ?_) (show 1 ≤ 128 by omega)
    rcases z with (y | _) | _
    exacts [calls_read _ u y, u _, u _]
  · exact Law.calls_mono (Law.calls_map.2 (calls_fresh ..)) (Nat.zero_le _)
  · exact Law.calls_mono (use_calls (c := picking C E s.1) (d := 1) (a := 1) (w := 3) (fun s y => calls_read s u y)
      (fun _ _ _ _ => trivial) (fun x mu b s => ⟨Nat.zero_le _, fun _ => calls_written s u _ x mu b _ _⟩) (fun _ _ => trivial)
      le_rfl _ (.moment x) _) (by omega)
  · exact calls_round (d := 1) (w := 0) (e := requesting C E) (fun _ _ _ => u _)
      (fun _ _ _ => Law.calls_map.2 (calls_call _ le_rfl)) ..
omit C E rel in
theorem hop9 : Hop9 := fun C E rel B n h b => by
  have := centre_hides (Sign.setup C E) (fits h) ((toLock C E rel).run B) _ (lock_calls C E rel B n b ())
  rw [Centre.real, Centre.ideal, boxed_eq rel _ _ withD false (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) holders_anew, boxed_eq rel _ _ (fun k _ => k) true (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => congrArg (Last.mk _) (funext₃ fun τ a l' => congrArg sample (by
      by_cases r : Opens a l'
      exacts [(if_pos r).trans (if_pos r).symm, (if_neg r).trans (if_neg r).symm]))) (fun _ _ => rfl)
    (show ((pure () : PMF Unit).bind fun _ => _) = _ from (PMF.pure_bind ..).trans (PMF.map_id _))] at this
  push_cast at this
  simp only [zero_add] at this
  linarith
end Graupel.Falls.Signer
