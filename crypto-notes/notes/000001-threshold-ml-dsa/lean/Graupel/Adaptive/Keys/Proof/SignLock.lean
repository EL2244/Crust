import Graupel.Adaptive.Keys.Proof.SignPlan
import Graupel.Adaptive.Whole.Proof.SignLock
import Graupel.Proof.IdealKeygen.Draws
import Graupel.Proof.Tamper.Counts
open Common.Hop Graupel.Lock
/-! # After influenced keys: the lock hides its centre below the ideal signer -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Function Common Graupel.Falls Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops Graupel.Proof.Hops.Tool
  Graupel.Proof.Hops.Keygen Graupel.Proof.Sign Graupel.Proof.Sign.Boxed
open Common (Game onBelow)
open Graupel.Proof.Two.Sign.Boxed (holders_anew)
open Graupel.Tamper (any)
namespace Locks
export Graupel.IdealKeygen (sampled drawOn alike_late chance_map chance_alike late_on bare_late late_drop)
export Graupel.Falls.Signer (Caps Engine hosting forges closer quiet noting answered Holds Strings picking requesting picking_follows
  round_follows hosting_ora hosting_more hosting_moment hosting_round set_ora set_more set_moment set_forges forges_eq calls_all calls_round)
variable {σ Δ : Type} (C : Caps) (E : Engine) (rel : Bool) (gamma : Δ → Pair → Gamma → PMF Gamma)
/-- The state of the signer on fresh blocks. -/
abbrev Now := Signer.State Holder E.Block Cover
/-- The holder with a new Γ. -/
def moved (d : Δ) (k : Holder) : PMF Holder := (gamma d k.s k.γ).map fun γ => { k with γ }
/-- The game on set values, and the layer over the games on the centre. Both draw the holder at the change. -/
def setAt (i : Bool) := sampled (Signer.tried C E rel .set i) Signer.Call.isOra any false (fun d s => moved gamma d s.1) fun _ k s => (k, s.2)
def onBox := sampled (Signer.toLock C E rel) Signer.Call.isOra any false (fun d s => moved gamma d s.1) fun _ k s => (k, s.2)
variable {E}
/-- The law of the new Γ, and the state with it. -/
def law (d : Δ) (s : Now E) : PMF Gamma := gamma d s.1.s s.1.γ
def turn (_ : Δ) (γ : Gamma) (s : Now E) : Now E := ({ s.1 with γ }, s.2)
variable (E)
theorem set_eq (i B) : Game.chance (setAt C E rel gamma i) B =
    (drawOn Sign.Inner.dist ((fun k => (k.given, k, (.start, fun _ => none), .start)) <$> sample (Two.Sign.holders E))
      (hosting C (code C E .set) (closer C E i) (·.pk)) (fun o s => forges (code C E .set s.1) s.1.pk rel o s.2)
      Signer.Call.isOra any (law gamma) turn).chance B := by
  refine (chance_map (Signer.tried C E rel .set i) Signer.Call.isOra any (law gamma) (fun _ s γ => ({ s.1 with γ } : Holder))
    (fun k s => (k, s.2)) B).trans (late_on.trans ?_)
  simp only [decide_true, Bool.and_true, id_map']; rfl
variable {C E}
/-- One call of the layer over a game on the centre. -/
theorem box_step (answer : Signer.Answer C E σ) (fix : Holder → σ → Holder) (i : Bool) (key : ∀ k s, (fix k s).pk = k.pk)
    (same : ∀ k s, closer C E i (fix k s) = answered answer s) (alike : ∀ k s, quiet C E (fix k s) = quiet C E k)
    (x) (s : Now E × Attempts (Sign.setup C E) Unit × σ) (j : Holds s.1.2.2.locked s.1.2.1.1.used.length s.1.2.1.1.stage s.2) :
    (fun r => (r.1, fix r.2.1.1 r.2.2.2, r.2.1.2)) <$> (fun r => (r.1.1, r.1.2, r.2)) <$>
      (hosting C (picking C E) (fun _ => requesting C E) (·.pk) x s.1).serve (Boxed.down (Signer.box answer).serve) s.2 =
      hosting C (code C E .set) (closer C E i) (·.pk) x (fix s.1.1 s.2.2, s.1.2) ∧
    Leaves (fun r => Holds r.2.1.2.2.locked r.2.1.2.1.1.used.length r.2.1.2.1.1.stage r.2.2) ((fun r => (r.1.1, r.1.2, r.2)) <$>
      (hosting C (picking C E) (fun _ => requesting C E) (·.pk) x s.1).serve (Boxed.down (Signer.box answer).serve) s.2) := by
  have old (y : Sign.Call Inner (Fin 8)) (eq : (code C E .set (fix s.1.1 s.2.2)).serve C s.1.1.pk y s.1.2.1 =
      (quiet C E (fix s.1.1 s.2.2)).serve C s.1.1.pk y s.1.2.1) :
      (fun r => (r.1, fix r.2.1.1 r.2.2.2, r.2.1.2)) <$> (fun r => (r.1.1, r.1.2, r.2)) <$>
        (noting C (picking C E) (·.pk) y s.1).serve (Boxed.down (Signer.box answer).serve) s.2 =
        noting C (code C E .set) (·.pk) y (fix s.1.1 s.2.2, s.1.2) ∧
      Leaves (fun r => Holds r.2.1.2.2.locked r.2.1.2.1.1.used.length r.2.1.2.1.1.stage r.2.2) ((fun r => (r.1.1, r.1.2, r.2)) <$>
        (noting C (picking C E) (·.pk) y s.1).serve (Boxed.down (Signer.box answer).serve) s.2) := by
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
/-- A game on the centre under toLock is a game on attempts. -/
theorem boxed_eq (start : PMF σ) (answer : Signer.Answer C E σ) (fix : Holder → σ → Holder) (i : Bool)
    (key : ∀ k s, (fix k s).pk = k.pk) (giv : ∀ k s, (fix k s).given = k.given)
    (same : ∀ k s, closer C E i (fix k s) = answered answer s) (alike : ∀ k s, quiet C E (fix k s) = quiet C E k)
    (anew : (start.bind fun s => (Two.Sign.holders E).map (fix · s)) = Two.Sign.holders E)
    (kept : ∀ k s, (fix k s).s = k.s ∧ (fix k s).γ = k.γ) (turns : ∀ k γ s, fix { k with γ } s = { fix k s with γ }) (B) :
    (Centre.game (Sign.setup C E) start answer).chance ((onBox C E rel gamma).run B) = Game.chance (setAt C E rel gamma i) B := by
  have game : Centre.game (Sign.setup C E) start answer = .on Sign.Inner.dist ((fun s => ((), .start, s)) <$> sample start)
      (Signer.box answer).serve fun b _ => pure b := rfl
  rw [set_eq, game]
  refine (chance_alike _ (alike_late (Signer.toLock C E rel) Signer.Call.isOra any false (law gamma)
    (fun _ s γ => ({ s.1 with γ } : Holder)) (fun k s => (k, s.2)) B)).trans ?_
  refine (bare_late (μ := law gamma) (put := turn) _ _ _ _ _ _).trans ?_
  refine late_drop (fun s => (fix s.1.1 s.2.2, s.1.2)) (fun s => Holds s.1.2.2.locked s.1.2.1.1.used.length s.1.2.1.1.stage s.2) ?_ ?_
    (box_step answer fix i key same alike) (fun o s _ => ?_)
    fun d s j => ⟨(congrArg₂ (gamma d) (kept ..).1 (kept ..).2).symm, fun γ => ⟨congrArg (·, s.1.2) (turns ..), j⟩⟩
  · have := (Alike.draw start fun s _ => Alike.map (Two.Sign.holders E) (fix · s) fun k _ => .refl _).trans (Alike.split start _
      fun k => (.ret (k.given, k, (Sign.Tries.start, fun _ => none), Falls.Signer.Strings.start) : Prog Inner Sign.Inner.Ans (_ × Now E))).symm
    simp only [anew, giv] at this
    exact this
  · exact fun _ _ => ⟨le_rfl, fun _ => ⟨fun _ => rfl, nofun⟩⟩
  · rw [forges_eq, (picking_follows answer s.1.1 s.2.2 s.1.2.2.locked).forges, key, bind_map_left, bind_pure, forges_eq,
      set_forges, alike]
    rfl
/-- A layer that takes a change, whose steps make at most k marked calls each. -/
theorem calls_late {I Q α I' Q' α' Δ : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') {o no lost}
    {move : Δ → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (Bool × L.σ)} {d : Q' → Bool} {A} {a k b n : ℕ}
    (first : ∀ i, Law.Calls (onBelow d) (L.first i) a) (host : ∀ x s, Law.Calls (onBelow d) (L.host x s) k)
    (last : ∀ y s, Law.Calls (onBelow d) (L.last y s) b) (moved : ∀ x s, Law.Calls (onBelow d) (move x s) k)
    (h : ∀ i, Law.Calls (fun _ => true) (A i) n) (i) : Law.Calls d ((Tamper.late L o no lost move).run A i) (a + k * n + b) := by
  refine calls_all _ (fun i => Law.calls_map.2 (first i)) (fun x s => ?_) (fun y s => Tamper.calls_lastLate y s (last ..)) h i
  rcases x with x | x <;> simp only [Tamper.late] <;> split_ifs
  exacts [Law.calls_map.2 (host ..), trivial, trivial, Law.calls_map.2 (moved ..)]
theorem lock_calls (B) (n : ℕ) (b : ∀ i, Law.Calls (fun _ => true) (B i) n) (i) :
    Law.Calls Centre.Call.isOracle ((onBox C E rel gamma).run B i) (0 + 128 * n + 6) := by
  have u (z) : Law.Calls (onBelow Centre.Call.isOracle) (Signer.below C E z) 1 := calls_one _
  unfold onBox
  refine calls_late (Signer.toLock C E rel) (fun _ _ _ => trivial) (fun x s => Law.calls_map.2 ?_)
    (fun o s => Boxed.calls_forges (d := 1) (c := picking C E s.1) (fun s y => calls_read s u y) ..)
    (fun _ _ => Law.calls_map.2 (calls_sample _)) b i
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
theorem hides (h : 11 ≤ C.bits) (B) (n : ℕ) (b : ∀ i, Law.Calls (fun _ => true) (B i) n) :
    Game.chance (setAt C E rel gamma false) B ≤ Game.chance (setAt C E rel gamma true) B +
      (2 * ((128 * n + 6 + C.tries) * C.tries * Lock.mass) + Centre.advantages (Sign.setup C E) ((onBox C E rel gamma).run B)) := by
  have := centre_hides (Sign.setup C E) (fits h) ((onBox C E rel gamma).run B) _ (lock_calls rel gamma B n b ())
  rw [Centre.real, Centre.ideal, boxed_eq rel gamma _ _ withD false (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) holders_anew (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => rfl), boxed_eq rel gamma _ _ (fun k _ => k) true
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => congrArg (Signer.Last.mk _) (funext₃ fun τ a l' => congrArg sample (by
      by_cases r : Signer.Opens a l'
      exacts [(if_pos r).trans (if_pos r).symm, (if_neg r).trans (if_neg r).symm]))) (fun _ _ => rfl)
    (show ((pure () : PMF Unit).bind fun _ => _) = _ from (PMF.pure_bind ..).trans (PMF.map_id _)) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => rfl)] at this
  push_cast at this
  simp only [zero_add] at this
  linarith
end Locks
theorem hop9 : Hop9 := fun _ D rel B n b => Locks.hides rel D.gamma (by decide) B n b
end Graupel.Adaptive.After
