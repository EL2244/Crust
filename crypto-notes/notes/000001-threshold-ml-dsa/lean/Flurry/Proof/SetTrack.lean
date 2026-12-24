import Flurry.Proof.BaseRel
import Flurry.Proof.PathsFactorBase
import Common.OracleGames.Proof.Count
import Common.OracleGames.Statement.Base
import Common.Basic
import Common.Oracle
import Common.Prog
import Common.OracleGames.Statement.Tools
import Common.Laws
import Common.Tools.Prog
import Common.OracleGames.Proof.Overlay
import Common.OracleGames.Proof.Move
import Common.OracleGames.Proof.Law
import Common.OracleGames.Proof.RelayTop
import Common.Coin
/-! # The game of reprogramming above the oracles of Own: its two worlds as programs on the oracles of Plain

A relay asks that game for each call of H. At fixed oracles, the table of set points that the host of
Overlaid keeps is compared with the table that a code keeps itself. The side data S of a set point is free. -/
noncomputable section
namespace Flurry.Planting
open Classical Finset Function
open Common hiding map_bind bind_assoc
open scoped ENNReal
variable {G : Setting} {S α β : Type}

abbrev SetCall (S : Type) := Common.Reprogram.Call Bytes S
abbrev SetReply (S : Type) : SetCall S → Type := Common.Reprogram.Call.Reply Out
abbrev Above (G : Setting) (S : Type) := Over G (SetReply S)
abbrev Up (G : Setting) (S : Type) := Prog (SetCall S ⊕ Own G) (Above G S)
abbrev Down (G : Setting) := Prog (Bytes ⊕ Own G) (Plain G)
def askF (y : Bytes) : Up G S Out := call (Sum.inl (Common.Reprogram.Call.ask y))
def setAt (p : PMF (Bytes × S)) : Up G S (Bytes × S) := call (Sum.inl (Common.Reprogram.Call.set p))
/-- H is asked of the game, and the other oracles stand beside it. -/
def route : (z : Bytes ⊕ Own G) → Up G S (Plain G z) | .inl y => askF y | .inr x => own x

/-! ## The game below the side oracles -/
/-- The host of Overlaid, which passes the calls of the side oracles on. -/
def laying (new : Bool) : (c : SetCall S ⊕ Own G) → Seen → Down G (Above G S c × Seen)
  | .inl c, F => (overlay new c F).via fun y => call (Sum.inl y)
  | .inr z, F => (·, F) <$> own z
theorem keeps_over (new : Bool) (q : Up G S α) (T : Tab (Own.Ans (G := G))) (F : Seen) :
    (q.serve (keeps Own.law) T).serve (overlay new) F =
      (fun r => ((r.1.1, r.2), r.1.2)) <$> (q.serve (laying new) F).serve (keeps Own.law) T := by
  induction q generalizing T F with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b T F)
  | ask c k ih =>
    show (keeps Own.law c T >>= fun r => (k r.1).serve _ r.2).serve _ F =
      _ <$> (laying new c F >>= fun r => (k r.1).serve _ r.2).serve _ T
    rw [Common.serve_seq, Common.serve_seq, map_bind]
    have e : (keeps Own.law c T).serve (overlay new) F =
        (fun r => ((r.1.1, r.2), r.1.2)) <$> (laying new c F).serve (keeps Own.law) T := by
      cases c with
      | inl c =>
        show ((·, T) <$> call c).serve (overlay new) F = _ <$> ((overlay new c F).via _).serve _ T
        rw [Paths.keeps_left, Functor.map_map]
        exact (bind_pure_comp (fun r => ((r.1, T), r.2)) (overlay new c F))
      | inr z =>
        show _ = _ <$> ((keeps Own.law (.inr z) T).bind _)
        simp only [keeps]
        cases T z <;> rfl
    rw [e, bind_map_left]
    exact congrArg _ (funext fun r => ih r.1.1 r.2 r.1.2)
theorem law_over (new : Bool) (q : Up G S α) : Common.Reprogram.law new (aside Own.law q) (fun _ => none) =
    lazy plainLaw (Prod.fst <$> q.serve (laying new) fun _ => none) fun _ => none := by
  rw [overlaid, ← law_aside, older.1, aside, aside]
  congr 1
  show Prod.fst <$> (q.serve (keeps Own.law) (fun _ => none) >>= fun r => pure r.1).serve _ _ =
    Prod.fst <$> (q.serve (laying new) (fun _ => none) >>= fun r => pure r.1).serve _ _
  rw [Common.serve_seq, Common.serve_seq, keeps_over, map_bind, map_bind, bind_map_left]
  rfl

/-! ## At a fixed oracle the host's table of set points is the code's -/
variable (g : (z : Bytes ⊕ Own G) → Plain G z) (new : Bool)
def lay (new : Bool) (T : Seen) : Seen := if new then T else fun _ => none
/-- p under the game, from the table T, runs as p', and κ gives the table at the end. -/
def Tracks (T : Seen) (κ : α → Seen) (p : Up G S α) (p' : Down G α) : Prop :=
  Common.fixed g (p.serve (laying new) (lay new T)) = (Common.fixed g p').map fun a => (a, lay new (κ a))
variable {g new} {T : Seen}
theorem Tracks.pure {κ : α → Seen} {a : α} (h : κ a = T) : Tracks (S := S) g new T κ (pure a) (pure a) :=
  h ▸ (PMF.pure_map (fun a => (a, lay new (κ a))) a).symm
theorem Tracks.bind {κ : α → Seen} {κ' : β → Seen} {p : Up G S α} {p' : Down G α} {f : α → Up G S β} {f' : α → Down G β}
    (h : Tracks g new T κ p p') (hf : ∀ a ∈ (Common.fixed g p').support, Tracks g new (κ a) κ' (f a) (f' a)) :
    Tracks g new T κ' (p >>= f) (p' >>= f') := by
  unfold Tracks at *
  rw [Common.serve_seq, fx_bind, h, fx_bind, PMF.bind_map, PMF.map_bind]
  exact bind_congr_on hf
theorem Tracks.map {κ : α → Seen} {κ' : β → Seen} {p : Up G S α} {p' : Down G α} (h : Tracks g new T κ p p') (f : α → β)
    (e : ∀ a, κ' (f a) = κ a) : Tracks g new T κ' (f <$> p) (f <$> p') :=
  h.bind (f := fun a => Pure.pure (f a)) (f' := fun a => Pure.pure (f a)) fun a _ => .pure (e a)
theorem tracks_sample (p : PMF α) : Tracks (S := S) g new T (fun _ => T) (sample p) (sample p) := by
  unfold Tracks; rw [fx_sample]; rfl
/-- On each path the program does not call H, and its result gives the table T. -/
def Still (κ : α → Seen) (T : Seen) : Down G α → Prop
  | .ret a => κ a = T
  | .draw _ k => ∀ b, Still κ T (k b)
  | .ask (.inl _) _ => False
  | .ask (.inr _) k => ∀ v, Still κ T (k v)
theorem Still.bind {κ : α → Seen} {κ' : β → Seen} {p : Down G α} {f : α → Down G β} (h : Still κ T p)
    (hf : ∀ a, κ a = T → Still κ' T (f a)) : Still κ' T (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask c k ih => rcases c with y | z; exacts [h, fun v => ih v (h v)]
theorem Still.tracks {κ : α → Seen} {p : Down G α} (h : Still κ T p) : Tracks (S := S) g new T κ (p.via route) p := by
  induction p with
  | ret a => exact .pure h
  | draw q k ih =>
    exact (tracks_sample q).bind (f := fun b => (k b).via route) (f' := k) fun b _ => ih b (h b)
  | ask c k ih => rcases c with y | z; exacts [h.elim, ih (g (.inr z)) (h _)]
/-- The call is neither of the game's calls. -/
theorem Still.only {κ : α → Seen} {p : Down G α} (h : Still κ T p) : (p.via (route (S := S))).Only (·.isRight) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask c k ih => rcases c with y | z; exacts [h.elim, ⟨rfl, fun v => ih v (h v)⟩]
/-- The fixed value of H. -/
def hashAt (g : (z : Bytes ⊕ Own G) → Plain G z) (y : Bytes) : Out := g (.inl y)
theorem fixed_fips (y : Bytes) : Common.fixed g (fipsCall y) = .pure (hashAt g y) := rfl
theorem serve_pure (a : α) (F : Seen) : Common.fixed g ((Pure.pure a : Up G S α).serve (laying new) F) = .pure (a, F) := rfl
theorem serve_ask (y : Bytes) (F : Seen) :
    Common.fixed g ((askF y : Up G S Out).serve (laying new) F) = .pure ((F y).getD (hashAt g y), F) := by
  show Common.fixed g ((laying new (.inl (.ask y)) F).bind _) = _
  simp only [laying, overlay]
  cases F y <;> rfl
theorem serve_set (p : PMF (Bytes × S)) (F : Seen) : Common.fixed g ((setAt p : Up G S _).serve (laying new) F) =
    p.bind fun z => (unif Out).bind fun y => PMF.pure (z, if new then update F z.1 (some y) else F) := by
  have e : Common.fixed g ((setAt p : Up G S _).serve (laying new) F) = p.bind fun z => (unif Out).bind fun y =>
      PMF.pure (z, if new then @update _ _ (fun a b => propDecidable (a = b)) F z.1 (some y) else F) := rfl
  have i : (fun a b : Bytes => propDecidable (a = b)) = inferInstanceAs (DecidableEq Bytes) := Subsingleton.elim _ _
  rw [e, i]
/-- The hash as a code reads it: through its table if new holds. -/
theorem fixed_read (y : Bytes) (K : Kept G) : Common.fixed g (if new then readH fipsCall y K else fipsCall y) =
    .pure ((lay new K.set y).getD (hashAt g y)) := by
  cases new
  · rfl
  · show Common.fixed g (readH fipsCall y K) = .pure ((K.set y).getD _)
    unfold readH
    cases K.set y <;> rfl
theorem tracks_read (y : Bytes) (K : Kept G) :
    Tracks (S := S) g new K.set (fun _ => K.set) (askF y) (if new then readH fipsCall y K else fipsCall y) := by
  unfold Tracks
  rw [serve_ask, fixed_read, PMF.pure_map]

/-! ## Counts of set points -/
def isAsk : SetCall S ⊕ Own G → Bool := Sum.elim (· matches .ask _) fun _ => false
def setMark : SetCall S → Bool := (· matches .set _)
def isSet : SetCall S ⊕ Own G → Bool := Sum.elim setMark fun _ => false
/-- A distribution that the call names gives no point a mass above ε. -/
def Small (ε : ℝ≥0∞) : SetCall S ⊕ Own G → Prop | .inl (.set p) => ∀ y, p.map Prod.fst y ≤ ε | _ => True
theorem few_down {ε : ℝ≥0∞} {q : Up G S α} {n : ℕ} (h : Law.Calls isSet q n) (h' : q.Only (Small ε))
    (T : Side (Own.Ans (G := G))) : Common.Reprogram.Sets ε (Prod.fst <$> down Own.law q T) n ∧
      Law.Calls setMark (Prod.fst <$> down Own.law q T) n := by
  induction q generalizing n T with
  | ret a => exact ⟨trivial, trivial⟩
  | draw p k ih => exact ⟨fun b hb => (ih b (h b hb) (h' b) T).1, fun b hb => (ih b (h b hb) (h' b) T).2⟩
  | ask x k ih =>
    rcases x with (y | l) | z
    · exact ⟨fun v => (ih v (h.2 v) (h'.2 v) T).1, Nat.zero_le n, fun v => (ih v (h.2 v) (h'.2 v) T).2⟩
    · exact ⟨⟨h.1, h'.1, fun v _ => (ih v (h.2 v) (h'.2 v) T).1⟩, h.1, fun v => (ih v (h.2 v) (h'.2 v) T).2⟩
    · cases e : T z with
      | some v => rw [down_some _ k e]; exact ih v (h.2 v) (h'.2 v) T
      | none =>
        rw [down_none _ k e]
        exact ⟨fun v _ => (ih v (h.2 v) (h'.2 v) _).1, fun v _ => (ih v (h.2 v) (h'.2 v) _).2⟩
end Flurry.Planting
