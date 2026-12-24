import Graupel.Proof.CommitVia
import Graupel.Proof.UpCountBase
import Graupel.Turns.Whole.Proof.WidePlan
/-! Graupel with tokens: a member commits to w only on a record that it holds. -/
open Common.Hop Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Wait
open Classical Finset Function Graupel.Proof.Games Common
open Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Up (calls_digest calls_steer calls_streams)
open Common (Nothing)
open Common.Hop (val)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Values Disks handing blind)
open scoped ENNReal
variable {E : Engine} {S : Up.Setup E} {C : Caps} {γ δ σ τ : Type}

def Stands (d : Store S) (U : Task) (j : Graupel.Party) : Prop := (d.2.disk U.target U.name j).isSome
def Grows (d d' : Store S) : Prop := ∀ r n j, (d.2.disk r n j).isSome → d'.2.disk r n j = d.2.disk r n j
variable {d d' d'' : Store S} {U : Task} {j : Graupel.Party}
theorem Grows.rfl : Grows d d := fun _ _ _ _ => Eq.refl _
theorem Grows.trans (a : Grows d d') (b : Grows d' d'') : Grows d d'' := fun r n j h =>
  (b r n j (a r n j h ▸ h)).trans (a r n j h)
theorem Grows.stands (a : Grows d d') (h : Stands d U j) : Stands d' U j := by unfold Stands; rw [a _ _ _ h]; exact h
theorem Grows.share (a : Grows d d') (h : Stands d U j) : d'.share U j = d.share U j := congrArg (·.getD 0) (a _ _ _ h)
theorem leaves_pass {Q : Type} {V : Q → Type} (R : Rosters S) (s1 T up read draw) (x : Pass S) (d : Store S) :
    Leaves (fun y => Grows d y.2) (handing (V := V) R C s1 T up read draw x.ask d) := by
  have ans (q : Held.Step S) : Leaves (fun y => ∀ r n j, (d.2.disk r n j).isSome → y.2.disk r n j = d.2.disk r n j)
      (R.targets.answer (m := Prog Q V) .nothing read (fun _ _ => sample blind) q d.2) := by
    cases q <;> simp only [Offsets.Setting.answer]
    case write p name =>
      split
      · split_ifs with e
        · intro r n j h
          refine if_neg ?_
          rintro ⟨rfl, rfl, rfl⟩
          simp [e] at h
        · exact fun _ _ _ _ => rfl
      · exact fun _ _ _ _ => rfl
    case opens | peek => exact fun _ _ _ _ => rfl
    all_goals split <;> try split_ifs
    all_goals first | exact fun _ _ _ _ => rfl | exact Commit.leaves_bind (Commit.leaves_true _) fun _ _ _ _ _ _ => rfl |
      exact Commit.leaves_bind (Commit.leaves_true _) fun _ _ => Commit.leaves_bind (Commit.leaves_true _) fun _ _ _ _ _ _ => rfl
  obtain ⟨s, k⟩ := d
  cases x <;> rw [handing]
  · exact fun _ _ _ _ => rfl
  all_goals split_ifs <;> first | exact fun _ _ _ _ => rfl | exact leaves_then (ans _) fun _ => id

abbrev Asked (C : Caps) (S : Up.Setup E) : Op C S ⊕ Empty → Type := Two Op.Reply Nothing
def Needs : Op C S ⊕ Empty → Store S → Prop
  | .inl (.fix a B), d => Stands d B.task a.party
  | _, _ => True
def Gives : (x : Op C S ⊕ Empty) → Asked C S x → Store S → Prop
  | .inl (.coin _ j U), r, d => (show Option Dig from r).isSome → Stands d U j
  | _, _, _ => True
def Safe : Above C S γ → (γ → Store S → Prop) → Store S → Prop
  | .ret a, P, d => P a d
  | .draw q k, P, d => ∀ b ∈ q.support, Safe (k b) P d
  | .ask x k, P, d => Needs x d ∧ ∀ r d', Grows d d' → Gives x r d' → Safe (k r) P d'
variable {p : Above C S γ} {P : γ → Store S → Prop} {P' : δ → Store S → Prop}
theorem safe_bind {f : γ → Above C S δ} (h : Safe p P d) (h' : ∀ a d', P a d' → Safe (f a) P' d') : Safe (p >>= f) P' d := by
  induction p generalizing d with
  | ret a => exact h' a d h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r d' a b => ih r (h.2 r d' a b)⟩
def fixes : Op C S ⊕ Empty → Bool | .inl (.fix ..) => true | _ => false
theorem safe_free (h : Law.Calls fixes p 0) (a : Grows d d') : Safe p (fun _ k => Grows d k) d' := by
  induction p generalizing d' with
  | ret _ => exact a
  | draw q k ih => exact fun b m => ih b (h b m) a
  | ask x k ih =>
    refine ⟨?_, fun r _ b _ => ih r (by simpa using h.2 r) (a.trans b)⟩
    have := h.1
    rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | e <;> trivial
theorem safe_le {H : (x : Op C S ⊕ Empty) → σ → PMF (Asked C S x × σ)} {H' : (x : Op C S ⊕ Empty) → τ → PMF (Asked C S x × τ)}
    (Rel : σ → τ → Prop) (store : σ → Store S)
    (step : ∀ x s t F F', Rel s t → Needs x (store s) → (∀ r s' t', Rel s' t' → Grows (store s) (store s') →
      Gives x r (store s') → F (r, s') ≤ F' (r, t')) → avg (H x s) F ≤ avg (H' x t) F')
    {F : γ → σ → ℝ≥0∞} {F' : γ → τ → ℝ≥0∞} (le : ∀ a s t, Rel s t → P a (store s) → F a s ≤ F' a t) :
    ∀ s t, Rel s t → Safe p P (store s) → Hop.val H F p s ≤ Hop.val H' F' p t := by
  induction p with
  | ret a => intro s t e h; rw [val_ret, val_ret]; exact le a s t e h
  | draw q k ih => intro s t e h; rw [val_draw, val_draw]; exact avg_le_avg fun b m => ih b s t e (h b m)
  | ask x k ih =>
    intro s t e h; rw [val_ask, val_ask]
    exact step x s t _ _ e h.1 fun r s' t' e' a b => ih r s' t' e' (h.2 r _ a b)

def who : Run S → Option (Graupel.Party × Task)
  | .none => none
  | .sealed j U _ | .listed j U _ | .held j U .. => some (j, U)
  | .fixed j B | .ready j B _ => some (j, B.task)
def Holding (run : ℕ → Run S) (d : Store S) : Prop := ∀ r y, who (run r) = some y → Stands d y.2 y.1
variable {run : ℕ → Run S}
theorem Holding.set (h : Holding run d) (r x) (e : who x = some (j, U)) (u : Stands d U j) : Holding (update run r x) d := by
  intro r' y e'
  by_cases c : r' = r
  · rw [c, update_self, e] at e'; cases e'; exact u
  · exact h r' y (by rwa [update_of_ne c] at e')
theorem Holding.at (h : Holding run d) {r x} (e : run r = x) (e' : who x = some (j, U)) : Stands d U j := h r _ (e ▸ e')
theorem Holding.free {f : γ → Above C S δ} (h : Holding run d) (c : Law.Calls fixes p 0)
    (h' : ∀ a d', Holding run d' → Safe (f a) P' d') : Safe (p >>= f) P' d :=
  safe_bind (safe_free c .rfl) fun a d' g => h' a d' fun r y e => g.stands (h r y e)
theorem answer_safe (R : Rosters S) (N : Links S) (T) (x : Call C S) (s : Memory S) (h : Holding s.run d) :
    Safe (answer R N T x s) (fun y => Holding y.2.run) d := by
  have up (z) : Law.Calls fixes (asking (C := C) (S := S) z) 0 := calls_call _ le_rfl
  have tests (P st L x) : Law.Calls fixes (tested (C := C) (S := S) P st L x) 0 :=
    Law.calls_map.2 (calls_each (n := 0) fun _ => calls_ite (calls_call _ le_rfl) trivial)
  cases x
  case pass x => cases x <;> simp only [answer] <;> split_ifs <;> first | exact h | exact h.free (calls_call _ le_rfl) fun _ _ => id
  all_goals simp only [answer]
  case ora => exact h.free (calls_call _ le_rfl) fun _ _ => id
  case b1 =>
    split_ifs; swap; · exact h
    refine ⟨trivial, fun c d' g u => ?_⟩
    have h' : Holding s.run d' := fun r y e => g.stands (h r y e)
    cases c; exacts [h', h'.set _ _ rfl (u rfl)]
  case b2 =>
    split; swap; · exact h
    next e =>
    split_ifs; swap; · exact h
    exact h.free (calls_call _ le_rfl) fun _ _ h => h.set _ _ rfl (h.at e rfl)
  case b3 =>
    split; swap; · exact h
    next e =>
    refine h.free (tests ..) fun y _ h => ?_
    cases y; · exact h
    refine h.free (up _) fun _ _ h => h.free (calls_streams up ..) fun _ _ h => ?_
    show Holding (Memory.run (ite ..)) _
    split_ifs; exacts [h.set _ _ rfl (h.at e rfl), h]
  case b4 =>
    split; swap; · exact h
    next e _ =>
    split; swap; · exact h
    refine ⟨h.at e rfl, fun y d' g _ => ?_⟩
    cases y <;> exact fun r y e => g.stands (h r y e)
  case bind =>
    split; swap; · exact h
    next e => split_ifs; exacts [h.set _ _ rfl (h.at e rfl), h]
  case ready =>
    split; swap; · exact h
    next e => split_ifs; exacts [h.set _ _ rfl (h.at e rfl), h]
  case w1 =>
    split; swap; · exact h
    split_ifs; exacts [h.free (calls_digest up ..) fun _ _ => id, h]
  case steer =>
    split; swap; · exact h
    refine h.free (tests ..) fun y _ h => ?_
    cases y; exacts [h, h.free (calls_steer up ..) fun _ _ => id]
  all_goals split; exacts [h.free (calls_call _ le_rfl) fun _ _ => id, h]
end Graupel.Proof.Two.Whole.Wide.Tokens.Wait
