import Gyre.Unfiltered.Proof.Ahead
import Gyre.Unfiltered.Proof.Carry
import Gyre.Unfiltered.Proof.CarryFinish
import Gyre.Unfiltered.Proof.KeyBits
import Gyre.Unfiltered.Proof.PrepLaw
import Gyre.Unfiltered.Proof.Slot
import Gyre.Unfiltered.Proof.StrongAheadRun
import Gyre.Unfiltered.Proof.StrongPlan
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongAhead
open Classical Gyre.Unfiltered.Ahead

variable {β : Type}

theorem gives_readsRun (A : Mat) (t : Vec 6 Fq) : ReadsRun (gives Coin.call A t) := fun d m mu c hc => by
  unfold gives
  exact ahead_whole hc _

theorem noCoin_reveal {n : ℕ} {v : Fin n → Fq} {f : (Fin n → Fq) → Attempt} (h : NoCoin (whole Coin.call (f v))) :
    NoCoin (whole Coin.call (reveal v >>= f)) := h.map _
theorem noCoin_hash {x : Bytes} {f : Out → Attempt} (h : ∀ o, NoCoin (whole Coin.call (f o))) :
    NoCoin (whole Coin.call (Coin.call (Op.hash x) >>= f)) := h

theorem noCoin_finish (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (mu : Bytes) :
    NoCoin (whole Coin.call (finish A t s1 r mu)) := by
  unfold finish
  refine noCoin_reveal (noCoin_hash fun _ => noCoin_hash fun _ => noCoin_reveal (noCoin_reveal ?_))
  split
  · exact NoCoin.map (p := pure _) trivial _
  · trivial

theorem noCoin_shown (d : Vec 6 Fq) (v : View) (lam : Vec 5 Fq) (ok : Prop) :
    NoCoin (whole Coin.call (shown d v lam ok)) := by
  unfold shown
  refine NoCoin.map (NoCoin.map (NoCoin.map ?_ _) _) _
  split
  · exact NoCoin.map (p := pure _) trivial _
  · trivial

theorem hidden_d {A : Mat} {d : Vec 6 Fq} {h : Ready Fq} (hh : Leaf (hidden A d) h) : h.d = d := by
  obtain ⟨⟨lam, lam', xi, u⟩, -, hh⟩ := leaf_bind.1 hh
  rw [leaf_pure.1 hh]

theorem serve_eq (A : Mat) (t : Vec 6 Fq) (tr : Bytes) (fin : Bool → Ready Fq → Bytes → Coin.P Attempt) (b : Bool)
    (F : Finisher) (hF : ∀ ts ms r mu, F (state ts ms) r mu = fin b r mu >>= fun c => pure (c, state ts ms))
    (last : Forgery → St × List Forgery → Coin.P β) (last' : Forgery → List Forgery → Coin.P β)
    (hl : ∀ f ts ms made, last f (state ts ms, made) = last' f made) (p : Coin.Prog Call Call.Reply Forgery)
    (ts : ℕ → Attempt) (ms : List Bytes) (made : List Forgery) :
    (p.serve (respondListing A t tr F) (state ts ms, made) >>= fun r => last r.1 r.2) =
      value (act (gives Coin.call A t) tr fin) last' p (fun i => (b, ts i)) made := by
  induction p generalizing ts ms made with
  | ret f => exact hl f ts ms made
  | coin n k ih => simp only [serve_coin, coin_bind, value, ih]
  | ask x k ih =>
    cases x with
    | hash x =>
      simp only [serve_ask, respondListing, respond, state_hash, map_def, bind_assoc, pure_def, ret_bind, value, ih]
    | step i =>
      simp only [serve_ask, respondListing, respond, St.step, state_hash, map_def, bind_assoc, pure_def, ret_bind,
        value, act, List.nil_append, ← flag_update, ← ih _ _ ms]
      rfl
    | message i m =>
      have idle (hc : ready (ts i) = none)
          (e : respondListing A t tr F (.message i m) (state ts ms, made) = pure ([], state ts ms, made)) :
          ((Coin.Prog.ask (.message i m) k).serve (respondListing A t tr F) (state ts ms, made) >>= fun r => last r.1 r.2) =
            value (act (gives Coin.call A t) tr fin) last' (.ask (.message i m) k) (fun i => (b, ts i)) made := by
        simp only [serve_ask, e, pure_def, ret_bind, value, act, hc, Option.elim_none, List.nil_append,
          Function.update_eq_self, ih]
      have hi : (state ts ms).attempts i = ts i := rfl
      rcases hc : ts i with (_ | r) | _ | _
      · exact idle (by rw [hc]; rfl) (by simp only [respondListing, hi, hc])
      · simp only [serve_ask, respondListing, hi, hc, hF, St.step, state_hash, map_def, bind_assoc, pure_def, ret_bind,
          value, act, ready, Option.elim_some, Function.update_self, Function.update_idem, ← flag_update,
          ← ih _ _ (m :: ms)]
        rfl
      · exact idle (by rw [hc]; rfl) (by simp only [respondListing, hi, hc])
      · exact idle (by rw [hc]; rfl) (by simp only [respondListing, hi, hc])

theorem same_prepare (hP : PrepareLaw) (hF : FinishLaw) (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (tr : Bytes)
    (last : Forgery → List Forgery → Coin.P β) :
    Same (act (gives Coin.call A t) tr (fins A t s1)) last (pure (false, prepare A)) (pure (true, prepare A)) := by
  refine (same_ahead false (late_prepare A).good).trans (Same.trans ?_ (same_ahead true (late_prepare A).good).symm)
  refine (Same.of_eqv ((hP A).bind_left _)).trans ?_
  rw [bind_assoc]
  refine Same.bind fun w _ => ?_
  obtain ⟨view, _ | r⟩ := w
  · exact same_void false true view
  · simp only [Option.elim_some, map_def, bind_assoc, pure_def, ret_bind]
    refine same_late (gives_readsRun A t) false true (hidden A r.d) r (fun h hh => hidden_d hh) (fun h mu c hc => ?_)
      (fun mu c hc => ?_) (fun mu w hw => ?_) (fun mu => ?_) view
    · obtain rfl := leaf_pure.1 hc
      exact ⟨(late_finish _ _ _ _ _).good, noCoin_finish _ _ _ _ _⟩
    · obtain ⟨v, lam, ok, rfl⟩ := leaf_unset hc
      exact ⟨(late_shown _ _ _ _).good, noCoin_shown _ _ _ _⟩
    · obtain ⟨c, hc, hw⟩ := leaf_bind.1 hw
      obtain ⟨v, lam, ok, rfl⟩ := leaf_unset hc
      exact shown_void hw
    · simp only [fins, bind_assoc, pure_def, ret_bind]
      exact hF A t s1 (St.init A) r mu

end Gyre.Unfiltered.StrongAhead

namespace Gyre.Unfiltered
open Gyre.Unfiltered.StrongAhead

theorem strongAhead : StrongAhead := by
  intro p A rho t s1
  refine Eqv.prob (Eqv.bind_right fun o _ => ?_) _
  have real := serve_eq A t (take 64 o) (Ahead.fins A t s1) false (realFin A t s1) (fun _ _ _ _ => rfl)
    (winsStrongly A rho t) (fun f made => winsStrongly A rho t f (St.init A, made)) (fun _ _ _ _ => rfl) p
    (fun _ => prepare A) [] []
  have late := serve_eq A t (take 64 o) (Ahead.fins A t s1) true (unset A t s1) (Ahead.unset_state A t s1)
    (winsStrongly A rho t) (fun f made => winsStrongly A rho t f (St.init A, made)) (fun _ _ _ _ => rfl) p
    (fun _ => prepare A) [] []
  exact (Eqv.of_eq real).trans ((value_congr p [] fun _ =>
    same_prepare (prepareLaw bitLaw slotLaw carry) finishLaw A t s1 _ _).trans (Eqv.of_eq late.symm))

end Gyre.Unfiltered
