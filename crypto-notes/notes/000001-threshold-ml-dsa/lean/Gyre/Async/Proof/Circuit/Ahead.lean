import Gyre.Async.Proof.Circuit.AheadAttempt
import Gyre.Async.Proof.Circuit.Base
open Gyre.Async.Circuit Gyre.Async.Circuit.Early Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith
namespace Stock
namespace Early
open Classical
open Gyre.Async.Arith.Ahead (ready)
open Gyre.Async.Arith.StrongAhead (value act Same NoCoin same_ahead same_void same_late value_congr)

variable {β : Type} {A : Mat} {t : Vec 6 Fq} {s1 : Vec 5 Fq}

def _root_.Gyre.Async.Circuit.Early.fins (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) : Bool → Ready Fq → Bytes → Coin.P Attempt
  | false, r, mu => pure (finish A t s1 r mu)
  | true, r, mu => draws >>= fun (lam, lam', xi, u) =>
    challenge mu (w1Of r.d (xOf A xi (A.app lam - lam') u) u) >>= fun ch =>
      pure (tested t r.d ch.2 (viewOf A t s1 r.d (A.app lam - lam') xi u ch.2) lam)

theorem _root_.Gyre.Async.Circuit.Early.leaf_fins {r : Ready Fq} {mu : Bytes} {c : Attempt} (h : Leaf (fins A t s1 true r mu) c) :
    ∃ v lam, c = shown r.d v lam := by
  obtain ⟨⟨lam, lam', xi, u⟩, -, h⟩ := leaf_bind.1 h
  obtain ⟨ch, -, h⟩ := leaf_bind.1 h
  exact ⟨_, _, leaf_pure.1 h⟩

theorem _root_.Gyre.Async.Circuit.Early.finish_hidden (r : Ready Fq) (mu : Bytes) :
    (Async.Circuit.hidden A r.d >>= fun h => fins A t s1 false h mu >>= whole Coin.call) = fins A t s1 true r mu >>= whole Coin.call := by
  simp only [Async.Circuit.hidden, fins, bind_assoc, pure_bind]
  refine bind_congr fun ⟨lam, lam', xi, u⟩ => ?_
  simp only [whole_finish]
  rfl

theorem _root_.Gyre.Async.Circuit.Early.late_gives (j : ℕ) (r : Ready Fq) (m mu : Bytes) : Eqv (late A t s1 j r m mu)
    (fins A t s1 true r mu >>= fun c => gives A t r.d m mu c >>= fun l => pure (c, l, false)) := by
  simp only [late, fins, bind_assoc, pure_bind]
  refine Eqv.bind_right fun ⟨lam, lam', xi, u⟩ hd => ?_
  dsimp only
  set w1 := w1Of r.d (xOf A xi (A.app lam - lam') u) u
  set v := viewOf A t s1 r.d (A.app lam - lam') xi u
  have once : NoCoin (challenge mu w1) := fun _ _ => trivial
  refine Eqv.trans (once.twice fun ch ch' => pure (if Async.Circuit.accepts t ch.2 (v ch.2) then
    (shown r.d (v ch.2) (some lam), [sigOf A t m ch'.1 ch'.2 (v ch.2) lam], false)
    else (shown r.d (v ch.2) none, [], false))).symm (Eqv.bind_right fun ch _ => ?_)
  unfold tested
  by_cases h : Async.Circuit.accepts t ch.2 (v ch.2)
  · simp only [if_pos h, gives_some (within_draws hd), bind_assoc, pure_bind]
    exact Eqv.refl _
  · simp only [if_neg h, gives_none, pure_bind]
    exact Eqv.drop _ _

theorem _root_.Gyre.Async.Circuit.Early.hidden_d {d : Vec 6 Fq} {h : Ready Fq} (hh : Leaf (Async.Circuit.hidden A d) h) : h.d = d := by
  obtain ⟨⟨lam, lam', xi, u⟩, -, hh⟩ := leaf_bind.1 hh
  rw [leaf_pure.1 hh]

theorem _root_.Gyre.Async.Circuit.Early.same_prepare (hP : PrepareDist) (tr : Bytes) (last : Forgery → List (Bytes ⊕ Forgery) → Coin.P β) :
    Same (act (beside (gives A t)) tr (fins A t s1)) last (pure (false, prepare A)) (pure (true, prepare A)) := by
  refine (same_ahead false (late_prepare A).good).trans (Same.trans ?_ (same_ahead true (late_prepare A).good).symm)
  refine (Same.of_eqv ((hP A).bind_left _)).trans ?_
  rw [bind_assoc]
  refine Same.bind fun w _ => ?_
  obtain ⟨view, _ | r⟩ := w
  · exact same_void false true view
  · simp only [Option.elim_some, map_def, bind_assoc, pure_def, ret_bind]
    refine same_late (readsRun_beside readsRun_gives) false true (Async.Circuit.hidden A r.d) r (fun h hh => hidden_d hh)
      (fun h mu c hc => ?_) (fun mu c hc => ?_) (fun mu w hw => ?_) (fun mu => .of_eq (finish_hidden r mu)) view
    · obtain rfl := leaf_pure.1 hc
      exact ⟨(late_finish _).good, noCoin_finish _⟩
    · obtain ⟨v, lam, rfl⟩ := leaf_fins hc
      exact ⟨(late_shown _).good, noCoin_shown _⟩
    · obtain ⟨c, hc, hw⟩ := leaf_bind.1 hw
      obtain ⟨v, lam, rfl⟩ := leaf_fins hc
      exact shown_void hw

def _root_.Gyre.Async.Circuit.Early.state (ts : ℕ → Attempt) (ms : List (Bytes ⊕ Forgery)) : State := ⟨ts, lefts ms, rights ms, false⟩

theorem _root_.Gyre.Async.Circuit.Early.serve_fins (tr : Bytes) (b : Bool) (F : Async.Circuit.Finisher Bytes fun _ => Out)
    (hF : ∀ j r m mu, Eqv (F j r m mu)
      (fins A t s1 b r mu >>= fun c => gives A t r.d m mu c >>= fun l => pure (c, l, false)))
    (last : Last) (p : Coin.Prog Call Call.Reply Forgery) (ts : ℕ → Attempt) :
    Eqv (p.serve (Async.Circuit.respond id tr F) ⟨ts, [], [], false⟩ >>= fun r => last r.1 r.2.msgs r.2.made)
      (value (act (beside (gives A t)) tr (fins A t s1)) (fun f ms => last f (lefts ms) (rights ms)) p
        (fun i => (b, ts i)) []) := by
  refine serve_value b (Async.Circuit.respond id tr F) state (fun _ _ _ => rfl) (fun i ts ms => .of_eq ?_) (fun i m ts ms => ?_) _ _
    (fun _ _ _ => rfl) p ts []
  · simp only [Async.Circuit.respond, State.step, act, id, map_def, bind_assoc, pure_bind]
    rfl
  · have idle (hc : ready (ts i) = none) (e : Async.Circuit.respond id tr F (.message i m) (state ts ms) = pure ([], state ts ms)) :
        Eqv (Async.Circuit.respond id tr F (.message i m) (state ts ms))
          (act (beside (gives A t)) tr (fins A t s1) (some m) (b, ts i) >>= fun r =>
            pure (r.1, state (Function.update ts i r.2.1.2) (r.2.2 ++ ms))) := by
      simp only [e, act, hc, Option.elim_none, pure_bind, List.nil_append, Function.update_eq_self]
      exact Eqv.refl _
    have hi : (state ts ms).attempts i = ts i := rfl
    rcases hc : ts i with (_ | r) | _ | _
    · exact hc ▸ idle (by rw [hc]; rfl) (by simp only [Async.Circuit.respond, hi, hc])
    · simp only [Async.Circuit.respond, hi, hc, act, ready, Option.elim_some, id, bind_assoc, beside, pure_bind]
      refine Eqv.bind_right fun o _ => ((hF _ _ _ _).bind_left _).trans (.of_eq ?_)
      simp only [bind_assoc, pure_bind, State.step, map_def, state, lefts_entries, rights_entries, Function.update_self,
        Function.update_idem, Bool.or_false]
    · exact hc ▸ idle (by rw [hc]; rfl) (by simp only [Async.Circuit.respond, hi, hc])
    · exact hc ▸ idle (by rw [hc]; rfl) (by simp only [Async.Circuit.respond, hi, hc])

end Early
open Gyre.Async.Circuit.Early

theorem _root_.Gyre.Async.Circuit.hopAhead : PrepareDist → HopAhead := by
  intro hP H 𝒜 rho A t s1 opened last
  refine congrArg (· true) (distH_of_eqv ?_)
  simp only [play, bind_assoc]
  refine Eqv.bind_right fun o _ => ?_
  exact (serve_fins (s1 := s1) _ false (realFin A t s1) (fun _ _ _ _ => .refl _) last _ _).trans
    ((StrongAhead.value_congr _ [] fun _ => same_prepare hP _ _).trans
      (serve_fins _ true (late A t s1) late_gives last _ _).symm)

end Stock
end Gyre.Async.Arith
