import Gyre.Async.Proof.Arith.StrongAheadGame
import Gyre.Async.Proof.Arith.StrongSpec
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith.StrongAhead
open Classical Gyre.Async.Arith.Ahead

variable {α β M : Type}

def NoCoin : Coin.P α → Prop
  | .ret _ => True
  | .coin _ _ => False
  | .ask _ k => ∀ o, NoCoin (k o)

theorem NoCoin.map {p : Coin.P α} (h : NoCoin p) (f : α → β) : NoCoin (f <$> p) := by
  induction p with
  | ret a => trivial
  | coin n k ih => exact h.elim
  | ask x k ih => exact fun o => ih o (h o)

theorem NoCoin.twice {p : Coin.P α} (h : NoCoin p) (K : α → α → Coin.P β) :
    Eqv (p >>= fun a => p >>= fun a' => K a a') (p >>= fun a => K a a) := by
  induction p with
  | ret a => exact Eqv.refl _
  | coin n k ih => exact h.elim
  | ask x k ih =>
    exact (Eqv.call_again x k fun _ a o' => k o' >>= K a).trans (Eqv.bind_right (p := Coin.call x) fun o _ => ih o (h o))

theorem ahead_whole {c : Attempt} (hc : Good c) (K : List Fq × List Fq × List Fq → Coin.P β) :
    Eqv (ahead Coin.call c >>= K) (whole Coin.call c >>= fun w => ahead Coin.call (replay w.2 w.1) >>= K) := by
  have e (c : Attempt) : (ahead Coin.call c >>= K) = next Coin.call c >>= fun r1 => next Coin.call r1.2 >>= fun r2 =>
      next Coin.call r2.2 >>= fun r3 => next Coin.call r3.2 >>= fun r4 => K (r1.1, r2.1, r4.1) := by
    simp only [ahead, bind_assoc, pure_def, ret_bind]
  simp only [e]
  exact next_ahead hc (fun e c => next Coin.call c >>= fun r2 => next Coin.call r2.2 >>= fun r3 => next Coin.call r3.2 >>= fun r4 =>
    K (e, r2.1, r4.1)) fun e c hc =>
    next_ahead hc (fun psi c => next Coin.call c >>= fun r3 => next Coin.call r3.2 >>= fun r4 => K (e, psi, r4.1)) fun psi c hc =>
    next_ahead hc (fun _ c => next Coin.call c >>= fun r4 => K (e, psi, r4.1)) fun _ c hc =>
    next_ahead hc (fun lam _ => K (e, psi, lam)) fun _ _ _ => (Eqv.drop _ _).symm

abbrev Lister (M : Type) := Vec 6 Fq → Bytes → Bytes → Attempt → Coin.P (List M)

def ReadsRun (G : Lister M) : Prop :=
  ∀ d m mu c, Good c → Eqv (G d m mu c) (whole Coin.call c >>= fun w => G d m mu (replay w.2 w.1))

def act (G : Lister M) (tr : Bytes) (fin : Bool → Ready Fq → Bytes → Coin.P Attempt) : Act M (Bool × Attempt)
  | none, c => next Coin.call c.2 >>= fun r => pure (r.1, (c.1, r.2), [])
  | some m, c => (ready c.2).elim (pure ([], c, [])) fun r => Coin.call (tr ++ m) >>= fun o =>
    fin c.1 r (take 64 o) >>= fun c' => G r.d m (take 64 o) c' >>= fun l =>
      next Coin.call c' >>= fun r => pure (r.1, (c.1, r.2), l)

variable {G : Lister M} {tr : Bytes} {fin : Bool → Ready Fq → Bytes → Coin.P Attempt} {last : Forgery → List M → Coin.P β}

theorem same_ahead (b : Bool) {c : Attempt} (hc : Good c) :
    Same (act G tr fin) last (pure (b, c)) (whole Coin.call c >>= fun w => pure (b, replay w.2 w.1)) := by
  refine Same.of_rel (fun d d' => ∃ c, Good c ∧ d = pure (b, c) ∧
    d' = whole Coin.call c >>= fun w => pure (b, replay w.2 w.1)) ?_ ⟨c, hc, rfl, rfl⟩
  rintro _ _ ⟨c, hc, rfl, rfl⟩ m K hK -
  have hK' (l) (v) (c : Attempt) (hc : Good c) :
      Eqv (K (v, (b, c), l)) (whole Coin.call c >>= fun w => K (v, (b, replay w.2 w.1), l)) := by
    simpa only [bind_assoc, pure_def, ret_bind] using hK v l _ _ ⟨c, hc, rfl, rfl⟩
  cases m with
  | none =>
    simp only [act, bind_assoc, pure_def, ret_bind]
    exact next_ahead hc (fun v c => K (v, (b, c), [])) (hK' [])
  | some m =>
    rcases hc with ⟨a, rfl⟩ | hc
    · exact Eqv.refl _
    · simp only [act, bind_assoc, pure_def, ret_bind, hc.ready, Option.elim_none]
      refine (hK' [] [] c hc.good).trans (Eqv.bind_right fun w hw => ?_)
      rw [hc.ready_whole hw]
      exact Eqv.refl _

theorem same_void (b b' : Bool) (view : List (List Fq)) :
    Same (act G tr fin) last (pure (b, replay none view)) (pure (b', replay none view)) := by
  refine Same.of_rel (fun d d' => ∃ view, d = pure (b, replay none view) ∧ d' = pure (b', replay none view)) ?_
    ⟨view, rfl, rfl⟩
  rintro _ _ ⟨view, rfl, rfl⟩ m K hK -
  have hK' (v) (view) : Eqv (K (v, (b, replay none view), [])) (K (v, (b', replay none view), [])) :=
    hK v [] _ _ ⟨view, rfl, rfl⟩
  cases m with
  | none => cases view <;> simpa only [act, pure_def, ret_bind, next_replay_nil, next_replay_cons] using hK' _ _
  | some m => cases view <;> exact hK' _ _

theorem list_ahead (hG : ReadsRun G) (d : Vec 6 Fq) (m mu : Bytes) {c : Attempt} (hc : Good c)
    (hn : NoCoin (whole Coin.call c)) (K : List M → List Fq → Attempt → Coin.P β)
    (hK : ∀ l v c, Good c → Eqv (K l v c) (whole Coin.call c >>= fun w => K l v (replay w.2 w.1))) :
    Eqv (G d m mu c >>= fun l => next Coin.call c >>= fun r => K l r.1 r.2) (whole Coin.call c >>= fun w =>
      G d m mu (replay w.2 w.1) >>= fun l => next Coin.call (replay w.2 w.1) >>= fun r => K l r.1 r.2) := by
  refine (Eqv.bind_right fun l _ => next_ahead hc (K l) (hK l)).trans (((hG d m mu c hc).bind_left _).trans ?_)
  rw [bind_assoc]
  exact (Eqv.bind_right fun w _ => Eqv.comm _ _ _).trans (hn.twice fun w w' =>
    G d m mu (replay w.2 w.1) >>= fun l => next Coin.call (replay w'.2 w'.1) >>= fun r => K l r.1 r.2)

theorem same_late (hG : ReadsRun G) (b b' : Bool) (g : Coin.P (Ready Fq)) (r : Ready Fq) (hd : ∀ h, Leaf g h → h.d = r.d)
    (hb : ∀ h mu c, Leaf (fin b h mu) c → Good c ∧ NoCoin (whole Coin.call c))
    (hb' : ∀ mu c, Leaf (fin b' r mu) c → Good c ∧ NoCoin (whole Coin.call c))
    (void : ∀ mu w, Leaf (fin b' r mu >>= whole Coin.call) w → w.2 = none)
    (hfin : ∀ mu, Eqv (g >>= fun h => fin b h mu >>= whole Coin.call) (fin b' r mu >>= whole Coin.call))
    (view : List (List Fq)) :
    Same (act G tr fin) last (g >>= fun h => pure (b, replay (some h) view)) (pure (b', replay (some r) view)) := by
  refine Same.of_rel (fun d d' => ∃ view, d = (g >>= fun h => pure (b, replay (some h) view)) ∧
    d' = pure (b', replay (some r) view)) ?_ ⟨view, rfl, rfl⟩
  rintro _ _ ⟨view, rfl, rfl⟩ m K hK hS
  have hK' (v) (view) : Eqv (g >>= fun h => K (v, (b, replay (some h) view), []))
      (K (v, (b', replay (some r) view), [])) := by
    simpa only [bind_assoc, pure_def, ret_bind] using hK v [] _ _ ⟨view, rfl, rfl⟩
  cases m with
  | none =>
    cases view <;> simpa only [act, bind_assoc, pure_def, ret_bind, next_replay_nil, next_replay_cons] using hK' _ _
  | some m =>
    cases view with
    | cons v vs => simpa only [act, bind_assoc, pure_def, ret_bind, replay, ready, Option.elim_none] using hK' [] (v :: vs)
    | nil =>
      simp only [act, bind_assoc, pure_def, ret_bind, replay, ready, Option.elim_some]
      refine (Eqv.comm g _ _).trans (Eqv.bind_right fun o _ => ?_)
      have once (b : Bool) (c : Attempt) (hc : Good c ∧ NoCoin (whole Coin.call c)) :=
        list_ahead hG r.d m (take 64 o) hc.1 hc.2 (fun l v c => K (v, (b, c), l)) fun l v c hc => by
          simpa only [bind_assoc, pure_def, ret_bind] using hS v l _ _ (same_ahead b hc)
      refine (Eqv.bind_right fun h hh => Eqv.bind_right fun c hc =>
        (Eqv.of_eq (by rw [hd h hh])).trans (once b c (hb h _ c hc))).trans (Eqv.trans ?_ (Eqv.bind_right fun c hc => once b' c (hb' _ c hc)).symm)
      have := (hfin (take 64 o)).bind_left fun w => G r.d m (take 64 o) (replay w.2 w.1) >>= fun l =>
        next Coin.call (replay w.2 w.1) >>= fun r => K (r.1, (b, r.2), l)
      refine (Eqv.of_eq (by simp only [bind_assoc])).trans (this.trans (Eqv.trans ?_ (Eqv.of_eq (bind_assoc ..))))
      refine Eqv.bind_right fun w hw => ?_
      rw [void _ w hw]
      refine Eqv.bind_right fun l _ => ?_
      cases w.1 with
      | nil => exact hS [] l _ _ (same_void b b' [])
      | cons v vs => simpa only [pure_def, ret_bind, next_replay_cons] using hS v l _ _ (same_void b b' vs)

end Gyre.Async.Arith.StrongAhead
