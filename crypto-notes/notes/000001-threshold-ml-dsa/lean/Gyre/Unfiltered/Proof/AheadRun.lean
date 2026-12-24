import Gyre.Unfiltered.Proof.AheadGame
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Ahead
open Classical

variable {α β γ : Type} {n : ℕ}

def replay (a : α) : List (List Fq) → Circ Fq α
  | [] => .ret a
  | v :: vs => .ask (.reveal v.length v.get) fun _ => replay a vs

@[simp] theorem next_replay_nil (H : Bytes → Coin.P Out) (a : α) : next H (replay a []) = .ret ([], replay a []) := rfl
@[simp] theorem next_replay_cons (H : Bytes → Coin.P Out) (a : α) (v : List Fq) (vs : List (List Fq)) :
    next H (replay a (v :: vs)) = .ret (v, replay a vs) := by
  simp [replay, next]

theorem next_whole (H : Bytes → Coin.P Out) (c : Circ Fq α) (K : List Fq → Circ Fq α → Coin.P β) :
    (next H c >>= fun r => whole H r.2 >>= fun w => K r.1 (replay w.2 w.1)) =
    whole H c >>= fun w => next H (replay w.2 w.1) >>= fun r => K r.1 r.2 := by
  induction c with
  | ret a => rfl
  | coin n k ih => simp only [next, whole, coin_bind, ih]
  | ask x k ih =>
    cases x with
    | fresh n => simp only [next, whole, bind_assoc, ih]
    | hash x => simp only [next, whole, bind_assoc, ih]
    | reveal n v => simp only [next, whole, map_def, bind_assoc, pure_def, ret_bind, next_replay_cons]
    | multiply n x y l => simp only [next, whole, map_def, bind_assoc, pure_def, ret_bind, next_replay_cons]

def ready : Circ Fq (Option α) → Option α
  | .ret a => a
  | _ => none

def Late : Circ Fq (Option α) → Prop
  | .ret a => a = none
  | .coin _ k => ∀ i, Late (k i)
  | .ask (.fresh _) k => ∀ v, Late (k v)
  | .ask (.hash _) k => ∀ o, Late (k o)
  | .ask (.reveal _ _) k => ∀ w, (∃ a, k w = .ret a) ∨ Late (k w)
  | .ask (.multiply _ _ _ _) k => ∀ w, (∃ a, k w = .ret a) ∨ Late (k w)
def Good (c : Circ Fq (Option α)) : Prop := (∃ a, c = .ret a) ∨ Late c

theorem Late.good {c : Circ Fq (Option α)} (h : Late c) : Good c := Or.inr h
theorem good_ret (a : Option α) : Good (.ret a) := Or.inl ⟨a, rfl⟩

theorem Late.next {H : Bytes → Coin.P Out} {c : Circ Fq (Option α)} (h : Late c) {r} (hr : Leaf (Unfiltered.next H c) r) :
    Good r.2 := by
  induction c with
  | ret a => obtain rfl := leaf_pure.1 hr; exact good_ret _
  | coin n k ih => cases hr with | coin i hi => exact ih i (h i) hi
  | ask x k ih =>
    cases x with
    | fresh n => obtain ⟨v, -, hv⟩ := leaf_bind.1 hr; exact ih v (h v) hv
    | hash x => obtain ⟨v, -, hv⟩ := leaf_bind.1 hr; exact ih v (h v) hv
    | reveal n v => obtain rfl := leaf_pure.1 hr; exact h _
    | multiply n x y l => obtain rfl := leaf_pure.1 hr; exact h _

theorem Good.next {H : Bytes → Coin.P Out} {c : Circ Fq (Option α)} (h : Good c) {r} (hr : Leaf (Unfiltered.next H c) r) :
    Good r.2 := by
  rcases h with ⟨a, rfl⟩ | h
  · obtain rfl := leaf_pure.1 hr; exact good_ret _
  · exact h.next hr

theorem Late.ready {c : Circ Fq (Option α)} (h : Late c) : Ahead.ready c = none := by
  cases c with
  | ret a => exact h
  | coin n k => rfl
  | ask x k => rfl

theorem Late.ready_whole {H : Bytes → Coin.P Out} {c : Circ Fq (Option α)} (h : Late c) {w} (hw : Leaf (whole H c) w) :
    Ahead.ready (replay w.2 w.1) = none := by
  induction c with
  | ret a => obtain rfl := leaf_pure.1 hw; exact h
  | coin n k ih => cases hw with | coin i hi => exact ih i (h i) hi
  | ask x k ih =>
    cases x with
    | fresh n => obtain ⟨v, -, hv⟩ := leaf_bind.1 hw; exact ih v (h v) hv
    | hash x => obtain ⟨v, -, hv⟩ := leaf_bind.1 hw; exact ih v (h v) hv
    | reveal n v => obtain ⟨v, -, rfl⟩ := leaf_map.1 hw; rfl
    | multiply n x y l => obtain ⟨v, -, rfl⟩ := leaf_map.1 hw; rfl

def act (tr : Bytes) (fin : Bool → Ready Fq → Bytes → Coin.P Attempt) : Act (Bool × Attempt)
  | none, c => next Coin.call c.2 >>= fun r => pure (r.1, (c.1, r.2), [])
  | some m, c => (ready c.2).elim (pure ([], c, [])) fun r => Coin.call (tr ++ m) >>= fun o =>
    fin c.1 r (take 64 o) >>= fun c' => next Coin.call c' >>= fun r => pure (r.1, (c.1, r.2), [m])

theorem next_ahead {c : Attempt} (hc : Good c) (K : List Fq → Attempt → Coin.P β)
    (hK : ∀ v c, Good c → Eqv (K v c) (whole Coin.call c >>= fun w => K v (replay w.2 w.1))) :
    Eqv (next Coin.call c >>= fun r => K r.1 r.2) (whole Coin.call c >>= fun w => next Coin.call (replay w.2 w.1) >>= fun r => K r.1 r.2) := by
  rw [← next_whole]
  exact Eqv.bind_right fun r hr => hK r.1 r.2 (hc.next hr)

variable {tr : Bytes} {fin : Bool → Ready Fq → Bytes → Coin.P Attempt} {last : Forgery → List Bytes → Coin.P β}

theorem same_ahead (b : Bool) {c : Attempt} (hc : Good c) :
    Same (act tr fin) last (pure (b, c)) (whole Coin.call c >>= fun w => pure (b, replay w.2 w.1)) := by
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
    Same (act tr fin) last (pure (b, replay none view)) (pure (b', replay none view)) := by
  refine Same.of_rel (fun d d' => ∃ view, d = pure (b, replay none view) ∧ d' = pure (b', replay none view)) ?_
    ⟨view, rfl, rfl⟩
  rintro _ _ ⟨view, rfl, rfl⟩ m K hK -
  have hK' (v) (view) : Eqv (K (v, (b, replay none view), [])) (K (v, (b', replay none view), [])) :=
    hK v [] _ _ ⟨view, rfl, rfl⟩
  cases m with
  | none => cases view <;> simpa only [act, pure_def, ret_bind, next_replay_nil, next_replay_cons] using hK' _ _
  | some m => cases view <;> exact hK' _ _

theorem same_late (b b' : Bool) (g : Coin.P (Ready Fq)) (r : Ready Fq)
    (hb : ∀ h mu c, Leaf (fin b h mu) c → Good c) (hb' : ∀ mu c, Leaf (fin b' r mu) c → Good c)
    (void : ∀ mu w, Leaf (fin b' r mu >>= whole Coin.call) w → w.2 = none)
    (hfin : ∀ mu, Eqv (g >>= fun h => fin b h mu >>= whole Coin.call) (fin b' r mu >>= whole Coin.call))
    (view : List (List Fq)) :
    Same (act tr fin) last (g >>= fun h => pure (b, replay (some h) view)) (pure (b', replay (some r) view)) := by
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
      have ahead (b : Bool) (c : Attempt) (hc : Good c) : Eqv (next Coin.call c >>= fun r => K (r.1, (b, r.2), [m]))
          (whole Coin.call c >>= fun w => next Coin.call (replay w.2 w.1) >>= fun r => K (r.1, (b, r.2), [m])) :=
        next_ahead hc (fun v c => K (v, (b, c), [m])) fun v c hc => by
          simpa only [bind_assoc, pure_def, ret_bind] using hS v [m] _ _ (same_ahead b hc)
      refine (Eqv.bind_right fun h _ => Eqv.bind_right fun c hc => ahead b c (hb h _ c hc)).trans
        (Eqv.trans ?_ (Eqv.bind_right fun c hc => ahead b' c (hb' _ c hc)).symm)
      have := (hfin (take 64 o)).bind_left fun w => next Coin.call (replay w.2 w.1) >>= fun r => K (r.1, (b, r.2), [m])
      refine (Eqv.of_eq (by simp only [bind_assoc])).trans (this.trans (Eqv.trans ?_ (Eqv.of_eq (bind_assoc ..))))
      refine Eqv.bind_right fun w hw => ?_
      rw [void _ w hw]
      cases w.1 with
      | nil => exact hS [] [m] _ _ (same_void b b' [])
      | cons v vs => simpa only [pure_def, ret_bind, next_replay_cons] using hS v [m] _ _ (same_void b b' vs)

end Gyre.Unfiltered.Ahead
