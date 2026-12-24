import Gyre.Async.Proof.Arith.Base3
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith.Ahead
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

theorem Late.next {H : Bytes → Coin.P Out} {c : Circ Fq (Option α)} (h : Late c) {r} (hr : Leaf (Arith.next H c) r) :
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

theorem Good.next {H : Bytes → Coin.P Out} {c : Circ Fq (Option α)} (h : Good c) {r} (hr : Leaf (Arith.next H c) r) :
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

theorem next_ahead {c : Attempt} (hc : Good c) (K : List Fq → Attempt → Coin.P β)
    (hK : ∀ v c, Good c → Eqv (K v c) (whole Coin.call c >>= fun w => K v (replay w.2 w.1))) :
    Eqv (next Coin.call c >>= fun r => K r.1 r.2) (whole Coin.call c >>= fun w => next Coin.call (replay w.2 w.1) >>= fun r => K r.1 r.2) := by
  rw [← next_whole]
  exact Eqv.bind_right fun r hr => hK r.1 r.2 (hc.next hr)

end Gyre.Async.Arith.Ahead
