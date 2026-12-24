import Gyre.Unfiltered.Proof.Base
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Ending
open Classical Finset

variable {α β : Type} {n : ℕ}

def NoHash : Circ Fq α → Prop
  | .ret _ => True
  | .coin _ k => ∀ i, NoHash (k i)
  | .ask x k => (∀ y, x ≠ .hash y) ∧ ∀ r, NoHash (k r)

theorem NoHash.pure (a : α) : NoHash (Pure.pure a : Circ Fq α) := trivial
theorem NoHash.bind {p : Circ Fq α} {f : α → Circ Fq β} (hp : NoHash p) (hf : ∀ a, NoHash (f a)) :
    NoHash (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | coin n k ih => exact fun i => ih i (hp i)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem NoHash.fresh (n : ℕ) : NoHash (Unfiltered.fresh n : Circ Fq _) := ⟨fun _ h => (by cases h), fun _ => trivial⟩
theorem NoHash.reveal (v : Fin n → Fq) : NoHash (Unfiltered.reveal v) := ⟨fun _ h => (by cases h), fun _ => trivial⟩
theorem NoHash.multiply (x y l : Fin n → Fq) : NoHash (Unfiltered.multiply x y l) := ⟨fun _ h => (by cases h), fun _ => trivial⟩
theorem NoHash.product (x y : Fin n → Fq) : NoHash (Unfiltered.product x y) :=
  (NoHash.fresh n).bind fun _ => (NoHash.multiply ..).bind fun _ => trivial
theorem NoHash.differ (u b : Vec 6 Fq) : NoHash (Unfiltered.differ u b) := (NoHash.product ..).bind fun _ => trivial
theorem NoHash.borrow (p u b l : Vec 6 Fq) : NoHash (Unfiltered.borrow p u b l) := (NoHash.product ..).bind fun _ => trivial
theorem NoHash.discard_reveal (v : Fin n → Fq) : NoHash (discard (Unfiltered.reveal v)) :=
  ⟨fun _ h => (by cases h), fun _ => trivial⟩

theorem NoHash.prepare (A : Mat) : NoHash (Unfiltered.prepare A : Attempt) := by
  unfold Unfiltered.prepare
  refine (NoHash.fresh _).bind fun a => (NoHash.multiply ..).bind fun square => ?_
  split
  swap; · exact NoHash.pure _
  refine (NoHash.fresh _).bind fun _ => (NoHash.product ..).bind fun _ => (NoHash.multiply ..).bind fun _ => ?_
  split
  swap; · exact NoHash.pure _
  refine (NoHash.differ ..).bind fun _ => (NoHash.differ ..).bind fun _ => (NoHash.differ ..).bind fun _ =>
    (NoHash.differ ..).bind fun _ => (NoHash.product ..).bind fun _ => (NoHash.product ..).bind fun _ =>
    (NoHash.reveal _).bind fun _ => (NoHash.product ..).bind fun _ => (NoHash.product ..).bind fun _ =>
    (NoHash.borrow ..).bind fun _ => (NoHash.borrow ..).bind fun _ => (NoHash.borrow ..).bind fun _ =>
    (NoHash.borrow ..).bind fun _ => NoHash.pure _

theorem NoHash.shown (d : Vec 6 Fq) (v : View) (lam : Vec 5 Fq) (ok : Prop) : NoHash (Unfiltered.shown d v lam ok) := by
  unfold Unfiltered.shown
  refine (NoHash.discard_reveal _).bind fun _ => (NoHash.discard_reveal _).bind fun _ =>
    (NoHash.discard_reveal _).bind fun _ => ?_
  split
  · exact (NoHash.discard_reveal _).bind fun _ => NoHash.pure _
  · exact NoHash.pure _

theorem NoHash.noAsk_next (H : Bytes → Coin.P Out) {c : Circ Fq α} (hc : NoHash c) : NoAsk (next H c) := by
  induction c with
  | ret a => exact NoAsk.pure _
  | coin n k ih => exact fun i => ih i (hc i)
  | ask x k ih =>
    cases x with
    | fresh n => exact (NoAsk.unif _).bind fun v => ih v (hc.2 v)
    | hash y => exact absurd rfl (hc.1 y)
    | reveal n v => exact NoAsk.pure _
    | multiply n x y l => exact NoAsk.pure _

theorem NoHash.leaf_next (H : Bytes → Coin.P Out) {c : Circ Fq α} (hc : NoHash c) {r : List Fq × Circ Fq α}
    (hr : Leaf (next H c) r) : NoHash r.2 := by
  induction c with
  | ret a => rw [leaf_pure.1 hr]; trivial
  | coin n k ih => cases hr with | coin i h => exact ih i (hc i) h
  | ask x k ih =>
    cases x with
    | fresh n => obtain ⟨v, -, h⟩ := leaf_bind.1 hr; exact ih v (hc.2 v) h
    | hash y => exact absurd rfl (hc.1 y)
    | reveal n v => rw [leaf_pure.1 hr]; exact hc.2 _
    | multiply n x y l => rw [leaf_pure.1 hr]; exact hc.2 _

theorem noHash_update {tries : ℕ → Attempt} (h : ∀ j, NoHash (tries j)) (i : ℕ) {c : Attempt} (hc : NoHash c) (j : ℕ) :
    NoHash (Function.update tries i c j) := by
  rcases eq_or_ne j i with rfl | hj
  · rwa [Function.update_self]
  · rw [Function.update_of_ne hj]; exact h j

theorem noAsk_step {s : St} (h : ∀ j, NoHash (s.attempts j)) (i : ℕ) : NoAsk (s.step i) := ((h i).noAsk_next _).map _

theorem leaf_step {s : St} (h : ∀ j, NoHash (s.attempts j)) (i : ℕ) {r : List Fq × St} (hr : Leaf (s.step i) r) :
    r.2.msgs = s.msgs ∧ r.2.set = s.set ∧ ∀ j, NoHash (r.2.attempts j) := by
  obtain ⟨⟨v, c⟩, ha, rfl⟩ := leaf_map.1 hr
  exact ⟨rfl, rfl, noHash_update h i ((h i).leaf_next _ ha)⟩

theorem draw_shape (A : Mat) (s1 : Vec 5 Fq) (s2 t : Vec 6 Fq) (b : ℕ → Option (Vec 6 Fq)) (swap : ℕ → Prop)
    (s : St) (r : Ready Fq) (mu : Bytes) : ∃ rest : Out → Out → Coin.P (Attempt × St),
    draw A s1 s2 t b swap s r mu = (Coin.unif Out >>= fun out => s.hash (take 48 out) >>= fun o => rest out o) ∧
    ∀ out o, NoAsk (rest out o) ∧ ∀ e, Leaf (rest out o) e → NoHash e.1 ∧ e.2.attempts = s.attempts ∧ e.2.msgs = s.msgs ∧
      ∃ w1, e.2.set = Function.update s.set (mu ++ w1Encode w1) (some out) := by
  refine ⟨_, draw_eq A s1 s2 t b swap s r mu, fun out o => ⟨?_, fun e he => ?_⟩⟩
  · refine NoAsk.masks.bind fun ⟨lam, lam', xi, u⟩ => NoAsk.bind ?_ fun _ => NoAsk.pure _
    split
    · exact (NoAsk.unif _).map _
    · exact NoAsk.pure _
  · obtain ⟨⟨lam, lam', xi, u⟩, -, he⟩ := leaf_bind.1 he
    obtain ⟨v, -, he⟩ := leaf_bind.1 he
    rw [leaf_pure.1 he]
    exact ⟨NoHash.shown .., rfl, rfl, v.1, rfl⟩

end Gyre.Unfiltered.Ending
