import Gyre.Unfiltered.Proof.MetCouple
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Met
open Classical Finset
open scoped ENNReal

variable {α β : Type} {n : ℕ}

def Free (c : Circ Fq α) : Prop := c.Calls (· matches .hash _) 0

theorem Free.pure (a : α) : Free (Pure.pure a : Circ Fq α) := trivial
theorem Free.bind {c : Circ Fq α} {f : α → Circ Fq β} (hc : Free c) (hf : ∀ a, Free (f a)) : Free (c >>= f) :=
  Calls.bind (m := 0) (m' := 0) hc fun a _ => hf a
theorem Free.fresh (n : ℕ) : Free (Unfiltered.fresh n) := ⟨le_rfl, fun _ => trivial⟩
theorem Free.reveal (v : Fin n → Fq) : Free (Unfiltered.reveal v) := ⟨le_rfl, fun _ => trivial⟩
theorem Free.multiply (x y l : Fin n → Fq) : Free (Unfiltered.multiply x y l) := ⟨le_rfl, fun _ => trivial⟩
theorem Free.product (x y : Fin n → Fq) : Free (Unfiltered.product x y) :=
  .bind (.fresh n) fun _ => .bind (.multiply _ _ _) fun _ => .pure _
theorem Free.differ (u b : Vec 6 Fq) : Free (Unfiltered.differ u b) := .bind (.product _ _) fun _ => .pure _
theorem Free.borrow (p u b last : Vec 6 Fq) : Free (Unfiltered.borrow p u b last) := .bind (.product _ _) fun _ => .pure _
theorem Free.discard {c : Circ Fq α} (hc : Free c) : Free (Functor.discard c) := by
  have : Functor.discard c = c >>= fun _ => Pure.pure () := rfl
  exact this ▸ .bind hc fun _ => .pure _

theorem Free.prepare (A : Mat) : Free (Unfiltered.prepare A) := by
  unfold Unfiltered.prepare
  refine .bind (.fresh _) fun a => .bind (.multiply _ _ _) fun square => ?_
  split
  swap
  · exact .pure _
  refine .bind (.fresh _) fun _ => .bind (.product _ _) fun _ => .bind (.multiply _ _ _) fun test => ?_
  split
  swap
  · exact .pure _
  exact .bind (.differ _ _) fun _ => .bind (.differ _ _) fun _ => .bind (.differ _ _) fun _ =>
    .bind (.differ _ _) fun _ => .bind (.product _ _) fun _ => .bind (.product _ _) fun _ =>
    .bind (.reveal _) fun _ => .bind (.product _ _) fun _ => .bind (.product _ _) fun _ =>
    .bind (.borrow _ _ _ _) fun _ => .bind (.borrow _ _ _ _) fun _ => .bind (.borrow _ _ _ _) fun _ =>
    .bind (.borrow _ _ _ _) fun _ => .pure _

theorem Free.shown (d : Vec 6 Fq) (v : View) (lam : Vec 5 Fq) (ok : Prop) : Free (Unfiltered.shown d v lam ok) := by
  unfold Unfiltered.shown
  refine .bind (.discard (.reveal _)) fun _ => .bind (.discard (.reveal _)) fun _ =>
    .bind (.discard (.reveal _)) fun _ => ?_
  dsimp only
  split
  · exact .bind (.discard (.reveal _)) fun _ => .pure _
  · exact .pure _

theorem Free.next {c : Circ Fq α} (hc : Free c) (H : Bytes → Coin.P Out) :
    Unfiltered.next H c = Unfiltered.next Coin.call c ∧ NoAsk (Unfiltered.next Coin.call c) ∧ ∀ r, Leaf (Unfiltered.next Coin.call c) r → Free r.2 := by
  induction c with
  | ret a => exact ⟨rfl, NoAsk.pure _, fun r hr => by rw [leaf_pure.1 hr]; exact hc⟩
  | coin n k ih =>
    refine ⟨congrArg _ (funext fun i => (ih i (hc i)).1), fun i => (ih i (hc i)).2.1, fun r hr => ?_⟩
    cases hr with
    | coin i hi => exact (ih i (hc i)).2.2 r hi
  | ask x k ih =>
    cases x with
    | fresh n =>
      refine ⟨congrArg _ (funext fun v => (ih v (hc.2 v)).1), (NoAsk.unif _).bind fun v => (ih v (hc.2 v)).2.1,
        fun r hr => ?_⟩
      obtain ⟨v, -, hv⟩ := leaf_bind.1 hr
      exact (ih v (hc.2 v)).2.2 r hv
    | reveal n v => exact ⟨rfl, NoAsk.pure _, fun r hr => by rw [leaf_pure.1 hr]; exact hc.2 _⟩
    | multiply n x y l => exact ⟨rfl, NoAsk.pure _, fun r hr => by rw [leaf_pure.1 hr]; exact hc.2 _⟩
    | hash x => exact absurd hc.1 (by simp)

theorem step_le {s : St} {i : ℕ} (hs : Free (s.attempts i)) {f g : List Fq × St → Coin.P Bool} {T T' : Table} {ε : ℝ≥0∞}
    (h : ∀ v c, Free c → prob (f (v, bare { s with attempts := Function.update s.attempts i c })) T ≤
      prob (g (v, { s with attempts := Function.update s.attempts i c })) T' + ε) :
    prob ((bare s).step i >>= f) T ≤ prob (s.step i >>= g) T' + ε := by
  obtain ⟨e, hn, hl⟩ := hs.next s.hash
  unfold St.step
  rw [e, map_def, map_def, bind_assoc, bind_assoc]
  exact noAsk_le hn fun r hr => h r.1 r.2 (hl r hr)

end Gyre.Unfiltered.Met
