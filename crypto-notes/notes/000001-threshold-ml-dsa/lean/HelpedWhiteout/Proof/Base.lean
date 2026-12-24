import HelpedWhiteout.Statement.Rows
import HelpedWhiteout.Statement.Sums
import Common.Hops.Proof.On
import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Common.Tools.Mean
/-! # Values, counts and routes of the shared parts of the code -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {G : Setting} {w : ℕ} {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} (g : (z : Q) → R z)

instance (x : Cell G) : Countable x.Ans := by cases x <;> infer_instance
instance (x : Point G) : Countable x.Ans := by cases x <;> infer_instance
instance (x : Side G) : Countable x.Ans := by cases x <;> infer_instance
instance (x : Sessions.Point G) : Countable x.Ans := by cases x <;> infer_instance
instance (x : Sessions.Own G) : Countable x.Ans := by cases x <;> infer_instance

/-! ## Rows -/
section Rows
variable {n : ℕ} {V : Type} [Zero V] (J : Finset (Fin n))
@[simp] theorem eval_row (f : Fin n → Prog Q R V) : eval g (row J f) = fun j => if j ∈ J then eval g (f j) else 0 := by
  rw [row, eval_each]; funext j; split_ifs <;> rfl
theorem noDraw_row {f : Fin n → Prog Q R V} (h : ∀ j, NoDraw (f j)) : NoDraw (row J f) :=
  noDraw_each fun j => by split_ifs; exacts [h j, trivial]
theorem via_row (f : Fin n → Prog Q R V) (r : (x : Q) → Prog Q' R' (R x)) : (row J f).via r = row J fun j => (f j).via r := by
  rw [row, via_each]; exact congrArg _ (funext fun j => by split_ifs <;> rfl)
theorem calls_row {c : Q → Bool} {f : Fin n → Prog Q R V} {k : ℕ} (h : ∀ j, Law.Calls c (f j) k) : Law.Calls c (row J f) (n * k) :=
  calls_each fun j => calls_ite (h j) trivial
end Rows

/-! ## Pads, masks and pieces -/
section Parts
variable (A : Mat) (cell : (x : Cell G) → Prog Q R x.Ans)
@[simp] theorem eval_handsOut (x S) : eval g (handsOut cell x S) = ∑ i ∈ S, eval g (cell (.hand x i)) := by
  rw [handsOut, eval_map, eval_row]; exact sum_congr rfl fun i h => if_pos h
theorem signed_congr {n : ℕ} {V : Type} [AddCommGroup V] {J : Finset (Fin n)} {i : Fin n} {u v : Fin n → V}
    (h : ∀ j ∈ J.erase i, u j = v j) : signed J i u = signed J i v := by
  unfold signed
  congr 1 <;> refine sum_congr rfl fun j m => h j (mem_erase.2 ⟨?_, (mem_filter.1 m).1⟩)
  exacts [(mem_filter.1 m).2.ne', (mem_filter.1 m).2.ne]
@[simp] theorem eval_handsIn (J S i rq ct) : eval g (handsIn cell J S i rq ct) = ∑ j ∈ J, eval g (cell (.hand (rq.rid, rq.k, j) i)) +
    signed S i fun j => eval g (cell (.mask rq ct (min i j) (max i j))) := by
  simp only [handsIn, eval_bind, eval_row, eval_pure]
  exact congrArg₂ _ (sum_congr rfl fun i h => if_pos h) (signed_congr fun j h => if_pos h)
@[simp] theorem eval_lent (x S) : eval g (lent A cell x S) = (enc G.b (image A (G.draw (eval g (cell (.piece x))))),
    modp (G.draw (eval g (cell (.piece x)))).1 - ∑ i ∈ S, eval g (cell (.hand x i))) := by
  simp only [lent, eval_bind, eval_pure, eval_handsOut]
variable {cell} (h : ∀ x, NoDraw (cell x))
include h
theorem noDraw_handsOut (x S) : NoDraw (handsOut cell x S) := noDraw_map _ (noDraw_row _ fun _ => h _)
theorem noDraw_handsIn (J S i rq ct) : NoDraw (handsIn cell J S i rq ct) :=
  noDraw_bind (noDraw_row _ fun _ => h _) fun _ => noDraw_bind (noDraw_row _ fun _ => h _) fun _ => trivial
theorem noDraw_lent (x S) : NoDraw (lent A cell x S) := noDraw_bind (h _) fun _ => noDraw_bind (noDraw_handsOut h ..) fun _ => trivial
end Parts

/-! ## The challenge and the verifier -/
section Reads
variable (A : Mat) (hash : Bytes → Prog Q R Out) (com : Label G → Seed → Prog Q R (Dig × Pad G.b))
/-- What `challenged` gives for functions `H` and `C`. -/
def challengeAt (H : Bytes → Out) (C : Label G → Seed → Dig × Pad G.b) (S : Finset (Party G)) (rq : Request G) (sd : Party G → Seed) :
    Option (Bytes × Challenge) :=
  if ∀ j ∈ S, (C (rq.rid, rq.k, j) (sd j)).1 = rq.L j then
    let ct := take 48 (H (rq.rest.1 ++ w1Encode (w1Of A S rq fun j => (C (rq.rid, rq.k, j) (sd j)).2)))
    some (ct, sampleInBall (H ct))
  else none
theorem w1Of_congr {S : Finset (Party G)} {rq} {u v : Party G → Pad G.b} (h : ∀ j ∈ S, u j = v j) : w1Of A S rq u = w1Of A S rq v := by
  rw [w1Of, w1Of, sum_congr rfl h]
theorem eval_challenged (S rq sd) : eval g (challenged A hash com S rq sd) =
    challengeAt A (fun y => eval g (hash y)) (fun x o => eval g (com x o)) S rq sd := by
  simp only [challenged, eval_bind, eval_row, challengeAt]
  have e : (∀ j ∈ S, (if j ∈ S then eval g (com (rq.rid, rq.k, j) (sd j)) else 0).1 = rq.L j) ↔
      ∀ j ∈ S, (eval g (com (rq.rid, rq.k, j) (sd j))).1 = rq.L j := forall₂_congr fun j h => by rw [if_pos h]
  by_cases c : ∀ j ∈ S, (eval g (com (rq.rid, rq.k, j) (sd j))).1 = rq.L j
  · rw [if_pos (e.2 c), if_pos c, w1Of_congr A (v := fun j => (eval g (com (rq.rid, rq.k, j) (sd j))).2) fun j h => by rw [if_pos h]]
    simp only [challengeOf, eval_map, eval_bind, eval_pure]
  · rw [if_neg (mt e.1 c), if_neg c]; rfl
/-- What the verifier reads for a function `H`. -/
def readAt (H : Bytes → Out) (pk : PK) (msg : Bytes) (s : Sig) : Read :=
  (take 64 (H (take 64 (H pk.encode) ++ msg)), fun i => useHint (s.h i)
    ((pk.A.app s.z - scale (sampleInBall (H s.ct)) fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i), sampleInBall (H s.ct))
theorem eval_verified (pk) (f : Output w) : eval g (verified hash pk f) = let H y := eval g (hash y)
    (∀ i, size (centred (f.sig i).z) < 524288 - 196 ∧
      (f.sig i).ct = take 48 (H ((readAt H pk f.msg (f.sig i)).1 ++ w1Encode (readAt H pk f.msg (f.sig i)).2.1)),
    fun i => readAt H pk f.msg (f.sig i)) := by
  simp only [verified, verify, recompute, digest, eval_bind, eval_each, eval_pure, readAt]
variable {hash com} (h : ∀ y, NoDraw (hash y))
include h
theorem noDraw_challenged (h' : ∀ x o, NoDraw (com x o)) (S rq sd) : NoDraw (challenged A hash com S rq sd) :=
  noDraw_bind (noDraw_row _ fun _ => h' ..) fun _ => by
    split_ifs
    exacts [noDraw_map _ (noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial), trivial]
theorem noDraw_recompute (pk m s) : NoDraw (recompute hash pk m s) :=
  noDraw_bind (noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ => noDraw_bind (h _) fun _ => trivial
theorem noDraw_verified (pk) (f : Output w) : NoDraw (verified hash pk f) :=
  noDraw_bind (noDraw_each fun _ => noDraw_bind (noDraw_recompute h ..) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ =>
    noDraw_bind (noDraw_each fun _ => noDraw_recompute h ..) fun _ => trivial
end Reads

/-! ## The public part has no oracles of its own -/
theorem aside_empty (ν : (z : Empty) → PMF (Nothing z)) (p : Prog Q R α) :
    aside ν (p.via fun y => call (R := Two R Nothing) (Sum.inl y)) = p := by
  have e (T : Tab Nothing) : (p.via fun y => call (R := Two R Nothing) (Sum.inl y)).serve (keeps ν) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  rw [aside, e, Functor.map_map]; exact id_map p
theorem desk_run (last : Input G → Output w → Mem G → Code G α) (𝒜 : Adversary G w) (i : Input G) : (desk last).run 𝒜 i = (do
    let o ← hashH (PK.of i.a i.t).encode
    let r ← (𝒜 i).serve (fun x s => step (take 64 o) s x) .start
    last i r.1 r.2) := by
  let up : (y : Hook G) → Prog (Hook G ⊕ Empty) (Two Hook.Ans Nothing) y.Ans := fun y => call (Sum.inl y)
  have e (tr : Bytes) (p : Prog (Move G) Move.Reply (Output w)) (s : Mem G) :
      p.serve (fun x (s : (Input G × Bytes) × Mem G) => (fun r => (r.1, s.1, r.2)) <$> (step s.1.2 s.2 x).via up) ((i, tr), s) =
      (fun r => (r.1, (i, tr), r.2)) <$> (p.serve (fun x s => step tr s x) s).via up := by
    induction p generalizing s with
    | ret a => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
    | ask x k ih =>
      simp only [Prog.ask_eq, serve_seq, serve_call, Hop.via_bind, bind_map_left, _root_.map_bind, ih]
  refine Eq.trans (congrArg (aside fun z : Empty => z.elim) ?_) (aside_empty _ _)
  refine congrArg (Prog.ask (Sum.inl (Hook.ask (.h (PK.of i.a i.t).encode)))) (funext fun o : Out => ?_)
  exact (congrArg (· >>= fun r => (last r.2.1.1 r.1 r.2.2).via up) (e (take 64 o) (𝒜 i) .start)).trans
    ((bind_map_left ..).trans (Hop.via_bind up ((𝒜 i).serve (fun x s => step (take 64 o) s x) .start) fun r => last i r.1 r.2).symm)

/-! ## Simulations in which the left run may be lost -/
theorem val_le_dead {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    {o : Q → Bool} (Rel : ℕ → σ → τ → Prop) (Dead : σ → Prop) (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (lost : ∀ a s, Dead s → fin a s = 0) (last : ∀ n a s t, Rel n s t → fin a s ≤ fin' a t)
    (step : ∀ n x s t F F', (o x).toNat ≤ n → Rel n s t → (∀ r s', Dead s' → F (r, s') = 0) →
      (∀ r s' t', Rel (n - (o x).toNat) s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ n s t, Law.Calls o p n → Rel n s t → val h fin p s ≤ val h' fin' p t := by
  have zero (p : Prog Q R α) : ∀ s, Dead s → val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  induction p with
  | ret a => intro n s t _ r; rw [val_ret, val_ret]; exact last n a s t r
  | draw q k ih => intro n s t c r; rw [val_draw, val_draw]; exact avg_le_avg fun b hb => ih b n s t (c b hb) r
  | ask x k ih =>
    intro n s t c r; rw [val_ask, val_ask]
    exact step n x s t _ _ c.1 r (fun y s' d => zero _ s' d) fun y s' t' r' => ih y _ s' t' (c.2 y) r'
end HelpedWhiteout
