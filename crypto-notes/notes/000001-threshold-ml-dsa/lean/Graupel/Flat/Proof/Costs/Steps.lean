import Graupel.Flat.Proof.Costs.Base
import Graupel.Flat.Statement.Reductions.Steps
/-! # Flat Graupel: the calls in one step of a party, and the two layers that run the steps -/
noncomputable section
namespace Graupel.Flat.Count
open Classical Function Common Common.Threshold
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_then costs_add costs_le costs_ite costs_elim costs_each
  costs_serve costs_drawn costs_via)
variable {E : Evaluator} {Q' β : Type} {R : Q' → Type} {w : Q' → ℕ} {k : ℕ}

/-- A weight for each kind of act. -/
structure Rate where (ora hash commit reveal test body key value response : ℕ)
/-- Each act weighs at most its rate. -/
structure Rated (X : Acts R E) (w : Q' → ℕ) (r : Rate) : Prop where
  ora : ∀ z, Weighs w (X.oracle z) r.ora
  hash : ∀ x, Weighs w (X.hash x) r.hash
  commit : ∀ t s tid, Weighs w (X.commit t s tid) r.commit
  reveal : ∀ t tid L o, Weighs w (X.reveal t tid L o) r.reveal
  test : ∀ tid j c o, Weighs w (X.test tid j c o) r.test
  body : ∀ t L x, Weighs w (X.body t L x) r.body
  key : ∀ x c m W, Weighs w (X.key x c m W) r.key
  value : ∀ x c y o, Weighs w (X.value x c y o) r.value
  response : ∀ x y m, Weighs w (X.response x y m) r.response
/-- The weight k covers each of the seven steps. -/
def Rate.Covers (r : Rate) (k : ℕ) : Prop := r.hash + r.commit ≤ k ∧ r.reveal ≤ k ∧
  128 * r.test + 17 * r.ora + 10 * r.hash + 56 * r.body ≤ k ∧ 2 * r.ora + r.hash + 56 * r.key ≤ k ∧
  1792 * r.ora + 57 * r.hash + 56 * r.value ≤ k ∧ 617 * r.hash + 56 * r.response ≤ k
variable {X : Acts R E} {r : Rate} (h : Rated X w r)
include h
theorem Rated.shake (y) : Weighs w (X.shake y) r.ora := h.ora _
theorem Rated.toss (t tid L o) : Weighs w (X.toss t tid L o) (128 * r.test + r.ora) :=
  costs_add (costs_each fun _ => costs_ite (fun _ => h.test ..) trivial) fun _ => costs_ite (fun _ => costs_map (h.ora _)) trivial
theorem Rated.tell (p view a x) : Weighs w (X.tell p view a x) (r.hash + r.value) := costs_add (h.hash _) fun _ => h.value ..
theorem Rated.close (p rid I μ view a x) : Weighs w (X.close p rid I μ view a x) (11 * r.hash + r.response) :=
  costs_le (h.hash _) (fun _ => costs_add (costs_each fun _ => h.hash _) fun _ => costs_add (h.hash _) fun _ =>
    costs_add (h.hash _) fun _ => costs_map (h.response ..)) (by omega)
theorem Rated.names {n} (f : Fin n → (Seed × Streams) × E.Block) (l : n ≤ 8) :
    Weighs w ((List.ofFn f).mapM fun b => X.hash (.block b.2)) (8 * r.hash) :=
  (mapM fun _ => h.hash _).mono (Nat.mul_le_mul_right _ (by simpa using l))
theorem Rated.step (c : r.Covers k) (s : State E) (run x) : Weighs w (step X s run x) k := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c
  unfold Flat.step; dsimp only
  repeat' first
    | exact pure
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | (with_reducible apply costs_drawn; intro _)
    | (with_reducible first | apply next | apply costs_then
       · first
         | exact h.hash _ | exact h.commit .. | exact h.reveal .. | exact h.toss .. | exact digest h.shake ..
         | exact few (Fin.isLt _) fun _ => costs_add (h.ora _) fun _ => costs_map (h.ora _)
         | exact h.names _ (Fin.isLt _)
         | exact forEach fun _ _ => costs_map (h.body ..)
         | exact forEach fun _ _ => h.key ..
         | exact forEach fun _ _ => pick h.shake ..
         | exact forEach fun _ _ => h.tell ..
         | exact forEach fun _ _ => h.close ..
       · omega
       try intro _)
    | split
omit h

variable (F : Primitives E) (T N : ℕ) (C : Finset Party) {Z σ : Type} {V : Z → Type} {u : Z → ℕ} {d : ℕ}
theorem hosting {ora : (z : Oracle) → Prog Z V z.Ans}
    {go : Log (scheme F T N) → ℕ → State E → Input → σ → Prog Z V ((Output × State E) × σ)}
    (h : ∀ z, Weighs u (ora z) d) (h' : ∀ l n s x t, Weighs u (go l n s x t) k) (x g) :
    Weighs u (Flat.hosting F T N ora go x g) (if x.isOracle then d else k) := by
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact costs_map (h z)
  · exact costs_ite (fun _ => costs_map (costs_elim trivial fun y => h' ..)) trivial
  · trivial
  · exact x.elim

/-! ## The layer toSteps -/
/-- The weight of a request. -/
def Rate.op (r : Rate) : Op E → ℕ
  | .ora _ => r.ora | .hash _ => r.hash | .coin .. => r.commit | .reveal .. => r.reveal | .test .. => r.test
  | .fix .. => r.body | .opens .. => r.key | .tell .. => r.value | .close .. => r.response
theorem asked (p n) : Rated (.asked F C p n) (sided (r.op (E := E)) 0) r := by
  constructor <;> intros <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem pays_toSteps (c : r.Covers k) : Pays (toSteps F T N C) r.op 0 (fun x => if x.isOracle then r.ora else k) 0 0 := by
  refine ⟨fun _ => costs_map fun _ _ => trivial, fun x s => ?_, fun _ _ => trivial⟩
  dsimp only [toSteps]
  refine hosting F T N (fun _ => ?_) (fun _ _ _ _ _ => ?_) x s
  exacts [costs_call _ le_rfl, costs_map ((asked F C ..).step c ..)]

/-! ## The reduction to the PRF -/
/-- Only a call of the PRF weighs. -/
def keyedRate : Call E → ℕ | .prf .. => 1 | _ => 0
theorem own (p : Secrets) : Rated (.own p) (keyedRate (E := E)) ⟨0, 0, 1, 0, 0, 129, 129, 129, 258⟩ := by
  have c (s u x) : Weighs (keyedRate (E := E)) (coins p s u x) 1 := costs_call _ le_rfl
  have d (S m x) : Weighs (keyedRate (E := E)) (pad p S m x) 128 :=
    costs_map (costs_each (n := 1) fun _ => costs_ite (fun _ => costs_call _ le_rfl) trivial)
  have o (z : Inner) : Weighs (keyedRate (E := E)) (call (Call.oracle (.inl (.inner z))) : Code E _) 0 := costs_call _ le_rfl
  exact ⟨fun _ => costs_call _ le_rfl, fun _ => costs_call _ le_rfl,
    fun _ _ _ => costs_add (m := 0) (c ..) fun _ => costs_map (costs_call _ le_rfl), fun _ _ _ _ => trivial,
    fun _ _ _ _ => costs_map (costs_call _ le_rfl), fun _ _ _ => costs_add (c ..) fun _ => costs_map (d ..),
    fun _ _ _ _ => costs_add (c ..) fun _ => costs_map (d ..), fun _ _ _ _ => costs_add (c ..) fun _ => costs_map (d ..),
    fun _ _ _ => costs_le (matrices (d := 0) o ..) (fun _ => costs_add (c ..) fun _ =>
      costs_add (c ..) fun _ => costs_add (d ..) fun _ => costs_add (m := 0) (d ..) fun _ => trivial) le_rfl⟩
theorem pays_toPrf : Pays (toPrf F T N C) (fun _ => 1) 0 (fun x => if x.isOracle then 0 else 14448) 0 0 := by
  have side (z : Oracle) : Weighs (sided (fun _ : PrfCall => 1) 0)
      (call (Sum.inr z) : Prog _ (Two PrfCall.Ans Oracle.Ans) _) 0 := costs_call _ le_rfl
  refine ⟨fun _ => costs_map (free_via side _), fun x s => ?_, fun _ _ => costs_map (free_via side _)⟩
  dsimp only [toPrf, playing]
  refine hosting F T N side (fun _ _ s _ _ => ?_) x s
  refine costs_map (costs_serve ?_ ((own s.secrets).step (by simp [Rate.Covers]) ..) _)
  rintro (z | x | ⟨j, x⟩) u
  exacts [costs_map (side z), trivial, costs_map (costs_ite (fun _ => trivial) (costs_call _ le_rfl))]
end Graupel.Flat.Count
