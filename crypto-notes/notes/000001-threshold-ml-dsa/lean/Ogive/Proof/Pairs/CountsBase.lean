import Ogive.Proof.Plan.PairsSteps
import Ogive.Proof.Shared.CallsPairs
/-! # Two pairs: counts of the calls that reach the books -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Finset Function Common Common.Hop Logic
open Ogive.Front (Shadow)
variable {slots : Bool} {Γ : Setting} {α : Type} (A : Mat) (s : Pair)
abbrev counted : (terms slots Γ A s).Call → Bool := fun x => x.isCounted || x.isTest
variable (slots Γ) in
/-- The count on code on names, after the way to the box. -/
def priced : Logic (Below slots Γ) where
  t p m P := (prog (counted A s)).T (p.via (route A s)) m P
  pure' h := gives (L := prog _) h
  bind' h k := by rw [Common.via_bind]; exact seq (L := prog _) h k
  map' h := by rw [Common.via_map]; exact onMap (L := prog _) h
  void' h := by
    show (prog _).T (Prog.via _ (const _ () <$> _)) _ _
    rw [Common.via_map]; exact onto (L := prog _) (T.any h) fun _ => trivial
  mono' h l k := (prog _).mono' h l k
variable (slots Γ) in
abbrev onSym : Logic (Code slots Γ) := (priced slots Γ A s).state (Shadow (.pairs slots) Γ)
theorem onForM {M : Type → Type 1} [Monad M] {L : Logic M} {ι : Type} {l : List ι} {x : ι → M Unit} {a : ℕ} (h : ∀ i, L.U (x i) a) :
    L.U (l.forM x) (l.length * a) := by
  induction l with
  | nil => exact ret
  | cons i l ih => exact T.le (next (h i) fun _ => ih) (by simp [Nat.succ_mul]; omega)
/-- The handles that are made for a list of names. -/
def width (l : List (Hd slots Γ)) : ℕ := (l.map fun h => h.before.length + 1).sum
theorem uses_use (l : List (Hd slots Γ)) : (prog (counted A s)).U (use A s l) (width l) :=
  T.le (onForM (a := 1) fun _ => onIte (fun _ => of_calls (Prog.Calls.call_one _)) fun _ => of_calls (Prog.Calls.call_one _))
    (by simp [width, List.length_flatMap])
def Op.cost : Op slots Γ → ℕ
  | .pub _ | .note _ => 1 | .make h | .get h | .once h => width [h] | .look b => width b.reads | .test t => width t.uses + 1 | _ => 0
theorem uses_route (x : Op slots Γ) : (prog (counted A s)).U (route A s x) x.cost := by
  cases x with
  | pub | note => exact of_calls (Prog.Calls.call_one _)
  | make h => exact uses_use ..
  | get h | once h | look h => exact next (b := 0) (uses_use ..) fun _ => of_calls (Prog.Calls.call_zero rfl _)
  | test h => exact next (uses_use ..) fun _ => of_calls (Prog.Calls.call_one _)
  | unlock => exact of_calls (Prog.Calls.call_zero rfl _)
  | _ => exact ret
variable {A s}
theorem uses_op (x : Op slots Γ) {m : ℕ} (h : x.cost ≤ m := by exact le_rfl) : (onSym slots Γ A s).U (op x) m := fun t => by
  refine last (L := priced slots Γ A s) (P' := fun _ => True) (x := Common.call x) ?_ fun _ => trivial
  show (prog _).T (Prog.via _ (Common.call x)) _ _
  rw [Common.via_call]; exact (uses_route A s x).le h
theorem uses_mark (e : Event slots Γ) : (onSym slots Γ A s).U (mark e) 0 := uses_op _
theorem uses_check (p : Prop) : (onSym slots Γ A s).U (check p) 0 := uses_op _
theorem uses_draw (p : PMF α) : (onSym slots Γ A s).U (StateT.lift (sample p : Below slots Γ _)) 0 := fun _ =>
  last (L := priced slots Γ A s) (P' := fun _ => True) (onSample (o := counted A s) p) fun _ => trivial
abbrev all : Ora slots Γ → Bool := fun _ => true
theorem one : Weighs (all (slots := slots) (Γ := Γ)) 1 := weighs_one _
theorem uses_run {p : Pairs.Code slots Γ α} {m : ℕ} {P : α → Prop} (h : (onCode all).T p m P) : (onSym slots Γ A s).T (run p) m P := by
  obtain ⟨h, k⟩ := h
  induction p generalizing m with
  | ret a => exact gives (L := onSym slots Γ A s) k
  | draw q f ih => exact fun t => ⟨fun b => (ih b (h b) (k b) t).1, fun b => (ih b (h b) (k b) t).2⟩
  | ask z f ih =>
    have l : (onSym slots Γ A s).U (look z) 1 := by
      rcases z with y | z
      exacts [uses_op _, next (b := 0) (uses_op _) fun _ => last (onModify _) fun _ => trivial]
    exact T.le (next l fun y => ih y (h.2 y) (k y)) (by have : 1 ≤ m := h.1; simp only [all, Bool.toNat_true]; omega)
theorem width_le (h : Hd slots Γ) : width [h] ≤ 8 := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _ | ⟨_, _ | _, _⟩⟩ | _ | _ | _ <;> simp [width, Hd.before, Hd.linked]
theorem width_sent (pid S p a K) : (Op.look (.sent pid S p a K) : Op slots Γ).cost ≤ 131 := by
  have := List.length_filter_le (fun t : Fin 64 => decide (t.val < K)) (List.finRange 64)
  simp only [Op.cost, width, Look.reads, List.map_cons, List.map_map, List.sum_cons, Hd.before, comp_def, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate_nat, List.length_finRange] at this ⊢
  omega
/-- The trace adds no call. -/
theorem calls_logged {B : Below slots Γ Bool} {m : ℕ} (h : Law.Calls (counted A s) (B.via (route A s)) m) :
    Law.Calls (counted A s) ((logged B).via (route A s)) m := by
  have key (p : Below slots Γ Bool) : ∀ ℓ m, Law.Calls (counted A s) (p.via (route A s)) m →
      Law.Calls (counted A s) ((p.serve (fun x (ℓ : Trace slots Γ) => (·, x :: ℓ) <$> Common.call x) ℓ).via (route A s)) m := by
    induction p using Prog.induction_do with
    | hp a => exact fun _ _ _ => trivial
    | hs β l k ih => exact fun ℓ m h b hb => ih b ℓ m (h b hb)
    | hc x k ih =>
      intro ℓ m h
      rw [serve_seq, serve_call, bind_map_left, Common.via_bind, Common.via_call]
      rw [Common.via_bind, Common.via_call] at h
      exact Law.calls_bind.2 ((Law.calls_bind.1 h).imp fun y n => ih y _ n)
  rw [logged, Common.via_map]
  exact calls_add (m := 0) (key B [] m h) fun _ => trivial
end Ogive.Pairs.Sym
