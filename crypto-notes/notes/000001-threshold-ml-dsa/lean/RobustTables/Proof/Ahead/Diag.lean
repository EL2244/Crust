import RobustTables.Proof.Ahead.Rematch
import Common.Tools.Prog

/-! # Rules for the two readings, and code that reads alike on both sides -/
noncomputable section
namespace RobustTables.Ahead
open Common Function Classical
open MoulinCores.Wire.Locks (Reads)
variable {K I Q α β σ : Type} {Y : K → Type} {R : Q → Type} (μ : (k : K) → PMF (Y k))

/-- A call on a pair. -/
def twin (k : K) (a b : Option I) : Prog (Twin K I) (fun w => Y w.1) (Y k) := call (R := fun w : Twin K I => Y w.1) (k, a, b)
/-- Code that reads the same cells on both sides. -/
def diag (q : Prog (K × I) (fun c => Y c.1) α) : Prog (Twin K I) (fun w => Y w.1) α := q.via fun c : K × I => twin c.1 (some c.2) (some c.2)
theorem left_twin (k : K) (a b : Option I) : left μ (twin k a b) = side μ k a := bind_pure (side μ k a)
theorem right_twin (k : K) (a b : Option I) : right μ (twin k a b) = side μ k b := bind_pure (side μ k b)
theorem left_diag (q : Prog (K × I) (fun c => Y c.1) α) : left μ (diag q) = q := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask c k ih => exact congrArg (Prog.ask c) (funext ih)
theorem right_diag (q : Prog (K × I) (fun c => Y c.1) α) : right μ (diag q) = q := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask c k ih => exact congrArg (Prog.ask c) (funext ih)
theorem via_bind' {Q' : Type} {R' : Q' → Type} (e : (x : Q) → Prog Q' R' (R x)) (q : Prog Q R α) (f : α → Prog Q R β) :
    (q >>= f).via e = q.via e >>= fun a => (f a).via e := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask c k ih => exact (congrArg (e c).bind (funext ih)).trans (bind_assoc (e c) _ _).symm
theorem via_serve' {Q' Q'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} (e : (x : Q') → Prog Q'' R'' (R' x)) (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (q : Prog Q R α) (s : σ) : (q.serve h s).via e = q.serve (fun x s => (h x s).via e) s := by
  induction q generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask c k ih => exact (via_bind' e (h c s) _).trans (congrArg ((h c s).via e).bind (funext fun r => ih r.1 r.2))
theorem left_seq (q : Prog (Twin K I) (fun w => Y w.1) α) (f : α → Prog (Twin K I) (fun w => Y w.1) β) :
    left μ (q >>= f) = left μ q >>= fun a => left μ (f a) := via_bind' _ q f
theorem right_seq (q : Prog (Twin K I) (fun w => Y w.1) α) (f : α → Prog (Twin K I) (fun w => Y w.1) β) :
    right μ (q >>= f) = right μ q >>= fun a => right μ (f a) := via_bind' _ q f
theorem left_map (f : α → β) (q : Prog (Twin K I) (fun w => Y w.1) α) : left μ (f <$> q) = f <$> left μ q := via_bind' _ q _
theorem right_map (f : α → β) (q : Prog (Twin K I) (fun w => Y w.1) α) : right μ (f <$> q) = f <$> right μ q := via_bind' _ q _
theorem left_serve (h : (x : Q) → σ → Prog (Twin K I) (fun w => Y w.1) (R x × σ)) (q : Prog Q R α) (s : σ) :
    left μ (q.serve h s) = q.serve (fun x s => left μ (h x s)) s := via_serve' _ h q s
theorem right_serve (h : (x : Q) → σ → Prog (Twin K I) (fun w => Y w.1) (R x × σ)) (q : Prog Q R α) (s : σ) :
    right μ (q.serve h s) = q.serve (fun x s => right μ (h x s)) s := via_serve' _ h q s

variable {P : K → Prop} {g : (c : K × I) → Y c.1}
/-- Code that reads the cells `D` alike on both sides keeps a property of the set of pairs. -/
theorem Walk.diag {D : K × I → Prop} {J : Set (Twin K I) → Prop}
    (hJ : ∀ c S, D c → J S → Fits S (c.1, some c.2, some c.2) ∧ J (insert (c.1, some c.2, some c.2) S))
    {q : Prog (K × I) (fun c => Y c.1) α} (h : Reads D q) {S} (i : J S) : Walk P g (diag q) S fun _ S => J S := by
  induction q generalizing S with
  | ret a => exact i
  | draw l k ih => exact fun b _ => ih b (h b) i
  | ask c k ih => exact ⟨(hJ c S h.1 i).1, fun _ => ⟨c.2, rfl, ih _ (h.2 _) (hJ c S h.1 i).2⟩, fun _ v => ih v (h.2 v) (hJ c S h.1 i).2⟩
theorem Walk.ends {q : Prog (Twin K I) (fun w => Y w.1) α} {S Post} {E : α → Prop} (h : Walk P g q S Post) (e : Ends E q) :
    Walk P g q S fun a S => Post a S ∧ E a := by
  induction q generalizing S with
  | ret a => exact ⟨h, e⟩
  | draw l k ih => exact fun b m => ih b (h b m) (e b m)
  | ask w k ih => exact ⟨h.1, fun x => (h.2.1 x).imp fun i y => ⟨y.1, ih _ y.2 (e _)⟩, fun x v => ih v (h.2.2 x v) (e v)⟩
theorem Walk.map {q : Prog (Twin K I) (fun w => Y w.1) α} {f : α → β} {S Post} (h : Walk P g q S fun a S => Post (f a) S) :
    Walk P g (f <$> q) S Post := Walk.bind h
theorem Ends.via {Q' : Type} {R' : Q' → Type} {E : α → Prop} {q : Prog Q R α} (h : Ends E q) (e : (x : Q) → Prog Q' R' (R x)) : Ends E (q.via e) := by
  induction q with
  | ret a => exact h
  | draw l k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact Ends.bind (q := e x) (Ends.all _) fun v _ => ih v (h v)
theorem Ends.serve {Q' : Type} {R' : Q' → Type} {E : α → Prop} {q : Prog Q R α} (h : Ends E q) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Ends (fun r => E r.1) (q.serve k s) := by
  induction q generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b m => ih b (h b m) s
  | ask x f ih => exact Ends.bind (q := k x s) (Ends.all _) fun r _ => ih r.1 (h r.1) r.2
theorem Ends.and {E E' : α → Prop} {q : Prog Q R α} (h : Ends E q) (h' : Ends E' q) : Ends (fun a => E a ∧ E' a) q := by
  induction q with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b m => ih b (h b m) (h' b m)
  | ask x k ih => exact fun v => ih v (h v) (h' v)

end RobustTables.Ahead
