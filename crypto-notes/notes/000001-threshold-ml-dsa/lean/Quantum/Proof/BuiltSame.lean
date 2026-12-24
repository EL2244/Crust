import Quantum.Proof.BaseTop
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # Programs with one law under every host

Same is kept by bind, serve and aside. A host that may end the run is a host with a stopped state, and private oracles
move below a host. -/
noncomputable section
namespace Quantum
open Classical Function Common
variable {Q Q' G G' Z α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {RG' : G' → Type} {V : Z → Type}

namespace Same
theorem refl (p : Prog Q R α) : Same p p := fun _ _ _ => rfl
theorem of_eq {p p' : Prog Q R α} (e : p = p') : Same p p' := e ▸ refl p
theorem symm {p p' : Prog Q R α} (u : Same p p') : Same p' p := fun _ h s => (u _ h s).symm
theorem trans {p p' p'' : Prog Q R α} (u : Same p p') (v : Same p' p'') : Same p p'' := fun _ h s => (u _ h s).trans (v _ h s)
theorem bind {p p' : Prog Q R α} {f f' : α → Prog Q R β} (u : Same p p') (v : ∀ a, Same (f a) (f' a)) :
    Same (p.bind f) (p'.bind f') := fun _ h s => by
  rw [lawWith_bind, lawWith_bind, u _ h s]; exact congrArg _ (funext fun r => v r.1 _ h r.2)
theorem map {p p' : Prog Q R α} (u : Same p p') (f : α → β) : Same (f <$> p) (f <$> p') := u.bind fun _ => refl _
theorem draw (p : PMF γ) {k k' : γ → Prog Q R α} (u : ∀ b ∈ p.support, Same (k b) (k' b)) : Same (.draw p k) (.draw p k') :=
  fun _ h s => bind_congr_on fun b hb => u b hb _ h s
theorem ask (x : Q) {k k' : R x → Prog Q R α} (u : ∀ r, Same (k r) (k' r)) : Same (.ask x k) (.ask x k') :=
  fun _ h s => congrArg (h x s).bind (funext fun r => u r.1 _ h r.2)
theorem serve {p p' : Prog Q R α} (u : Same p p') (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Same (p.serve h s) (p'.serve h s) := fun _ g t => by rw [lawWith_serve, lawWith_serve, u]
theorem serve_host (p : Prog Q R α) {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} (u : ∀ x s, Same (h x s) (h' x s)) (s : σ) :
    Same (p.serve h s) (p.serve h' s) := by
  induction p generalizing s with
  | ret a => exact refl _
  | draw q k ih => exact draw q fun b _ => ih b s
  | ask x k ih => exact (u x s).bind fun r => ih r.1 r.2
theorem aside (ν : (z : Z) → PMF (V z)) {p p' : Prog (Q ⊕ Z) (Two R V) α} (u : Same p p') : Same (aside ν p) (aside ν p') :=
  (u.serve _ _).map _
/-- A draw whose value is not read may be dropped. -/
theorem drop (p : PMF γ) {k : γ → Prog Q R α} {c : Prog Q R α} (u : ∀ b ∈ p.support, Same (k b) c) : Same (.draw p k) c :=
  fun _ h s => (bind_congr_on fun b hb => u b hb _ h s).trans (PMF.bind_const ..)
theorem lazy_eq {p p' : Prog Z V α} (u : Same p p') (ν : (z : Z) → PMF (V z)) (T) : lazy ν p T = lazy ν p' T := by
  have e (p : Prog Z V α) (T) : lazyT ν p T = lawWith (fun z T => lazyT ν (call z) T) p T := by
    induction p generalizing T with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
    | ask z k ih => exact (lazyT_bind (call z) k T).trans (congrArg _ (funext fun r => ih r.1 r.2))
  rw [lazy_eq_map, lazy_eq_map, e, e, u]
theorem fixed_eq {p p' : Prog Z V α} (u : Same p p') (g : (z : Z) → V z) : fixed g p = fixed g p' := by
  rw [fixed_eq_lawWith, fixed_eq_lawWith, u]
end Same

/-- One host follows another through a map of states. -/
theorem serve_sim (abs : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (u : ∀ x s, Same ((fun r => (r.1, abs r.2)) <$> h x s) (h' x (abs s))) (p : Prog Q R α) (s : σ) :
    Same ((fun r => (r.1, abs r.2)) <$> p.serve h s) (p.serve h' (abs s)) := by
  induction p generalizing s with
  | ret a => exact .refl _
  | draw q k ih => exact .draw q fun b _ => ih b s
  | ask x k ih =>
    refine .trans (.of_eq (Law.bind_assoc (h x s) _ _)) (.trans (.bind (.refl _) fun r => ih r.1 r.2) ?_)
    exact .trans (.of_eq (Law.map_bind (fun r : R x × σ => (r.1, abs r.2)) (h x s) fun r => (k r.1).serve h' r.2).symm)
      ((u x s).bind fun _ => .refl _)
/-- A table that a host fills as it is read is a private oracle. abs reads the host's table as a partial function. -/
theorem same_aside {ν : (z : Z) → PMF (V z)} (abs : τ → (z : Z) → Option (V z))
    {t : (c : Q ⊕ Z) → τ → Prog Q R (Two R V c × τ)} (u : ∀ c T, Same ((fun r => (r.1, abs r.2)) <$> t c T) (keeps ν c (abs T)))
    {T : τ} (e : abs T = fun _ => none) (p : Prog (Q ⊕ Z) (Two R V) α) : Same (Prod.fst <$> p.serve t T) (aside ν p) := by
  have := (serve_sim abs u p T).map Prod.fst
  rw [Functor.map_map, e] at this; exact this

/-! ## Programs beside private oracles -/
/-- The program, with its calls read as calls of the first family. -/
def up (p : Prog Q R α) : Prog (Q ⊕ Z) (Two R V) α := Prod.fst <$> p.serve (fun x _ => .ask (.inl x) fun r => .ret (r, ())) ()
/-- The program, with its calls read as calls of the second family. -/
def side (p : Prog Z V α) : Prog (Q ⊕ Z) (Two R V) α := Prod.fst <$> p.serve (fun z _ => .ask (.inr z) fun r => .ret (r, ())) ()
@[simp] theorem up_ret (a : α) : (up (.ret a) : Prog (Q ⊕ Z) (Two R V) α) = .ret a := rfl
@[simp] theorem up_draw (p : PMF γ) (k : γ → Prog Q R α) :
    (up (.draw p k) : Prog (Q ⊕ Z) (Two R V) α) = .draw p fun b => up (k b) := rfl
@[simp] theorem up_ask (x : Q) (k : R x → Prog Q R α) :
    (up (.ask x k) : Prog (Q ⊕ Z) (Two R V) α) = .ask (.inl x) fun r => up (k r) := rfl
@[simp] theorem side_ret (a : α) : (side (.ret a) : Prog (Q ⊕ Z) (Two R V) α) = .ret a := rfl
@[simp] theorem side_draw (p : PMF γ) (k : γ → Prog Z V α) :
    (side (.draw p k) : Prog (Q ⊕ Z) (Two R V) α) = .draw p fun b => side (k b) := rfl
@[simp] theorem side_ask (z : Z) (k : V z → Prog Z V α) :
    (side (.ask z k) : Prog (Q ⊕ Z) (Two R V) α) = .ask (.inr z) fun r => side (k r) := rfl
theorem up_bind (p : Prog Q R α) (f : α → Prog Q R β) :
    (up (p.bind f) : Prog (Q ⊕ Z) (Two R V) β) = (up p).bind fun a => up (f a) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (R := Two R V) (.inl x)) (funext ih)
theorem up_map (f : α → β) (p : Prog Q R α) : (up (f <$> p) : Prog (Q ⊕ Z) (Two R V) β) = f <$> up p := up_bind p _
theorem plain_up {a : Q → Bool} {b : Z → Bool} {p : Prog Q R α} {k : ℕ} (u : Law.Plain a p k) :
    Law.Plain (Sum.elim a b) (up p : Prog (Q ⊕ Z) (Two R V) α) k := by
  induction p generalizing k with
  | ret y => trivial
  | draw q f ih => exact u.elim
  | ask x f ih => exact ⟨u.1, u.2.1, fun r => ih r (u.2.2 r)⟩
theorem plain_side {a : Q → Bool} {b : Z → Bool} {p : Prog Z V α} {k : ℕ} (u : Law.Plain b p k) :
    Law.Plain (Sum.elim a b) (side p : Prog (Q ⊕ Z) (Two R V) α) k := by
  induction p generalizing k with
  | ret y => trivial
  | draw q f ih => exact u.elim
  | ask x f ih => exact ⟨u.1, u.2.1, fun r => ih r (u.2.2 r)⟩
theorem serve_up (ν : (z : Z) → PMF (V z)) (p : Prog Q R α) (T) : (up p).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem aside_up (ν : (z : Z) → PMF (V z)) (p : Prog Q R α) : aside ν (up p) = p := by
  rw [aside, serve_up, Functor.map_map]; exact id_map p
theorem aside_up_bind (ν : (z : Z) → PMF (V z)) (p : Prog Q R α) (f : α → Prog (Q ⊕ Z) (Two R V) β) :
    aside ν ((up p).bind f) = p.bind fun a => aside ν (f a) := by
  rw [aside, Law.serve_bind, serve_up, Law.map_bind]; exact Law.bind_assoc ..
theorem aside_bind_up (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (f : α → Prog Q R β) :
    aside ν (p.bind fun a => up (f a)) = (aside ν p).bind f := by
  rw [aside, aside, Law.serve_bind, Law.map_bind]
  refine (Law.bind_assoc ..).trans (congrArg _ (funext fun r => ?_))
  rw [serve_up]; exact (Law.map_bind ..).trans (bind_ret _)
/-- The host h, which lets calls of the second family pass. -/
def beside (h : (x : G) → σ → Prog G' RG' (RG x × σ)) : (c : G ⊕ Z) → σ → Prog (G' ⊕ Z) (Two RG' V) (Two RG V c × σ)
  | .inl x, s => up (h x s)
  | .inr z, s => .ask (.inr z) fun v => .ret (v, s)
theorem serve_side (h : (x : G) → σ → Prog G' RG' (RG x × σ)) (p : Prog Z V α) (s : σ) :
    (side p : Prog (G ⊕ Z) (Two RG V) α).serve (beside h) s = (·, s) <$> side p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (R := Two RG' V) (.inr x)) (funext ih)
theorem keeps_serve (ν : (z : Z) → PMF (V z)) (h : (x : G) → σ → Prog G' RG' (RG x × σ)) (p : Prog (G ⊕ Z) (Two RG V) α)
    (T) (s : σ) : (fun r => (r.1.1, r.2)) <$> (p.serve (keeps ν) T).serve h s =
      Prod.fst <$> (p.serve (beside h) s).serve (keeps ν) T := by
  induction p generalizing T s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b T s)
  | ask c k ih =>
    cases c with
    | inl x =>
      refine .trans (Law.bind_assoc (h x s) _ _) (.trans (congrArg _ (funext fun r => ih r.1 T r.2)) (.symm ?_))
      change Prod.fst <$> ((up (h x s)).bind _).serve _ T = _
      rw [Law.serve_bind, serve_up, Law.map_bind]; exact Law.bind_assoc ..
    | inr z =>
      change _ <$> ((keeps (V := RG) ν (.inr z) T).bind fun r => (k r.1).serve (keeps ν) r.2).serve h s =
        Prod.fst <$> (keeps (V := RG') ν (.inr z) T).bind fun r => ((k r.1).serve (beside h) s).serve (keeps ν) r.2
      cases e : T z with
      | some v => simp only [keeps, e]; exact ih v T s
      | none => simp only [keeps, e]; exact congrArg (Prog.draw (ν z)) (funext fun v => ih v _ s)
/-- Private oracles move below a host. -/
theorem aside_serve (ν : (z : Z) → PMF (V z)) (h : (x : G) → σ → Prog G' RG' (RG x × σ)) (p : Prog (G ⊕ Z) (Two RG V) α)
    (s : σ) : (aside ν p).serve h s = aside ν (p.serve (beside h) s) := (serve_map ..).trans (keeps_serve ν h p _ s)

/-! ## Hosts that may end the run -/
/-- h answers a call, or ends the run with an output. If the program ends first, fin gives the output. -/
def handle (h : (x : Q) → σ → Prog Q' R' ((R x × σ) ⊕ β)) (fin : α → σ → Prog Q' R' β) : Prog Q R α → σ → Prog Q' R' β
  | .ret a, s => fin a s
  | .draw p k, s => .draw p fun b => handle h fin (k b) s
  | .ask x k, s => (h x s).bind fun | .inl r => handle h fin (k r.1) r.2 | .inr b => .ret b
/-- The same host with a stopped state, which keeps the output and answers by fixed values. -/
def stopping (d : (x : Q) → R x) (h : (x : Q) → σ → Prog Q' R' ((R x × σ) ⊕ β)) (x : Q) : σ ⊕ β → Prog Q' R' (R x × (σ ⊕ β))
  | .inl s => (fun | .inl r => (r.1, .inl r.2) | .inr b => (d x, .inr b)) <$> h x s
  | .inr b => .ret (d x, .inr b)
def stopped (fin : α → σ → Prog Q' R' β) (a : α) : σ ⊕ β → Prog Q' R' β | .inl s => fin a s | .inr b => .ret b
theorem same_stopped (d : (x : Q) → R x) (h : (x : Q) → σ → Prog Q' R' ((R x × σ) ⊕ β)) (fin : α → σ → Prog Q' R' β)
    (p : Prog Q R α) (b : β) : Same ((p.serve (stopping d h) (.inr b)).bind fun r => stopped fin r.1 r.2) (.ret b) := by
  induction p with
  | ret a => exact .refl _
  | draw q k ih => exact .drop q fun y _ => ih y
  | ask x k ih => exact ih (d x)
theorem same_handle (d : (x : Q) → R x) (h : (x : Q) → σ → Prog Q' R' ((R x × σ) ⊕ β)) (fin : α → σ → Prog Q' R' β)
    (p : Prog Q R α) (s : σ) : Same (handle h fin p s) ((p.serve (stopping d h) (.inl s)).bind fun r => stopped fin r.1 r.2) := by
  induction p generalizing s with
  | ret a => exact .refl _
  | draw q k ih => exact .draw q fun y _ => ih y s
  | ask x k ih =>
    refine .trans ?_ (.of_eq ((Law.bind_assoc _ _ _).trans (Law.map_bind _ (h x s) _)).symm)
    rw [handle]
    refine Same.bind (.refl (h x s)) fun y => ?_
    cases y with
    | inl r => exact ih r.1 r.2
    | inr b => exact (same_stopped d h fin (k (d x)) b).symm
end Quantum
