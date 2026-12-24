import Common.Tools.Law
import Common.Tools.OracleTable
import Common.OracleGames.Main
import MoulinCores.Proof.Wire.Locks.Tools

/-! # Two readings of one program on cells

Cells have a kind, which fixes the law of their value, and an index. A program on pairs of indices has a left and a right reading, in which a missing
index stands for a fresh draw. The two readings have one law if the pairs on each path match cells one to one. -/
noncomputable section
namespace RobustTables.Ahead
open Common Function Classical
open MoulinCores.Wire.Locks (Reads)
variable {K I α β : Type} {Y : K → Type}

/-- A kind with an index for each reading. -/
abbrev Twin (K I : Type) := K × Option I × Option I
/-- A read of a cell, or a fresh draw. -/
def side (μ : (k : K) → PMF (Y k)) (k : K) : Option I → Prog (K × I) (fun c => Y c.1) (Y k)
  | none => sample (μ k)
  | some i => call (R := fun c : K × I => Y c.1) (k, i)
def left (μ : (k : K) → PMF (Y k)) (q : Prog (Twin K I) (fun w => Y w.1) α) : Prog (K × I) (fun c => Y c.1) α := q.via fun w : Twin K I => side μ w.1 w.2.1
def right (μ : (k : K) → PMF (Y k)) (q : Prog (Twin K I) (fun w => Y w.1) α) : Prog (K × I) (fun c => Y c.1) α := q.via fun w : Twin K I => side μ w.1 w.2.2
/-- The pair names an earlier cell on the left if and only if it names the matching cell on the right. -/
def Fits (S : Set (Twin K I)) (w : Twin K I) : Prop :=
  ∀ w' ∈ S, w'.1 = w.1 → ((w.2.1 = w'.2.1 ∧ w.2.1 ≠ none) ↔ (w.2.2 = w'.2.2 ∧ w.2.2 ≠ none))
/-- All pairs fit on each path on which the cells of the kinds `P` have the values `g`. Such cells are read alike on both sides. -/
def Walk (P : K → Prop) (g : (c : K × I) → Y c.1) :
    Prog (Twin K I) (fun w => Y w.1) α → Set (Twin K I) → (α → Set (Twin K I) → Prop) → Prop
  | .ret a, S, Post => Post a S
  | .draw l k, S, Post => ∀ b ∈ l.support, Walk P g (k b) S Post
  | .ask w k, S, Post => Fits S w ∧ (P w.1 → ∃ i, w.2 = (some i, some i) ∧ Walk P g (k (g (w.1, i))) (insert w S) Post) ∧
      (¬ P w.1 → ∀ v, Walk P g (k v) (insert w S) Post)

/-- The two readings have one law. -/
def Rematch : Prop := ∀ (K I α : Type) (Y : K → Type) (μ : (k : K) → PMF (Y k)) (P : K → Prop) (q : Prog (Twin K I) (fun w => Y w.1) α),
  (∀ g, Walk P g q ∅ fun _ _ => True) →
  lazy (fun c : K × I => μ c.1) (left μ q) (fun _ => none) = lazy (fun c : K × I => μ c.1) (right μ q) fun _ => none
/-- An oracle may be computed from cells of its own, by code with no draw that gives the right law. -/
def Expand : Prop := ∀ (Z Z' α : Type) (V : Z → Type) (V' : Z' → Type) (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
  (e : (z : Z) → Prog Z' V' (V z)) (D : Z → Z' → Prop) (q : Prog Z V α), (∀ z z' c, D z c → D z' c → z = z') → (∀ z, Reads (D z) (e z)) →
  (∀ z, NoDraw (e z)) → (∀ z, lazy ν' (e z) (fun _ => none) = ν z) → lazy ν' (q.via e) (fun _ => none) = lazy ν q fun _ => none

section Rules
variable {P : K → Prop} {g : (c : K × I) → Y c.1}
theorem Walk.mono {q : Prog (Twin K I) (fun w => Y w.1) α} {S} {Post Post' : α → Set (Twin K I) → Prop} (h : Walk P g q S Post)
    (m : ∀ a S, Post a S → Post' a S) : Walk P g q S Post' := by
  induction q generalizing S with
  | ret a => exact m _ _ h
  | draw l k ih => exact fun b m => ih b (h b m)
  | ask w k ih => exact ⟨h.1, fun e => (h.2.1 e).imp fun i x => ⟨x.1, ih _ x.2⟩, fun e v => ih v (h.2.2 e v)⟩
theorem Walk.bind {q : Prog (Twin K I) (fun w => Y w.1) α} {f : α → Prog (Twin K I) (fun w => Y w.1) β} {S} {Post}
    (h : Walk P g q S fun a S => Walk P g (f a) S Post) : Walk P g (q >>= f) S Post := by
  induction q generalizing S with
  | ret a => exact h
  | draw l k ih => exact fun b m => ih b (h b m)
  | ask w k ih => exact ⟨h.1, fun e => (h.2.1 e).imp fun i x => ⟨x.1, ih _ x.2⟩, fun e v => ih v (h.2.2 e v)⟩
theorem Walk.serve {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → Prog (Twin K I) (fun w => Y w.1) (R x × σ)} {Inv : σ → Set (Twin K I) → Prop}
    (step : ∀ x s S, Inv s S → Walk P g (h x s) S fun r S => Inv r.2 S) (A : Prog Q R α) {s S} (i : Inv s S) :
    Walk P g (A.serve h s) S fun r S => Inv r.2 S := by
  induction A generalizing s S with
  | ret a => exact i
  | draw l k ih => exact fun b _ => ih b i
  | ask x k ih => exact Walk.bind (q := h x s) ((step x s S i).mono fun r S i => ih r.1 i)
end Rules

section Ends
variable {Q : Type} {R : Q → Type}
/-- Each result meets `P`, on any answers and on draws inside their supports. -/
def Ends (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw l k => ∀ b ∈ l.support, Ends P (k b)
  | .ask _ k => ∀ v, Ends P (k v)
theorem Ends.bind {P : α → Prop} {P' : β → Prop} {q : Prog Q R α} {f : α → Prog Q R β} (h : Ends P q) (h' : ∀ a, P a → Ends P' (f a)) :
    Ends P' (q >>= f) := by
  induction q with
  | ret a => exact h' a h
  | draw l k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact fun v => ih v (h v)
theorem Ends.mono {P P' : α → Prop} {q : Prog Q R α} (h : Ends P q) (m : ∀ a, P a → P' a) : Ends P' q := by
  induction q with
  | ret a => exact m a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun v => ih v (h v)
theorem Ends.all (q : Prog Q R α) : Ends (fun _ => True) q := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ih
theorem Ends.map {P : β → Prop} {q : Prog Q R α} {f : α → β} (h : Ends (fun a => P (f a)) q) : Ends P (f <$> q) := h.bind fun _ e => e
/-- Under any host the results lie where `Ends` says. -/
theorem Ends.law {σ : Type} {P : α → Prop} {q : Prog Q R α} (e : Ends P q) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) :
    ∀ r ∈ (lawWith h q s).support, P r.1 := by
  induction q generalizing s with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact e
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (e b hb) s r hr
  | ask x k ih => intro r hr; obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (e _) y.2 r hr
end Ends

end RobustTables.Ahead
