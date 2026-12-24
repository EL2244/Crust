import RobustTables.Proof.Ahead.Plan
import MoulinTables.Proof.Wire.Locks.Both
import Common.Tools.Coupled

/-! # The operations on fixed cells -/
noncomputable section
namespace RobustTables.Ahead
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open scoped ENNReal

section General
variable {Z Q α β σ : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z)
theorem fixed_seq (q : Prog Z V α) (f : α → Prog Z V β) : fixed g (q >>= f) = (fixed g q).bind fun a => fixed g (f a) := by
  induction q with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind _ _ _).symm
  | ask x k ih => exact ih _
theorem fixed_pure (a : α) : fixed g (pure a : Prog Z V α) = .pure a := rfl
theorem fixed_call (z : Z) : fixed g (call z) = .pure (g z) := rfl
theorem fixed_sample (l : PMF α) : fixed g (sample l : Prog Z V α) = l := PMF.bind_pure l
theorem fixed_map (f : α → β) (q : Prog Z V α) : fixed g (f <$> q) = (fixed g q).map f := fixed_seq g q _
theorem fixed_each {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} (h : ∀ i, fixed g (f i) = .pure (v i)) : fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each, fixed_seq, h 0, PMF.pure_bind, fixed_seq, ih fun i => h i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem fixed_every {O : Type} [Fintype O] {f : O → Prog Z V α} {v : O → α} (h : ∀ o, fixed g (f o) = .pure (v o)) : fixed g (every f) = .pure v := by
  rw [every, fixed_map, fixed_each g fun i => h _, PMF.pure_map]
  exact congrArg PMF.pure (funext fun o => by simp)
theorem fixed_via (e : (x : Q) → Prog Z V (R x)) (q : Prog Q R α) :
    fixed g (q.via e) = (lawWith (fun x (_ : Unit) => (fixed g (e x)).map (·, ())) q ()).map Prod.fst := by
  induction q with
  | ret a => exact (PMF.pure_map Prod.fst (a, ())).symm
  | draw l k ih => simp only [Prog.via, fixed, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    refine (fixed_seq g (e x) _).trans ?_
    simp only [lawWith, PMF.map_bind, PMF.bind_map, ih, comp_def]
end General

variable {p : Profile} {X : Firm p} (ν : Shares → PMF Pair) (C : Finset p.Party) (g : Values X)
def tableAt (z : X.Early) : z.Val := cast z (g (kindOf z, .table z))
def homeAt (z : X.Early) : z.Val := cast z (g (kindOf z, homeOf z))
def secretAt (c : Secret p) : (c.kind X).Val := g (c.kind X, c.spot X)
def keysAt (a : Name) : X.Keys := fun o => g (.key, .key a o)
def knownAt (a : Name) : X.Keys := fun o => if o.Known C then g (.key, .key a o) else 0
/-- A guess of the log is true. -/
def Bad (S : Side X) : Prop := ∃ γ ∈ S.log, secretAt g γ.1 = γ.2
theorem fixed_cell (k : Kind X) (i : Spot X) : fixed g (cell k i) = .pure (g (k, i)) := rfl
theorem fixed_table (z : X.Early) : fixed g (table z) = .pure (tableAt g z) := rfl
theorem fixed_home (z : X.Early) : fixed g (home z) = .pure (homeAt g z) := rfl
theorem fixed_secret (c : Secret p) : fixed g (secret c) = .pure (secretAt g c) := rfl
theorem fixed_allKeys (a : Name) : fixed g (allKeys a) = .pure (keysAt g a) := fixed_every g fun _ => rfl
theorem fixed_knownKeys (a : Name) : fixed g (knownKeys C a) = .pure (knownAt C g a) :=
  fixed_every g fun o => by unfold knownAt; split_ifs <;> rfl
theorem fixed_anyTrue (l : List (Guess X)) : fixed g (anyTrue l) = .pure (∃ γ ∈ l, secretAt g γ.1 = γ.2) := by
  induction l with
  | nil => exact congrArg PMF.pure (by simp)
  | cons γ l ih =>
    rw [anyTrue, fixed_seq, fixed_map, fixed_secret, PMF.pure_map, PMF.pure_bind, fixed_seq, ih, PMF.pure_bind]
    exact congrArg PMF.pure (by simp)
/-- The hosts on fixed cells. -/
def tablesOn (x : Op X) (_ : Unit) : PMF (x.Val × Unit) := (fixed g (onTables ν C x)).map (·, ())
def cellsOn (one two : Bool) (x : Op X) (S : Side X) : PMF (x.Val × Side X) := fixed g (onCells ν C one two x S)
/-- The answer to a call, and the side after it. -/
def askAt (z : X.Early) (S : Side X) : z.Val × Side X := (place z).elim (tableAt g z, S) fun γ =>
  if S.Shut C γ.1 then (tableAt g z, { S with log := γ :: S.log }) else (if secretAt g γ.1 = γ.2 then homeAt g z else tableAt g z, S)
theorem cellsOn_ask (one two : Bool) (z : X.Early) (S : Side X) : cellsOn ν C g one two (.ask z) S = .pure (askAt C g z S) := by
  unfold cellsOn askAt; simp only [onCells]
  cases place z with
  | none => rfl
  | some γ =>
    simp only [Option.elim]
    split_ifs with a b
    · rfl
    · rw [fixed_seq, fixed_secret, PMF.pure_bind, if_pos b]; rfl
    · rw [fixed_seq, fixed_secret, PMF.pure_bind, if_neg b]; rfl
theorem fixed_second (one two : Bool) (D : Ops X Prop) :
    fixed g (second ν C one two D) = (lawWith (cellsOn ν C g one two) D {}).map fun r => (r.1, Bad g r.2) := by
  rw [second, fixed_seq, fixed_serve, PMF.map]
  refine congrArg _ (funext fun r => ?_)
  rw [fixed_seq, fixed_anyTrue, PMF.pure_bind]; rfl
theorem fixed_first (D : Ops X Prop) : fixed g (D.via (onTables ν C)) = (lawWith (tablesOn ν C g) D ()).map Prod.fst := fixed_via g _ D
/-- A bound on all fixed cells holds for drawn cells. -/
theorem drawn_le {α β : Type} (q : Code X α) (q' : Code X β) (φ : α → ℝ≥0∞) (φ' : β → ℝ≥0∞) (h : ∀ g, mean (fixed g q) φ ≤ mean (fixed g q') φ') :
    mean (drawn ν q) φ ≤ mean (drawn ν q') φ' := averaged _ _ _ _ _ q q' φ φ' h

variable {τ : Type} (h : (x : Bytes) → τ → PMF (Out × τ)) (C' : Finset p.Party) (Q : ℕ)
/-- The value of a caller under a host of the operations, from the run of the adversary. -/
theorem mean_caller {α σ : Type} (k : (x : Op X) → σ → PMF (x.Val × σ)) (mode : Mode) (key : Key) (A : X.Player α) (test : X.Test α) (t : τ) (s : σ)
    (φ : Prop × σ → ℝ≥0∞) : mean (lawWith k (caller C C' Q h mode key A test t) s) φ =
      mean (lawWith (under k (Ahead.beside C C' Q h mode key)) A (({}, {}, {}, t), s)) fun r =>
        mean (lawWith h (test r.1 r.2.1.2.1.toCore r.2.1.2.2.1) r.2.1.2.2.2) fun y => φ (y.1, r.2.2) := by
  rw [caller, mean_lawWith_seq, mean_lawWith_serve]
  refine congrArg _ (funext fun r => ?_)
  rw [lawWith_map, lawWith_sample, mean_map, mean_map]
/-- Two modes on fixed cells, which a relation couples move by move. -/
theorem good_le {α : Type} {one two one' two' : Bool} {mode mode' : Mode} (key : Key) (A : X.Player α) (test : X.Test α) (t : τ)
    (Rel : Values X → St X τ × Side X → St X τ × Side X → Prop) (start : ∀ g, Rel g (({}, {}, {}, t), {}) (({}, {}, {}, t), {}))
    (same : ∀ g s s', Rel g s s' → s.1.2 = s'.1.2 ∧ s.2.log = s'.2.log)
    (step : ∀ g x s s', Rel g s s' → Coupled (fun r r' => r.1 = r'.1 ∧ Rel g r.2 r'.2) 1 0
      (under (cellsOn ν C g one two) (Ahead.beside C C' Q h mode key) x s) (under (cellsOn ν C g one' two') (Ahead.beside C C' Q h mode' key) x s')) :
    good ν C one two (caller C C' Q h mode key A test t) ≤ good ν C one' two' (caller C C' Q h mode' key A test t) := by
  refine drawn_le ν _ _ _ _ fun g => ?_
  rw [fixed_second, fixed_second, mean_map, mean_map, mean_caller, mean_caller]
  have := MoulinCores.Sim.run (Rel := Rel g) (step g) A (start g)
  refine (this _ _ (fun _ => mean_ind_le_one _ _) fun r r' e => ?_).trans_eq (by rw [one_mul, add_zero])
  obtain ⟨a, b⟩ := same g _ _ e.2
  simp only [Bad, ← e.1, ← a, ← b]; exact le_rfl

end RobustTables.Ahead
