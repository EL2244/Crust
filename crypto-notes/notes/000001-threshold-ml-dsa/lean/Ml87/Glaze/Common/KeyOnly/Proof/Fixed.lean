import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
import Common.Laws
import Ml87.Glaze.Common.Tools.Encoding
import Ml87.Glaze.Common.Tools.Mean
-- A copy of `Common.KeyOnly.Proof.Fixed` at the constants of ML-DSA-87.
/-! # The games under one fixed function in place of the hash -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
open scoped ENNReal
variable {α β σ τ : Type}

section Fixed
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z)
theorem fixed_bind (p : Prog Z V α) (f : α → Prog Z V β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => simp only [bind_eq, Prog.bind, fixed, PMF.bind_bind] at *; simp only [ih]
  | ask x k ih => exact ih _
theorem fixed_pure (a : α) : fixed g (pure a : Prog Z V α) = .pure a := rfl
theorem fixed_map (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := by
  rw [map_eq_pure_bind, fixed_bind]; rfl
theorem fixed_call (x : Z) : fixed g (call x) = .pure (g x) := rfl
theorem fixed_sample (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
theorem fixed_via {Z' : Type} {V' : Z' → Type} (h : (z : Z') → Prog Z V (V' z)) (g' : (z : Z') → V' z)
    (e : ∀ z, fixed g (h z) = .pure (g' z)) (p : Prog Z' V' α) : fixed g (p.via h) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [Prog.via, fixed, ih]
  | ask x k ih => rw [Prog.via, ← bind_eq, fixed_bind, e, PMF.pure_bind, ih]; rfl
/-- A property of states that the host keeps holds at the end of each run. -/
theorem fixed_keeps {Q : Type} {R : Q → Type} (h : (x : Q) → σ → Prog Z V (R x × σ)) (J : σ → Prop)
    (hJ : ∀ x s, J s → ∀ r ∈ (fixed g (h x s)).support, J r.2) (p : Prog Q R α) (s : σ) (hs : J s) :
    ∀ r ∈ (fixed g (p.serve h s)).support, J r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [Prog.serve, fixed, PMF.mem_support_pure_iff] at hr; exact hr ▸ hs
  | draw p k ih =>
    intro r hr; rw [Prog.serve, fixed, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hr⟩ := hr; exact ih b s hs r hr
  | ask x k ih =>
    intro r hr; rw [Prog.serve, ← bind_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr; exact ih b.1 b.2 (hJ x s hs b hb) r hr
end Fixed

variable (g : Bytes → Out)
/-- The function `g` with the table written over it. -/
def laid (T : Table) (x : Bytes) : Out := (T x).getD (g x)
theorem fixed_read (T : Table) (x : Bytes) : fixed (V := fun _ => Out) g (read T x) = .pure (laid g T x) := by
  unfold read laid; cases T x <;> rfl
def muOf (f : Bytes → Out) (pk : PK) (msg : Bytes) : Bytes := take 64 (f (take 64 (f pk.encode) ++ msg))
/-- The verdict of the stock verifier under the function `f`. -/
def acc (f : Bytes → Out) (pk : PK) (msg : Bytes) (s : Sig) : Prop :=
  (size (centred s.z) < 524288 - 120 ∧ s.ct = take 64 (f (muOf f pk msg ++ w1Encode fun i => useHint (s.h i)
    ((pk.A.app s.z - scale (sampleInBall (f s.ct)) fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i)))) ∧ weight s.h ≤ 75
section Reads
variable {g} {h : Bytes → P Out} {f : Bytes → Out} (e : ∀ x, fixed (V := fun _ => Out) g (h x) = .pure (f x))
include e
theorem fixed_digest (pk : PK) (msg : Bytes) : fixed (V := fun _ => Out) g (digest h pk msg) = .pure (muOf f pk msg) := by
  simp only [digest, fixed_bind, e, PMF.pure_bind, fixed_pure, muOf]
theorem fixed_accepts (pk : PK) (msg : Bytes) (s : Sig) :
    fixed (V := fun _ => Out) g (accepts h 75 pk msg s) = .pure (acc f pk msg s) := by
  simp only [accepts, verify, recompute, fixed_bind, fixed_digest e, e, PMF.pure_bind, fixed_pure, acc]
end Reads
/-- The log and the table after a list of attempts. -/
def recorded (pk : PK) : Writes → List Bytes × Table → List Bytes × Table
  | [], s => s
  | e :: l, s => recorded pk l (e.1 :: s.1, put s.2 (muOf (laid g s.2) pk e.1) e.2)
theorem fixed_record (pk : PK) (l : Writes) (s) : fixed (V := fun _ => Out) g (record pk l s) = .pure (recorded g pk l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih => rw [record, fixed_bind, fixed_digest (fixed_read g s.2), PMF.pure_bind, ih]; rfl
theorem recorded_append (pk : PK) (l l' : Writes) (s) : recorded g pk (l ++ l') s = recorded g pk l' (recorded g pk l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih => exact ih _

/-! ## The adversary with its hash as an environment of the signer -/
variable (F : Signer)
abbrev Shown (x : F.Call) := F.Reply x × Writes
def inner (pk : PK) : (x : Bytes ⊕ F.Call) → List Bytes × Table →
    Prog F.Call (Shown F) (Two (fun _ => Out) F.Reply x × List Bytes × Table)
  | .inl x, s => .ret (laid g s.2 x, s)
  | .inr c, s => .ask c fun r => .ret (r.1, recorded g pk r.2 s)
/-- The win as the adversary's side computes it. -/
def wins (pk : PK) (a : Bytes × Sig) (s : List Bytes × Table) : Prop := acc (laid g s.2) pk a.1 a.2 ∧ a.1 ∉ s.1
def around (pk : PK) (A : Forger F) : Prog F.Call (Shown F) Prop :=
  (fun r => wins g pk r.1 r.2) <$> A.serve (inner g F pk) ([], fun _ => none)
/-- A host on the hash that keeps the log and the table beside the state of a host with no hash. -/
theorem fixed_serve (pk : PK) (H : (c : F.Call) → τ → PMF (Shown F c × τ))
    (h : (x : Bytes ⊕ F.Call) → σ → P (Two (fun _ => Out) F.Reply x × σ)) (e : τ → List Bytes × Table → σ)
    (J : τ → List Bytes × Table → Prop)
    (left : ∀ x t s, fixed (V := fun _ => Out) g (h (.inl x) (e t s)) = .pure (laid g s.2 x, e t s))
    (right : ∀ c t s, J t s → fixed (V := fun _ => Out) g (h (.inr c) (e t s)) =
      (H c t).map (fun r => (r.1.1, e r.2 (recorded g pk r.1.2 s))) ∧ ∀ r ∈ (H c t).support, J r.2 (recorded g pk r.1.2 s))
    (A : Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) α) (t : τ) (s) (hJ : J t s) :
    fixed (V := fun _ => Out) g (A.serve h (e t s)) =
      (lawWith H (A.serve (inner g F pk) s) t).map fun r => (r.1.1, e r.2 r.1.2) := by
  induction A generalizing t s with
  | ret a => simp only [Prog.serve, fixed, lawWith, PMF.pure_map]
  | draw p k ih => simp only [Prog.serve, fixed, lawWith, PMF.map_bind, ih _ t s hJ]
  | ask x k ih =>
    rcases x with x | c
    · rw [Prog.serve, ← bind_eq, fixed_bind, left, PMF.pure_bind, ih _ t s hJ]; rfl
    · rw [Prog.serve, ← bind_eq, fixed_bind, (right c t s hJ).1, PMF.bind_map]
      simp only [Prog.serve, inner, Prog.bind, lawWith, PMF.map_bind]
      exact bind_congr_support _ fun r hr => ih _ _ _ ((right c t s hJ).2 r hr)

/-- The run beside the simulator. -/
theorem fixed_sim (k : Public) (A : Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) α) :
    fixed (V := fun _ => Out) g (A.serve (simHost F k) (F.simStart, [], fun _ => none)) =
      (lawWith (fun x s => fixed (fun ct => g (List.ofFn ct)) (F.sim k x s))
        (A.serve (inner g F k.pk) ([], fun _ => none)) F.simStart).map fun r => (r.1.1, r.2, r.1.2) := by
  refine fixed_serve g F k.pk _ (simHost F k) (fun t s => (t, s)) (fun _ _ => True) (fun x t s => ?_)
    (fun c t s _ => ⟨?_, fun _ _ => trivial⟩) A _ _ trivial
  · rw [simHost, fixed_map, fixed_read, PMF.pure_map]
  · rw [simHost, fixed_bind, fixed_via g _ (fun ct => g (List.ofFn ct)) fun _ => rfl]
    simp only [fixed_bind, fixed_record, PMF.pure_bind, fixed_pure]; rfl
end Common.KeyOnly
