import RobustTables.Proof.Batches.Leaves.Plan
import RobustTables.Proof.Batches.Leaves.Runs

/-! # Leaves set late: the count of calls and the join of the steps -/
noncomputable section
namespace RobustTables.Batch
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Extra)
open Firm Common.Prog
open scoped ENNReal

namespace Leaves
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} (X : Rules F C C') (N : ℕ) (key : Key)
/-- The act is a call of the oracle for leaves. -/
def tries : Act F → Bool | .ask _ => true | _ => false
theorem calls_forM {Q α : Type} {A : Q → Type} {o : Q → Bool} {f : α → Prog Q A Unit} (h : ∀ a, (f a).Calls o 0) (l : List α) : (l.forM f).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons a l ih => exact zero_bind (h a) fun _ => ih
theorem calls_op {x : Act F} (h : tries x = false) : (op (Y := Y) x).Calls (inCode tries) 0 :=
  Calls.call_zero (o := inCode tries) (x := .inl x) h 0
theorem calls_moving (x : Y.firm.Move) (s : Home Y) : (moving (C := C) (C' := C') N key x s).Calls (inCode tries) x.Tries.toNat := by
  cases x
  case ask z => cases z <;> first | exact (Calls.call_one _).map | exact (calls_party ..).map
  case commit => exact Calls.ite (Calls.ite (calls_op rfl).map trivial) trivial
  case audit => exact Calls.ite (zero_bind (calls_party ..) fun _ => zero_bind (calls_op rfl) fun _ => trivial) trivial
  all_goals simp only [moving]; exact (calls_moved N false key _ s).mono (Nat.zero_le _)
theorem calls_feed {α : Type} (q : Code Y E.Call (Extra.Call.Ans E) α) (w : World E) : (q.serve (feed X) w).Calls (inCode tries) 0 := by
  refine Calls.serve (k := 0) (o := fun _ => false) (m := 0) ?_ (Calls.none q 0) w
  rintro (c | z) w
  exacts [Calls.sample _ _, (calls_own z _).map]
theorem calls_turning (υ) (x : Turn Y E) (s : Home Y × World E) :
    (turning X N key υ x s).Calls (inCode tries) (match x with | .move x => x.Tries | _ => false : Bool).toNat := by
  obtain ⟨s, w⟩ := s
  cases x
  case post j n z =>
    refine Calls.sample_bind fun r => ?_
    split
    · refine Calls.ite (Calls.map ?_) trivial
      exact zero_bind (calls_forM (fun _ => calls_op rfl) _) fun _ => zero_bind (calls_mapM (fun a => calls_op (x := .leaf (j, a)) rfl) _) fun _ =>
        zero_bind (calls_party ..) fun _ => trivial
    · trivial
  case collect j n =>
    simp only [turning]
    cases s.runs j n with
    | none => trivial
    | some y =>
      refine Calls.ite (Calls.sample_bind fun r => ?_) trivial
      split
      · exact zero_bind (calls_forM (fun _ => calls_op rfl) _) fun _ => trivial
      · trivial
  case move x => exact Calls.ite (calls_moving N key x s).map trivial
  all_goals simp only [turning]; exact (calls_feed X _ w).map
/-- The caller calls the oracle for leaves only where the adversary does. -/
theorem counted {P : KeyShown → Player Y E (Bytes × Sig)} {h h' h'' m b a} (hP : ∀ w, (P w).Calls h h' h'' m b a) : Law.Calls asks (caller X N P) h' := by
  refine Calls.law (Calls.of_le (o₂ := inCode tries) (by rintro ((_ | _ | _ | _ | _) | z) e <;> exact e) ?_)
  refine Calls.sample_bind fun w₀ => Calls.sample_bind fun key => Calls.sample_bind fun w => Calls.sample_bind fun υ =>
    bind_zero ((Calls.serve (k := 1) ?_ (hP w).2.1 _).mono (by omega)) fun r => calls_via (fun z => calls_hashed z 0) _ 0
  rintro (z | x) s
  · exact (calls_hashed ..).map
  · rw [one_mul]; have := calls_turning X N key υ x s; cases x <;> exact this

theorem plain_bind {Z α β : Type} {V : Z → Type} {q : Prog Z V α} {f : α → Prog Z V β} (h : NoDraw q) (h' : ∀ a, NoDraw (f a)) : NoDraw (q >>= f) := by
  induction q with
  | ret a => exact h' a
  | draw l k ih => exact h.elim
  | ask x k ih => exact fun v => ih v (h v)
theorem plain_each {Z β : Type} {V : Z → Type} {n : ℕ} {f : Fin n → Prog Z V β} (h : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact plain_bind (h 0) fun _ => plain_bind (ih fun i => h i.succ) fun _ => trivial
theorem plain_via {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} {q : Prog Z V α} {g : (z : Z) → Prog Z' V' (V z)} (h : NoDraw q) (h' : ∀ z, NoDraw (g z)) :
    NoDraw (q.via g) := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact h.elim
  | ask x k ih => exact plain_bind (h' x) fun v => ih v (h v)
/-- A Commit is formed with no draw. -/
theorem plain_code (i y) : NoDraw (code Y i y) := by
  refine plain_via (fun _ _ => plain_bind (q := each _ _) (plain_each fun l => ?_) fun _ => trivial) fun _ _ => trivial
  split_ifs
  exacts [fun _ => trivial, trivial]
instance (z : Inner Y) : Countable z.Val := by
  rcases z with (((_ | (⟨_ | _⟩ | ⟨_ | _ | _⟩ | _ | _)) | ((_ | _ | _ | ⟨_ | _ | _⟩) | _)) | ((_ | _ | _ | _ | _) | _)) | _ <;> infer_instance
theorem salts : (Fintype.card Salt : ℝ≥0∞)⁻¹ = .ofReal (bits 256) := by
  rw [MoulinCores.bits, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Real.rpow_neg (by norm_num), ENNReal.ofReal_inv_of_pos (by positivity)]
  norm_num
end Leaves
open Leaves

theorem lateLeaves_of (hides : Hides) (early : EarlySplit) (late : LateSplit) (order : Ordered) : LateLeaves := by
  intro p F Y C C' E X N ν P h h' h'' m b a ε J hP
  have e := hides _ _ _ _ _ _ _ (Inner.law ν) (code Y) (empty p) (caller X N P) plain_code rfl rfl (order p F Y C C' E X N ν P ε J) h' (counted X N hP)
  have pos : 0 ≤ bits 256 := (Real.rpow_pos_of_pos two_pos _).le
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← salts]
  exact (early p F Y C C' E X N ν P ε J).trans (e.trans (add_le_add (late p F Y C C' E X N ν P ε J) le_rfl))

end RobustTables.Batch
