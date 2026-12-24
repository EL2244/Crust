import RobustTables.Proof.Batches.Leaves.Salted

/-! # A salt is drawn once for an index, so it may lie in a cell -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Function Classical
open MoulinCores (Blur coupled_maps)
open scoped ENNReal
namespace Drawing
variable {I S M A D Z α : Type} {V : Z → Type} [Fintype S] [Nonempty S] (ν : (z : Z) → PMF (V z))

/-- Code that reads no salt runs on the first table alone. -/
theorem lift_law (c : Prog Z V α) (T : Tab V) (U : Tab fun _ : I => S) :
    lawWith (ro (both ν)) (lift (V := fun _ : I => S) c) (join T U) = (lawWith (ro ν) c T).map fun r => (r.1, join r.2 U) := by
  induction c generalizing T with
  | ret a => exact (PMF.pure_map (fun r : α × Tab V => (r.1, join r.2 U)) (a, T)).symm
  | draw l k ih =>
    show l.bind (fun b => lawWith _ (lift (k b)) _) = _
    simp only [lawWith, PMF.map_bind, ih]
  | ask z k ih =>
    show (ro (both ν) (.inl z) (join T U)).bind (fun r => lawWith _ (lift (k r.1)) r.2) = _
    rw [lawWith, PMF.map_bind]
    rcases e : T z with _ | v
    · rw [ro_none (both ν) (show join T U (.inl z) = none from e), ro_none _ e, PMF.bind_map, PMF.bind_map]
      exact congrArg (ν z).bind (funext fun v => by rw [comp_apply, comp_apply, ← join_left]; exact ih v _)
    · rw [ro_some (both ν) (show join T U (.inl z) = some v from e), ro_some _ e, PMF.pure_bind, PMF.pure_bind]; exact ih v T

variable [Fintype D] [Nonempty D] (code : I → A → Prog Z V M)
/-- The host that draws its salts. -/
abbrev plain (late : Bool) := host (D := D) call code (fun _ => sample (unif S)) late
/-- The host that reads them from cells. -/
abbrev cells (late : Bool) := host (D := D) (fun z => lift (call z)) (fun i a => lift (code i a)) (fun i => own (V := fun _ : I => S) i) late
/-- The salt has not been drawn in this phase. -/
def Unread (late : Bool) (y : Phase A) : Prop := if late then y ≠ .taken else y = .fresh
/-- One law gives the step of both hosts. -/
def Joint (late : Bool) (x : Op I S M A ⊕ Z) (G : I → Phase A) (e : Store I S M D) (T : Tab V) (U : Tab fun _ : I => S) : Prop :=
  ∃ μ : PMF ((Two (Op.Val D) V x × Store I S M D × Tab V) × Tab fun _ : I => S), under (ro ν) (plain code late) x (e, T) = μ.map Prod.fst ∧
    under (ro (both ν)) (cells code late) x (e, join T U) = μ.map (fun r => (r.1.1, r.1.2.1, join r.1.2.2 r.2)) ∧
    ∀ r ∈ μ.support, ∀ i, Unread late (G i) → r.2 i = none
variable {late : Bool} {G : I → Phase A} {e : Store I S M D} {T : Tab V} {U : Tab fun _ : I => S}
theorem joint_lift {x : Op I S M A ⊕ Z} (h : cells code late x e = lift (plain code late x e)) (u : ∀ i, Unread late (G i) → U i = none) :
    Joint ν code late x G e T U := by
  refine ⟨(under (ro ν) (plain code late) x (e, T)).map (·, U), ?_, ?_, fun r hr => ?_⟩
  · rw [PMF.map_comp]; exact (PMF.map_id _).symm
  · simp only [under, h, lift_law, PMF.map_comp]; rfl
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact u
theorem form_laws (i : I) (a : A) (n : U i = none) : ∃ μ : PMF ((Unit × Store I S M D × Tab V) × Tab fun _ : I => S),
    (lawWith (ro ν) (e.form code (fun _ => sample (unif S)) i a) T).map (fun r => (r.1.1, r.1.2, r.2)) = μ.map Prod.fst ∧
    (lawWith (ro (both ν)) (e.form (fun i a => lift (code i a)) (fun i => own (V := fun _ : I => S) i) i a) (join T U)).map (fun r => (r.1.1, r.1.2, r.2)) =
      μ.map (fun r => (r.1.1, r.1.2.1, join r.1.2.2 r.2)) ∧ ∀ r ∈ μ.support, ∀ j, j ≠ i → r.2 j = U j := by
  refine ⟨(lawWith (ro ν) (code i a) T).bind fun r => (unif S).map fun s =>
    (((), { e with formed := update e.formed i (s, r.1) }, r.2), update U i (some s)), ?_, ?_, fun r hr j ne => ?_⟩
  · rw [Store.form, lawWith_seq, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [lawWith_sample_seq, PMF.map_bind, PMF.map_comp, PMF.map]
    exact congrArg _ (funext fun s => PMF.pure_map _ _)
  · rw [Store.form, lawWith_seq, lift_law, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [comp_apply, own, lawWith_call_seq, ro_none (both ν) (show join r.2 U (.inr i) = none from n), PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.map]
    refine congrArg (unif S).bind (funext fun s => ?_)
    rw [comp_apply, ← join_right]
    exact PMF.pure_map _ _
  · obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact update_of_ne ne _ _
theorem unread_update {i : I} {y : Phase A} (h : Unread late y → Unread late (G i)) (u : ∀ i, Unread late (G i) → U i = none) (j : I)
    (hj : Unread late (update G i y j)) : U j = none := by
  by_cases c : j = i
  · subst c; rw [update_self] at hj; exact u j (h hj)
  · rw [update_of_ne c] at hj; exact u j hj
theorem joint (x : Op I S M A ⊕ Z) (may : May x G) (u : ∀ i, Unread late (G i) → U i = none) : Joint ν code late x (next x G) e T U := by
  have formed {i : I} {y : Phase A} (h : ¬ Unread late y) {r : Tab fun _ : I => S} (k : ∀ j, j ≠ i → r j = U j) (j : I) (hj : Unread late (update G i y j)) :
      r j = none := by
    by_cases c : j = i
    · subst c; rw [update_self] at hj; exact (h hj).elim
    · rw [update_of_ne c] at hj; exact (k j c).trans (u j hj)
  rcases x with (z | ⟨i, a⟩ | i | ⟨i, a⟩ | i) | z
  · refine joint_lift ν code ?_ u
    show (e.set z).elim _ _ = lift ((e.set z).elim _ _)
    cases e.set z <;> rfl
  · cases late
    · obtain ⟨μ, h₁, h₂, h₃⟩ := form_laws ν code (e := e) (T := T) i a (u i may)
      exact ⟨μ, h₁, h₂, fun r hr => formed (y := .noted a) nofun (h₃ r hr)⟩
    · exact joint_lift ν code rfl (unread_update (fun _ => by rw [show G i = .fresh from may]; nofun) u)
  · obtain ⟨a, h⟩ := may
    refine joint_lift ν code (by cases late <;> rfl) (unread_update (fun w => ?_) u)
    rw [h] at w ⊢
    cases late
    · cases w
    · nofun
  · cases late
    · exact joint_lift ν code rfl (unread_update nofun u)
    · obtain ⟨μ, h₁, h₂, h₃⟩ := form_laws ν code (e := e) (T := T) i a (u i (by rw [show G i = .rooted a from may]; nofun))
      exact ⟨μ, h₁, h₂, fun r hr => formed (y := .taken) (fun w => w rfl) (h₃ r hr)⟩
  · exact joint_lift ν code rfl u
  · exact joint_lift ν code rfl u
/-- The stores agree, the tables agree on the further oracles, and the salts that were not drawn have empty cells. -/
def Link (late : Bool) (G : I → Phase A) (s : Store I S M D × Tab V) (t : Store I S M D × Tab (Two V fun _ : I => S)) : Prop :=
  ∃ U, t = (s.1, join s.2 U) ∧ ∀ i, Unread late (G i) → U i = none
theorem mean_serve {Z' : Type} {V' : Z' → Type} (ν' : (z : Z') → PMF (V' z)) (k : (x : Op I S M A ⊕ Z) → Store I S M D → Prog Z' V' (Two (Op.Val D) V x × Store I S M D))
    (q : Caller I S M A D V Prop) (e : Store I S M D) : mean (lazy ν' (q.serve k e) fun _ => none) (fun r => ind r.1) =
      mean (lawWith (under (ro ν') k) q (e, fun _ => none)) fun r => ind r.1 := by
  rw [Blur.lazy_ro, mean_map, mean_lawWith_serve]
end Drawing

open Drawing in
theorem fresh : Fresh := by
  intro I S M A D Z V _ _ _ _ _ ν code e q _ _ _ o
  have start (late : Bool) : Link late (fun _ : I => (.fresh : Phase A)) (e, (fun _ => none : Tab V)) (e, fun _ => none) :=
    ⟨fun _ => none, congrArg _ (funext fun | .inl _ | .inr _ => rfl), fun _ _ => rfl⟩
  rw [win, win, onCells, onCells, mean_serve, mean_serve, mean_serve, mean_serve]
  constructor
  · simpa only [or_false] using Orderly.run (h := under (ro ν) (plain code false)) (h' := under (ro (both ν)) (cells code false)) (Rel := Link false)
      (Bad := fun _ => False) (fun x G s t may ⟨U, h, u⟩ => by
        obtain ⟨μ, h₁, h₂, h₃⟩ := joint ν code (e := s.1) (T := s.2) x may u
        rw [h, h₁, h₂]
        exact coupled_maps μ fun r hr => .inr ⟨rfl, r.2, rfl, h₃ r hr⟩) (fun _ _ b => b.elim) o (start false)
  · simpa only [or_false] using Orderly.run (h := under (ro (both ν)) (cells code true)) (h' := under (ro ν) (plain code true))
      (Rel := fun G t s => Link true G s t) (Bad := fun _ => False) (fun x G t s may ⟨U, h, u⟩ => by
        obtain ⟨μ, h₁, h₂, h₃⟩ := joint ν code (e := s.1) (T := s.2) x may u
        rw [h, h₁, h₂]
        exact coupled_maps μ fun r hr => .inr ⟨rfl, r.2, rfl, h₃ r hr⟩) (fun _ _ b => b.elim) o (start true)

end RobustTables.Batch.Leaves
