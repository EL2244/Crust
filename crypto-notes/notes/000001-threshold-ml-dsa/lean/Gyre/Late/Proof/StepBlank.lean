import Gyre.Late.Proof.StepResolve
import Gyre.Engine.Proof.Natural
/-! # The shadow's state, with no honest points and no shares of keys -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem kind_eq (c : Plan Fq) : kind c = c.front.1 := by cases c <;> rfl
/-- The shape of the program reads neither the share of the key nor the tape. -/
theorem program_shape (G : Γ.Good) (n : ℕ) (s1 s1' : Vec 5 Fq) (τ τ' : ℕ → Fq) (task : Task p) (V : View p) :
    ((program Γ H E n s1 τ task).run V).1.map (fun _ => (⟨⟩ : PUnit)) = ((program Γ H E n s1' τ' task).run V).1.map (fun _ => ⟨⟩) ∧
    ((program Γ H E n s1 τ task).run V).2 = ((program Γ H E n s1' τ' task).run V).2 := by
  have h1 := programIn_map (forget Fq) G H E n s1 τ task
  have h2 := programIn_map (forget Fq) G H E n s1' τ' task
  have e : (⇑(forget Fq) ∘ s1) = ⇑(forget Fq) ∘ s1' ∧ (⇑(forget Fq) ∘ τ) = ⇑(forget Fq) ∘ τ' := ⟨rfl, rfl⟩
  rw [e.1, e.2, h2] at h1
  have r1 := congrArg (fun c : Plan PUnit => c.run V) h1
  simp only [Plan.run_map] at r1
  rw [program_eq, program_eq]
  exact ⟨(Prod.ext_iff.1 r1).1.symm, (Prod.ext_iff.1 r1).2.symm⟩
theorem front_of_shape {c c' : Plan Fq} (h : c.map (fun _ => (⟨⟩ : PUnit)) = c'.map (fun _ => ⟨⟩)) :
    c.front.1 = c'.front.1 ∧ c.front.2.1.length = c'.front.2.1.length ∧ c.front.2.2 = c'.front.2.2 := by
  have := congrArg Plan.front h
  simp only [Plan.front_map, Prod.mk.injEq] at this
  exact ⟨this.1, by simpa using congrArg List.length this.2.1, this.2.2⟩

@[simp] theorem blank_procs_s (s : State κ) : s.blank.procs = s.procs.map Proc.blank := rfl
@[simp] theorem blank_log_s (s : State κ) : s.blank.log = s.log := rfl
@[simp] theorem blank_first (s : State κ) : s.blank.first = s.first := rfl
@[simp] theorem blank_disclosed (s : State κ) : s.blank.disclosed = s.disclosed := rfl
@[simp] theorem blank_getElem (s : State κ) (n : ℕ) : s.blank.procs[n]? = (s.procs[n]?).map Proc.blank := by simp
@[simp] theorem Proc.blank_toFace (x : Proc κ) : x.blank.toFace = x.toFace := rfl
@[simp] theorem Proc.blank_blank_s (x : Proc κ) : x.blank.blank = x.blank := by
  simp only [Proc.blank]; congr 1; funext i; split <;> simp_all
@[simp] theorem State.blank_blank (s : State κ) : s.blank.blank = s.blank := by
  simp only [State.blank, List.map_map, Function.comp_def, Proc.blank_blank_s]
theorem stored_blank_s (s : State κ) (i : Party p) (a : κ.Digest) :
    s.blank.stored i a = (s.stored i a).map fun k => { k with s1 := 0 } := by
  simp only [State.stored, State.blank, List.find?_map]; rfl
theorem key_blank_s (s : State κ) (x : Proc κ) : (s.blank.key x.blank).1 = (s.key x).1 ∧ (s.blank.key x.blank).2.1 = (s.key x).2.1 := by
  simp only [State.key, Proc.blank]
  cases x.job with
  | keygen c => exact ⟨rfl, rfl⟩
  | sign c a w B =>
    show ((s.blank.stored x.party a).elim 0 fun k => (k.rho, k.t, k.s1)).1 = ((s.stored x.party a).elim 0 fun k => (k.rho, k.t, k.s1)).1 ∧
      ((s.blank.stored x.party a).elim 0 fun k => (k.rho, k.t, k.s1)).2.1 = ((s.stored x.party a).elim 0 fun k => (k.rho, k.t, k.s1)).2.1
    rw [stored_blank_s]; cases s.stored x.party a <;> exact ⟨rfl, rfl⟩
/-- The place of the shadow of a process has the same shape. -/
theorem place_blank (G : Γ.Good) (s : State κ) (x : Proc κ) :
    (place Γ H E s.blank x.blank).1.map (fun _ => (⟨⟩ : PUnit)) = (place Γ H E s x).1.map (fun _ => ⟨⟩) ∧
    (place Γ H E s.blank x.blank).2 = (place Γ H E s x).2 := by
  unfold place
  cases hV : x.seen with
  | none => simp [Proc.blank, hV]
  | some V =>
    have hV' : x.blank.seen = some V := hV
    simp only [hV', Option.elim, node]
    have k := key_blank_s s x
    have hj : x.blank.job = x.job := rfl
    have hb : x.blank.batch = x.batch := rfl
    rw [hj, hb, k.1, k.2]
    exact program_shape G _ _ _ _ _ _ _
/-- Two programs of one shape have one constructor, and lists of one length. -/
theorem shape_cases {c c' : Plan Fq} (h : c.map (fun _ => (⟨⟩ : PUnit)) = c'.map (fun _ => ⟨⟩)) :
    (∀ v k, c = .sum v k → ∃ v' k', c' = .sum v' k' ∧ v'.length = v.length) ∧
    (∀ k, c = .coin k → ∃ k', c' = .coin k') ∧ (∀ k, c = .echo k → ∃ k', c' = .echo k') ∧
    (∀ v n k, c = .show v n k → ∃ v' k', c' = .show v' n k' ∧ v'.length = v.length) ∧
    (∀ v k, c = .tell v k → ∃ v' k', c' = .tell v' k' ∧ v'.length = v.length) ∧
    (∀ k, c = .ask k → ∃ k', c' = .ask k') ∧ (∀ k, c = .lock k → ∃ k', c' = .lock k') ∧
    (∀ rho t s1, c = .store rho t s1 → ∃ s1', c' = .store rho t s1') ∧ (c = .stop → c' = .stop) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> subst_vars <;> cases c' <;> simp_all [Plan.map]
theorem place_blank_kind (G : Γ.Good) (s : State κ) (x : Proc κ) :
    kind (place Γ H E s.blank x.blank).1 = kind (place Γ H E s x).1 ∧ (place Γ H E s.blank x.blank).2 = (place Γ H E s x).2 := by
  have h := place_blank (H := H) (E := E) G s x
  exact ⟨by rw [kind_eq, kind_eq]; exact (front_of_shape h.1).1, h.2⟩
/-- The face that a shadow shows. -/
theorem face_blank (G : Γ.Good) (s : State κ) (x : Proc κ) :
    (x.blank.toFace, kind (place Γ H E s.blank x.blank).1, (place Γ H E s.blank x.blank).2) =
      (x.toFace, kind (place Γ H E s x).1, (place Γ H E s x).2) := by
  rw [(place_blank_kind G s x).1, (place_blank_kind G s x).2]; rfl
end Gyre.Late
