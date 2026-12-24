import Model.Skel.Conc
namespace Skel
open Dist Prog

variable {Q Q₁ Q₂ A : Type}

/-- Two independent systems side by side; each query goes to one of them. -/
@[reducible] def par (S₁ : Sys Q₁ A) (S₂ : Sys Q₂ A) : Sys (Q₁ ⊕ Q₂) A where
  σ := S₁.σ × S₂.σ
  init := S₁.init.bind (fun s => S₂.init.map (fun t => (s, t)))
  step := fun s q => match q with
    | .inl q => (S₁.step s.1 q).map (fun r => (r.1, (r.2, s.2)))
    | .inr q => (S₂.step s.2 q).map (fun r => (r.1, (s.1, r.2)))

@[reducible] def relabel (e : Q₁ → Q₂) (S : Sys Q₂ A) : Sys Q₁ A where
  σ := S.σ
  init := S.init
  step := fun s q => S.step s (e q)

/-- The system that aborts on every query (an address beyond the cap). -/
@[reducible] def abortSys (Q A : Type) : Sys Q A where
  σ := Unit
  init := Dist.pure ()
  step := fun _ _ => Dist.zero

def leftH : Hist (Q₁ ⊕ Q₂) A → Hist Q₁ A
  | [] => []
  | (.inl q, a) :: h => (q, a) :: leftH h
  | (.inr _, _) :: h => leftH h

def rightH : Hist (Q₁ ⊕ Q₂) A → Hist Q₂ A
  | [] => []
  | (.inl _, _) :: h => rightH h
  | (.inr q, a) :: h => (q, a) :: rightH h

section
variable [DecidableEq A]

theorem E_post_par (S₁ : Sys Q₁ A) (S₂ : Sys Q₂ A) (h : Hist (Q₁ ⊕ Q₂) A)
    (G : S₁.σ × S₂.σ → Rat) :
    (post (par S₁ S₂) h).E G
      = (post S₁ (leftH h)).E (fun s => (post S₂ (rightH h)).E (fun t => G (s, t))) := by
  induction h generalizing G with
  | nil => simp [post, par, leftH, rightH]
  | cons x h ih =>
    obtain ⟨q, a⟩ := x
    rw [E_post_cons, ih]
    cases q with
    | inl q =>
      simp only [leftH, rightH, E_post_cons]
      apply E_congr; intro s
      have : ∀ t, ((par S₁ S₂).step (s, t) (.inl q)).E (fun r => if r.1 = a then G r.2 else 0)
          = (S₁.step s q).E (fun r => if r.1 = a then G (r.2, t) else 0) := fun t => by
        simp [par]
      simp only [this]
      rw [E_comm]
      apply E_congr; intro r
      split
      · rfl
      · exact E_zero _
    | inr q =>
      simp only [leftH, rightH, E_post_cons]
      apply E_congr; intro s
      apply E_congr; intro t
      simp

theorem beh_par (S₁ : Sys Q₁ A) (S₂ : Sys Q₂ A) (h : Hist (Q₁ ⊕ Q₂) A) :
    beh (par S₁ S₂) h = beh S₁ (leftH h) * beh S₂ (rightH h) := by
  unfold beh mass
  rw [E_post_par, E_const]; rfl

theorem post_relabel (e : Q₁ → Q₂) (S : Sys Q₂ A) (h : Hist Q₁ A) :
    post (relabel e S) h = post S (h.map (fun x => (e x.1, x.2))) := by
  induction h with
  | nil => rfl
  | cons x h ih => obtain ⟨q, a⟩ := x; simp only [post, List.map_cons, ih]

theorem beh_relabel (e : Q₁ → Q₂) (S : Sys Q₂ A) (h : Hist Q₁ A) :
    beh (relabel e S) h = beh S (h.map (fun x => (e x.1, x.2))) := by
  unfold beh; rw [post_relabel]

theorem Pot.par {b : Nat} {uA : List A} {P₁ S₁ : Sys Q₁ A} {P₂ S₂ : Sys Q₂ A} {R₁ R₂ : Rat}
    {V₁ V₂} (H₁ : Pot b uA (beh P₁) (beh S₁) R₁ V₁) (H₂ : Pot b uA (beh P₂) (beh S₂) R₂ V₂) :
    Pot b uA (beh (Skel.par P₁ P₂)) (beh (Skel.par S₁ S₂)) (R₁ * R₂)
      (fun n h => V₁ n (leftH h) * V₂ n (rightH h)) := by
  refine ⟨beh_nonneg _, beh_nonneg _, fun h h0 => ?_, fun n h => ?_, fun n h q => ?_,
    fun n h => ?_, fun n => ?_⟩
  · rw [beh_par] at h0 ⊢
    rcases Rat.mul_eq_zero.mp h0 with e | e
    · rw [H₁.ac _ e]; simp
    · rw [H₂.ac _ e]; simp
  · rw [beh_par, beh_par, atom_mul]
    exact mul_le_mul' (H₁.leaf n _) (H₂.leaf n _)
      (atom_nonneg b (H₁.pnn _) (H₁.snn _)) (atom_nonneg b (H₂.pnn _) (H₂.snn _))
  · cases q with
    | inl q =>
      simp only [leftH, rightH]
      rw [lsum_mul_right]
      exact mul_le_mul' (H₁.step n _ q) (H₂.mono n _)
        (lsum_nonneg (fun a _ => H₁.nonneg n _)) (H₂.nonneg n _)
    | inr q =>
      simp only [leftH, rightH]
      rw [lsum_mul_left]
      exact mul_le_mul' (H₁.mono n _) (H₂.step n _ q)
        (H₁.nonneg n _) (lsum_nonneg (fun a _ => H₂.nonneg n _))
  · exact mul_le_mul' (H₁.mono n _) (H₂.mono n _) (H₁.nonneg n _) (H₂.nonneg n _)
  · exact mul_le_mul' (H₁.root n) (H₂.root n) (H₁.nonneg n _) (H₂.nonneg n _)

theorem Pot.relabel {b : Nat} {uA : List A} {P S : Sys Q₂ A} {R : Rat} {V} (e : Q₁ → Q₂)
    (H : Pot b uA (beh P) (beh S) R V) :
    Pot b uA (beh (Skel.relabel e P)) (beh (Skel.relabel e S)) R
      (fun n h => V n (h.map (fun x => (e x.1, x.2)))) := by
  refine ⟨beh_nonneg _, beh_nonneg _, fun h h0 => ?_, fun n h => ?_, fun n h q => ?_,
    fun n h => H.mono n _, fun n => H.root n⟩
  · rw [beh_relabel e S] at h0; rw [beh_relabel e P]; exact H.ac _ h0
  · rw [beh_relabel e P, beh_relabel e S]; exact H.leaf n _
  · exact H.step n _ (e q)

theorem beh_abort (h : Hist Q A) : beh (abortSys Q A) h = ind h.isEmpty := by
  cases h with
  | nil => simp [beh, post, abortSys, mass]
  | cons x h =>
    obtain ⟨q, a⟩ := x
    unfold beh mass; rw [E_post_cons]
    simp [abortSys, E_zero]

theorem Pot.abort (b : Nat) (uA : List A) :
    Pot b uA (beh (abortSys Q A)) (beh (abortSys Q A)) 1 (fun _ h => ind h.isEmpty) := by
  refine ⟨beh_nonneg _, beh_nonneg _, fun _ h => h, fun n h => ?_, fun n h q => ?_,
    fun _ _ => Rat.le_refl, fun _ => Rat.le_refl⟩
  · rw [atom_self, beh_abort]; exact Rat.le_refl
  · simp only [List.isEmpty_cons, ind_false, lsum_zero]; exact ind_nonneg _

end
end Skel
