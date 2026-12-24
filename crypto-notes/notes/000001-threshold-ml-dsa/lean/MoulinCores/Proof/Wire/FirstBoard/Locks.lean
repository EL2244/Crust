import MoulinCores.Proof.Wire.FirstBoard.Locks.Until

/-! # Wraps and locks of the first kind -/
noncomputable section
namespace MoulinCores.Wire.First.Mid
open Common Common.KeyOnly MoulinCores.Wire.Locks MoulinCores.Wire.Guess Finset Function Classical
open scoped ENNReal
attribute [-instance] instDecidableEqSum
variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party} {ε : ℝ}
namespace Locks

variable (C) in
def Rel (s : Board R × Tab (V R)) (B : Board R) (L : Log R) (T : Tab (V R)) : Prop :=
  s.1.1 = B.1 ∧ s.1.2.2 = B.2.2 ∧ Core C (fun y => B.1.jobs (ans y)) s.1.2.1 B.2.1 s.2 T L
theorem step (x : Bytes ⊕ Post R) (s : Board R × Tab (V R)) (B : Board R) (L : Log R) (T : Tab (V R)) (h : Rel C s B L T) :
    Coupled (fun r r' => Hit (ν R) (guess C) ((x, B) :: L) r'.2 ∨ r.1 = r'.1.1 ∧ Rel C r.2 r'.1.2 ((x, B) :: L) r'.2) 1 0
      (under (ro (ν R)) (withAnswer panel C C' (source panel C C')) x s) (lawWith (ro (ν R)) (withAnswer panel C C' (target panel C C') x B) T) := by
  obtain ⟨A, S⟩ := s
  obtain ⟨h₁, h₂, r⟩ := h
  dsimp only at h₁ h₂ r
  replace r := r.more (x, B)
  rw [← PMF.map_id (lawWith _ _ T)]
  refine Coupled.map ?_
  dsimp only [id]
  rcases call_cases x with ⟨z, rfl⟩ | ⟨j, y, J, rfl⟩ | ⟨hz, ha⟩
  · rw [hash_step, hash_step, lawWith_map, lawWith_map, r.unset z]
    refine Coupled.map ?_
    rcases e : B.2.1.set z with _ | w
    · by_cases c : Sealed C (fun y => B.1.jobs (ans y)) B.2.1 T z
      · obtain ⟨J, a, b, -, d⟩ := c
        exact Coupled.of_forall _ fun t ht _ => .inl (hit_stays (hit_of ⟨B, List.mem_cons_self, e, fun J' k => by
          cases a.symm.trans k; exact b⟩ d) _ t ht)
      refine (reads_couple (A := (· = hashZ z)) (reads_call rfl) (by rintro _ rfl; exact r.hash z c)).mono
        (fun s t k => .inr ⟨k.1, h₁, h₂, r.grow (List.Subset.refl _) fun y => ?_⟩) le_rfl le_rfl
      by_cases n : y = hashZ z
      · refine .inr (.inr ⟨z, n, c, k.2.1 y n, or_iff_not_imp_right.2 fun m => ⟨B, List.mem_cons_self, e, fun J k => ?_⟩⟩)
        exact by_contra fun l => m ⟨J, k, l⟩
      · exact .inl (k.2.2 y n)
    · rw [Option.elim_none, read_drawn (r.set z w e).2]
      exact Coupled.pure (.inr ⟨rfl, h₁, h₂, r⟩)
  · by_cases ok : B.1.Allows panel C B.2.1.who (.send j (ans y) J)
    swap
    · rw [withAnswer, withAnswer, side_no ok, side_no (by rwa [h₁, r.who])]; exact Coupled.pure (.inr ⟨rfl, h₁, h₂, r⟩)
    rw [answer_step ok, answer_step (by rwa [h₁, r.who]), lawWith_map, lawWith_map]
    refine Coupled.map ?_
    have jb (m) : (fun y' => (B.1.note (.send j (ans y) J) m).jobs (ans y')) = update (fun y => B.1.jobs (ans y)) y (some J) := funext fun y' => by
      rw [jobs_send]
      by_cases n : y' = y
      · subst n; rw [update_self, update_self]
      · rw [update_of_ne n, update_of_ne fun k => n (ans_inj k)]
    refine Coupled.mono (Rel := Good C (update (fun y => B.1.jobs (ans y)) y (some J)) ((.inr (.send j (ans y) J), B) :: L)) ?_
      (fun s t c => c.imp_right fun c => ⟨c.1, by rw [h₁, c.1], h₂, by rw [jb]; exact c.2⟩) le_rfl le_rfl
    rw [source, target, lawWith_seq, lawWith_seq]
    exact coupled_seq (keys_couple r ok.1 ok.2.2.2.1) fun s t c => after_keys c.2.2 (update_self ..) ok.1 ok.2.1 c.1 c.2.1
  · obtain ⟨α, q, f, Rc, K, n, hq, e₁, e₂, jb, hn⟩ := plain_step (panel := panel) (C := C) (C' := C') h₁ h₂ r.who r.plain x hz ha
    rw [e₁, e₂, lawWith_map, lawWith_map]
    refine Coupled.map ((reads_couple hq r.cells).mono (fun s t c => .inr ⟨by rw [c.1], by rw [c.1], by rw [c.1], ?_⟩) le_rfl le_rfl)
    have := r.plainly c.2.1 c.2.2
    simp only [jb, h₁, c.1]
    rcases hn t.1 with k | ⟨j, l, m, hl, k⟩ <;> rw [k]
    exacts [this, this.note_plain hl j m]

theorem until_step (F : Fine (R := R) panel C C' ε) : Within R ε (isHash R) (mid panel C C' 3 2) (mid panel C C' 3 3) := fun D n hD => by
  rw [mid_eq _ _ _ (by decide), mid_eq _ _ _ (by decide)]
  refine ((Blur.run (blur_answer panel C C' fun M j a v e J => blur_of_same (source_same panel C C' M j a v e J)) _ _)
    Prop D ind ind_le_one).trans ((hop (guess C) (Rel := Rel C) (Inv := Shown C) (fun x a s L T h _ => step x a s L T h)
      (blur_answer panel C C' (blur_target panel C C')) keeps (rare F) D hD ⟨rfl, rfl, ?_⟩ fun _ => ⟨by simp, fun _ _ _ _ _ h => by cases h⟩).trans
        (add_le_add_left ((Blur.run (blur_answer panel C C' fun M j a v e J => (blur_of_same (answer_same panel C C' M j a v e J (.inl rfl)
          (b := True) (by simp))).symm) _ _) Prop D ind ind_le_one) _))
  exact ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ h => (by cases h),
    fun _ _ => rfl, fun _ _ h => (by cases h), fun _ h => absurd rfl h⟩
end Locks

theorem locks (F : Fine (R := R) panel C C' ε) : Locks (R := R) panel C C' ε := ⟨Locks.until_step F, Locks.late_step⟩

end MoulinCores.Wire.First.Mid
