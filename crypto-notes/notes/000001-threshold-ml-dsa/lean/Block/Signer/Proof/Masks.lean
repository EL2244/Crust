import Block.Signer.Statement.Masks
import Moulin.IdealSigner.Proof.Masks
/-! # From the sampler of the wide masks to the exact Gaussian -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Function
open IdealSigner (Oracle Run sampled wide maskFactor one_le_maskFactor wide_le maskFactor_le)
open Shared.Gauss.Core (leaves_ite leaves_any' support_fixed)
open Common.Hop (leaves_bind fixed_map fixed_bind fixed_pure chance_nonneg)
open scoped ENNReal
variable (D : KeySet) (R : Rule) (C : Caps)

/-- The masks drawn so far. -/
def drawn (σ : State) : ℕ := 1280 * σ.runs.length + 21 * σ.runs.countP (·.2.done)
def Tidy (σ : State) : Prop := (σ.runs.map Prod.fst).Nodup ∧ σ.runs.length ≤ C.resharings + 1
theorem count_set {σ : State} (h : (σ.runs.map Prod.fst).Nodup) {n y} (e : σ.runs.lookup n = some y) (x : Run) :
    (σ.setRun n x).runs.countP (·.2.done) + y.done.toNat = σ.runs.countP (·.2.done) + x.done.toNat := by
  obtain ⟨l, p, k, b, g, c, f⟩ := σ
  simp only [State.setRun] at h e ⊢
  induction l with
  | nil => cases e
  | cons a l ih =>
    have h' := List.nodup_cons.1 h
    by_cases c : a.1 = n
    · have off : l.map (fun b => if b.1 = n then (n, x) else b) = l := by
        conv_rhs => rw [← List.map_id l]
        exact List.map_congr_left fun b hb => if_neg fun d : b.1 = n => h'.1 (c ▸ d ▸ List.mem_map_of_mem hb)
      obtain rfl : a.2 = y := by simpa [List.lookup, c] using e
      simp only [List.map_cons, if_pos c, off, List.countP_cons]
      cases a.2.done <;> cases x.done <;> simp
    · have : (n == a.1) = false := by simpa using Ne.symm c
      simp only [List.lookup, this] at e
      have := ih h'.2 e
      simp only [List.map_cons, if_neg c, List.countP_cons]; omega
theorem tidy_set {σ : State} (h : Tidy C σ) (n x) : Tidy C (σ.setRun n x) ∧ (σ.setRun n x).runs.length = σ.runs.length := by
  have : (σ.setRun n x).runs.map Prod.fst = σ.runs.map Prod.fst := by
    simp only [State.setRun, List.map_map]
    exact List.map_congr_left fun b _ => by simp only [comp]; split_ifs with e <;> simp [*]
  exact ⟨⟨this ▸ h.1, (List.length_map _).trans_le h.2⟩, List.length_map _⟩
attribute [local irreducible] pick digest in
theorem tidy (s) (x : Call) (σ) (h : Tidy C σ) : Leaves (fun y => Tidy C y.2 ∧ drawn σ ≤ drawn y.2) (answerSampled D R C s x σ) := by
  have same : Tidy C σ ∧ drawn σ ≤ drawn σ := ⟨h, le_rfl⟩
  rcases x with z | ⟨n, sid⟩ | n | n | _ | _ | _ | _ | _ | _ <;> simp only [answerSampled, answer]
  · exact fun _ => same
  · refine leaves_ite (fun c _ => ⟨⟨?_, ?_⟩, ?_⟩) fun _ => same
    · rw [List.map_append]
      refine List.Nodup.append h.1 (List.nodup_singleton _) (List.disjoint_singleton.2 fun m => ?_)
      obtain ⟨b, hb, e⟩ := List.mem_map.1 m
      simpa [show b.1 = n from e] using List.lookup_eq_none_iff.1 c.1 b hb
    · rw [List.length_append]; exact Nat.succ_le_succ c.2.1
    · simp only [drawn, List.length_append, List.countP_append]; omega
  · split
    · rename_i sid done e
      refine fun sd => ⟨(tidy_set C h ..).1, ?_⟩
      have := count_set h.1 e ⟨sid, some sd, done⟩
      simp only [drawn, (tidy_set C h ..).2] at this ⊢; omega
    · exact same
  · split
    · rename_i sid sd e
      refine fun _ _ => ⟨(tidy_set C h ..).1, ?_⟩
      have := count_set h.1 e ⟨sid, some sd, true⟩
      simp only [drawn, (tidy_set C h ..).2, Bool.toNat_false] at this ⊢; omega
    · exact same
  · split; exacts [fun _ _ => same, same]
  · exact leaves_ite (fun _ _ => same) fun _ => same
  · split; exacts [leaves_ite (fun _ _ _ => same) fun _ => same, same]
  · split
    · refine leaves_ite (fun _ => leaves_any' _ fun _ => ?_) fun _ => same
      exact leaves_any' _ fun _ => same
    · exact same
  · split <;> exact same
  · split
    · split_ifs <;> exact same
    · exact same
instance (z : Oracle) : Countable z.Answer := by cases z <;> infer_instance
theorem smooth_le (new) (A : Adversary) :
    (gameSampled D R C new).chance A ≤ maskFactor ^ (1301 * (C.resharings + 1)) * (game D R C new).chance A := by
  have c1 : 1 ≤ ENNReal.ofReal maskFactor := ENNReal.one_le_ofReal.2 one_le_maskFactor
  refine Hop.dom _ one_le_maskFactor _ (fun σ : Pair × State => drawn σ.2) (Tidy C ·.2) (fun _ => False)
    (fun g => support_fixed g fun _ => ⟨List.nodup_nil, Nat.zero_le _⟩) (fun g x σ h r hr => ?_) (fun g a σ _ => (if_neg id).mpr le_rfl)
    (fun g x ⟨s, σ⟩ n F h _ hF => ?_) A
  · have := support_fixed g (leaves_bind (P' := fun y : _ × Pair × State => Tidy C y.2.2 ∧ drawn σ.2 ≤ drawn y.2.2)
      (f := fun y : x.Reply × State => pure (y.1, σ.1, y.2)) (tidy D R C σ.1 x σ.2 h) fun _ h => ⟨h.1, h.2⟩) r hr
    refine ⟨this.1, id, fun _ => ⟨this.2, ?_⟩⟩
    have := this.1.2
    have := List.countP_le_length (p := fun b : ℕ × Run => b.2.done) (l := r.2.2.runs)
    unfold drawn; omega
  have gain {k : ℕ} (f : (Fin k → ℤ) → x.Reply × Pair × State) (e : ∀ v, drawn (f v).2.2 = drawn σ + k) :
      avg (sampled k) (fun v => F (f v)) ≤ .ofReal maskFactor ^ n * avg (wide k) fun v => F (f v) := by
    by_cases z : ∀ v, F (f v) = 0
    · simp only [z, Shared.Gauss.Core.avg_const]; exact zero_le
    push Not at z
    obtain ⟨v, hv⟩ := z
    obtain rfl : k = n := by have := (hF _ hv).2; have := e v; dsimp only at *; omega
    exact wide_le ..
  rcases x with z | ⟨m, sid⟩ | m | m | _ | _ | _ | _ | _ | _ <;> try exact le_mul_of_one_le_left' (one_le_pow₀ c1)
  · simp only [answer, answerSampled]
    split_ifs
    · simp only [fixed_map, fixed_bind, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_map, Shared.Gauss.Core.avg_bind', avg_pure]
      exact gain _ fun v => by simp only [drawn, List.length_append, List.countP_append]; simp; omega
    · exact le_mul_of_one_le_left' (one_le_pow₀ c1)
  · simp only [answer, answerSampled]
    rcases e : σ.runs.lookup m with _ | ⟨sid, _ | sd, _ | _⟩ <;> try exact le_mul_of_one_le_left' (one_le_pow₀ c1)
    change avg (fixed g (sample (sampled 21) >>= fun v => pure (_, _))) F ≤ _ * avg (fixed g (sample (wide 21) >>= fun v => pure (_, _))) F
    simp only [fixed_bind, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure]
    refine gain _ fun v => ?_
    have := count_set h.1 e ⟨sid, some sd, true⟩
    simp only [drawn, (tidy_set C h ..).2, Bool.toNat_false, Bool.toNat_true] at this ⊢; omega
theorem late_le (new) (A : Adversary) :
    (lateSampled D R C new).chance A ≤ maskFactor ^ (1301 * (C.resharings + 1)) * (lateGame D R C new).chance A := by
  have c1 : 1 ≤ ENNReal.ofReal maskFactor := ENNReal.one_le_ofReal.2 one_le_maskFactor
  refine Hop.dom _ one_le_maskFactor _ (fun σ : Pair × State × Book => drawn σ.2.1) (Tidy C ·.2.1) (fun _ => False)
    (fun g => support_fixed g fun _ => ⟨List.nodup_nil, Nat.zero_le _⟩) (fun g x σ h r hr => ?_) (fun g a σ _ => (if_neg id).mpr le_rfl)
    (fun g x ⟨s, σ, B⟩ n F h _ hF => ?_) A
  · have := support_fixed g (leaves_bind (P' := fun y : _ × Pair × State × Book => Tidy C y.2.2.1 ∧ drawn σ.2.1 ≤ drawn y.2.2.1)
      (f := fun y : x.Reply × State => pure (y.1, σ.1, y.2, σ.2.2.note y.2.log.head? x y.1)) (tidy D R C σ.1 x σ.2.1 h) fun _ h => ⟨h.1, h.2⟩) r hr
    refine ⟨this.1, id, fun _ => ⟨this.2, ?_⟩⟩
    have := this.1.2
    have := List.countP_le_length (p := fun b : ℕ × Run => b.2.done) (l := r.2.2.1.runs)
    unfold drawn; omega
  have gain {k : ℕ} (f : (Fin k → ℤ) → x.Reply × Pair × State × Book) (e : ∀ v, drawn (f v).2.2.1 = drawn σ + k) :
      avg (sampled k) (fun v => F (f v)) ≤ .ofReal maskFactor ^ n * avg (wide k) fun v => F (f v) := by
    by_cases z : ∀ v, F (f v) = 0
    · simp only [z, Shared.Gauss.Core.avg_const]; exact zero_le
    push Not at z
    obtain ⟨v, hv⟩ := z
    obtain rfl : k = n := by have := (hF _ hv).2; have := e v; dsimp only at *; omega
    exact wide_le ..
  rcases x with z | ⟨m, sid⟩ | m | m | _ | _ | _ | _ | _ | _ <;> try exact le_mul_of_one_le_left' (one_le_pow₀ c1)
  · simp only [answer, answerSampled]
    split_ifs
    · simp only [fixed_map, fixed_bind, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_map, Shared.Gauss.Core.avg_bind', avg_pure]
      exact gain _ fun v => by simp only [drawn, List.length_append, List.countP_append]; simp; omega
    · exact le_mul_of_one_le_left' (one_le_pow₀ c1)
  · simp only [answer, answerSampled]
    rcases e : σ.runs.lookup m with _ | ⟨sid, _ | sd, _ | _⟩ <;> try exact le_mul_of_one_le_left' (one_le_pow₀ c1)
    change avg (fixed g (sample (sampled 21) >>= fun v => pure (_, _))) F ≤ _ * avg (fixed g (sample (wide 21) >>= fun v => pure (_, _))) F
    simp only [fixed_bind, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure]
    refine gain _ fun v => ?_
    have := count_set h.1 e ⟨sid, some sd, true⟩
    simp only [drawn, (tidy_set C h ..).2, Bool.toNat_false, Bool.toNat_true] at this ⊢; omega
theorem masks : Masks := fun D R C new A =>
  ⟨(smooth_le D R C new A).trans (mul_le_mul_of_nonneg_right (maskFactor_le _) (chance_nonneg ..)),
    (late_le D R C new A).trans (mul_le_mul_of_nonneg_right (maskFactor_le _) (chance_nonneg ..))⟩
end BlockSigner
