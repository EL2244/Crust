import Ogive.Proof.Core.SolvesEnd
/-! # The step to SelfTargetMSIS -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop
open scoped ENNReal
open AllLive.Proof.Steps (stTail lazy_decide ofReal_pr avg_swap avg_unif_add)
variable {ρ : Row} {M : Model ρ} {α : Type} (G : Bytes → Out) (a : Rho × Mat)

theorem avg_leaves {E : α → Prop} {p : P α} (h : Leaves E p) {F F' : α → ℝ≥0∞} (l : ∀ x, E x → F x ≤ F' x) :
    avg (fixed G p) F ≤ avg (fixed G p) F' := by
  refine avg_le_avg fun x hx => l x ?_
  induction p with
  | ret y => obtain rfl := (PMF.mem_support_pure_iff _ _).1 hx; exact h
  | draw q k ih => obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hx; exact ih b (h b) hb
  | ask z k ih => exact ih _ (h _) hx
/-- The value of a run of the simulator with a given last step. -/
def worth (img : M.Rest → Vec 6 Fq) (last : (Bytes × Sig) × Sim.State M → P Prop) (p : Prog (Call M) Call.Reply (Bytes × Sig))
    (σ : Sim.State M) : ℝ≥0∞ := fixed G (p.serve (Sim.answer a.2 call img) σ >>= last) True
section
variable {img img' : M.Rest → Vec 6 Fq} {last : (Bytes × Sig) × Sim.State M → P Prop} {σ : Sim.State M}
theorem worth_draw {β : Type} (q : PMF β) (k : β → Prog (Call M) Call.Reply (Bytes × Sig)) :
    worth G a img last (.draw q k) σ = avg q fun b => worth G a img last (k b) σ := PMF.bind_apply ..
theorem worth_ask (c : Call M) (k : c.Reply → Prog (Call M) Call.Reply (Bytes × Sig)) : worth G a img last (.ask c k) σ =
    avg (fixed G (Sim.answer a.2 call img c σ)) fun y => worth G a img last (k y.1) y.2 := by
  have e : (Prog.ask c k).serve (Sim.answer a.2 call img) σ >>= last =
      Sim.answer a.2 call img c σ >>= fun y => (k y.1).serve (Sim.answer a.2 call img) y.2 >>= last := Law.bind_assoc ..
  rw [worth, e, fixed_bind]; exact PMF.bind_apply ..
/-- Only a first deal reads the image or changes the key. -/
theorem answer_other (c : Call M) (h : σ.key.isSome ∨ ∀ r, c ≠ .deal r) : Sim.answer a.2 call img c σ = Sim.answer a.2 call img' c σ ∧
    Leaves (fun y => y.2.key = σ.key) (Sim.answer a.2 call img c σ) := by
  cases c with
  | hash y => exact ⟨rfl, leaves_map _ fun _ => rfl⟩
  | deal r =>
    have k := h.resolve_right fun n => n r rfl
    simp only [Sim.answer, k, if_true]; exact ⟨trivial, rfl⟩
  | toss k =>
    refine ⟨rfl, ?_⟩
    rw [Sim.answer]; split_ifs
    · exact leaves_map _ fun _ => rfl
    · rfl
  | complete j off =>
    refine ⟨rfl, ?_⟩
    rw [Sim.answer]; split
    · exact leaves_map _ fun p => by cases p <;> rfl
    · rfl
  | place j mu =>
    refine ⟨rfl, ?_⟩
    rw [Sim.answer]; split
    · split_ifs <;> rfl
    · rfl
  | release j => exact ⟨rfl, rfl⟩
end
theorem dealt_le (img img' : M.Rest → Vec 6 Fq) {r b t} (sum : b + image a.2 (M.rest r) = t) (p : Prog (Call M) Call.Reply (Bytes × Sig))
    (σ : Sim.State M) (hs : Written σ) (key : σ.key = some (r, b)) :
    worth G a img (keyEnd a) p σ ≤ worth G a img' (targetEnd a t) p σ := by
  induction p generalizing σ with
  | ret o => exact end_le G o σ hs a key sum
  | draw q k ih => rw [worth_draw, worth_draw]; exact avg_le_avg fun b _ => ih b σ hs key
  | ask c k ih =>
    obtain ⟨e, keep⟩ := answer_other a (img := img) (img' := img') (σ := σ) c (.inl (by rw [key]; rfl))
    rw [worth_ask, worth_ask, ← e]
    exact avg_leaves G (AllLive.Proof.Steps.leaves_and (written_answer a.2 call img c σ hs) keep)
      fun y hy => ih y.1 y.2 hy.1 (hy.2.trans key)
theorem undealt_le (p : Prog (Call M) Call.Reply (Bytes × Sig)) (σ : Sim.State M) (hs : Written σ) (key : σ.key = none) :
    (avg (unif (Vec 6 Fq)) fun b => worth G a (fun _ => b) (keyEnd a) p σ) ≤
      avg (unif (Vec 6 Fq)) fun t => worth G a (fun r => t - image a.2 (M.rest r)) (targetEnd a t) p σ := by
  induction p generalizing σ with
  | ret o =>
    refine le_trans (avg_le_avg (F' := fun _ => 0) fun b _ => le_of_eq ?_) ((avg_const ..).trans_le zero_le)
    show fixed G (keyEnd a (o, σ)) True = 0
    simp [keyEnd, key, fixed_pure]
  | draw q k ih =>
    simp only [worth_draw]
    rw [avg_swap, avg_swap (unif (Vec 6 Fq))]
    exact avg_le_avg fun b _ => ih b σ hs key
  | ask c k ih =>
    simp only [worth_ask]
    by_cases d : ∃ r, c = .deal r
    · obtain ⟨r, rfl⟩ := d
      simp only [Sim.answer, key, Option.isSome_none, Bool.false_eq_true, if_false, fixed_pure, avg_pure]
      rw [← avg_unif_add (-image a.2 (M.rest r))]
      refine avg_le_avg fun t _ => ?_
      rw [← sub_eq_add_neg]
      exact dealt_le G a _ _ (sub_add_cancel ..) _ _ hs rfl
    · have o (img : M.Rest → Vec 6 Fq) := answer_other a (img := img) (img' := fun _ => 0) (σ := σ) c (.inr fun r e => d ⟨r, e⟩)
      simp only [fun img => (o img).1]
      rw [avg_swap, avg_swap (unif (Vec 6 Fq))]
      exact avg_leaves G (AllLive.Proof.Steps.leaves_and (written_answer a.2 call _ c σ hs) (o _).2)
        fun y hy => ih y.1 y.2 hy.1 (hy.2.trans key)
theorem fixed_decide (p : P Prop) : fixed G ((fun E => decide E) <$> p) true = fixed G p True := by
  rw [fixed_map, PMF.map_apply, tsum_eq_single True fun E hE => by
    rw [if_neg]; intro e; exact hE (eq_true (of_decide_eq_true e.symm))]
  simp
theorem pr_le_fixed {p p' : P Prop} (h : ∀ G : Bytes → Out, fixed G p True ≤ fixed G p' True) : World.rom.Pr p ≤ World.rom.Pr p' := by
  refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 ?_
  have := lazy_le (fun _ : Bytes => unif Out) ((fun E => decide E) <$> p) ((fun E => decide E) <$> p') (pure false) 1 0 fun G => by
    rw [fixed_decide, fixed_decide, one_mul, add_zero]; exact (h G).trans le_self_add
  rw [lazy_decide, lazy_decide, lazy_pure, PMF.pure_apply, if_neg (by simp), one_mul, add_zero, add_zero] at this
  exact (ofReal_pr p).trans_le (this.trans_eq (ofReal_pr p').symm)
theorem solves : Solves := fun ρ M B => pr_le_fixed fun G => by
  show ((unif (Rho × Mat)).bind fun a => (unif (Vec 6 Fq)).bind fun b => fixed G (toKey B a b)) True ≤
    ((unif (Rho × Mat)).bind fun a => (unif (Vec 6 Fq)).bind fun t => fixed G (toTarget B a t >>= stTail a t)) True
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => mul_le_mul_right ?_ _
  rw [PMF.bind_apply, PMF.bind_apply]
  refine (undealt_le G a (B a) Sim.start (fun _ h => absurd rfl h) rfl).trans_eq (tsum_congr fun t => congrArg _ ?_)
  exact congrArg (fun p => fixed G p True) (Law.bind_assoc ..).symm
end Ogive.Core
