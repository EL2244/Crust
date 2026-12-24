import Sylvanite.Proof.Math.Quantum.Cut
import Sylvanite.Proof.Math.Quantum.Block
import Sylvanite.Proof.Math.Quantum.Closure
/-! One-way to hiding for fixed functions (Ambainis, Hamburg, Unruh 2019, Theorem 3). -/
open ENNReal
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false

/-- From the amplitudes of an event and of its complement to its probability. -/
theorem le_add_rt_two {p p' q q' d : ℝ≥0∞} (e : p + q = 1) (e' : p' + q' = 1)
    (h : rt p ≤ rt p' + d) (h' : rt q' ≤ rt q + d) : p ≤ p' + rt 2 * d := by
  have key : ∀ x y : ℝ≥0∞, rt x ≤ rt y + d → rt x + rt y ≤ rt 2 → x ≤ y + rt 2 * d := by
    intro x y h h2
    calc x = rt x * rt x := (rt_mul_self x).symm
      _ ≤ rt x * (rt y + d) := by gcongr
      _ = rt x * rt y + rt x * d := mul_add ..
      _ ≤ (rt y + d) * rt y + rt x * d := by gcongr
      _ = rt y * rt y + (rt x + rt y) * d := by ring
      _ ≤ _ := by rw [rt_mul_self]; gcongr
  have sq : ∀ x y : ℝ≥0∞, (rt x + rt y) ^ 2 ≤ 2 * (x + y) := fun x y => by
    have := two_mul_le_sq (rt x) (rt y)
    rw [rt_sq, rt_sq] at this
    rw [add_sq, rt_sq, rt_sq]
    calc _ = x + y + 2 * rt x * rt y := by ring
      _ ≤ x + y + (x + y) := by gcongr
      _ = _ := by ring
  rcases le_total (p + p') 1 with h1 | h1
  · exact key _ _ h (le_rt_of_sq_le ((sq _ _).trans (by simpa using mul_le_mul_right h1 2)))
  have hq : q ≠ ∞ := ne_top_of_le_ne_top one_ne_top (le_add_self.trans e.le)
  have h2 : q' + q ≤ 1 := by
    refine ENNReal.le_of_add_le_add_left one_ne_top ?_
    calc 1 + (q' + q) ≤ p + p' + (q' + q) := by gcongr
      _ = (p + q) + (p' + q') := by ring
      _ = 1 + 1 := by rw [e, e']
  have := key _ _ h' (le_rt_of_sq_le ((sq _ _).trans (by simpa using mul_le_mul_right h2 2)))
  refine ENNReal.le_of_add_le_add_right hq ?_
  calc p + q = p' + q' := e.trans e'.symm
    _ ≤ p' + (q + rt 2 * d) := by gcongr
    _ = _ := by ring

/-- Laws whose events are close in amplitude are close. -/
theorem close_of_rt {α : Type} {p p' : PMF α} {d : ℝ≥0∞}
    (h : ∀ g : α → ℝ≥0∞, (∀ a, g a ≤ 1) →
      rt (Ex p g) ≤ rt (Ex p' g) + d ∧ rt (Ex p' g) ≤ rt (Ex p g) + d) :
    Close (rt 2 * d) p p' := fun E => by
  have k : ∀ E : α → Prop, rt (Pr p E) ≤ rt (Pr p' E) + d ∧ rt (Pr p' E) ≤ rt (Pr p E) + d :=
    fun E => by
      rw [pr_eq_ex, pr_eq_ex]; exact h _ fun a => by split_ifs <;> simp
  have h1 := k E
  have h2 := k fun a => ¬ E a
  exact ⟨le_add_rt_two (Privacy.Pr_add_not p E) (Privacy.Pr_add_not p' E) h1.1 h2.2,
    le_add_rt_two (Privacy.Pr_add_not p' E) (Privacy.Pr_add_not p E) h1.2 h2.1⟩

variable {Q Y σ α : Type} {R : Q → Type} {RY : Y → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] {M : Reg Q} {hash : ∀ q, Comp Y RY (R q)}

theorem dev_perm (q : Query R M) {G H : ∀ q, R q} {S : Set Q}
    (h : ∀ c ∈ M.D, c ∉ S → G c = H c) (ψ : Vec M.W) :
    Dev (apply (permLin (q.σ G))) (apply (permLin (q.σ H))) ψ
      (2 * rt (nsq (proj (fun w => ∃ c ∈ S, q.at' w = some c) ψ))) := by
  classical
  have hs : ∀ K, Sub (apply (permLin (W := M.W) K)) := fun K => .apply fun ψ => (nsq_permLin _ ψ).le
  have := Dev.of_near (ψ := ψ) (φ := proj (fun w => ¬ ∃ c ∈ S, q.at' w = some c) ψ) (d := 0)
    (hs (q.σ G)) (hs (q.σ H)) (Dev.of_le (fun f _ => le_of_eq ?_) 0)
  · rwa [zero_add, sub_eq_of_eq_add (proj_add_not _ ψ).symm] at this
  rw [wp_apply, wp_apply]
  congr 1
  funext w
  simp only [permLin, LinearMap.funLeft_apply, proj_apply, q.keeps_symm]
  split_ifs with hw
  · rfl
  · rw [q.reads_symm fun c hc => h c (q.dom w c hc) fun hS => hw ⟨c, hS, hc⟩]

open Classical in
/-- The weight that a call puts on `S`. -/
noncomputable def hitW (hq : Y → Option Q) (S : Set Q) : Op R M ⊕ Y → Vec M.W → ℝ≥0∞
  | .inl (.act _), _ => 0
  | .inl (.query q), ψ => nsq (proj (fun w => ∃ c ∈ S, q.at' w = some c) ψ)
  | .inr y, ψ => if ∃ c ∈ S, hq y = some c then nsq ψ else 0

theorem mulVec_ofFun {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
    (g : W → ι) (j) (ψ : Vec W) : ((Instr.ofFun g).K j).mulVecLin ψ =
      proj (fun b => g b = (Fintype.equivFin ι).symm j) ψ := by
  funext b
  simp [Instr.ofFun, proj_apply, Matrix.mulVec_diagonal]

/-- The number of hash queries, in superposition or classical. -/
def wHash (hq : Y → Option Q) (z : Op R M ⊕ Y) : ℕ := if isQuery hq z then 1 else 0

open Classical in
theorem tot_hitW_le {hq : Y → Option Q} (g : ∀ y, σ → PMF (RY y × σ)) (S : σ → Set Q)
    {c : Prog R M Y RY α} {T : ℕ} (hc : c.Cost (wHash hq) T) (s) :
    tot (kstep hash g) (fun z s => hitW hq (S s) z) c s M.init.1 ≤
      T * Pr ((den hash (extractor hq T c)).run g s) fun o => ∃ x ∈ S o.2, o.1 = some x := by
  refine (tot_le_cut (probe := probeAt hq)
    (F := out fun o => if ∃ x ∈ S o.2, o.1 = some x then 1 else 0) ?_ hc s _).trans_eq ?_
  · rintro ((I | q) | y) s ψ
    · simp [hitW]
    · simp only [isQuery, if_true, probeAt, measureAt, wp_sim_query, kstep, wp_map, Instr.kraus,
        wp_query, hitW]
      refine (sum_ofFun_at id q (S s) ψ).ge.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      exact (congrArg (fun φ => _ * nsq φ) (mulVec_ofFun q.atD j ψ)).symm
    · simp only [hitW, isQuery, probeAt]
      by_cases h : ∃ c ∈ S s, hq y = some c
      · obtain ⟨c, hc, e⟩ := h
        simp [e, hc, out]
      · simp [h]
  · rw [pr_eq_ex, ex_den, extractor, wp_sim_map]
    congr 2
    funext o ψ
    rcases o with ⟨_ | o, s⟩ <;> simp [found, out]

/-- One-way to hiding against a challenger with state `σ`. The handlers `g` and `g'` answer hash
queries by `G s` and `H s`, which agree outside `S s`, and are otherwise equal. The error is in
terms of the success of the extractor in the run with `H`. -/
theorem o2h_state {hq : Y → Option Q} {g g' : ∀ y, σ → PMF (RY y × σ)} {G H : σ → ∀ q, R q}
    {S : σ → Set Q} (hg : ∀ q s, (hash q).run g s = PMF.pure (G s q, s))
    (hg' : ∀ q s, (hash q).run g' s = PMF.pure (H s q, s))
    (hS : ∀ s q, q ∉ S s → G s q = H s q)
    (hy : ∀ y s, (¬ ∃ c ∈ S s, hq y = some c) → g y s = g' y s)
    {c : Prog R M Y RY α} {T : ℕ} (hc : c.Cost (wHash hq) T) (s) {f : α × σ → ℝ≥0∞}
    (hf : ∀ o, f o ≤ 1) :
    let d := 2 * T * rt (Pr ((den hash (extractor hq T c)).run g' s) fun o =>
      ∃ x ∈ S o.2, o.1 = some x)
    rt (Ex ((den hash c).run g s) f) ≤ rt (Ex ((den hash c).run g' s) f) + d ∧
    rt (Ex ((den hash c).run g' s) f) ≤ rt (Ex ((den hash c).run g s) f) + d := by
  intro d
  have r4 : ∀ x, rt (4 * x) = 2 * rt x := fun x => by rw [← rt_sq_mul]; norm_num
  have hd : rt (T * tot (kstep hash g') (fun z s ψ => 4 * hitW hq (S s) z ψ) c s M.init.1) ≤ d := by
    rw [tot_const_mul, mul_left_comm, r4]
    refine (mul_le_mul_right (rt_mono (mul_le_mul_right (tot_hitW_le g' S hc s) _)) _).trans_eq ?_
    rw [← mul_assoc (T : ℝ≥0∞), ← sq, rt_sq_mul, ← mul_assoc]
  have dev : ∀ {a a' : ∀ y, σ → PMF (RY y × σ)} {A A' : σ → ∀ q, R q},
      (∀ q s, (hash q).run a s = PMF.pure (A s q, s)) →
      (∀ q s, (hash q).run a' s = PMF.pure (A' s q, s)) → (∀ s q, q ∉ S s → A s q = A' s q) →
      (∀ y s, (¬ ∃ c ∈ S s, hq y = some c) → a y s = a' y s) → ∀ z s (ψ : Vec M.W), True →
      Dev (kstep hash a z s) (kstep hash a' z s) ψ (rt (4 * hitW hq (S s) z ψ)) := by
    rintro a a' A A' ha ha' hA hy ((I | q) | y) s ψ -
    · exact Dev.refl _ _ _
    · intro f hf
      obtain ⟨G', e, hG⟩ := run_readAll (ha · s) M.D.toList
      obtain ⟨H', e', hH⟩ := run_readAll (ha' · s) M.D.toList
      simp only [kstep, e, e', wp_sample, ex_pure, r4, hitW]
      refine (dev_perm q (fun c hc hS => ?_) ψ).map _ f hf
      rw [hG c (Finset.mem_toList.2 hc), hH c (Finset.mem_toList.2 hc), hA s c hS]
    · by_cases h : ∃ c ∈ S s, hq y = some c
      · refine (Dev.triv (kstep_sub _ _ _ _) _ _).mono (rt_mono ?_)
        simp only [hitW, h, if_true]
        exact le_mul_of_one_le_left' (by norm_num)
      · simp only [kstep, hy y s h]; exact Dev.refl _ _ _
  have := hybrid_tot (h := kstep hash g) (h' := kstep hash g') (kstep_sub hash g)
    (fun _ _ => True) (wHash hq) (fun z s ψ => 4 * hitW hq (S s) z ψ) ?_
    (fun _ _ _ _ => .of_forall _ (fun _ _ => trivial) _) hc (Eff.out hf) (s := s)
    (ψ := M.init.1) trivial
  · rw [ex_den, ex_den]
    exact ⟨(this.1 (dev hg hg' hS hy)).trans (by gcongr),
      (this.2 (dev hg' hg (fun s q h => (hS s q h).symm) fun y s h => (hy y s h).symm)).trans
        (by gcongr)⟩
  · rintro ((I | q) | y) s ψ h
    · simp [hitW]
    · simp [wHash, isQuery] at h
    · cases e : hq y with
      | none => simp [hitW, e]
      | some x => simp [wHash, isQuery, e] at h

theorem eval_eq_run' (H : ∀ y, RY y) (c : Comp Y RY α) :
    c.eval H = (c.run (fun y (u : Unit) => PMF.pure (H y, u)) ()).map Prod.fst := by
  rw [Comp.eval_eq_run, PMF.map_comp]; exact (PMF.map_id _).symm

/-- Two fixed functions for all classical calls. They agree on the calls that do not ask `S`. -/
theorem o2h_eval {hq : Y → Option Q} {G' H' : ∀ y, RY y} {G H : ∀ q, R q} {S : Set Q}
    (hg : ∀ q, (hash q).eval G' = PMF.pure (G q)) (hg' : ∀ q, (hash q).eval H' = PMF.pure (H q))
    (hS : ∀ q, q ∉ S → G q = H q) (hy : ∀ y, (¬ ∃ c ∈ S, hq y = some c) → G' y = H' y)
    {c : Prog R M Y RY α} {T : ℕ} (hc : c.Cost (wHash hq) T) {f : α → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) :
    let d := 2 * T * rt (Pr ((den hash (extractor hq T c)).eval H') fun o => ∃ x ∈ S, o = some x)
    rt (Ex ((den hash c).eval G') f) ≤ rt (Ex ((den hash c).eval H') f) + d ∧
    rt (Ex ((den hash c).eval H') f) ≤ rt (Ex ((den hash c).eval G') f) + d := by
  simp only [eval_eq_run', ex_map, Privacy.Pr_map]
  exact o2h_state (G := fun _ => G) (H := fun _ => H) (S := fun _ => S)
    (fun q _ => by rw [Comp.eval_eq_run, hg, PMF.pure_map])
    (fun q _ => by rw [Comp.eval_eq_run, hg', PMF.pure_map]) (fun _ => hS)
    (fun y _ h => by rw [hy y h]) hc () fun o => hf o.1

theorem rt_Ex_le_mul (μ : PMF σ) {f g e : σ → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ ω ∈ μ.support, rt (f ω) ≤ rt (g ω) + a * rt (e ω)) :
    rt (Ex μ f) ≤ rt (Ex μ g) + a * rt (Ex μ e) := by
  have := rt_Ex_le μ (f := f) (g := g) (e := fun ω => a ^ 2 * e ω) (by simpa only [rt_sq_mul] using h)
  rwa [ex_const_mul, rt_sq_mul] at this

section Ahu
variable {Ω Z : Type} (μ : PMF Ω) (S : Ω → Set Q) (G H : Ω → ∀ q, R q) (z : Ω → Z)
  (A : Z → Prog R M Q R α) (T : ℕ)

/-- The law of the output of `A` on `z` with oracle `H`. -/
noncomputable def ahuRun : PMF α := μ.bind fun ω => (den Comp.ask (A (z ω))).eval (H ω)

/-- The probability that the extractor with oracle `H` outputs an element of `S`. -/
noncomputable def ahuGuess : ℝ≥0∞ := Ex μ fun ω =>
  Pr ((den Comp.ask (extractor some T (A (z ω)))).eval (H ω)) fun o => ∃ x ∈ S ω, o = some x

variable {μ S G H z A T} (hS : ∀ ω ∈ μ.support, ∀ q, q ∉ S ω → G ω q = H ω q)
  (hA : ∀ z, (A z).Cost (weight 1 fun _ => 1) T)
include hS hA

/-- AHU19, Theorem 3, in amplitude. `T` counts queries, not depth, and `μ` has countable support. -/
theorem ahu_rt {f : α → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) :
    rt (Ex (ahuRun μ G z A) f) ≤ rt (Ex (ahuRun μ H z A) f) + 2 * T * rt (ahuGuess μ S H z A T) ∧
    rt (Ex (ahuRun μ H z A) f) ≤ rt (Ex (ahuRun μ G z A) f) + 2 * T * rt (ahuGuess μ S H z A T) := by
  have k := fun ω hω => o2h_eval (hash := Comp.ask) (hq := some) (S := S ω) (G' := G ω)
    (H' := H ω) (fun _ => rfl) (fun _ => rfl) (hS ω hω)
    (fun y h => hS ω hω y fun hy => h ⟨y, hy, rfl⟩)
    ((hA (z ω)).mono_weight (by rintro ((_ | _) | _) <;> simp [wHash, isQuery, weight])) hf
  simp only [ahuRun, ex_bind]
  exact ⟨rt_Ex_le_mul μ fun ω hω => (k ω hω).1, rt_Ex_le_mul μ fun ω hω => (k ω hω).2⟩

end Ahu

end Sylvanite.Quantum
