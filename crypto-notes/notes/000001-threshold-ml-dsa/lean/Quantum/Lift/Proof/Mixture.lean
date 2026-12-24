import Quantum.Lift.Statement.Lift
import Quantum.Proof.BaseFormTop
import Quantum.Proof.BaseLaw
import Quantum.Proof.HideTables
/-! # Mixtures, Born's rule and replacement -/
noncomputable section
namespace Quantum.Lifting
open Classical Common MeasureTheory
open scoped ENNReal
variable {Q G α β σ : Type} {R : Q → Type} {RG : G → Type}

theorem law_random (ν : (x : Q) → PMF (R x)) (p : Prog Q R α) : (Env.random ν).law p = lazy ν p fun _ => none := by
  rw [Env.law, lazy_eq_law]
  exact PMF.pure_bind _ _
theorem law_fixed (g : (x : Q) → R x) (p : Prog Q R α) : (Env.fixed g).law p = fixed g p := by
  rw [Env.law, fixed_eq_law]
  exact PMF.pure_bind _ _
theorem still_fixed (g : (x : Q) → R x) (o : Q → Bool) : Still o (Env.fixed g).answer := fun x _ _ => ⟨g x, rfl⟩
theorem tabled_fixed (g : (x : Q) → R x) (o : Q → Bool) : Tabled (Env.fixed g) o :=
  ⟨{ Ω := Unit, μ := Measure.dirac (), part := fun _ => Env.fixed g, still := fun _ => still_fixed g o
     mean := fun _ _ _ => by simp }⟩
theorem tabled_random (ν : (x : Q) → PMF (R x)) (o : Q → Bool) : Tabled (Env.random ν) o := by
  obtain ⟨Ω, m, μ, one, val, -, law⟩ := Hiding.tables Q R ν
  exact ⟨{ Ω := Ω, μ := μ, part := fun g => Env.fixed (val g), still := fun g => still_fixed _ o
           mean := fun α p φ => by simp only [law_random, law_fixed]; exact (law α p φ).2 }⟩
theorem law_under (E : Env G RG) (host : (x : Q) → σ → Prog G RG (R x × σ)) (s : σ) (p : Prog Q R α) :
    (hosted E host s).law p = E.law (Prod.fst <$> p.serve host s) := by
  simp only [Env.law, hosted, PMF.bind_map, lawWith_map, lawWith_serve, PMF.map_comp]
  rfl
theorem still_under {E : Env G RG} {host : (x : Q) → σ → Prog G RG (R x × σ)} {o a k} (hs : Still a E.answer)
    (hp : Law.Pointwise o a k host) (s : σ) : Still o (hosted E host s).answer := by
  intro x u hx
  obtain ⟨f, hf, e⟩ := hp x u.1 hx
  obtain ⟨v, e'⟩ := lawWith_plain hs hf u.2
  refine ⟨v, ?_⟩
  show (lawWith E.answer (host x u.1) u.2).map _ = _
  rw [e, lawWith_map, e', PMF.pure_map, PMF.pure_map]
  rfl
theorem mixtures : Mixtures := by
  refine ⟨fun Q R o => ⟨fun g => tabled_fixed g o, fun ν => tabled_random ν o⟩, fun Q α R _ _ _ ν p φ => ?_,
    fun Q G σ R RG E host s o a k => ⟨fun _ p => law_under E host s p, fun ⟨M⟩ hp => ⟨?_⟩⟩⟩
  · simp only [law_random, law_fixed]
    exact lazy_eq_integral ν p φ fun _ => none
  · exact { Ω := M.Ω, μ := M.μ, part := fun ω => hosted (M.part ω) host s, still := fun ω => still_under (M.still ω) hp s
            mean := fun α p φ => by simp only [law_under]; exact M.mean _ _ φ }

theorem law_value [Zero β] {h : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} (hs : Still o h) {f : Prog Q R β} {j : ℕ}
    (u : Law.Plain o f j) (s : σ) : lawWith h f s = .pure (value h s f, s) := by
  induction f generalizing j with
  | ret a => rfl
  | draw p k ih => exact u.elim
  | ask x k ih =>
    obtain ⟨r, e⟩ := hs x s u.1
    have m : (h x s).support_nonempty.some = (r, s) := by
      have := (h x s).support_nonempty.some_mem
      generalize (h x s).support_nonempty.some = y at this
      rw [e] at this
      exact (PMF.mem_support_pure_iff _ _).1 this
    rw [value, m, lawWith, e, PMF.pure_bind]
    exact ih r (u.2.2 r)
theorem mean_law (E : Env Q R) (p : Prog Q R α) (φ : α → ℝ≥0∞) :
    ∑' a, E.law p a * φ a = ∑' s, E.start s * mean E.answer p s fun r => φ r.1 := by
  rw [Env.law, tsum_bind_mul']
  exact tsum_congr fun s => by rw [tsum_map_fst, mean]
theorem born : Born := by
  intro I Q α R E o M A _ j q d h i φ c
  rw [M.mean]
  refine lintegral_congr fun ω => ?_
  rw [mean_law]
  refine tsum_congr fun s => congrArg _ ?_
  exact mean_eq_form _ _ _ (c.2 i) (fun f s u => law_value (M.still ω) u s) c.1 s

variable {o : Q → Bool}
theorem same_refl (p : Prog Q R α) : SameOnTables o p p := fun _ _ _ _ => rfl
theorem same_symm {p p' : Prog Q R α} (u : SameOnTables o p p') : SameOnTables o p' p := fun σ h s hs => (u σ h s hs).symm
theorem same_trans {p p' p'' : Prog Q R α} (u : SameOnTables o p p') (v : SameOnTables o p' p'') : SameOnTables o p p'' :=
  fun σ h s hs => (u σ h s hs).trans (v σ h s hs)
theorem same_alike {p p' : Prog Q R α} (u : Alike p p') : SameOnTables o p p' := fun _ h s _ => u.lawWith_eq h s
theorem same_bind {p p' : Prog Q R α} {f f' : α → Prog Q R β} (u : SameOnTables o p p')
    (v : ∀ a, SameOnTables o (f a) (f' a)) : SameOnTables o (p >>= f) (p' >>= f') := fun σ h s hs => by
  rw [bind_eq, bind_eq, lawWith_bind, lawWith_bind, u σ h s hs]
  exact congrArg _ (funext fun r => v r.1 σ h r.2 hs)
theorem eq_of_means {p p' : PMF α} (e : ∀ φ : α → ℝ≥0∞, ∑' a, p a * φ a = ∑' a, p' a * φ a) : p = p' := by
  ext a
  have one (p : PMF α) : ∑' b, p b * (if b = a then 1 else 0) = p a := by
    rw [tsum_eq_single a fun b hb => by simp [hb]]; simp
  rw [← one p, ← one p', e]
theorem law_same {E : Env Q R} (hE : Tabled E o) {p p' : Prog Q R α} (u : SameOnTables o p p') : E.law p = E.law p' := by
  obtain ⟨M⟩ := hE
  refine eq_of_means fun φ => ?_
  rw [M.mean, M.mean]
  refine lintegral_congr fun ω => ?_
  simp only [Env.law, u _ _ _ (M.still ω)]
theorem replace : Replace := fun _ _ _ _ _ _ _ _ _ _ pre f _ hE u =>
  law_same hE (same_bind (same_refl pre) fun y => same_bind (u (f y)) fun _ => same_refl _)
end Quantum.Lifting
