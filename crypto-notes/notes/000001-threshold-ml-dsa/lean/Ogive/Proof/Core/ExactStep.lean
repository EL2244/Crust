import Ogive.Proof.Core.Base
import Common.Tools.Renyi
import Common.Tools.Prog
import Common.Ladder.Proof.Each
/-! # Moments of two programs on the hash, with an invariant of the first -/
noncomputable section
namespace Ogive.Core.Exact
open Classical Function Common Common.Hop
open scoped ENNReal
variable {β γ : Type} {a : ℝ}

/-- Each result of p meets I, and the moment of order a of p against p', with the weight w, is at most c. -/
def Step (a : ℝ) (p p' : P β) (I : β → Prop) (w : β → ℝ≥0∞) (c : ℝ≥0∞) : Prop :=
  ∀ T, (∀ r ∈ (lazyT ro p T).support, I r.1) ∧ renyiWith a (lazyT ro p T) (lazyT ro p' T) (fun r => w r.1) ≤ c
variable {I I' : β → Prop} {J : γ → Prop} {w w' : β → ℝ≥0∞} {u : γ → ℝ≥0∞} {c c' : ℝ≥0∞} {p p' : P β}
theorem Step.pure (ha : 1 < a) {b : β} (i : I b) (l : w b ≤ c) : Step a (pure b) (pure b) I w c := fun T => by
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact i
  · rw [renyiWith_self ha, lazyT_pure]; exact (avg_pure ..).trans_le l
theorem Step.same (ha : 1 < a) (p : P β) (c : ℝ≥0∞) : Step a p p (fun _ => True) (fun _ => c) c := fun T =>
  ⟨fun _ _ => trivial, by rw [renyiWith_self ha]; exact (avg_const ..).le⟩
theorem Step.bind (ha : 1 < a) {k k' : β → P γ} (h : Step a p p' I w c) (h' : ∀ b, I b → Step a (k b) (k' b) J u (w b)) :
    Step a (p >>= k) (p' >>= k') J u c := fun T => by
  rw [lazyT_bind, lazyT_bind]
  refine ⟨fun r hr => ?_, (renyiWith_bind ha ..).trans ((renyiWith_mono_on ha _ _ (w' := fun r => w r.1) fun r hr => ?_).trans (h T).2)⟩
  · obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (h' _ ((h T).1 y hy) _).1 r hb
  · exact (h' _ ((h T).1 r hr) _).2
theorem Step.first (ha : 1 < a) (p : P β) {k k' : β → P γ} (h' : ∀ b, Step a (k b) (k' b) J u c) : Step a (p >>= k) (p >>= k') J u c :=
  (Step.same ha p c).bind ha fun b _ => h' b
theorem Step.mono (h : Step a p p' I w c) (l : c ≤ c') : Step a p p' I w c' := fun T => ⟨(h T).1, (h T).2.trans l⟩
theorem Step.draw (ha : 1 < a) {q q' : PMF β} {r : ℝ≥0∞} (h : renyi a q q' ≤ r) (c : ℝ≥0∞) :
    Step a (sample q) (sample q') (· ∈ q.support) (fun _ => c) (r * c) := fun T => by
  have e (q : PMF β) : lazyT ro (sample q) T = q.map (·, T) := rfl
  rw [e, e, renyiWith_const]
  refine ⟨fun r hr => ?_, mul_le_mul_left ((renyi_map ha ..).trans h) _⟩
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact hy
theorem Step.renyi_le (ha : 1 < a) (h : Step a p p' I (fun _ => 1) c) (T : Tab fun _ : Bytes => Out) :
    renyi a (lazy ro p T) (lazy ro p' T) ≤ c := by
  rw [lazy_eq_map, lazy_eq_map]; exact (renyi_map ha ..).trans ((renyi_eq_with ..).trans_le (h T).2)

/-- The pick of Steer is a challenge that steering can pick. -/
theorem steer_picked (ha : 1 < a) (ρ : Row) (f : Form) (hash : Bytes → P Out) (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (v : Vec 6 Fq) (y : Vec 5 ℤ)
    (c : ℝ≥0∞) : Step a ((ρ.steer f call A t mu v y).via hash) ((ρ.steer f call A t mu v y).via hash)
      (fun p => ∀ x ∈ p, Picked ρ f x.c) (fun _ => c) c := by
  simp only [Row.steer, Row.pickOn, Common.via_bind, each_map, Common.via_pure, bind_map_left]
  refine Step.first ha _ fun o => Step.first ha _ fun o' => Step.pure ha (fun x hx => ?_) le_rfl
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hx
  dsimp only
  exact ⟨t, Rime.cells A ρ.hid (v + A.app (modq y)), o', j, hj, rfl⟩
/-- Independent draws, of which those in H move. -/
theorem renyi_hidden (ha : 1 < a) (H : Finset (Fin 3)) {q q' : PMF Pair} {r : ℝ≥0∞} (h : renyi a q q' ≤ r) :
    renyi a (each 3 fun g => if g ∈ H then q else pure 0) (each 3 fun g => if g ∈ H then q' else pure 0) ≤ r ^ H.card := by
  refine (renyi_each ha ..).trans ((Finset.prod_le_prod' (g := fun g => if g ∈ H then r else 1) fun g _ => ?_).trans_eq ?_)
  · split_ifs
    · exact h
    · exact (renyi_self ha _).le
  · rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
theorem sum_set {f : β → ℝ} {l : List β} {j : ℕ} {x : β} (h : l[j]? = some x) (y : β) :
    ((l.set j y).map f).sum + f x = (l.map f).sum + f y := by
  induction l generalizing j with
  | nil => cases h
  | cons z l ih =>
    cases j with
    | zero => cases h; simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; ring
    | succ j => have := ih (j := j) h; simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; linarith
end Ogive.Core.Exact
