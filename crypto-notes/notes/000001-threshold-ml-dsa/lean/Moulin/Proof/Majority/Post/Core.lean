import Common.Hops.Proof.LawSim
import Common.Regularity.Proof.Ring
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Majority.Post.Till
open Common Common.Hop
noncomputable section
namespace MoulinMajority.Check.Post
open Classical
open scoped ENNReal
open Common (avg)
variable {Q S α Ω : Type} {R : Q → Type}

def Splits (h h' : Ω → Host R S) (put : Ω → S → S) (E : S → Ω → Prop) (Dead : S → Prop) (x : Q) (s : S) : Prop :=
  ∃ (Z : Type) (pre : PMF Z) (post : Ω → Z → R x × S),
    (∀ ω, E s ω → h ω x (put ω s) = pre.map (post ω) ∧ h' ω x (put ω s) = pre.map (post ω)) ∧
    ∀ ζ ∈ pre.support, ∀ ω, E s ω → put ω (post ω ζ).2 = (post ω ζ).2 ∧ E (post ω ζ).2 ω ∧ (Dead (post ω ζ).2 ∨
      ∀ ω', E (post ω ζ).2 ω' ↔ E s ω' ∧ post ω' ζ = ((post ω ζ).1, put ω' (post ω ζ).2))
def among (μ : PMF Ω) (E : Ω → Prop) (f : Ω → ℝ≥0∞) : ℝ≥0∞ := ∑' ω, μ ω * if E ω then f ω else 0
variable {μ : PMF Ω} {E E' : Ω → Prop} {f g : Ω → ℝ≥0∞}
theorem among_mono (h : ∀ ω, E ω → f ω ≤ g ω) : among μ E f ≤ among μ E g :=
  ENNReal.tsum_le_tsum fun ω => mul_le_mul_right (by split_ifs with e; exacts [h ω e, le_rfl]) _
theorem among_congr (e : ∀ ω, E ω ↔ E' ω) (h : ∀ ω, E ω → f ω = g ω) : among μ E f = among μ E' g :=
  tsum_congr fun ω => congrArg _ (by
    by_cases t : E ω
    · rw [if_pos t, if_pos ((e ω).1 t), h ω t]
    · rw [if_neg t, if_neg fun u => t ((e ω).2 u)])
theorem among_avg {β : Type} (p : PMF β) (f : Ω → β → ℝ≥0∞) :
    among μ E (fun ω => avg p (f ω)) = avg p fun b => among μ E (f · b) := by
  unfold among avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun ω => ?_
  split_ifs
  · rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun b => mul_left_comm ..
  · simp
theorem among_parts {C : Type} (c : Ω → C) : among μ E f = ∑' y, among μ (fun ω => E ω ∧ c ω = y) f := by
  unfold among
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun ω => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (c ω) fun y hy => by exact if_neg fun t => hy t.2.symm]
  simp
theorem avg_map' {β γ : Type} (p : PMF β) (k : β → γ) (φ : γ → ℝ≥0∞) : avg (p.map k) φ = avg p fun b => φ (k b) := by
  rw [PMF.map, avg_bind]; exact tsum_congr fun b => congrArg _ (avg_pure _ _)

theorem posterior_core (μ : PMF Ω) {h h' : Ω → Host R S} {put : Ω → S → S} {E : S → Ω → Prop} {Dead : S → Prop}
    {Stop : Q → S → Prop} {fin : α → S → ℝ≥0∞} (put_put : ∀ ω ω' s, put ω' (put ω s) = put ω' s)
    (split : ∀ x s, ¬ Stop x s → ¬ Dead s → Splits h h' put E Dead x s)
    (dead : ∀ ω s A, E s ω → Dead s → val (h ω) fin A (put ω s) ≤ val (h' ω) fin A (put ω s))
    (stop : ∀ x (k : R x → Prog Q R α) s, Stop x s → ¬ Dead s →
      among μ (E s) (fun ω => avg (h ω x (put ω s)) fun r => val (h ω) fin (k r.1) r.2) ≤
        among μ (E s) fun ω => avg (h' ω x (put ω s)) fun r => val (h' ω) fin (k r.1) r.2)
    (A : Prog Q R α) : ∀ s, among μ (E s) (fun ω => val (h ω) fin A (put ω s)) ≤
      among μ (E s) fun ω => val (h' ω) fin A (put ω s) := by
  induction A with
  | ret a => intro s; simp only [val_ret]; exact le_rfl
  | draw q k ih =>
    intro s; simp only [val_draw, among_avg]; exact avg_le_avg fun b _ => ih b s
  | ask x k ih =>
    intro s
    by_cases hd : Dead s
    · exact among_mono fun ω e => dead ω s _ e hd
    simp only [val_ask]
    by_cases hs : Stop x s
    · exact stop x k s hs hd
    obtain ⟨Z, pre, post, law, next⟩ := split x s hs hd
    rw [among_congr (fun _ => Iff.rfl) fun ω e => by rw [(law ω e).1, avg_map'],
      among_congr (E := E s) (f := fun ω => avg (h' ω x (put ω s)) _) (fun _ => Iff.rfl) fun ω e => by rw [(law ω e).2, avg_map'],
      among_avg, among_avg]
    refine avg_le_avg fun ζ hζ => ?_
    by_cases none : ∀ ω, ¬ E s ω
    · exact among_mono fun ω e => absurd e (none ω)
    obtain ⟨ω₀, -⟩ := not_forall.1 none
    rw [among_parts fun ω => ((post ω ζ).1, put ω₀ (post ω ζ).2), among_parts fun ω => ((post ω ζ).1, put ω₀ (post ω ζ).2)]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases some : ∃ ω, (E s ω ∧ ((post ω ζ).1, put ω₀ (post ω ζ).2) = y) ∧ ¬ Dead (post ω ζ).2
    · obtain ⟨ω₁, ⟨e₁, rfl⟩, live⟩ := some
      have iff := (next ζ hζ ω₁ e₁).2.2.resolve_left live
      have key (ω) : (E s ω ∧ ((post ω ζ).1, put ω₀ (post ω ζ).2) = ((post ω₁ ζ).1, put ω₀ (post ω₁ ζ).2)) ↔
          E (post ω₁ ζ).2 ω := by
        rw [iff]
        refine and_congr_right fun e => ⟨fun t => ?_, fun t => by rw [t, put_put]⟩
        obtain ⟨t₁, t₂⟩ := Prod.ext_iff.1 t
        refine Prod.ext t₁ ?_
        have := congrArg (put ω) t₂
        rwa [put_put, put_put, (next ζ hζ ω e).1] at this
      have form (ω) (e : E (post ω₁ ζ).2 ω) : post ω ζ = ((post ω₁ ζ).1, put ω (post ω₁ ζ).2) := ((iff ω).1 e).2
      rw [among_congr key (g := fun ω => val (h ω) fin (k (post ω₁ ζ).1) (put ω (post ω₁ ζ).2))
          fun ω e => by rw [form ω ((key ω).1 e)],
        among_congr key (g := fun ω => val (h' ω) fin (k (post ω₁ ζ).1) (put ω (post ω₁ ζ).2))
          fun ω e => by rw [form ω ((key ω).1 e)]]
      exact ih _ _
    · refine among_mono fun ω e => ?_
      have d : Dead (post ω ζ).2 := by_contra fun t => some ⟨ω, e, t⟩
      have := dead ω _ (k (post ω ζ).1) (next ζ hζ ω e.1).2.1 d
      rwa [(next ζ hζ ω e.1).1] at this
end MoulinMajority.Check.Post
