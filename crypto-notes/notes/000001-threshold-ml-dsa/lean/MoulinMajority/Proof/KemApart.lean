import Moulin.Proof.Layer.Prim.Law
import Moulin.Proof.Layer.Prim.PairTop
import MoulinMajority.Model.Bytes.Game
open Common.Hop
noncomputable section
namespace MoulinMajority.KemHyb
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Game Nothing Layer)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

def hit (d : Dig) (ct : Bytes) : ℝ≥0∞ := avg (unif Coins) fun c => indB (decide (ct = (k.K.enc (k.K.gen d).1 c).1))
def col (d : Dig) : ℝ≥0∞ := avg (unif Coins) fun c => hit k d (k.K.enc (k.K.gen d).1 c).1
def phi (s : KemState G) : ℝ≥0∞ := (s.2.map fun e => hit k (s.1 e.1) e.2.1).sum
def cols (s : KemState G) : ℝ≥0∞ := ∑ h ∈ univ.filter (fun h => k.host h = h), col k (s.1 h)
def pot2 (s : KemState G) : ℝ≥0∞ :=
  ((k.m - s.2.length : ℕ) : ℝ≥0∞) * phi k s + ((k.m - s.2.length : ℕ) : ℝ≥0∞) ^ 2 * cols k s
def Apart (s : KemState G) : Prop := (s.2.map fun y => (y.1, y.2.1)).Nodup

variable {k}
theorem avg_list_sum {β γ : Type} (q : PMF β) (l : List γ) (φ : γ → β → ℝ≥0∞) :
    avg q (fun a => (l.map fun e => φ e a).sum) = (l.map fun e => avg q (φ e)).sum := by
  induction l with
  | nil => simp [avg_const]
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [avg_add, ih]

theorem avg_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (φ : α → ℝ≥0∞) :
    avg (unif (α × β)) (fun m => φ m.1) = avg (unif α) φ := by
  rw [avg_prod]; simp only [avg_const]

theorem apart_snoc {s : KemState G} {h : Party G} {x : Bytes × Bytes} :
    Apart (s.1, s.2 ++ [(h, x)]) ↔ Apart s ∧ ∀ e ∈ s.2, ¬ (e.1 = h ∧ e.2.1 = x.1) := by
  simp only [Apart, List.map_append, List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true, true_and, List.mem_singleton, List.mem_map]
  refine and_congr_right fun _ => ⟨fun g e he c => g _ ⟨e, he, rfl⟩ _ rfl (by rw [c.1, c.2]), ?_⟩
  rintro g a ⟨e, he, rfl⟩ b rfl ab
  simp only [Prod.mk.injEq] at ab
  exact g e he ab

theorem meet_le {h : Party G} {s : KemState G} (hs : Apart s) (K : Coins × Coins → Bytes) :
    avg (unif (Coins × Coins)) (fun m => indB (decide ¬ Apart (s.1, s.2 ++ [(h, (k.K.enc (k.K.gen (s.1 h)).1 m.1).1, K m)]))) ≤
      phi k s := by
  calc _ ≤ avg (unif (Coins × Coins)) (fun m => (s.2.map fun e =>
          indB (decide (e.1 = h ∧ e.2.1 = (k.K.enc (k.K.gen (s.1 h)).1 m.1).1))).sum) := avg_mono _ fun m => by
        by_cases g : Apart (s.1, s.2 ++ [(h, (k.K.enc (k.K.gen (s.1 h)).1 m.1).1, K m)])
        · simp [g, indB]
        · obtain ⟨e, he, he'⟩ : ∃ e ∈ s.2, e.1 = h ∧ e.2.1 = (k.K.enc (k.K.gen (s.1 h)).1 m.1).1 := by
            by_contra n
            push Not at n
            exact g (apart_snoc.2 ⟨hs, fun e he c => n e he c.1 c.2⟩)
          refine (ind_le _).trans (le_of_eq_of_le ?_ (List.le_sum_of_mem (List.mem_map.2 ⟨e, he, rfl⟩)))
          simp [he', indB]
    _ = _ := avg_list_sum ..
    _ ≤ phi k s := List.sum_le_sum fun e _ => ?_
  by_cases he : e.1 = h
  · simp only [he, true_and, hit]
    exact (avg_fst (β := Coins) (fun c => indB (decide (e.2.1 = (k.K.enc (k.K.gen (s.1 h)).1 c).1)))).le
  · simp [he, indB, avg_const]
end MoulinMajority.KemHyb
