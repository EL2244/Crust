import MoulinMajority.Proof.Packed.SizePlaces
import MoulinMajority.Proof.Packed.StopAlgAlike
import MoulinMajority.Proof.PostPlan
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Fit
open Classical Finset Shared.Games Moulin.Proof
open MoulinMajority.Packed.Halt (weighed_congr onPoints_congr)
variable {G : Setup} {t : Task G} {v v' : Dealt}

def Blind (t : Task G) (n : ℕ) : Prop := (count t false).1 - 8 ≤ n ∧ n < (count t false).1
def Blindless (t : Task G) (v v' : Dealt) : Prop := v' true = v true ∧ ∀ n, ¬ Blind t n → v' false n = v false n

theorem top_blind (t : Task G) : top t false + 16 = (count t false).1 - 8 := by
  simp only [top, count, Bool.false_eq_true, if_false]; omega

theorem Blindless.plain (h : Blindless t v v') {n : ℕ} {x : Affine} (hx : Plain t n x) : x v' = x v :=
  hx v v' fun e _ he => h.2 e fun hb => by have := top_blind t; unfold Blind at hb; omega
theorem Blindless.kept (h : Blindless t v v') {n : ℕ} {x : Affine} (hx : KeptOnly t n x) : x v' = x v :=
  hx v v' fun e _ _ => congrFun h.1 e
theorem Blindless.ch_false (h : Blindless t v v') {n : ℕ} (hn : n ≤ 8) : ch t v' false n = ch t v false n := by
  simp only [ch]
  congr 1
  funext c
  exact h.2 _ fun hb => by have := top_blind t; have := c.2; unfold Blind at hb; omega
theorem Blindless.ch_true (h : Blindless t v v') (n : ℕ) : ch t v' true n = ch t v true n := by
  simp only [ch, h.1]
theorem Blindless.masks (h : Blindless t v v') : mask2 t v' = mask2 t v ∧ mask4 t v' = mask4 t v :=
  ⟨funext fun _ => h.ch_true _, funext fun _ => h.ch_true _⟩

variable (F : Facts t)
include F
theorem Blindless.mixed (h : Blindless t v v') {p : ℕ} (hp : p < polysPerVector t) : read v' (Packed.mixed t p) = read v (Packed.mixed t p) := by
  show v' false _ + v' false _ = v false _ + v false _
  have h1 := F.mixAt_lt hp
  have h5 : (count t false).1 ≤ place t false 5 + p := by simp [place_false_5]; omega
  have hr : rest t false + 24 ≤ (count t false).1 := by simp only [count, Bool.false_eq_true, if_false]; omega
  rw [h.2 _ fun hb => by unfold Blind at hb; omega, h.2 _ fun hb => by unfold Blind at hb; omega]

variable {y : Course} (hy : Lists t y) (h : Blindless t v v')
include hy h
theorem Blindless.c₁ (x : ℕ) : Packed.c₁ t y v' x = Packed.c₁ t y v x := by
  have w : combined (read v') y.r₀.1 (y.l.map fun z => ((z.pairs, z.l), 0)) = combined (read v) y.r₀.1 (y.l.map fun z => ((z.pairs, z.l), 0)) :=
    weighed_congr _ fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      have r := hy.reads.1 x hx
      exact ⟨h.plain r.1, fun p hp => ⟨h.plain (r.2.2 p hp).1, h.plain (r.2.2 p hp).2⟩⟩
  simp only [Packed.c₁, packedPart, w]
  congr 1
  funext e
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · congr 1
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    have hc : polysPerUnit t * (u + 1) ≤ polysPerUnit t * (11 * t.attempts) := Nat.mul_le_mul_left _ (by omega)
    have hB : polysPerVector t = polysPerUnit t * (11 * t.attempts) := by unfold polysPerVector; ring
    rw [h.mixed F (by rw [hB]; rw [Nat.mul_add, Nat.mul_one] at hc; omega)]
  · rfl
theorem Blindless.c₁' : Packed.c₁' t y v' = Packed.c₁' t y v := by
  have w : combined (read v') y.r₀.1 y.l' = combined (read v) y.r₀.1 y.l' := weighed_congr _ fun z hz =>
    have r := hy.reads.2 z hz
    ⟨h.kept r.1, fun p hp => ⟨h.kept (r.2 p hp).1, h.kept (r.2 p hp).2⟩⟩
  have z : (y.l.zipIdx.map fun z => ∑ s ∈ range t.slots, read v' (z.1.z s) • (y.r₀.1 ^ (z.2 + 1) * y.σ ^ (s + 1))) =
      y.l.zipIdx.map fun z => ∑ s ∈ range t.slots, read v (z.1.z s) • (y.r₀.1 ^ (z.2 + 1) * y.σ ^ (s + 1)) :=
    List.map_congr_left fun z hz => sum_congr rfl fun s hs => by
      rw [show read v' (z.1.z s) = read v (z.1.z s) from
        h.kept ((hy.reads.1 z.1 (List.fst_mem_of_mem_zipIdx hz)).2.1 s (mem_range.1 hs))]
  simp only [Packed.c₁', plainPart, w, z]
theorem Blindless.c₃ (x : ℕ) : Packed.c₃ t y v' x = Packed.c₃ t y v x := by
  simp only [Packed.c₃, h.c₁ F hy, h.ch_false (show 0 ≤ 8 by omega), h.ch_false (show 8 ≤ 8 by omega)]
theorem Blindless.c₃' : Packed.c₃' t y v' = Packed.c₃' t y v := by
  simp only [Packed.c₃', h.c₁' F hy, h.masks.1, h.ch_true]
theorem Blindless.c₅ (x : ℕ) : Packed.c₅ t y v' x = Packed.c₅ t y v x := by simp only [Packed.c₅, h.c₃ F hy]
theorem Blindless.c₅' : Packed.c₅' t y v' = Packed.c₅' t y v := by simp only [Packed.c₅', h.c₃' F hy, h.masks.2]
theorem Blindless.fields (i : Party G) : field2 t y v' i = field2 t y v i ∧ field4 t y v' i = field4 t y v i := by
  constructor <;> funext e
  · simp only [field2, h.c₁ F hy, h.c₁' F hy, h.masks.1]
  · simp only [field4, h.c₃ F hy, h.c₃' F hy, h.masks.2]
end MoulinMajority.Packed.Ablation.Game.Fit
