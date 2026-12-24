import Common.Hops.Proof.Eval
import Graupel.Adaptive.Whole.Proof.BoxPadEarly
/-! # Pairwise pads: means over the pads that the ideal game has not fixed -/
noncomputable section
namespace Graupel.Falls.Pad
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Proof.Up
open scoped ENNReal
variable {S : Setup} {H H' : S.X → Finset Party} {w w' : S.X → Mat S → ℝ≥0∞} {K K' : Written S → ℝ≥0∞}

/-- The mean of K, with the weights w, over the pads among the signers H x of each listed input x. -/
def lift (H : S.X → Finset Party) (w : S.X → Mat S → ℝ≥0∞) : List S.X → (Written S → ℝ≥0∞) → Written S → ℝ≥0∞
  | [], K, W => K W
  | x :: l, K, W => mean (unif (Mat S)) fun E => w x E * lift H w l K (glue (S.name x) (H x) E W)
theorem lift_congr : ∀ {l : List S.X}, (∀ y ∈ l, H y = H' y ∧ w y = w' y) → ∀ W, lift H w l K W = lift H' w' l K W
  | [], _, _ => rfl
  | x :: l, h, W => by
    simp only [lift, (h x (by simp)).1, (h x (by simp)).2, lift_congr (l := l) fun y m => h y (by simp [m])]
theorem lift_le : ∀ {l : List S.X} {W}, (∀ W', (∀ z, (∀ y ∈ l, ¬ Inside (S.name y) (H y) z) → W' z = W z) → K W' ≤ K' W') →
    lift H w l K W ≤ lift H w l K' W
  | [], W, h => h W fun _ _ => rfl
  | x :: l, _, h => mean_mono _ fun _ _ => mul_le_mul_right (lift_le fun W' u => h W' fun z v =>
      (u z fun y m => v y (by simp [m])).trans (if_neg (v x (by simp)))) _
theorem lift_mean {β : Type} (d : PMF β) (K : β → Written S → ℝ≥0∞) : ∀ (l : List S.X) W,
    lift H w l (fun W => mean d fun a => K a W) W = mean d fun a => lift H w l (K a) W
  | [], _ => rfl
  | x :: l, W => by simp only [lift, lift_mean d K l, ← mean_mul]; exact mean_comm ..
theorem lift_const (c : ℝ≥0∞) : ∀ {l : List S.X} (W), (∀ y ∈ l, mean (unif (Mat S)) (w y) ≤ 1) → lift H w l (fun _ => c) W ≤ c
  | [], _, _ => le_rfl
  | x :: l, _, h => (mean_mono _ fun _ _ => mul_le_mul_right (lift_const c _ fun y m => h y (by simp [m])) _).trans
      ((mean_mul_const ..).trans_le (mul_le_of_le_one_left' (h x (by simp))))
theorem lift_zero : ∀ (l : List S.X) W, lift H w l (fun _ => 0) W = 0
  | [], _ => rfl
  | x :: l, W => by simp [lift, lift_zero l]
theorem glue_comm {n n' : S.M} (h : n ≠ n') (P P' E E') (W : Written S) :
    glue n P E (glue n' P' E' W) = glue n' P' E' (glue n P E W) := funext fun z => by
  unfold glue; split_ifs with a b; exacts [absurd (a.1.symm.trans b.1) h, rfl, rfl, rfl]
theorem lift_glue {n : S.M} (P E) : ∀ {l : List S.X} (W), (∀ y ∈ l, S.name y ≠ n) →
    lift H w l (fun W => K (glue n P E W)) W = lift H w l K (glue n P E W)
  | [], _, _ => rfl
  | x :: l, W, h => by
    simp only [lift, lift_glue P E (l := l) _ fun y m => h y (by simp [m]), glue_comm (h x (by simp))]
abbrev Named (l : List S.X) : Prop := l.Pairwise (S.name · ≠ S.name ·)
theorem lift_perm {l l' : List S.X} (p : l.Perm l') (h : Named l) : ∀ W, lift H w l K W = lift H w l' K W := by
  induction p with
  | nil => exact fun _ => rfl
  | cons x _ ih => intro W; simp only [lift, ih (List.pairwise_cons.1 h).2]
  | swap x y l =>
    intro W
    simp only [lift, ← mean_mul, glue_comm ((List.pairwise_cons.1 h).1 x (by simp))]
    exact (mean_comm ..).trans (congrArg _ (funext fun _ => congrArg _ (funext fun _ => mul_left_comm ..)))
  | trans p _ ih ih' => exact fun W => (ih h W).trans (ih' (p.pairwise h Ne.symm) W)
theorem Named.erase {l : List S.X} (h : Named l) {x} (m : x ∈ l) : ∀ y ∈ l.erase x, S.name y ≠ S.name x :=
  fun y u => ((List.pairwise_cons.1 ((List.perm_cons_erase m).pairwise h Ne.symm)).1 y u).symm

/-! ## Values at a fixed table -/
variable (g : Cell S → S.G)
def above (W : Written S) (z : Cell S) : S.G := (W z).getD (g z)
def total (G : Cell S → S.G) (n : S.M) (P : Finset Party) (j : Party) : S.G :=
  ∑ k, signed j k (if j ∈ P ∧ k ∈ P.erase j then G (n, min j k, max j k) else 0)
theorem eval_reads (W : Written S) (z) : eval g (reads W z) = above g W z := by unfold reads above; cases W z <;> rfl
theorem draw_reads (W : Written S) (z) : NoDraw (reads W z) := by unfold reads; cases W z; exacts [noDraw_call _, trivial]
section
variable (r : Cell S → Prog (Cell S) (fun _ => S.G) S.G) (n : S.M) (P : Finset Party) (j : Party)
theorem eval_among : eval g (among r n P j) = total (fun z => eval g (r z)) n P j := by
  simp only [among, eval_map, eval_each, total, apply_ite (Hop.eval g), eval_pure]
theorem draw_among (h : ∀ z, NoDraw (r z)) : NoDraw (among r n P j) :=
  noDraw_map _ (noDraw_each fun k => by split_ifs; exacts [h _, trivial])
end
theorem draw_answer (x : Call S) (b : Book S.X) : NoDraw (answer x b) := by
  cases x
  · exact draw_among _ _ _ _ noDraw_call
  · exact noDraw_each fun j => by split_ifs; exacts [draw_among _ _ _ _ noDraw_call, trivial]
  · exact noDraw_call _
  all_goals trivial
theorem total_eq (G : Cell S → S.G) (n : S.M) {P : Finset Party} {j : Party} (h : j ∈ P) :
    total G n P j = ∑ k ∈ P.erase j, signed j k (G (n, min j k, max j k)) := by
  rw [total, ← sum_subset (subset_univ (P.erase j)) fun k _ u => by rw [if_neg fun c => u c.2, Up.Pad.signed_zero]]
  exact sum_congr rfl fun k u => by rw [if_pos ⟨h, u⟩]
/-- A pad is the sum over the honest signers plus the sum over those that are out. -/
theorem total_split {n : S.M} {P D : Finset Party} (sub : D ⊆ P) {j : Party} (h : j ∈ P \ D) {E W W'}
    (e : ∀ z : Cell S, z.1 = n → W' z = glue n (P \ D) E W z) :
    total (above g W') n P j = ins E (P \ D) j + total (above g W) n (insert j D) j := by
  have ⟨h1, h2⟩ := mem_sdiff.1 h
  have u : P.erase j = (P \ D).erase j ∪ D := by
    ext k; simp only [mem_erase, mem_union, mem_sdiff]
    exact ⟨fun c => (Classical.em (k ∈ D)).elim .inr fun d => .inl ⟨c.1, c.2, d⟩,
      fun c => c.elim (fun c => ⟨c.1, c.2.1⟩) fun c => ⟨fun v => h2 (v ▸ c), sub c⟩⟩
  rw [total_eq _ _ h1, total_eq _ _ (mem_insert_self ..), erase_insert h2, u,
    sum_union (disjoint_left.2 fun k a => (mem_sdiff.1 (mem_of_mem_erase a)).2), ins]
  refine congrArg₂ _ (sum_congr rfl fun k a => ?_) (sum_congr rfl fun k a => ?_)
  · have m := mem_of_mem_erase a
    rw [above, e _ rfl, glue, if_pos]; · rfl
    rcases lt_or_gt_of_ne (ne_of_mem_erase a) with l | l
    · simpa only [Inside, min_eq_right l.le, max_eq_left l.le, true_and] using ⟨m, h, l⟩
    · simpa only [Inside, min_eq_left l.le, max_eq_right l.le, true_and] using ⟨h, m, l⟩
  · rw [above, above, e _ rfl, glue, if_neg]
    rintro ⟨-, b, c, -⟩
    rcases le_total j k with l | l
    · exact (mem_sdiff.1 (max_eq_right l ▸ c)).2 a
    · exact (mem_sdiff.1 (min_eq_right l ▸ b)).2 a

/-! ## The weights -/
def rank (P D : Finset Party) : ℕ := if P ⊆ D then #P - 1 else #(P ∩ D)
/-- The pads among P give the sums v at the signers D that have sent. -/
def weight (P D : Finset Party) (v : Party → S.G) (E : Mat S) : ℝ≥0∞ := size S.G ^ rank P D * ind (∀ k ∈ P ∩ D, ins E P k = v k)
theorem weight_le (P D : Finset Party) (v : Party → S.G) : mean (unif (Mat S)) (weight P D v) ≤ 1 := by
  unfold weight rank
  split_ifs with c
  · rcases P.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · rw [← mass hi v _ Subset.rfl, card_erase_of_mem hi]
      exact mean_mono _ fun E _ => mul_le_mul_right (ind_mono fun u k m =>
        u k (mem_inter.2 ⟨mem_of_mem_erase m, c (mem_of_mem_erase m)⟩)) _
  · obtain ⟨i, hi, n⟩ := not_subset.1 c
    exact (mass hi v _ fun k m => mem_erase.2 ⟨fun e => n (e ▸ (mem_inter.1 m).2), (mem_inter.1 m).1⟩).le
variable {P D : Finset Party} {i j : Party} {v : Party → S.G} {E : Mat S}
theorem weight_empty (h : P.Nonempty) : weight P ∅ v E = 1 := by
  simp [weight, rank, h.ne_empty]
theorem card_last (n : j ∉ D) (l : P.erase j ⊆ D) : P ∩ D = P.erase j := by
  ext k; simp only [mem_inter, mem_erase]
  exact ⟨fun c => ⟨fun e => n (e ▸ c.2), c.1⟩, fun c => ⟨c.2, l (mem_erase.2 c)⟩⟩
theorem weight_last (hj : j ∈ P) (n : j ∉ D) (l : P.erase j ⊆ D) (Φ : S.G → ℝ≥0∞) : let y := -∑ k ∈ P.erase j, v k
    weight P D v E * Φ (ins E P j) ≤ weight P (insert j D) (update v j y) E * Φ y := by
  intro y
  have all : P ⊆ insert j D := fun k m => mem_insert.2 ((Classical.em (k = j)).imp id fun c => l (mem_erase.2 ⟨c, m⟩))
  rw [weight, weight, rank, rank, if_neg fun c => n (c hj), if_pos all, card_last n l, card_erase_of_mem hj]
  by_cases c : ∀ k ∈ P.erase j, ins E P k = v k
  swap; · simp only [ind_neg c, mul_zero, zero_mul, zero_le]
  have e : ins E P j = y := by
    rw [eq_neg_iff_add_eq_zero, ← sum_ins E P, ← add_sum_erase _ _ hj, sum_congr rfl c]
  rw [ind_pos c, ind_pos fun k m => ?_, e]
  by_cases d : k = j
  · rw [d, update_self, e]
  · rw [update_of_ne d, c k (mem_erase.2 ⟨d, (mem_inter.1 m).1⟩)]
theorem weight_next (hj : j ∈ P) (n : j ∉ D) (l : ¬ P.erase j ⊆ D) (Φ : S.G → ℝ≥0∞) :
    weight P D v E * Φ (ins E P j) = mean (unif S.G) fun y => weight P (insert j D) (update v j y) E * Φ y := by
  have no : ¬ P ⊆ insert j D := fun c => l fun k m => (mem_insert.1 (c (mem_of_mem_erase m))).resolve_left (ne_of_mem_erase m)
  have n' : j ∉ P ∩ D := fun c => n (mem_inter.1 c).2
  rw [← one (ins E P j) fun y => weight P D v E * Φ y]
  refine congrArg _ (funext fun y => ?_)
  rw [weight, weight, rank, rank, if_neg fun c => n (c hj), if_neg no, inter_insert_of_mem hj, card_insert_of_notMem n',
    ind_congr (p := ∀ k ∈ insert j _, _) (p' := y = ins E P j ∧ ∀ k ∈ P ∩ D, ins E P k = v k), ind_and]
  · ring
  · simp only [forall_mem_insert, update_self]
    exact and_congr eq_comm (forall₂_congr fun k m => by rw [update_of_ne fun (c : k = j) => n' (c ▸ m)])
theorem weight_all (hj : j ∈ P) (Φ : (Party → S.G) → ℝ≥0∞) (h : ∀ y y', (∀ k ∈ P, y k = y' k) → Φ y = Φ y') :
    Φ (ins E P) ≤ mean (unif (Party → S.G)) fun u => let y := update u j (-∑ k ∈ P.erase j, u k); weight P P y E * Φ y := by
  rw [← one_mul (Φ _), ← agree (ins E P) (P.erase j), ← mean_mul_const]
  refine mean_mono _ fun u _ => ?_
  by_cases c : ∀ k ∈ P.erase j, u k = ins E P k
  swap; · simp only [ind_neg c, mul_zero, zero_mul, zero_le]
  have e (k) (m : k ∈ P) : ins E P k = update u j (-∑ k ∈ P.erase j, u k) k := by
    by_cases d : k = j
    · rw [d, update_self, eq_neg_iff_add_eq_zero, ← sum_ins E P, ← add_sum_erase _ _ hj, sum_congr rfl c]
    · rw [update_of_ne d, c k (mem_erase.2 ⟨d, m⟩)]
  simp only [weight, rank, if_true, inter_self, card_erase_of_mem hj, ind_pos c, ind_pos e, h _ _ e, le_refl]
/-- The weight once the pads of i are fixed to e. -/
theorem weight_drop (hi : i ∈ P) (ne : (P.erase i).Nonempty) (e : Party → S.G) :
    weight P D v (merge i (P.erase i) e E) ≤
      mean (if i ∈ D then .pure (v i) else if P.erase i ⊆ D then .pure (-∑ k ∈ P.erase i, v k) else unif S.G) fun u =>
        size S.G * ind (∑ k ∈ P.erase i, signed i k (e k) = u) * weight (P.erase i) D (fun k => v k + signed i k (e k)) E := by
  by_cases c : ∀ k ∈ P ∩ D, ins (merge i (P.erase i) e E) P k = v k
  swap; · simp only [weight, ind_neg c, mul_zero, zero_le]
  have c' (k) (m : k ∈ P.erase i ∩ D) : ins E (P.erase i) k = v k + signed i k (e k) := by
    rw [← c k (mem_inter.2 ⟨mem_of_mem_erase (mem_inter.1 m).1, (mem_inter.1 m).2⟩), ins_merge hi (mem_inter.1 m).1, sub_add_cancel]
  have k1 := card_pos.2 ne
  have k2 := card_erase_of_mem hi
  simp only [weight, ind_pos c, ind_pos c', mul_one]
  split_ifs with a b
  · rw [mean_pure, ind_pos ((ins_merge_self ..).symm.trans (c i (mem_inter.2 ⟨hi, a⟩))), mul_one, ← pow_succ']
    refine le_of_eq (congrArg _ ?_)
    have : P ⊆ D ↔ P.erase i ⊆ D := ⟨(erase_subset ..).trans, fun u k m => (Classical.em (k = i)).elim (· ▸ a) fun d => u (mem_erase.2 ⟨d, m⟩)⟩
    have k3 := card_erase_of_mem (mem_inter.2 ⟨hi, a⟩)
    have k4 := card_pos.2 ⟨i, mem_inter.2 ⟨hi, a⟩⟩
    simp only [rank, this, erase_inter]; split_ifs <;> omega
  · rw [mean_pure, ind_pos, mul_one, ← pow_succ', rank, rank, if_neg fun u => a (u hi), if_pos b, card_last a b]
    · exact le_of_eq (congrArg _ (by omega))
    · rw [eq_neg_iff_add_eq_zero, add_comm, ← sum_add_distrib, ← sum_ins E (P.erase i)]
      exact sum_congr rfl fun k m => (c' k (mem_inter.2 ⟨m, b m⟩)).symm
  · simp only [eq_comm (a := ∑ k ∈ P.erase i, signed i k (e k))]
    rw [one _ fun _ => _, rank, rank, if_neg fun u => a (u hi), if_neg b, erase_inter, erase_eq_of_notMem fun u => a (mem_inter.1 u).2]
end Graupel.Falls.Pad
