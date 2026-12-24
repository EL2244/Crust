import Graupel.Adaptive.Keygen.Proof.NetBack.Ratio
/-! # Part (b) on the lattice engine: the price of exact draws over all moves of the engine -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common
open Moulin.Engine (Crs Echo Coins Body Got Steps)
open Moulin.Engine.End (price)
open Net (World Seat Base Heard Cells)
open scoped ENNReal
variable {N : ℕ} (h : Seat N) (n : ℕ)

/-- The price of the draws that the parties other than h may still make. -/
def owes (w : World N) : ℝ≥0∞ := ∑ j ∈ univ.erase h, debt w j n
variable {h n} {w : World N} {j : Seat N} {i : ℕ}
theorem owes_congr {w' : World N} (e : ∀ j, j ≠ h → w'.runs j = w.runs j) : owes h n w' = owes h n w :=
  sum_congr rfl fun j m => by simp only [debt, e j (ne_of_mem_erase m)]
theorem owes_split (q : j ≠ h) {w' : World N} (e : ∀ k, k ≠ j → debt w' k n = debt w k n) :
    owes h n w' = debt w' j n + ∑ k ∈ (univ.erase h).erase j, debt w k n := by
  rw [owes, ← add_sum_erase _ _ (mem_erase.2 ⟨q, mem_univ j⟩)]
  exact congrArg _ (sum_congr rfl fun k m => e k (ne_of_mem_erase m))
theorem owes_after (q : j ≠ h) {a} (e : (w.runs j)[i]? = some a) : ∃ x, owes h n w = x + owed a ∧ ∀ d y,
    owes h n (w.after j i d y).2 = x + rest y.1 := by
  obtain ⟨x, p, u⟩ := debt_after (n := n) e
  refine ⟨x + ∑ k ∈ (univ.erase h).erase j, debt w k n, ?_, fun d y => ?_⟩
  · rw [owes_split q fun _ _ => rfl, p, add_right_comm]
  · rw [owes_split q (u d y).2, (u d y).1, add_right_comm]
/-- One step of a party other than h, from a world with the price b. -/
theorem settle_le (q : j ≠ h) {a} (e : (w.runs j)[i]? = some a) (d) (p : Steps (Base N) (Net.Ends N)) {b : ℝ≥0∞} (fin : b ≠ ⊤)
    (le : ∀ x, owes h n w = x + owed a → x + toll p.run ≤ b) :
    (∀ r ∈ (w.settle j i d p).support, owes h n r.2 ≤ b) ∧ ∀ G : Option (Body (Base N)) × World N → ℝ≥0∞,
      mean (w.settle j i d p) (fun r => grown (owes h n r.2) * G r) ≤ grown b * mean (settle w j i d p) G := by
  obtain ⟨x, p₁, u⟩ := owes_after (n := n) q e
  have l := le x p₁
  refine ⟨fun r m => ?_, fun G => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact (u d y).trans_le ((add_le_add_right (rest_le _ _ y hy) _).trans l)
  · rw [Net.settle_eq, settle_eq, mean_map, mean_map]
    simp only [u, grown_add, mul_assoc, mean_mul]
    exact (mul_le_mul_right (advance_le _ _ (ne_top_of_le_ne_top fin (le_add_self.trans l)) _) _).trans
      ((mul_assoc ..).symm.trans_le (mul_le_mul_left ((grown_add ..).symm.trans_le (grown_mono l)) _))
theorem owes_fresh (q : j ≠ h) (l : (w.runs j).length < n) : owes h n (w.fresh j) + Moulin.Engine.End.total price = owes h n w := by
  have e (k) (ne : k ≠ j) : debt (w.fresh j) k n = debt w k n := by simp only [debt, World.fresh, update_of_ne ne]
  rw [owes_split q e, owes_split (w' := w) q fun _ _ => rfl, add_right_comm]
  congr 1
  simp only [debt, World.fresh, update_self, List.length_append, List.length_singleton, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, owed, Option.elim_none, add_zero]
  rw [show n - (w.runs j).length = n - ((w.runs j).length + 1) + 1 by omega]
  push_cast; ring
variable {Q τ : Type} {R : Q → Type} (g : (x : Q) → τ → PMF (R x × τ))
/-- The program p on the table samplers keeps the price under b, and b pays for p' in its place. -/
def Pays (h : Seat N) (n : ℕ) (b : ℝ≥0∞) (p p' : Prog Q R (Option (Body (Base N)) × World N)) : Prop := ∀ t,
  (∀ r ∈ (lawWith g p t).support, owes h n r.1.2 ≤ b) ∧ ∀ G : (Option (Body (Base N)) × World N) × τ → ℝ≥0∞,
    mean (lawWith g p t) (fun r => grown (owes h n r.1.2) * G r) ≤ grown b * mean (lawWith g p' t) G
variable {g} {b : ℝ≥0∞}
theorem Pays.same {p} (e : ∀ t, ∀ r ∈ (lawWith g p t).support, owes h n r.1.2 ≤ b) : Pays g h n b p p := fun t =>
  ⟨e t, fun _ => (mean_mono _ fun r m => mul_le_mul_left (grown_mono (e t r m)) _).trans_eq (mean_mul ..)⟩
theorem Pays.pure {y : Option (Body (Base N)) × World N} (e : owes h n y.2 ≤ b) : Pays g h n b (pure y) (pure y) :=
  .same fun _ _ m => by rw [mem_lawWith_pure.1 m]; exact e
theorem Pays.bind {α : Type} (u : Prog Q R α) {f f' : α → Prog Q R _} (e : ∀ a, Pays g h n b (f a) (f' a)) :
    Pays g h n b (u >>= f) (u >>= f') := fun t =>
  ⟨fun r m => let ⟨a, _, m⟩ := mem_lawWith_seq.1 m; (e a.1 a.2).1 r m, fun G => by
    rw [mean_lawWith_seq, mean_lawWith_seq, ← mean_mul]; exact mean_mono _ fun a _ => (e a.1 a.2).2 G⟩
theorem Pays.sample {μ μ' : PMF _} (e : (∀ r ∈ μ.support, owes h n r.2 ≤ b) ∧ ∀ G : Option (Body (Base N)) × World N → ℝ≥0∞,
    mean μ (fun r => grown (owes h n r.2) * G r) ≤ grown b * mean μ' G) : Pays g h n b (sample μ) (sample μ') := fun t =>
  ⟨fun r m => e.1 _ (mem_lawWith_sample.1 m).1, fun G => by rw [lawWith_sample, lawWith_sample, mean_map, mean_map]; exact e.2 _⟩
/-- **A start or a reply**, where start and step are the moves of h. -/
theorem engine_pays (s : Crs (Base N)) (C toss) (start : ℕ → World N → Prog Q R _) (step : ℕ → Heard N → Got (Base N) → Net.Run N → World N → Prog Q R _)
    (one : ∀ i w t, ∀ r ∈ (lawWith g (start i w) t).support, ∀ j, j ≠ h → r.1.2.runs j = w.runs j)
    (two : ∀ i r x a w t, ∀ y ∈ (lawWith g (step i r x a w) t).support, ∀ j, j ≠ h → y.1.2.runs j = w.runs j) (fin : owes h n w ≠ ⊤) (y) :
    Pays g h n (owes h n w) (Net.engine N n C toss (fun j i w => if j ≠ h then sample (Net.begin N s j i w) else start i w)
        (fun j i r x a w => if j ≠ h then sample (Net.goes N j i r x a w) else step i r x a w) y w)
      (Net.engine N n C toss (fun j i w => if j ≠ h then sample ((begin N s j i w).map (·.2)) else start i w)
        (fun j i r x a w => if j ≠ h then sample (goes N j i r x a w) else step i r x a w) y w) := by
  rcases y with j | ⟨j, i, r, held⟩ <;> simp only [Net.engine]
  · split_ifs with l q
    · rw [begin_eq]
      refine .sample (settle_le q (a := ⟨[], none, none⟩) (by simp [World.fresh]) [] (entire j s) fin fun x e => ?_)
      rw [← owes_fresh q l.2, e]
      exact add_le_add le_self_add (entire_le ..)
    · obtain rfl := not_not.1 q
      exact .same fun t r m => (owes_congr fun k ne => (one _ _ t r m k ne).trans (update_of_ne ne ..)).le
    · exact .pure le_rfl
  rcases run : (w.runs j)[i]? with _ | a
  · exact .pure le_rfl
  rw [Option.filter_some]
  split_ifs with safe q
  rotate_left 2
  · exact .pure le_rfl
  · exact .pure le_rfl
  all_goals
    simp only [Option.elim_some]
    rcases wait : a.wait with _ | ⟨e, k⟩
    · exact .pure le_rfl
    simp only [Option.elim_some]
    split_ifs
  · refine .bind _ fun x => .sample ?_
    rw [Net.goes, goes, wait]
    exact settle_le q run _ _ fin fun z e => e ▸ add_le_add_right (by rw [owed, wait]; exact le_iSup (fun r => toll (k r).run) _) _
  · obtain ⟨x, p, u⟩ := owes_after (n := n) q run
    exact .pure ((owes_congr fun _ _ => rfl).trans_le ((u a.dg (.inl none, [])).trans_le (p ▸ add_le_add_right zero_le _)))
  · exact .bind _ fun x => .same fun t y m => (owes_congr (two _ _ _ _ _ t y m)).le
  · obtain rfl := not_not.1 q
    exact .pure (owes_congr fun k ne => update_of_ne ne ..).le
theorem owes_start (h : Seat N) (n : ℕ) : grown (owes h n (empty N)) ≤ .ofReal (Real.exp (N * n * 2 ^ (-75.79 : ℝ))) ∧ owes h n (empty N) ≠ ⊤ := by
  have le : owes h n (empty N) ≤ .ofReal (N * n * 2 ^ (-75.79 : ℝ)) := by
    refine (sum_le_card_nsmul _ _ ((n : ℝ≥0∞) * .ofReal (2 ^ (-75.79 : ℝ))) fun j _ => ?_).trans ?_
    · simp only [debt, empty, List.length_nil, Nat.sub_zero, List.map_nil, List.sum_nil, add_zero]
      exact mul_le_mul_right (Moulin.Engine.End.built.2.trans (ENNReal.ofReal_le_ofReal (by gcongr <;> norm_num))) _
    · rw [nsmul_eq_mul, mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      exact mul_le_mul_left (by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin N)) _
  refine ⟨(grown_mono le).trans_eq ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top le⟩
  rw [grown, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
end Graupel.Adaptive.Keygen.NetBack
