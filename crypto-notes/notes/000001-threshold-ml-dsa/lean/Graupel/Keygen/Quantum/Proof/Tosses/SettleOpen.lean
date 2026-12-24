import Graupel.Keygen.Quantum.Proof.Tosses.SettleInv
/-! # A late opening in the box and in the ideal form -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted.Settle
open Common Common.Hop Classical Function Finset
open scoped ENNReal
variable {P : Plan} {Φ : Strings P} {g : Tables Φ} {n₀ n : ℕ} {z z' : State P} {t : Box Φ} {s : P.S} {j : P.Id} {k : P.κ} {c : P.Fp × P.W}

theorem sum_sort (S : Finset P.Id) (f : P.Id → P.M) : ((S.sort (· ≤ ·)).map f).sum = ∑ i ∈ S, f i := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
theorem law_piece (z : State P) (s k i) : lawWith (onCells g) (piece z s k i) () = .pure (pieceOf g z s k i, ()) := by
  unfold piece pieceOf
  split_ifs
  · rw [lawWith_map, lawWith_map, gives_right, PMF.pure_map, PMF.pure_map]
  · rw [lawWith_map, lawWith_call, onCells, PMF.pure_map]
/-- All late holders have opened their listed commitments on the view k. -/
def Full (z : State P) (s : P.S) (k : P.κ) : Prop := ∀ i ∈ P.late s, z.opened (s, i) = some k ∧ (z.vowed (s, i)).map (·.1) = some (P.list s k i)
theorem mean_opening (v u) (F : (P.Rnd × State P) × Unit → ℝ≥0∞) : mean (lawWith (onCells g) (opening s j k c v u z) ()) F =
    mean (unif P.Rnd) fun r => mean (unif P.W) fun y => let w := wrote z s j k c (r, y)
      F ((r, if Full w s k then settled w s k (totalOf g w s k) v u else w), ()) := by
  unfold opening
  rw [lawWith_sample_seq, mean_bind]
  refine mean_congr _ fun r _ => ?_
  rw [lawWith_sample_seq, mean_bind]
  refine mean_congr _ fun y _ => ?_
  by_cases h : Full (wrote z s j k c (r, y)) s k
  · dsimp only
    rw [if_pos h]
    erw [if_pos h, lawWith_seq, law_mapM _ fun i _ => law_piece (wrote z s j k c (r, y)) s k i, PMF.pure_bind, lawWith_pure, mean_pure]
    rfl
  · dsimp only
    rw [if_neg h]
    erw [if_neg h, lawWith_pure, mean_pure]
    rfl
theorem last_iff (e : Good g n₀ n z t z') (y) : Last z s j k c ↔ Full (wrote z' s j k c y) s k := by
  refine forall₂_congr fun i _ => ?_
  split_ifs with h
  · subst h; simp [opened_self, vowed_self]
  · have : (s, i) ≠ (s, j) := fun x => h (Prod.mk.inj x).2
    rw [opened_ne this, vowed_ne this, e.opened, e.vowed]
theorem law_other (e : Good g n₀ n z t z') (last : Last z s j k c) {i} (ne : i ≠ j) :
    lawWith (inBox g n₀) (other Φ z s k i) t = .pure (pieceOf g z' s k i, t) := by
  unfold other pieceOf
  split_ifs with late
  · have h := last i late
    rw [if_neg ne, e.opened] at h
    obtain ⟨c', r, h⟩ := e.shown _ _ _ h.1
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (e.written _ _ _ _ late h)
    simp [vals, e.com, e.vowed, h, hy]
  · simp [lawWith, inBox_side, cells]
theorem total_last (late : j ∈ P.late s) (listed : c = P.list s k j) (y : P.Rnd × P.W) : totalOf g (wrote z' s j k c y) s k =
    ((((P.who s).erase j).sort (· ≤ ·)).map (pieceOf g z' s k)).sum + P.enc.symm (c.2 - y.2) := by
  rw [totalOf, sum_sort, sum_sort, ← sum_erase_add _ _ (P.among s late)]
  congr 1
  · refine sum_congr rfl fun i hi => pieceOf_congr g (fun _ => vowed_ne ?_) fun r => com_ne ?_ <;>
      exact fun x => ne_of_mem_erase hi (by cases x; rfl)
  · simp [pieceOf, late, vals, vowed_self, com_self, listed]
theorem mean_write (s : P.S) (m : P.M) (T : Spot P → Option Φ.Y) (G : (Spot P → Option Φ.Y) → ℝ≥0∞) :
    mean (unif (Fin (spots s m).length → Φ.Y)) (fun y => G (Redraw.write T (spots s m) y)) =
      mean (unif Φ.Y) fun a => mean (unif Φ.Y) fun b => G (marked T s m a b) := by
  by_cases seed : P.seeded s
  · rw [mean_write_two (l := spots s m) (if_pos seed) T G]; simp only [marked, if_pos seed]; congr!
  · rw [mean_write_one (l := spots s m) (if_neg seed) T G]; simp only [marked, if_neg seed, mean_const]; congr!
theorem mean_inside {α β γ δ : Type} (p : PMF α) (q : PMF β) (p' : PMF γ) (q' : PMF δ) (G : α → β → γ → δ → ℝ≥0∞) :
    (mean p fun a => mean q fun b => mean p' fun x => mean q' fun y => G a b x y) =
      mean p' fun x => mean q' fun y => mean p fun a => mean q fun b => G a b x y :=
  (mean_congr _ fun _ _ => (mean_comm ..).trans (mean_congr _ fun _ _ => mean_comm ..)).trans
    ((mean_comm ..).trans (mean_congr _ fun _ _ => mean_comm ..))
/-- The opening costs n₀ / card M at most. -/
theorem opens_le (e : Good g n₀ (n + 1) z t z') (old : z'.vowed (s, j) = some (c, none))
    {F : (P.Rnd × P.W) × Box Φ → ℝ≥0∞} {F' : (P.Rnd × State P) × Unit → ℝ≥0∞} (one : ∀ r, F r ≤ 1)
    (next : ∀ y t' w', Good g n₀ n (wrote z s j k c y) t' w' → F (y, t') ≤ F' ((y.1, w'), ())) :
    mean (lawWith (inBox g n₀) ((setting Φ).opens s j k c z) t) F ≤
      (mean P.μ fun v => mean P.ν fun u => mean (lawWith (onCells g) (opening s j k c v u z') ()) F') + n₀ / Fintype.card P.M := by
  have late := e.pending _ _ _ old
  simp only [mean_opening, setting, lawWith, mean_bind, mean_lawWith_map]
  by_cases last : Last z s j k c
  swap
  · have part (y) : ¬ Full (wrote z' s j k c y) s k := mt (last_iff e y).2 last
    simp only [if_neg last, part, if_false, mean_const, mean_lawWith_sample]
    exact le_add_right (mean_mono _ fun r _ => mean_mono _ fun y _ => next (r, y) _ _ ((e.wrote old _).less (Nat.le_succ _)))
  have listed : c = P.list s k j := by simpa using last j late
  set rest := ((((P.who s).erase j).sort (· ≤ ·)).map (pieceOf g z' s k)).sum
  have room : t.1 < n₀ := by have := e.room; omega
  have full (y) : Full (wrote z' s j k c y) s k := (last_iff e y).1 last
  simp only [if_pos last, full, if_true, lawWith_seq,
    law_mapM _ fun i hi => law_other e last (ne_of_mem_erase ((mem_sort _).1 hi)), PMF.pure_bind, lawWith,
    inBox_set g room (spots_mass s _ _), mean_bind, mean_map, mean_pure, Option.elim, lawWith_pure, ← Φ.ha, ← Φ.hb]
  rw [mean_inside, ← mean_add_const]
  refine mean_mono _ fun r _ => ?_
  refine (mean_le_add_bad _ (B := fun y => rest + P.enc.symm (c.2 - y) ∈ {m | t.2 (.inr m) ≠ none}) (fun y => mean_le_one _ fun _ => one _)
    fun y _ fresh => ?_).trans (add_le_add_right ?_ _)
  · have good (a b) := (e.wrote (k := k) old (r, y)).settle (full (r, y))
      (fun _ => by rw [total_last late listed]; exact not_not.1 fresh) a b
    simp only [total_last late listed] at good ⊢
    exact (mean_write s _ t.2 fun T => F ((r, y), t.1 + 1, T)).trans_le (mean_mono _ fun a _ => mean_mono _ fun b _ => next (r, y) _ _ (good a b))
  · have := mean_unif_congr (((Equiv.subLeft c.2).trans P.enc.symm).trans (Equiv.addLeft rest)) fun m => ind (m ∈ {m | t.2 (.inr m) ≠ none})
    exact this.trans_le (mean_unif_set _ _ (e.seeds.trans (Nat.cast_le.2 room.le)))
end MoulinUnaided.EngineWire.Tosses.Lifted.Settle
