import Common.Hops.Proof.TableName
import Graupel.Proof.UpPadBase
open Common.Hop Common.Hop.Moment
noncomputable section
namespace Graupel.Proof.Up.Pad
open Classical Finset Function Common

section
variable {M V : Type} [AddCommGroup V] {T : Cells M V} {n : M} {P : Finset Party} {μ : Party → Option V} {j : Party}
def Good (T : Cells M V) (n : M) (P : Finset Party) (μ : Party → Option V) : Prop := ∀ j ∈ P,
  (∀ k ∈ P.erase j, (T (cell n j k)).isSome ↔ (μ j).isSome ∨ (μ k).isSome) ∧ ∀ v, μ j = some v → v = sum T n P j
theorem Good.other (h : Good T n P μ) {T' : Cells M V} (e : ∀ a b, T' (cell n a b) = T (cell n a b)) : Good T' n P μ :=
  fun a ha => ⟨fun b hb => e a b ▸ (h a ha).1 b hb, fun v u => ((h a ha).2 v u).trans (sum_congr' fun b _ => (e a b).symm)⟩
theorem Good.step (h : Good T n P μ) (hj : j ∈ P) (ν : Cell M → PMF V) {r : V × Cells M V}
    (hr : r ∈ (lazyT ν (among call n P j) T).support) : Good r.2 n P (update μ j (some r.1)) := by
  obtain ⟨value, drawn, same⟩ := among_path ν n P j T hj r hr
  intro a ha
  by_cases c : a = j
  · subst c
    exact ⟨fun b hb => by simp [drawn b hb], fun v u => by rw [← value]; simpa using u.symm⟩
  rw [update_of_ne c]
  refine ⟨fun b hb => ?_, fun v u => ((h a ha).2 v u).trans (sum_congr' fun b hb => ?_)⟩
  · by_cases d : b = j
    · subst d
      rw [cell_comm n a b]
      simp [drawn a (mem_erase.2 ⟨c, ha⟩)]
    · rw [update_of_ne d, same _ fun k _ e => (cell_eq e).2.elim (c ·.1) (d ·.2)]
      exact (h a ha).1 b hb
  · obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (((h a ha).1 b hb).2 (.inl (by simp [u])))
    rw [e, grows _ _ r hr _ _ e]
theorem Good.last (h : Good T n P μ) (hj : j ∈ P) (all : ∀ k ∈ P.erase j, (μ k).isSome) :
    sum T n P j = -∑ k ∈ P.erase j, (μ k).getD 0 := by
  rw [eq_neg_iff_add_eq_zero, ← sum_sum T n P, ← add_sum_erase _ _ hj]
  refine congrArg _ (sum_congr rfl fun k hk => ?_)
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (all k hk)
  rw [e]; exact (h k (mem_of_mem_erase hk)).2 v e
end

variable {P : Setup} {l : List P.X} {T : Cells P.M P.V} {m : Memo P} {x : P.X} {j : Party}
theorem law_next (h : Good T (P.name x) (P.hon x) (m x)) (hj : j ∈ P.hon x) :
    lazy (fun _ => unif P.V) (among call (P.name x) (P.hon x) j) T = next P m x j := by
  unfold next
  cases e : m x j with
  | some v => rw [among_drawn _ _ _ _ _ hj fun k u => ((h j hj).1 k u).2 (.inl (by simp [e])), ← (h j hj).2 v e]; rfl
  | none =>
    rw [Option.elim]
    split_ifs with all
    · rw [among_drawn _ _ _ _ _ hj fun k u => ((h j hj).1 k u).2 (.inr (all k u)), h.last hj all]
    · refine among_unif _ _ _ hj {k ∈ (P.hon x).erase j | T (cell (P.name x) j k) = none} ?_ (filter_subset ..) T
        fun k u => by simp only [mem_filter, u, true_and]
      push Not at all
      obtain ⟨k, u, v⟩ := all
      refine ⟨k, mem_filter.2 ⟨u, by_contra fun c => ?_⟩⟩
      rcases ((h j hj).1 k u).1 (Option.isSome_iff_ne_none.2 c) with c | c
      exacts [by simp [e] at c, v c]
structure Tied (l : List P.X) (T : Cells P.M P.V) (m : Memo P) : Prop where
  good : ∀ x ∈ l, Good T (P.name x) (P.hon x) (m x)
  cells : ∀ z : Cell P.M, (∀ x ∈ l, P.name x ≠ z.1) → T z = none
  kept : ∀ x ∉ l, ∀ j, m x j = none
theorem Tied.log (h : Tied l T m) (one : ∀ y ∈ l, P.name y = P.name x → y = x) : Tied (x :: l) T m := by
  refine ⟨fun y hy => ?_, fun z u => h.cells z fun y hy => u y (by simp [hy]), fun y u => h.kept y fun v => u (by simp [v])⟩
  by_cases c : y ∈ l
  · exact h.good y c
  obtain rfl : y = x := by simpa [c] using hy
  refine fun a _ => ⟨fun b _ => ?_, fun v u => by simp [h.kept y c] at u⟩
  simp [h.kept y c, h.cells (cell (P.name y) a b) fun z hz e => c (one z hz e ▸ hz)]
theorem Tied.step (h : Tied l T m) (hx : x ∈ l) (one : ∀ y ∈ l, P.name y = P.name x → y = x) (hj : j ∈ P.hon x)
    {r : P.V × Cells P.M P.V} (hr : r ∈ (lazyT (fun _ => unif P.V) (among call (P.name x) (P.hon x) j) T).support) :
    Tied l r.2 (update m x (update (m x) j (some r.1))) := by
  obtain ⟨-, -, same⟩ := among_path _ _ _ j T hj r hr
  refine ⟨fun y hy => ?_, fun z u => ?_, fun y u a => ?_⟩
  · by_cases c : y = x
    · subst c; rw [update_self]; exact (h.good y hy).step hj _ hr
    · rw [update_of_ne c]; exact (h.good y hy).other fun a b => same _ fun k _ e => c (one y hy (cell_eq e).1)
  · exact (same z fun k _ e => u x hx (by rw [e]; rfl)).trans (h.cells z u)
  · rw [update_of_ne fun (e : y = x) => u (e ▸ hx)]; exact h.kept y u a
def reading (P : Setup) (c : P.X × Party) (l : List P.X) : Prog (Cell P.M) (fun _ => P.V) (P.V × List P.X) :=
  (·, c.1 :: l) <$> among call (P.name c.1) (P.hon c.1) c.2
theorem run_le (names : ∀ x y, P.name x = P.name y → x = y ∨ P.clash x y) (p : Prog (P.X × Party) (fun _ => P.V) Bool)
    (l : List P.X) (T : Cells P.M P.V) (m : Memo P) (T') (h : Tied l T m) :
    lazy (fun _ => unif P.V) (rest (reading P) (Clear P) p l) T true ≤
      lazy (V := Nothing) (fun e => e.elim) (rest (serve P) (fun s => Clear P s.1) p (l, m)) T' true := by
  induction p generalizing l T m with
  | ret b => exact le_rfl
  | draw d k ih => exact (bind_true ..).trans_le ((avg_le_avg fun b _ => ih b l T m h).trans_eq (bind_true ..).symm)
  | ask c k ih =>
    obtain ⟨x, j⟩ := c
    by_cases ok : Clear P (x :: l)
    swap
    · have now (c l) (u : ¬ Clear P (c.1 :: l)) : Leaves (¬ Clear P ·.2) (reading P c l) := leaves_map _ fun _ => u
      have less (c : P.X × Party) (l) (u : ¬ Clear P l) : ¬ Clear P (c.1 :: l) :=
        fun v => u fun a ha b hb => v a (by simp [ha]) b (by simp [hb])
      exact (dead (h := reading P) (fun c l u => now c l (less c l u)) (now (x, j) l ok) k T).trans_le zero_le
    have one : ∀ y ∈ x :: l, P.name y = P.name x → y = x := fun y hy e =>
      (names y x e).resolve_right (ok y hy x (by simp))
    have h' := h.log fun y hy => one y (by simp [hy])
    rw [rest_ask, rest_ask, lazy_bind, reading, lazyT_map, bind_true, avg_map, serve]
    split_ifs with hj
    · refine (avg_le_avg fun r hr => ih r.1 _ r.2 _ (h'.step (by simp) one hj hr)).trans (le_of_eq ?_)
      refine Eq.trans ?_ (bind_true ..).symm
      rw [← law_next (h'.good x (by simp)) hj, lazy_eq_map, avg_map]
      rfl
    · rw [among_out _ _ _ _ _ hj, avg_pure]
      exact ih 0 _ T m h'
theorem uniform : Uniform := fun P names B => by
  rw [real, ideal, chance_box, chance_box]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (run_le names (B ()) [] _ _ _ ⟨by simp, fun _ _ => rfl, fun _ _ _ => rfl⟩)
end Graupel.Proof.Up.Pad
