import Refine.GlazeLasting.Proof.Arith.Residues
/-! # Scatter, groups and inner products in lanes -/
noncomputable section
namespace Refine.GlazeLasting.Arith.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open MoulinUnaided.Ring (big three lt64)

theorem scatter_spec {y w} (x : Slice zq.Zq) (first step : Usize) (hy : IsFour (2 ^ 32) y w) (h0 : 0 < step.val) (h : first.val + step.val * 3 ≤ Usize.max) :
    zq.four.Four.scatter y x first step ⦃ r => r.length = x.length ∧ (∀ l < 4, first.val + step.val * l < x.length → IsZ r.val[first.val + step.val * l]! (w l)) ∧
      ∀ i, (∀ l < 4, i ≠ first.val + step.val * l) → r.val[i]! = x.val[i]! ⦄ := by
  unfold zq.four.Four.scatter zq.four.Four.scatter_loop
  refine spec_bind (residues_spec hy) fun f hf => ?_
  rw [lanes_eq]
  refine index_loop _ (fun m (r : Slice zq.Zq) => r.length = x.length ∧ (∀ l < m, first.val + step.val * l < x.length → IsZ r.val[first.val + step.val * l]! (w l)) ∧
      ∀ i, (∀ l < m, i ≠ first.val + step.val * l) → r.val[i]! = x.val[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e ⟨h1, h2, h3⟩
    simp only [zq.four.Four.scatter_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx f k hk]
    rw [four_val] at hk
    have m : step.val * k.val ≤ step.val * 3 := Nat.mul_le_mul_left _ (by omega)
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    split
    · have lt : first.val + step.val * k.val < r.val.length := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      step as ⟨s, hs⟩
      refine ⟨_, rfl, by simpa [hs] using h1, fun l hl hl' => ?_, fun n hn => ?_⟩
      · rw [hs, Slice.set_val_eq, get_set _ _ _ _ (by omega), hj, hi]
        by_cases c : l = k.val
        · subst c; rw [if_pos rfl]; exact hf _ hk
        · rw [if_neg fun e => c (Nat.eq_of_mul_eq_mul_left h0 (by omega))]; exact h2 l (by omega) hl'
      · rw [hs, Slice.set_val_eq, get_set _ _ _ _ (by omega), hj, hi, if_neg (hn _ (by omega))]
        exact h3 n fun l hl => hn l (by omega)
    · have lt : x.val.length ≤ first.val + step.val * k.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, h1, fun l hl hl' => h2 l ?_ hl', fun n hn => h3 n fun l hl => hn l (by omega)⟩
      by_contra c
      rw [show l = k.val by omega] at hl'; scalar_tac
  · intro it it' r e h1
    simp only [zq.four.Four.scatter_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [four_val] at h1; exact h1⟩
theorem IsSums.to {b b' x u v} (h : IsSums b x u) (e : b ≤ b') (e' : ∀ l < 4, u l = v l) : IsSums b' x v :=
  fun l hl => ⟨fun i hi => ((h l hl).1 i hi).trans e, (h l hl).2.trans (e' l hl)⟩
theorem IsFour.to {b b' x u v} (h : IsFour b x u) (e : b ≤ b') (e' : ∀ l < 4, u l = v l) : IsFour b' x v :=
  fun l hl => ⟨fun i hi => ((h l hl).1 i hi).trans_le e, (h l hl).2.trans (e' l hl)⟩
theorem times_spec {x y u v} (hx : IsFour (2 ^ 32) x u) (hy : IsFour (2 ^ 27) y v) :
    zq.four.Four.times x y ⦃ r => IsFour (2 ^ 27 + 2 ^ 8) r fun l => u l * v l ⦄ :=
  spec_bind (add_product_four sums_zero hx hy (by norm_num)) fun _ h =>
    spec_mono (reduce_four h (by norm_num)) fun _ h => IsFour.to h le_rfl fun _ _ => zero_add _
theorem group_spec {v} (x : Slice zq.Zq) (out : Slice zq.four.Four) (hx : AreZ x.val v) (h : x.length / 4 ≤ out.length) (h' : 4 * out.length + 4 ≤ Usize.max) :
    zq.four.group x out ⦃ r => r.length = out.length ∧ AreFour (2 ^ 27) r.val fun g l => v.getD (4 * g + l) 0 ⦄ := by
  have hl := List.Forall₂.length_eq hx
  let I (m : ℕ) (r : Slice zq.four.Four) : Prop := r.length = out.length ∧ ∀ g < m, IsFour (2 ^ 27) r.val[g]! fun l => v.getD (4 * g + l) 0
  have put {g : Usize} {r : Slice zq.four.Four} {f} (hg : g.val < out.length) (hr : I g.val r) (hf : IsFour (2 ^ 27) f fun l => v.getD (4 * g.val + l) 0) :
      I (g.val + 1) (r.set g f) := by
    refine ⟨by simpa using hr.1, fun j hj => ?_⟩
    rw [Slice.set_val_eq, get_set _ _ _ _ (by have := hr.1; scalar_tac)]
    split
    · next c => subst c; exact hf
    · exact hr.2 j (by omega)
  unfold zq.four.group zq.four.group_loop0 zq.four.group_loop1
  rw [lanes_eq]
  step as ⟨n, hn⟩
  have hn : n.val = x.val.length / 4 := by scalar_tac
  refine spec_bind (index_loop _ I (I n.val) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun o ho => ?_
  · intro g it it' r hg e h1
    simp only [zq.four.group_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lanes_eq]
    step as ⟨i, hi⟩
    refine spec_bind (at_spec x i hx (by scalar_tac)) fun f hf => ?_
    have := h1.1
    step as ⟨s, hs⟩
    refine ⟨_, rfl, hs ▸ put (by scalar_tac) h1 (IsFour.to hf le_rfl fun l hl => ?_)⟩
    have : i.val = 4 * g.val := by scalar_tac
    rw [this, List.getD_eq_getElem _ _ (by omega), getElem!_pos v _ (by omega)]
  · intro it it' r e h1
    simp only [zq.four.group_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
  · have lo := ho.1
    refine index_loop _ I _ _ _ _ (by scalar_tac) ho ?_ ?_
    · intro g it it' r hg e h1
      simp only [zq.four.group_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lanes_eq]
      step as ⟨i, hi⟩
      refine spec_bind (gather_spec x i 1#usize hx (by scalar_tac)) fun f hf => ?_
      have := h1.1
      step as ⟨s, hs⟩
      refine ⟨_, rfl, hs ▸ put (by scalar_tac) h1 (IsFour.to hf le_rfl fun l hl => ?_)⟩
      have : i.val = 4 * g.val := by scalar_tac
      simp [this]
    · intro it it' r e h1
      simp only [zq.four.group_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h1.1, fun g hg => h1.2 g (by have := h1.1; scalar_tac)⟩
theorem products_spec {A A'} {u w : ℕ → ℕ → ZQ} (a b : Slice zq.four.Four) (h64 : a.length ≤ 64) (hab : a.length ≤ b.length) (ha : AreFour A a.val u)
    (hb : ∀ g < a.length, IsFour A' b.val[g]! (w g)) (hA : A * A' ≤ 2 ^ 55) :
    zq.four.products a b ⦃ r => IsFour (2 ^ 27 + 2 ^ 8) r fun l => ∑ g ∈ range a.length, u g l * w g l ⦄ := by
  unfold zq.four.products zq.four.products_loop
  step as ⟨c, hc, hc'⟩
  refine spec_bind (index_loop _ (fun m s => IsSums (m * (5 * 2 ^ 55)) s fun l => ∑ g ∈ range m, u g l * w g l)
    (fun s => IsSums (a.length * (5 * 2 ^ 55)) s fun l => ∑ g ∈ range a.length, u g l * w g l) _ _ _ (by simp) (IsSums.to sums_zero (by simp) (by simp)) ?_ ?_)
    fun s hs => reduce_four hs (by omega)
  · intro i it it' s hi e hs
    simp only [zq.four.products_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have hi : i.val < a.val.length := by simpa using hi
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have h1 := ha _ hi; have h2 := hb _ hi
    rw [getElem!_pos a.val _ hi, ← hx] at h1
    have ey : y = b.val[i.val]! := by rw [hy, getElem!_pos b.val _ (by scalar_tac)]; simp [hc, List.slice]
    rw [← ey] at h2
    refine spec_bind (add_product_four hs h1 h2 (by rw [Nat.mul_assoc 5]; scalar_tac)) fun s1 h3 => (spec_ok _).2 ⟨_, rfl, IsSums.to h3 ?_ fun l _ => ?_⟩
    · rw [Nat.mul_assoc 5]; omega
    · rw [sum_range_succ]
  · intro it it' s e hs
    simp only [zq.four.products_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
theorem dot_four {A A' u w} (a b : Slice zq.four.Four) (hab : a.length = b.length) (hl : a.length < 2 ^ 31) (ha : AreFour A a.val u) (hb : AreFour A' b.val w)
    (hA : A * A' ≤ 2 ^ 55) : zq.four.dot a b ⦃ r => IsZ r (∑ g ∈ range a.length, ∑ l ∈ range 4, u g l * w g l) ⦄ := by
  have most : zq.four.MOST.val = 64 := by simp [zq.four.MOST]
  unfold zq.four.dot zq.four.dot_loop
  step as ⟨n, hn⟩
  refine index_loop _ (fun m o => IsZ o (∑ g ∈ range (min (64 * m) a.length), ∑ l ∈ range 4, u g l * w g l)) _ _ _ _ (by simp) (by simpa using zero) ?_ ?_
  · intro k it it' o hk e ho
    simp only [zq.four.dot_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have hk : 64 * k.val < a.val.length := by rw [hn, most] at hk; scalar_tac
    step as ⟨p, hp⟩
    rw [most] at hp
    step as ⟨i, hi⟩
    have : (if i < zq.four.MOST then ok a.len else p + zq.four.MOST) ⦃ q => q.val = min (64 * (k.val + 1)) a.length ⦄ := by
      split
      · exact (spec_ok _).2 (by scalar_tac)
      · step; scalar_tac
    refine spec_bind this fun q hq => ?_
    clear this
    step as ⟨s, hs, hs'⟩
    step as ⟨t, ht, ht'⟩
    have cut (z : List zq.four.Four) (g) (hg : g < q.val - p.val) (hz : z.length = a.val.length) : (List.slice p.val q.val z)[g]! = z[64 * k.val + g]! := by
      rw [getElem!_pos _ g (by simp [List.slice]; scalar_tac), getElem!_pos z _ (by scalar_tac)]; simp [List.slice, hp]
    refine spec_bind (products_spec (u := fun g => u (64 * k.val + g)) (w := fun g => w (64 * k.val + g)) s t (by scalar_tac) (by scalar_tac)
      (fun g hg => by rw [hs, cut _ _ (by scalar_tac) rfl]; exact ha _ (by scalar_tac))
      (fun g hg => by rw [ht, cut _ _ (by scalar_tac) hab.symm]; exact hb _ (by scalar_tac)) hA) fun f hf => ?_
    refine spec_bind (residues_spec (IsFour.to hf (by norm_num) fun _ _ => rfl)) fun z hz => ?_
    simp (disch := decide) only [idx, bind_tc_ok]
    refine spec_bind (add_spec (hz 0 (by omega)) (hz 1 (by omega))) fun z2 h2 => spec_bind (add_spec (hz 2 (by omega)) (hz 3 (by omega))) fun z5 h5 => ?_
    refine spec_bind (add_spec h2 h5) fun z6 h6 => spec_bind (add_spec ho h6) fun o1 h1 => (spec_ok _).2 ⟨_, rfl, IsZ.to h1 ?_⟩
    rw [← hq, show q.val = 64 * k.val + s.length by scalar_tac, sum_range_add, min_eq_left hk.le, sum_comm (s := range s.length)]
    simp only [sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, add_assoc]
  · intro it it' o e ho
    simp only [zq.four.dot_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [min_eq_right (by rw [hn, most]; scalar_tac)] at ho
end Refine.GlazeLasting.Arith.Own
