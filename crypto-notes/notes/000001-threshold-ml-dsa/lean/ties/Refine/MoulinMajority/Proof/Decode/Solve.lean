import Refine.MoulinMajority.Proof.Decode.SolveBase
import Refine.MoulinMajority.Proof.Decode.SolveMath
/-! # Gaussian elimination -/
noncomputable section
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Polynomial
variable {F K : Type} {I : field.Scalar F} [_root_.Field K] (A : Arith I K)

def Arith.Grid (rows : List (alloc.vec.Vec F)) (m w : ℕ) (M : ℕ → ℕ → K) : Prop :=
  rows.length = m ∧ ∀ i (h : i < rows.length), A.Has rows[i].val w (M i)
variable {A}
theorem Arith.Grid.snoc {rows : List (alloc.vec.Vec F)} {m w : ℕ} {M : ℕ → ℕ → K} (h : A.Grid rows m w M) {v : alloc.vec.Vec F}
    (hv : A.Has v.val w (M m)) : A.Grid (rows ++ [v]) (m + 1) w M := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases e : i < rows.length
  · rw [List.getElem_append_left e]; exact h i e
  · obtain rfl : i = rows.length := by simp at hi; omega
    simpa using hv
theorem Arith.grid_nil (w : ℕ) (M : ℕ → ℕ → K) : A.Grid [] 0 w M := ⟨rfl, fun _ h => by simp at h⟩

theorem lead_spec (rows : Slice (alloc.vec.Vec F)) (r c : Usize) {m w : ℕ} {M : ℕ → ℕ → K} (h : A.Grid rows.val m w M)
    (hr : r.val ≤ m) (hc : c.val < w) : decode.lead I rows r c ⦃ p => r.val ≤ p.val ∧ p.val ≤ m ∧ (p.val < m → M p.val c.val ≠ 0) ∧
      ∀ i, r.val ≤ i → i < p.val → M i c.val = 0 ⦄ := by
  unfold decode.lead decode.lead_loop
  have hn := h.1
  refine scan_loop _ (fun j => ∀ i, r.val ≤ i → i < j → M i c.val = 0) _ _ _ (by simpa [hn] using hr) (fun _ _ _ => by omega) ?_ ?_
  · intro i it it' hri hi e hs
    simp only [decode.lead_loop.body, nextOf] at e ⊢
    rw [e]; simp only [bind_tc_ok]
    have hi' : i.val < rows.val.length := by simpa using hi
    step as ⟨v, hv⟩
    have hv' : A.Has v.val w (M i.val) := hv ▸ h.2 _ hi'
    have hc' : c.val < v.val.length := hv'.2.1 ▸ hc
    step as ⟨t, ht⟩
    step with Arith.zero A as ⟨z, hz, hz'⟩
    step with A.ne_spec (ht ▸ (hv'.at hc').1) hz as ⟨b, hb⟩
    rw [hz', ht, (hv'.at hc').2] at hb
    split_ifs with c0
    · simp only [spec_ok]
      exact ⟨hri, by omega, fun _ => hb.1 c0, hs⟩
    · simp only [spec_ok, true_and]
      intro k hk hk'
      by_cases e : k = i.val
      · rw [e]; by_contra h0; exact c0 (hb.2 h0)
      · exact hs k hk (by omega)
  · intro it e hs
    simp only [decode.lead_loop.body, nextOf] at e ⊢
    rw [e]; simp only [bind_tc_ok]
    have hl : (Slice.len rows).val = m := by simpa using hn
    exact (spec_ok _).2 ⟨by omega, by omega, fun h => by omega, hs⟩
theorem eliminated_spec (rows : Slice (alloc.vec.Vec F)) (r c : Usize) {m w : ℕ} {M : ℕ → ℕ → K} (h : A.Grid rows.val m w M)
    (hr : r.val < m) (hc : c.val < w) (h0 : M r.val c.val ≠ 0) :
    decode.eliminated I rows r c ⦃ v => A.Grid v.val m w (cleared M r.val c.val) ⦄ := by
  unfold decode.eliminated decode.eliminated_loop
  have hn := h.1
  have hr' : r.val < rows.val.length := by omega
  have hv := h.2 _ hr'
  have hc' : c.val < rows.val[r.val].val.length := hv.2.1 ▸ hc
  step as ⟨v, ev⟩
  step as ⟨v1, ev1⟩
  subst ev ev1
  step as ⟨t, ht⟩
  step with A.inv t (ht ▸ (hv.at hc').1) (by rw [ht, (hv.at hc').2]; exact h0) as ⟨u, hu, hu'⟩
  step with scaled_spec _ u (show A.Has (alloc.vec.Vec.deref rows.val[r.val]).val w (M r.val) by simpa using hv) hu as ⟨pivot, hp⟩
  rw [hu', ht, (hv.at hc').2] at hp
  refine span_loop _ (fun i s => A.Grid s.val i w (cleared M r.val c.val)) _ _ _ _ (by simp) (Arith.grid_nil _ _) ?_ ?_
  · intro i it it' s _ hi e hs
    simp only [decode.eliminated_loop.body, nextOf] at e ⊢
    rw [e]; simp only [bind_tc_ok]
    have hi' : i.val < rows.val.length := by simpa using hi
    have := hs.1
    simp only [uncurry]
    split_ifs with c0
    · unfold alloc.vec.CloneVec.clone
      step with Slice.clone_spec (clone := I.coremarkerCopyInst.cloneInst.clone) (s := pivot.slice) (fun x _ => A.clone x) as ⟨x, hx⟩
      step as ⟨y, hy⟩
      rw [hy, ← hx]
      exact hs.snoc (hp.congr fun k _ => by rw [cleared, if_pos (by rw [c0])])
    · have hw := h.2 _ hi'
      have hc'' : c.val < rows.val[i.val].val.length := hw.2.1 ▸ hc
      step as ⟨v, ev⟩
      step as ⟨v1, ev1⟩
      subst ev ev1
      step as ⟨t', ht'⟩
      step with less_spec _ _ t' (show A.Has (alloc.vec.Vec.deref rows.val[i.val]).val w (M i.val) by simpa using hw)
        (show A.Has (alloc.vec.Vec.deref pivot).val w _ by simpa using hp) (ht' ▸ (hw.at hc'').1) as ⟨x, hx⟩
      step as ⟨y, hy⟩
      rw [hy]
      exact hs.snoc (hx.congr fun k _ => by
        rw [cleared, if_neg (fun e => c0 (UScalar.eq_of_val_eq e)), ht', (hw.at hc'').2])
  · intro it s e hs
    simp only [decode.eliminated_loop.body, nextOf] at e ⊢
    rw [e]; simpa [hn] using hs
theorem swap_grid (rows : Slice (alloc.vec.Vec F)) (r p : Usize) {m w : ℕ} {M : ℕ → ℕ → K} (h : A.Grid rows.val m w M)
    (hr : r.val < m) (hp : p.val < m) :
    core.slice.Slice.swap rows r p ⦃ s => A.Grid s.val m w fun i => M (Equiv.swap r.val p.val i) ⦄ := by
  have hn := h.1
  step as ⟨s, h1, h2, h3, h4⟩
  have h1' : s.val.length = m := by simpa [hn] using h1
  refine ⟨h1', fun i hi => ?_⟩
  have key : s.val[i]! = rows.val[Equiv.swap r.val p.val i]! := by
    rw [Equiv.swap_apply_def]
    split_ifs with a b
    · rw [a, h2]
    · rw [b, h3]
    · exact h4 i a b
  have hlt : Equiv.swap r.val p.val i < rows.val.length := by rw [Equiv.swap_apply_def]; split_ifs <;> omega
  rw [getElem!_pos s.val i hi, getElem!_pos rows.val _ hlt] at key
  rw [key]; exact h.2 _ hlt
theorem solve_loop0_spec (rows : alloc.vec.Vec (alloc.vec.Vec F)) (N : Usize) {m : ℕ} {M0 : ℕ → ℕ → K}
    (h : A.Grid rows.val m (N.val + 1) M0) :
    decode.solve_loop0 I ⟨0#usize, N⟩ rows (alloc.vec.Vec.new Usize) ⦃ rows' ps => ∃ M, A.Grid rows'.val m (N.val + 1) M ∧
      Ech N.val m N.val M0 M (ps.val.map (·.val)) ⦄ := by
  unfold decode.solve_loop0
  refine span_loop (σ := alloc.vec.Vec (alloc.vec.Vec F) × alloc.vec.Vec Usize) _
    (fun c s => ∃ M, A.Grid s.1.val m (N.val + 1) M ∧ Ech N.val m c M0 M (s.2.val.map (·.val))) _ _ _ (rows, _) (by simp)
    ⟨M0, h, ech_start _ _ _⟩ ?_ ?_
  · rintro c it it' ⟨rs, ps⟩ _ hc e ⟨M, hM, hE⟩
    dsimp only at hM hE
    simp only [decode.solve_loop0.body, nextOf] at e ⊢
    rw [e]; simp only [bind_tc_ok]
    have hle := hE.le
    have hm := hM.1
    have := rs.property
    rw [List.length_map] at hle
    step with lead_spec _ (alloc.vec.Vec.len ps) c (show A.Grid (alloc.vec.Vec.deref rs).val m _ M by simpa using hM)
      (by simpa using hle) (by omega) as ⟨p, p1, p2, p3, p4⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at p1 p4
    split_ifs with c0
    · have c1 : p.val < m := by scalar_tac
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      step with swap_grid rs.slice (alloc.vec.Vec.len ps) p hM (by simp; omega) c1 as ⟨s, hs⟩
      have hE' := hE.swap (p := p.val) (by simpa using p1) c1
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hs
      rw [List.length_map] at hE'
      step with eliminated_spec _ (alloc.vec.Vec.len ps) c (show A.Grid (alloc.vec.Vec.deref ⟨s⟩).val m _ _ from by
        rw [deref_val]; exact hs) (by simp; omega) (by omega) (by simpa using p3 c1) as ⟨x, hx⟩
      step as ⟨y, hy⟩
      refine ⟨_, hx, ?_⟩
      have := hE'.clear (by simp; omega) (by simpa using p3 c1)
      simpa [hy] using this
    · have c1 : p.val = m := by scalar_tac
      simp only [spec_ok, true_and]
      exact ⟨M, hM, hE.skip fun i h1 h2 => p4 i (by simpa using h1) (by omega)⟩
  · rintro it ⟨rs, ps⟩ e hs
    simp only [decode.solve_loop0.body, nextOf] at e ⊢
    rw [e]; simpa using hs
theorem solve_spec (rows : alloc.vec.Vec (alloc.vec.Vec F)) (N : Usize) {m : ℕ} {M0 : ℕ → ℕ → K}
    (h : A.Grid rows.val m (N.val + 1) M0) :
    decode.solve I rows N ⦃ r => match r with
      | some x => ∃ z, A.Has x.val N.val z ∧ SolvesAll N.val m M0 z
      | none => ∀ z, ¬ SolvesAll N.val m M0 z ⦄ := by
  unfold decode.solve
  step with solve_loop0_spec rows N h as ⟨rs, ps, M, hM, hE⟩
  have hle := hE.le
  have hm := hM.1
  rw [List.length_map] at hle
  step with lead_spec _ (alloc.vec.Vec.len ps) N (show A.Grid (alloc.vec.Vec.deref rs).val m _ M by simpa using hM)
    (by simpa using hle) (by omega) as ⟨p, p1, p2, p3, p4⟩
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at p1 p4
  split_ifs with c0
  · have c1 : p.val < m := by scalar_tac
    simp only [spec_ok]
    exact hE.none (by simpa using p1) c1 (p3 c1)
  · have c1 : p.val = m := by scalar_tac
    step with Arith.zero A as ⟨z, hz, hz'⟩
    step with alloc.vec.from_elem_spec _ z N (A.clone z) as ⟨x, hx, _⟩
    have hx0 : A.Has x.val N.val fun _ => 0 := by rw [hx, ← hz']; exact Arith.has_replicate _ hz
    have key : decode.solve_loop1 ⟨0#usize, alloc.vec.Vec.len ps⟩ rs N ps x ⦃ y => ∃ z, A.Has y.val N.val z ∧
        (∀ j (h : j < ps.val.length), z ps.val[j].val = M j N.val) ∧ ∀ k, k ∉ ps.val.map (·.val) → z k = 0 ⦄ := by
      unfold decode.solve_loop1
      refine span_loop _ (fun r s => ∃ z, A.Has s.val N.val z ∧ (∀ j (h : j < ps.val.length), j < r → z ps.val[j].val = M j N.val) ∧
        ∀ k, k ∉ ps.val.map (·.val) → z k = 0) _ _ _ _ (by simp) ⟨_, hx0, fun _ _ h => by simp at h, fun _ _ => rfl⟩ ?_ ?_
      · rintro i it it' s _ hi e ⟨z, h1, h2, h3⟩
        simp only [decode.solve_loop1.body, nextOf] at e ⊢
        rw [e]; simp only [bind_tc_ok]
        have hi' : i.val < ps.val.length := by simpa using hi
        have hi'' : i.val < rs.val.length := by omega
        have hw := hM.2 _ hi''
        have hN : N.val < rs.val[i.val].val.length := by rw [hw.2.1]; omega
        have hlt := hE.lt i.val (by simpa using hi')
        have := h1.2.1
        rw [List.getElem_map] at hlt
        step as ⟨v, ev⟩
        subst ev
        step as ⟨t, ht⟩
        step as ⟨q, hq⟩
        subst hq
        step as ⟨u, back, _, hb⟩
        rw [hb]
        refine ⟨_, by simpa using h1.set ps.val[i.val].val (ht ▸ (hw.at hN).1 : A.good t), fun j hj hji => ?_, fun k hk => ?_⟩
        · by_cases e : j = i.val
          · subst e; rw [if_pos rfl, ht, (hw.at hN).2]
          · rw [if_neg fun e' => e (hE.inj (by simpa using hj) (by simpa using hi') (by simpa using e')), h2 j hj (by omega)]
        · rw [if_neg fun e' : k = _ => hk (by rw [e']; exact List.mem_map_of_mem (List.getElem_mem hi')), h3 k hk]
      · rintro it s e ⟨z, h1, h2, h3⟩
        simp only [decode.solve_loop1.body, nextOf] at e ⊢
        rw [e]; simp only [bind_tc_ok]
        exact (spec_ok _).2 ⟨z, h1, fun j hj => h2 j hj (by simpa using hj), h3⟩
    step with key as ⟨z', y, h1, h2, h3⟩
    exact ⟨z', h1, hE.some (fun i a b => p4 i (by simpa using a) (by omega)) (fun j hj => by
      rw [List.getElem_map]; exact h2 j (by simpa using hj)) fun k _ => h3 k⟩
end Refine.Moulin.Plan
