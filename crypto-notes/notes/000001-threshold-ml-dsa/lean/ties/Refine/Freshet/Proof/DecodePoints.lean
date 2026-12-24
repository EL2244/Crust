import Refine.Freshet.Proof.DecodeDivide
/-! # decode.rs: the two polynomials of the points -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Polynomial ControlFlow
open Refine.RangeKeys (fq Red)
open Refine.RangeKeys (sidx vpush sub_q mul_q)
variable {s : Setting} {x : setting.Setting}

/-- The words of a list as a function of the place. -/
def wordAt (l : List U32) (k : ℕ) : Fq := l[k]!.val
theorem party_at {P : List U32} (hP : nats P ⊆ s.parties) {k : ℕ} (hk : k < P.length) : P[k]!.val ∈ s.parties :=
  hP (List.mem_map.2 ⟨_, by rw [getElem!_pos P k hk]; exact List.getElem_mem hk, rfl⟩)
theorem party_lt (h : SettingIs x s) {a : ℕ} (ha : a ∈ s.parties) : a < q :=
  ((mem_parties.1 ha).2.trans h.ok.2).trans_lt (by decide)

/-- After level l, place k holds the difference on the points from k - l to k, or from 0 if k is below l. -/
def Level (P : List U32) (y : ℕ → Fq) (l : ℕ) (d : List U32) : Prop :=
  Red d ∧ d.length = P.length ∧ ∀ k < P.length, (d[k]!.val : Fq) = divided (wordAt P) y (min k l) (k - l)

theorem differences_spec (h : SettingIs x s) (P d : Slice U32) (i : Usize) {l : ℕ} {y : ℕ → Fq} (hP : nats P.val ⊆ s.parties)
    (hi : i.val = l + 1) (hl : i.val < P.val.length) (hd : Level P.val y l d.val) :
    decode.differences x P d i ⦃ r => Level P.val y (l + 1) r.val ⦄ := by
  unfold decode.differences
  step as ⟨k, hk⟩
  have ek : k.val + 1 = P.val.length := by scalar_tac
  unfold decode.differences_loop
  refine loop.spec_decr_nat (fun t : Slice U32 × Usize => t.2.val) (fun t => l ≤ t.2.val ∧ t.2.val < P.val.length ∧ Red t.1.val ∧
    t.1.val.length = P.val.length ∧ ∀ j < P.val.length, (t.1.val[j]!.val : Fq) =
      if j ≤ t.2.val then divided (wordAt P.val) y (min j l) (j - l) else divided (wordAt P.val) y (l + 1) (j - (l + 1))) _ _ (d, k) ?_
    ⟨by dsimp only; omega, by dsimp only; omega, hd.1, hd.2.1, fun j hj => by rw [if_pos (by dsimp only; omega)]; exact hd.2.2 j hj⟩
  rintro ⟨t, k⟩ ⟨h0, h1, h2, h3, h4⟩
  dsimp only at h0 h1 h2 h3 h4 ⊢
  unfold decode.differences_loop.body
  split
  · have c : l < k.val := by scalar_tac
    step with sidx as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step with sidx as ⟨b, hb⟩
    step with sub_q a b (ha ▸ h2.get _) (hb ▸ h2.get _) as ⟨u, u1, u2⟩
    step with sidx as ⟨e, he⟩
    step as ⟨m, hm⟩
    step with sidx as ⟨f, hf⟩
    step with inverse_gap_spec h e f (he ▸ party_at hP h1) (hf ▸ party_at hP (by omega)) as ⟨g, g1, g2⟩
    step with mul_q u g u1 g1 as ⟨w, w1, w2⟩
    step as ⟨z, hz⟩
    step as ⟨k1, hk1⟩
    have ez : z.val = t.val.set k.val w := by simp [hz]
    refine ⟨by omega, by omega, ez ▸ h2.set _ w1, by simp [ez, h3], fun n hn => ?_, by omega⟩
    rw [ez, get_set (by omega)]
    split
    · obtain ⟨a, ea⟩ : ∃ a, k.val = a + l + 1 := ⟨k.val - l - 1, by omega⟩
      rw [if_neg (by omega), w2, u2, g2, ha, hb, he, hf, h4 _ h1, h4 _ (by omega), if_pos le_rfl, if_pos (by omega),
        min_eq_right (by omega), min_eq_right (by omega), show n - (l + 1) = a by omega, show k.val - l = a + 1 by omega,
        show j.val - l = a by omega, show m.val = a by omega, ea]
      rfl
    · rw [h4 n hn]; exact if_congr (by omega) rfl rfl
  · have c : k.val = l := by scalar_tac
    refine (WP.spec_ok _).2 ⟨h2, h3, fun j hj => ?_⟩
    rw [h4 j hj]
    split
    · congr 1 <;> omega
    · rw [min_eq_right (by omega)]

theorem interpolate_spec (h : SettingIs x s) (P y : Slice U32) (hP : nats P.val ⊆ s.parties) (hl : y.val.length = P.val.length)
    (hy : Red y.val) (hs : P.val.length < Usize.max) : decode.interpolate x P y ⦃ r => Tight r.val ∧
      polyOf r.val = newton (wordAt P.val) (wordAt y.val) P.val.length ⦄ := by
  unfold decode.interpolate
  step with copy_spec as ⟨d, hd⟩
  apply spec_bind (Pₘ := fun r => Level P.val (wordAt y.val) (P.val.length - 1) r.val)
  · unfold decode.interpolate_loop0
    refine span_loop stepsSize _ (fun i (t : alloc.vec.Vec U32) => Level P.val (wordAt y.val) (i - 1) t.val) _ _ _ _
      ⟨hd ▸ hy, hd ▸ hl, fun k _ => by simp [hd, divided, wordAt]⟩ ?_ ?_
    · intro i it it' t h1 h2 hn ht
      unfold decode.interpolate_loop0.body
      simp only [hn, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
      step with differences_spec h P t.slice i hP (by scalar_tac) (by simpa using h2) ht as ⟨r, hr⟩
      exact .inl ⟨_, rfl, by rwa [show i.val + 1 - 1 = i.val - 1 + 1 by scalar_tac]⟩
    · intro it it' t hn ht
      unfold decode.interpolate_loop0.body
      simp only [hn, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, by rwa [show P.val.length - 1 = max (1#usize).val P.len.val - 1 by scalar_tac]⟩
  rintro d ⟨d1, d2, d3⟩
  apply spec_bind (Pₘ := fun r => Red r.val ∧ polyOf r.val = newton (wordAt P.val) (wordAt y.val) P.val.length)
  · unfold decode.interpolate_loop1
    refine index_loop _ (fun i (t : alloc.vec.Vec U32) => Red t.val ∧ t.val.length = i ∧
      newton (wordAt P.val) (wordAt y.val) P.val.length = newton (wordAt P.val) (wordAt y.val) (P.val.length - i) +
        polyOf t.val * Lagrange.nodal (Finset.range (P.val.length - i)) (wordAt P.val)) _ _ _ _ (by simp)
      ⟨by simp, by simp, by simp⟩ ?_ ?_
    · rintro i it it' t hi hn ⟨t1, t2, t3⟩
      have hi : i.val < P.val.length := by simpa using hi
      unfold decode.interpolate_loop1.body
      simp only [hn, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have eb : b.val = P.val.length - (i.val + 1) := by scalar_tac
      step with sidx as ⟨u, hu⟩
      step as ⟨a', ha'⟩
      step as ⟨b', hb'⟩
      have eb' : b'.val = b.val := by scalar_tac
      step with vat as ⟨w, hw⟩
      step with step_spec t u w t1 (hu ▸ party_lt h (party_at hP (by omega))) (hw ▸ d1.get _) (by omega) as ⟨r, r1, r2, r3⟩
      refine ⟨_, rfl, r1, by omega, ?_⟩
      rw [t3, r3, ← eb, show P.val.length - i.val = b.val + 1 by omega, hw, eb', d3 _ (by omega), hu, newton, Finset.sum_range_succ,
        ← newton, Finset.range_add_one, Lagrange.nodal_insert_eq_nodal (by simp), min_eq_left (by omega),
        show b.val - (P.val.length - 1) = 0 by omega, wordAt]
      ring
    · rintro it it' t hn ⟨t1, _, t3⟩
      unfold decode.interpolate_loop1.body
      simp only [hn, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, t1, by rw [t3]; simp [newton]⟩
  rintro p ⟨p1, p2⟩
  exact spec_mono (trim_spec p p1) fun r hr => ⟨hr.1, hr.2.trans p2⟩

theorem vanishing_spec (P : Slice U32) (hP : Red P.val) (hs : P.val.length + 1 < Usize.max) : decode.vanishing P ⦃ r => Tight r.val ∧
    polyOf r.val = Lagrange.nodal (Finset.range P.val.length) (wordAt P.val) ⦄ := by
  unfold decode.vanishing
  step with vpush as ⟨p, p1, p2⟩
  unfold decode.vanishing_loop
  refine index_loop _ (fun i (t : alloc.vec.Vec U32) => Red t.val ∧ t.val.length = i + 1 ∧
    polyOf t.val = Lagrange.nodal (Finset.range i) (wordAt P.val)) _ _ _ _ (by simp)
    ⟨by simp [p1, Red], by simp [p1], by simp [p1, polyOf_one]⟩ ?_ ?_
  · rintro i it it' t hi hn ⟨t1, t2, t3⟩
    have hi : i.val < P.val.length := by simpa using hi
    unfold decode.vanishing_loop.body
    simp only [hn, bind_tc_ok]
    step with sidx as ⟨u, hu⟩
    step with step_spec t u 0#u32 t1 (hu ▸ hP.get _) (by decide) (by omega) as ⟨r, r1, r2, r3⟩
    refine ⟨_, rfl, r1, by omega, ?_⟩
    rw [r3, t3, Finset.range_add_one, Lagrange.nodal_insert_eq_nodal (by simp), hu, wordAt, mul_comm]
    simp
  · rintro it it' t hn ⟨t1, t2, t3⟩
    unfold decode.vanishing_loop.body
    simp only [hn, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ⟨t1, ?_⟩, t3⟩
    rw [t2, t3, size_of_ne Lagrange.nodal_ne_zero, Lagrange.natDegree_nodal, Finset.card_range]

end Refine.Freshet
