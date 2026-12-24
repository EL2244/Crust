import Refine.Freshet.Proof.Lock.Test
/-! # Who rejects whom -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust freshet Spec Classical
open Refine.RangeKeys (fq Red Wide Gives A64 eq_ok vget sget vempty vpush vmut less more times party_loop upto_succ srange sto vrange
  bytes_cut list_ext!)
open Refine.RangeKeys.Spec (cut lagrange points)
open Refine.QuorumLock (Elem elem Reduced AllReduced Flags get_set get_repeat get_mem)
variable {O : Oracles} {s : Setting} {x : setting.Setting}

/-- The table v holds the relation R on the pairs D, counted from 0, and is clear on the others. -/
def Matrix (n : ℕ) (R : ℕ → ℕ → Prop) (v : List Flags) (D : ℕ → ℕ → Prop) : Prop :=
  v.length = n ∧ ∀ i < n, ∀ j < n, v[i]!.val[j]! = true ↔ D i j ∧ R (i + 1) (j + 1)
theorem Matrix.congr {n R v D D'} (h : Matrix n R v D) (e : ∀ i < n, ∀ j < n, D i j ↔ D' i j) : Matrix n R v D' :=
  ⟨h.1, fun i hi j hj => by rw [h.2 i hi j hj, e i hi j hj]⟩

variable [Lock]
section
variable [X : Ext]
theorem note_spec (W : Under X O x s) {y : lock.Tally} (hy : Sound s y.ballots.val) {D : ℕ → ℕ → Prop}
    (hM : Matrix s.n ((tallyOf y).Refuses O) y.rejects.val D) {i j : Usize} {k l : ℕ} (hi : i.val = k + 1) (hk : k < s.n)
    (hj : j.val = l + 1) (hl : l < s.n) : y.note i j ⦃ z => ∃ v, z = { y with rejects := v } ∧
      Matrix s.n ((tallyOf y).Refuses O) v.val fun a b => D a b ∨ a = k ∧ b = l ⦄ := by
  unfold lock.Tally.note
  have := W.setting.most; have hn := hM.1
  obtain ⟨i', ei, hi'⟩ := less i hi
  obtain ⟨j', ej, hj'⟩ := less j hj
  simp only [refuses_spec W hy hi hk hj hl, ei, ej, bind_tc_ok]
  refine spec_bind (vmut y.rejects i' (by omega)) fun ⟨r, back⟩ ⟨hr, hb⟩ => ?_
  simp only [flag_put hj' (show l < 200 by omega), bind_tc_ok]
  refine (spec_ok _).2 ⟨_, rfl, by simp [hb, hn], fun a ha b hb' => ?_⟩
  rw [hb, hi', get_set (by omega)]
  split
  · subst a
    rw [flag_set _ hj' (by omega)]
    split
    · subst b; simp
    · rw [hr, hi', hM.2 k ha b hb']; simp [*]
  · rw [hM.2 a ha b hb']; simp [*]

theorem compare_spec (W : Under X O x s) {y : lock.Tally} (hy : Sound s y.ballots.val)
    (hM : Matrix s.n ((tallyOf y).Refuses O) y.rejects.val fun a b => y.compared.val[a]! = true ∧ y.compared.val[b]! = true)
    {i : Usize} {k : ℕ} (hi : i.val = k + 1) (hk : k < s.n) : y.compare i ⦃ z => ∃ v c, z = { y with rejects := v, compared := c } ∧
      (∀ a, c.val[a]! = true ↔ y.compared.val[a]! = true ∨ a = k) ∧
      Matrix s.n ((tallyOf y).Refuses O) v.val fun a b => c.val[a]! = true ∧ c.val[b]! = true ⦄ := by
  unfold lock.Tally.compare lock.Tally.compare_loop
  have := W.setting.most; have := hy.length; have := usize_big
  obtain ⟨i', ei, hi'⟩ := less i hi
  simp only [ei, bind_tc_ok, flag_put hi' (show k < 200 by omega)]
  have hc : ∀ a, (y.compared.set i' true).val[a]! = true ↔ y.compared.val[a]! = true ∨ a = k := fun a => by
    rw [flag_set _ hi' (by omega)]; split <;> simp [*]
  generalize y.compared.set i' true = c at hc ⊢
  step as ⟨e, he⟩
  refine party_loop _ (fun m (z : lock.Tally) => ∃ v, z = { y with rejects := v, compared := c } ∧
    Matrix s.n ((tallyOf y).Refuses O) v.val fun a b => (y.compared.val[a]! = true ∧ y.compared.val[b]! = true) ∨
      (a = k ∧ b < m ∧ c.val[b]! = true) ∨ (b = k ∧ a < m ∧ c.val[a]! = true)) _ s.n _ _ (by scalar_tac)
    ⟨_, rfl, hM.congr fun _ _ _ _ => by simp⟩ ?_ ?_
  · rintro j l it it' _ hj hl en ⟨v, rfl, hv⟩
    obtain ⟨j', ej, hj'⟩ := less j hj
    simp only [lock.Tally.compare_loop.body, en, bind_tc_ok, uncurry_apply_pair, ej, flag_get hj' (show l < 200 by omega)]
    split
    · rename_i cl
      refine spec_bind (note_spec W (y := { y with rejects := v, compared := c }) hy hv hi hk hj hl) ?_
      rintro _ ⟨v1, rfl, h1⟩
      refine spec_bind (note_spec W (y := { y with rejects := v1, compared := c }) hy h1 hj hl hi hk) ?_
      rintro _ ⟨v2, rfl, h2⟩
      refine (spec_ok _).2 ⟨_, rfl, v2, rfl, Matrix.congr h2 fun a _ b _ => ?_⟩
      grind
    · exact (spec_ok _).2 ⟨_, rfl, v, rfl, hv.congr fun a _ b _ => by grind⟩
  · rintro it it' _ en ⟨v, rfl, hv⟩
    simp only [lock.Tally.compare_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, v, c, rfl, hc, hv.congr fun a _ b _ => by grind⟩

theorem compare_all_spec (W : Under X O x s) {y : lock.Tally} (hy : TallyGood O s y) : y.compare_all x.n ⦃ z =>
    ∃ v c, z = { y with rejects := v, compared := c } ∧ (∀ a < s.n, c.val[a]! = true ↔ (tallyOf y).Has (a + 1)) ∧
      Matrix s.n ((tallyOf y).Refuses O) v.val fun _ _ => True ⦄ := by
  unfold lock.Tally.compare_all lock.Tally.compare_all_loop0 lock.Tally.compare_all_loop1
  have := W.setting.most; have := W.setting.n; have := usize_big
  have hc : ∀ a < s.n, a + 1 ∈ (tallyOf y).compared ↔ y.compared.val[a]! = true := fun a ha => by
    rw [mem_compared hy.sound]; simp; omega
  refine spec_bind (loop.spec_decr_nat (fun z => s.n - z.rejects.val.length)
    (fun z => ∃ v, z = { y with rejects := v } ∧ v.val.length ≤ s.n ∧ (v.val.length < s.n → (tallyOf y).compared = []) ∧
      ∀ i r, v.val[i]? = some r → ∀ j < s.n, r.val[j]! = true ↔
        i + 1 ∈ (tallyOf y).compared ∧ j + 1 ∈ (tallyOf y).compared ∧ (tallyOf y).Refuses O (i + 1) (j + 1))
    (fun r => ∃ v, r = (y.lock, y.dig, y.ballots, y.present, v, y.compared, y.opened, y.fits, y.judged, y.tests) ∧
      Matrix s.n ((tallyOf y).Refuses O) v.val fun a b => y.compared.val[a]! = true ∧ y.compared.val[b]! = true) _ _ ?_
    ⟨_, rfl, by rw [hy.rows]; split <;> omega, fun a => by_contra fun b => by rw [hy.rows, if_neg b] at a; omega, hy.rejects⟩) ?_
  · rintro _ ⟨v, rfl, h1, h2, h3⟩
    simp only [lock.Tally.compare_all_loop0.body]
    split
    · have h0 := h2 (by scalar_tac)
      refine spec_bind (vpush v _ (by omega)) fun v' ⟨e, l⟩ => (spec_ok _).2
        ⟨⟨_, rfl, by scalar_tac, fun _ => h0, fun i r hr j hj => ?_⟩, by dsimp only; scalar_tac⟩
      rw [e] at hr
      rcases List.mem_append.1 (List.mem_of_getElem? hr) with a | a
      · obtain ⟨i', a⟩ := List.getElem?_of_mem a
        rw [h3 i' r a j hj, h0]; simp
      · rw [List.mem_singleton.1 a, flag_none, h0]; simp
    · have hl : v.val.length = s.n := by scalar_tac
      refine (spec_ok _).2 ⟨v, rfl, hl, fun i hi j hj => ?_⟩
      rw [h3 i _ (by rw [getElem!_pos v.val i (by omega), List.getElem?_eq_getElem]) j hj, hc i hi, hc j hj, and_assoc]
  rintro _ ⟨v0, rfl, h0⟩
  simp only [uncurry_apply_pair]
  step as ⟨e, he⟩
  refine party_loop _ (fun m (z : lock.Tally) => ∃ v c, z = { y with rejects := v, compared := c } ∧
    (∀ a < s.n, c.val[a]! = true ↔ y.compared.val[a]! = true ∨ (a < m ∧ y.present.val[a]! = true)) ∧
    Matrix s.n ((tallyOf y).Refuses O) v.val fun a b => c.val[a]! = true ∧ c.val[b]! = true) _ s.n _ _ (by omega)
    ⟨_, _, rfl, fun _ _ => by simp, h0⟩ ?_ ?_
  · rintro i k it it' _ hi hk en ⟨v, c, rfl, h1, h2⟩
    obtain ⟨i', ei, hi'⟩ := less i hi
    simp only [lock.Tally.compare_all_loop1.body, en, bind_tc_ok, uncurry_apply_pair, ei, flag_get hi' (show k < 200 by omega)]
    split
    · split
      · exact (spec_ok _).2 ⟨_, rfl, v, c, rfl, fun a ha => by grind, h2⟩
      · refine spec_bind (compare_spec W (y := { y with rejects := v, compared := c }) hy.sound h2 hi hk) ?_
        rintro _ ⟨v', c', rfl, h3, h4⟩
        exact (spec_ok _).2 ⟨_, rfl, v', c', rfl, fun a ha => by rw [h3]; grind, h4⟩
    · exact (spec_ok _).2 ⟨_, rfl, v, c, rfl, fun a ha => by grind, h2⟩
  · rintro it it' _ en ⟨v, c, rfl, h1, h2⟩
    simp only [lock.Tally.compare_all_loop1.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have h3 : ∀ a < s.n, c.val[a]! = true ↔ (tallyOf y).Has (a + 1) := fun a ha => by
      rw [h1 a ha, hy.present a ha, ← hc a ha]
      exact ⟨fun b => b.elim (hy.compared _) (·.2), fun b => .inr ⟨ha, b⟩⟩
    refine ⟨_, rfl, v, c, rfl, h3, h2.1, fun i hi j hj => ?_⟩
    rw [h2.2 i hi j hj]
    exact ⟨fun b => ⟨trivial, b.2⟩, fun b => ⟨⟨(h3 i hi).2 b.2.has.1, (h3 j hj).2 b.2.has.2⟩, b.2⟩⟩
end

theorem rejecters_spec (h : SettingIs x s) {y : lock.Tally} (hy : TallyGood O s y) {j : Usize} {l : ℕ} (hj : j.val = l + 1)
    (hl : l < s.n) : y.rejecters j ⦃ r => r.val =
      ((tallyOf y).compared.filter fun i => l + 1 ∈ (tallyOf y).compared ∧ (tallyOf y).Refuses O i (l + 1)).length ⦄ := by
  unfold lock.Tally.rejecters lock.Tally.rejecters_loop
  have := h.most; have := usize_big
  have hn : y.rejects.val.length ≤ s.n := by rw [hy.rows]; split <;> omega
  obtain ⟨j', ej, hj'⟩ := less j hj
  refine index_loop _ (fun k (c : Usize) => c.val = ((List.range' 1 k).filter fun i =>
    i ∈ (tallyOf y).compared ∧ l + 1 ∈ (tallyOf y).compared ∧ (tallyOf y).Refuses O i (l + 1)).length) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' c hi e hc
    have hi' : i.val < y.rejects.val.length := by simpa using hi
    have : c.val ≤ i.val := hc ▸ (List.length_filter_le ..).trans (by simp)
    have r := hy.rejects i.val y.rejects.val[i.val]! (by rw [getElem!_pos y.rejects.val _ hi', List.getElem?_eq_getElem]) l hl
    simp only [lock.Tally.rejecters_loop.body, e, bind_tc_ok, uncurry_apply_pair, vget y.rejects rfl hi', ej,
      flag_get hj' (show l < 200 by omega), upto_succ, List.filter_append, List.length_append, ← hc, List.filter_singleton, ← r,
      Bool.decide_eq_true]
    split
    · step as ⟨c', hc'⟩
      simp_all
    · rename_i b
      exact (spec_ok _).2 ⟨_, rfl, by rw [Bool.eq_false_iff.2 b]; rfl⟩
  · intro it it' c e hc
    simp only [lock.Tally.rejecters_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, hc.trans ?_⟩
    rw [vec_len_val, hy.rows]
    split
    · simp [*]
    · simp only [tallyOf, hy.length, List.filter_filter]
      refine congrArg _ (List.filter_congr fun i hi => ?_)
      rw [Bool.eq_iff_iff]
      simp only [List.mem_filter, hi, true_and, decide_eq_true_eq, Bool.and_eq_true, and_comm]

theorem false_rows_spec (h : SettingIs x s) {y : lock.Tally} (hy : TallyGood O s y) :
    y.false_rows x ⦃ r => nats r.val = (tallyOf y).falseRows O s ⦄ := by
  unfold lock.Tally.false_rows lock.Tally.false_rows_loop
  rw [hy.serves h, bind_tc_ok, if_pos rfl]
  have := h.most; have := h.n; have := h.f; have := usize_big
  step as ⟨e, he⟩
  refine party_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range' 1 k).filter fun j =>
    s.f < ((tallyOf y).compared.filter fun i => j ∈ (tallyOf y).compared ∧ (tallyOf y).Refuses O i j).length) _ s.n _ _ (by omega)
    rfl ?_ ?_
  · intro j l it it' v hj hl en hv
    have : v.val.length ≤ l := by rw [← nats_length, hv]; exact (List.length_filter_le ..).trans (by simp)
    simp only [lock.Tally.false_rows_loop.body, en, bind_tc_ok, uncurry_apply_pair, upto_succ, List.filter_append, ← hv]
    refine spec_bind (rejecters_spec h hy hj hl) fun c hc => ?_
    rw [List.filter_singleton, ← hc]
    split
    · refine spec_bind (vpush v j (by omega)) fun v' ⟨h', _⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [decide_eq_true (by scalar_tac), h', nats_append, ← hj]; rfl
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [decide_eq_false (by scalar_tac)]; simp
  · intro it it' v en hv
    simp only [lock.Tally.false_rows_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hv⟩

end Refine.Freshet
