-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Own.Sums
import Refine.Flat203.Proof.Same.Weights
import Refine.Flat203.Proof.Same.HeldDigest
import Refine.Flat.Proof.Loops
/-! # The sums over the rows of the keys -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Finset Refine.Flat Rust aggregate_flat_verify_203
open Aggregate.Flat (Digested eqR)

/-- An unreduced sum of c products at most, which stands for y. -/
def SumIs (c : ℕ) (s : SumQ) (y : Fq) : Prop :=
  (∀ t < dq, s.val[t]!.val ≤ c * (8380417 * 8380417)) ∧ A.of (fun t => s.val[t]!.val) = y

theorem SumIs.zero : SumIs 0 (Array.repeat _ 0#u64) 0 := by
  have h (t : ℕ) : ((Array.repeat _ 0#u64 : SumQ).val[t]!).val = 0 := by
    rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  exact ⟨fun t _ => (h t).le, by simp only [h, Aggregate.Flat.Ext.of, Nat.cast_zero, zero_mul, sum_const_zero]⟩
theorem SumIs.mono {c c' : ℕ} {s : SumQ} {y : Fq} (h : SumIs c s y) (hc : c ≤ c') : SumIs c' s y :=
  ⟨fun t ht => (h.1 t ht).trans (Nat.mul_le_mul_right _ hc), h.2⟩

theorem add_scaled_spec {c : ℕ} {s : SumQ} {y z : Fq} {w : fq.F} (h : SumIs c s y) (hc : c < 2 ^ 18) (x : U32)
    (hx : x.val < 8380417) (hw : IsF w z) : sides.plain.add_scaled s x w ⦃ r => SumIs (c + 1) r (y + x.val * z) ⦄ := by
  unfold sides.plain.add_scaled sides.plain.add_scaled_loop
  refine WP.spec_mono (index_loop _ (fun k o => w = o.2 ∧ ∀ t < dq,
    o.1.val[t]!.val = s.val[t]!.val + if t < k then x.val * w.val[t]!.val else 0)
    (fun r => ∀ t < dq, r.val[t]!.val = s.val[t]!.val + x.val * w.val[t]!.val) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_)
    fun r hr => ⟨fun t ht => ?_, ?_⟩
  · rintro t it it' ⟨o, _⟩ ht e ⟨rfl, ho⟩
    rw [fq_DEGREE] at ht
    dsimp only at ho
    simp only [sides.plain.add_scaled_loop.body, e, bind_tc_ok]
    have hl := SumQ_length o
    have hp : x.val * w.val[t.val]!.val ≤ 8380417 * 8380417 := Nat.mul_le_mul hx.le (hw.2 _ ht).le
    have hs : s.val[t.val]!.val ≤ (2 ^ 18 - 1) * (8380417 * 8380417) :=
      (h.1 _ ht).trans (Nat.mul_le_mul_right _ (by omega))
    have h0 := ho _ ht
    rw [if_neg (lt_irrefl _), add_zero] at h0
    step as ⟨i, hi⟩
    step with F_index w t ht as ⟨u, hu⟩
    subst hu
    step as ⟨i2, hi2⟩
    have e1 : i.val = x.val := by rw [hi]; simp
    have e2 : i2.val = w.val[t.val]!.val := by rw [hi2]; simp
    have h5 : i.val * i2.val ≤ 8380417 * 8380417 := by rw [e1, e2]; exact hp
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have e4 : i4.val = s.val[t.val]!.val := by rw [hi4, ← h0, getElem!_pos]
    step as ⟨i5, hi5⟩
    step as ⟨a, ha⟩
    refine ⟨_, rfl, rfl, fun j hj => ?_⟩
    show a.val[j]!.val = _
    rw [ha, Array.set_val_eq, set_get (by omega)]
    split
    · subst j; rw [if_pos (by omega), hi5, e4, hi3, e1, e2]
    · rw [ho j hj]; congr 1; split <;> split <;> first | rfl | omega
  · rintro it it' ⟨o, _⟩ e ⟨rfl, ho⟩
    rw [fq_DEGREE] at ho
    simp only [sides.plain.add_scaled_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, fun t ht => by rw [ho t ht, if_pos ht]⟩
  · have := h.1 t ht
    have hp : x.val * w.val[t]!.val ≤ 8380417 * 8380417 := Nat.mul_le_mul hx.le (hw.2 _ ht).le
    rw [hr t ht, add_mul]; omega
  · rw [← h.2, ← hw.1, mul_comm, toF, ← of_scale (u := fun t => x.val * w.val[t]!.val) fun t _ => by push_cast; ring]
    exact of_add fun t ht => by rw [hr t ht]; push_cast; rfl

theorem reduced_spec {c : ℕ} {s : SumQ} {y : Fq} (h : SumIs c s y) : sides.plain.reduced s ⦃ r => IsF r y ⦄ := by
  unfold sides.plain.reduced sides.plain.reduced_loop
  refine WP.spec_bind (fill_packed id _ (fun t v => v.val = s.val[t]!.val % 8380417) _ _ (fq_DEGREE.trans_le le_rfl) ?_ ?_)
    fun r hr => ?_
  · intro t it it' o ht e
    rw [fq_DEGREE] at ht
    simp only [sides.plain.reduced_loop.body, e, bind_tc_ok, id]
    have hl := SumQ_length s
    step as ⟨i, hi⟩
    step as ⟨q, hq⟩
    have e1 : q.val = 8380417 := by rw [hq, ← Q_val]; simp
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with F_update o t i3 ht as ⟨z, hz⟩
    subst hz
    refine ⟨i3, ?_, rfl⟩
    rw [hi3, UScalar.cast_val_eq, hi2, e1, hi, getElem!_pos]
    exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide)).trans (by decide))
  · intro it it' o e
    simp [sides.plain.reduced_loop.body, e]
  · rw [fq_DEGREE] at hr
    exact (WP.spec_ok _).2 ⟨h.2 ▸ of_congr fun t ht => by rw [hr t ht, fq_cast_mod],
      fun t ht => hr t ht ▸ Nat.mod_lt _ (by decide)⟩

variable [X : Ext] {dig : Bool} {S : Digested} {c j : ℕ} {f : ℕ → Fq} {key : keys.Key} {w : fq.F} {z : Fq}

theorem SignerIs.entry (h : SignerIs key dig S j) (k m i : Usize) (hk : k.val < 6) (hm : m.val < 6) (hi : i.val < 256) :
    key.value k m i ⦃ x => x.val = entry S j k m i ⦄ :=
  WP.spec_mono (h.1 k m i hk hi hm) fun x hx => by rw [Refine.Flat.entry, dif_pos (And.intro hk hi), hx]

theorem add_row_spec (sums : Slice SumQ) (h : Pt (SumIs c) sums.val 256 f) (hc : c < 2 ^ 18) (hk : SignerIs key dig S j)
    (k m : Usize) (h1 : k.val < 6) (h2 : m.val < 6) (hw : IsF w z) : sides.plain.add_row sums key k m w ⦃ r =>
      Pt (SumIs (c + 1)) r.val 256 fun i => f i + entry S j k m i * z ⦄ := by
  unfold sides.plain.add_row sides.plain.add_row_loop
  rw [← N_val] at h ⊢
  refine each_loop _ _ _ h ?_ ?_
  · intro i it it' x hi e hl hx
    rw [N_val] at hi hl
    simp only [sides.plain.add_row_loop.body, e, bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    step with hk.entry k m i h1 h2 hi as ⟨v, hv⟩
    have ha' : SumIs c a (f i.val) := by rw [ha, ← getElem!_pos]; exact hx
    step with add_scaled_spec ha' hc v (hv ▸ entry_lt ..) hw as ⟨a1, h3⟩
    exact ⟨a1, hv ▸ h3, by rw [hb]⟩
  · intro it it' x e
    simp [sides.plain.add_row_loop.body, e]

theorem add_column_spec (sums : Slice SumQ) (h : Pt (SumIs c) sums.val 256 f) (hc : c + 6 ≤ 2 ^ 18)
    (hk : SignerIs key dig S j) (m : Usize) (h2 : m.val < 6) (hw : IsF w z) : sides.plain.add_column sums key m w ⦃ r =>
      Pt (SumIs (c + 6)) r.val 256 fun i => f i + ∑ k ∈ range 6, (entry S j k m i : Fq) * (z * A.x ^ k) ⦄ := by
  unfold sides.plain.add_column sides.plain.add_column_loop
  refine index_loop _ (fun n (x : Slice SumQ) => Pt (SumIs (c + n)) x.val 256 fun i => f i + ∑ k ∈ range n, (entry S j k m i : Fq) * (z * A.x ^ k))
    _ _ _ _ (by simp) (h.congr fun _ _ => by simp) ?_ ?_
  · intro k it it' x hk' e hx
    rw [K_val] at hk'
    have := dq_range
    simp only [sides.plain.add_column_loop.body, e, bind_tc_ok]
    step with times_power_of_x_spec hw k (by omega) as ⟨v, hv⟩
    step with add_row_spec x hx (by omega) hk k m hk' h2 hv as ⟨y, hy⟩
    exact ⟨_, rfl, hy.congr fun i _ => by rw [sum_range_succ, add_assoc]⟩
  · intro it it' x e hx
    simp only [sides.plain.add_column_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by rwa [K_val] at hx⟩

variable {st : statement.held.Statement} {n : ℕ} {p : ℕ → Fq}

theorem StIs.few (h : StIs st dig S) : S.s ≤ 2 ^ S.n ∧ S.s ≤ 1024 := by
  have h1 : S.s ≤ S.slots := Nat.le_add_right ..
  have h2 := h.pin.slots.2
  have h3 : 2 ^ S.n ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) h.pin.small
  omega
theorem StIs.count_eq (h : StIs st dig S) : st.count ⦃ r => r.val = S.s ⦄ := by
  unfold statement.held.Statement.count
  simpa using h.count

theorem column_sums_spec (h : StIs st dig S) (v : Slice fq.F) (hv : Pt IsF v.val n p) (hn : S.s ≤ n) (m : Usize) (hm : m.val < 6) :
    sides.plain.column_sums st v m ⦃ r => Pt (SumIs (6 * S.s)) r.val 256 fun i =>
      ∑ j ∈ range S.s, ∑ k ∈ range 6, (entry S j k m i : Fq) * (p j * A.x ^ k) ⦄ := by
  unfold sides.plain.column_sums sides.plain.column_sums_loop
  refine WP.spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_array _ (fun _ => rfl) _)) fun t ht => ?_
  refine WP.spec_bind h.count_eq fun s hs => ?_
  have := h.few
  refine index_loop _ (fun a (x : alloc.vec.Vec SumQ) => Pt (SumIs (6 * a)) x.val 256 fun i =>
    ∑ j ∈ range a, ∑ k ∈ range 6, (entry S j k m i : Fq) * (p j * A.x ^ k)) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [ht.1, N_val]
    exact Pt.copies SumIs.zero 256
  · intro j it it' x hj e hx
    have := hv.1
    simp only [sides.plain.column_sums_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    step with h.signer j (by omega) as ⟨key, hk⟩
    step as ⟨u, hu⟩
    have hu' : IsF u (p j.val) := hu ▸ hv.get (by omega)
    step with add_column_spec _ hx (by omega) hk m hm hu' as ⟨y, hy⟩
    exact ⟨_, rfl, hy.congr fun i _ => (sum_range_succ _ _).symm⟩
  · intro it it' x e hx
    simp only [sides.plain.column_sums_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by rwa [hs] at hx⟩

theorem key_weighed_spec {g : ℕ → Fq} (ws : Slice fq.F) (hw : Pt IsF ws.val 256 g) (sums : Slice SumQ)
    (h : Pt (SumIs c) sums.val 256 f) : sides.plain.weighed ws sums ⦃ r => IsF r (∑ i ∈ range 256, g i * f i) ⦄ := by
  unfold sides.plain.weighed sides.plain.weighed_loop
  refine index_loop _ (fun a x => IsF x (∑ i ∈ range a, g i * f i)) _ _ _ _ (by simp) (by simpa using IsF.zero) ?_ ?_
  · intro i it it' x hi e hx
    rw [N_val] at hi
    have := hw.1
    have := h.1
    simp only [sides.plain.weighed_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    have hu' : IsF u (g i.val) := hu ▸ hw.get (by omega)
    step as ⟨a, ha⟩
    have ha' : SumIs c a (f i.val) := ha ▸ h.get (by omega)
    step with reduced_spec ha' as ⟨f1, h1⟩
    step with fq_mul_spec hu' h1 as ⟨f2, h2⟩
    step with fq_add_spec hx h2 as ⟨f3, h3⟩
    exact ⟨_, rfl, by rw [sum_range_succ]; exact h3⟩
  · intro it it' x e hx
    simp only [sides.plain.weighed_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by rwa [N_val] at hx⟩

theorem key_side_spec {R : Type} (rn : run.Runner R) (r : R) (h : StIs st dig S) {ρ xs xu : ℕ → Fq} (v a b : Slice fq.F)
    (hv : Pt IsF v.val (2 ^ S.n) (eqR S.n xs)) (ha : Pt IsF a.val 8 ρ) (hb : Pt IsF b.val 8 xu) :
    sides.plain.key_side rn st v a b r ⦃ ks s =>
      Pt IsF ks.val 6 (column A S ρ xs xu) ∧ IsF s (∑ i ∈ range 256, omega ρ xu i) ⦄ := by
  unfold sides.plain.key_side sides.plain.key_side_loop
  step with transform_table_spec a b ha hb as ⟨om, ho⟩
  have hL := L_val
  step as ⟨six, h6⟩
  have h6' : six.val = 6 := by omega
  refine WP.spec_bind (pushing_loop (R := IsF) (p := column A S ρ xs xu) _ six _ rfl ?_ ?_) fun t ht => ?_
  · intro m it it' x hm e hl
    simp only [sides.plain.key_side_loop.body, e, bind_tc_ok]
    step with column_sums_spec h v hv h.few.1 m (by omega) as ⟨cs, hc⟩
    step with key_weighed_spec om.deref (by simpa using ho) cs.deref (by simpa using hc) as ⟨y, hy⟩
    have := usize_big
    step as ⟨x', hx'⟩
    exact ⟨y, x', hy, hx', rfl⟩
  · intro it it' x e
    simp [sides.plain.key_side_loop.body, e]
  · rw [h6'] at ht
    have := ht.1
    step as ⟨f0, h0⟩
    step as ⟨f1, h1⟩
    step as ⟨f2, h2⟩
    step as ⟨f3, h3⟩
    step as ⟨f4, h4⟩
    step as ⟨f5, h5⟩
    step with digest_total_spec om.deref (by simpa using ho) as ⟨s, hs⟩
    refine ⟨⟨by simp, fun i hi => ?_⟩, hs⟩
    interval_cases i
    · exact h0 ▸ ht.get (i := 0) (by omega)
    · exact h1 ▸ ht.get (i := 1) (by omega)
    · exact h2 ▸ ht.get (i := 2) (by omega)
    · exact h3 ▸ ht.get (i := 3) (by omega)
    · exact h4 ▸ ht.get (i := 4) (by omega)
    · exact h5 ▸ ht.get (i := 5) (by omega)

end Refine.Flat203.Code
