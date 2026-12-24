import Refine.Yedoma.Proof.Script.ReadTop
import Refine.Yedoma.Proof.Count
/-! # The count and the test of Band -/
noncomputable section
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical
open _root_.seed_engine.program (Wire Public)
open Refine.SeedEngine (Words64 bit)
open Common (Bytes Vec Fq q)
open Read
open Refine.Mldsa (Poly Red rq si centre1 intProduct)

namespace Read
theorem flattened (a : Array Poly 6#usize) : core.slice.SliceArray.as_flattened (Array.to_slice a) ⦃ r =>
    nats r.val = flat a.val ∧ r.val.length = 1536 ⦄ := by
  have e : nats (a.val.flatMap (·.val)) = flat a.val := by simp [nats, flat, List.map_flatMap]
  have l : (a.val.flatMap (·.val)).length = 1536 := by
    have := congrArg List.length e
    rw [flat_length, show a.val.length = 6 from a.property] at this
    rw [nats, List.length_map] at this
    exact this
  have := usize_big
  unfold core.slice.SliceArray.as_flattened
  have v : (Array.to_slice a).val = a.val := by simp
  rw [dif_pos (by rw [v]; exact l.le.trans (by omega))]
  simp only [spec_ok]
  simpa [v] using And.intro e l
theorem full_range {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice T) v () ⦃ s => s.val = v.val ⦄ := (spec_ok v.slice).2 rfl
theorem range_small {p : Profile} (h : p.Valid) : p.range < 2 ^ 30 := by
  have := h.sizes; simp only [Profile.range]; omega
theorem hint_shifts_reads (g : key.Group) (c : Poly) (hc : Ball (nats c.val)) (ht : Residues q 1536 (flat g.t.val)) :
    sign.hint_shifts g c ⦃ r => ints r.val = List.ofFn (hintShifts (flat g.t.val) (nats c.val)) ⦄ := by
  obtain ⟨c1, c2, c3⟩ := hc.poly
  have l6 : g.t.val.length = 6 := g.t.property
  unfold sign.hint_shifts sign.hint_shifts_loop
  refine index_loop _ (fun k r => ints r.val = (List.ofFn (hintShifts (flat g.t.val) (nats c.val))).take (256 * k) ∧ r.val.length = 256 * k)
    _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < 6 := hi
    have big := usize_big
    have u (j : ℕ) (hj : j < 256) : ((g.t.val[i.val]!).val[j]!).val = (flat g.t.val)[256 * i.val + j]! := by
      rw [flat_get _ _ (by omega), show (256 * i.val + j) / 256 = i.val by omega, show (256 * i.val + j) % 256 = j by omega]
    simp only [sign.hint_shifts_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : g.t.val[i.val]! = a := by rw [ha, getElem!_pos]
    rw [ea] at u
    have red : Red a := fun j hj => by
      have : 256 * i.val + j < (flat g.t.val).length := by rw [ht.1]; omega
      rw [u j hj, getElem!_pos (flat g.t.val) _ this]; exact ht.2 _ (List.getElem_mem _)
    step with Mldsa.power2rounds_spec a red as ⟨t1, t0, _, _, n0, e0⟩
    step with Mldsa.challenge_times_spec c t0 c1 c2 ((Nat.mul_le_mul c3 n0).trans_lt (by norm_num)) as ⟨a1, ha1⟩
    have la : a1.val.length = 256 := a1.property
    step as ⟨s, hs⟩
    have hs : s.val = a1.val := by simp [hs]
    step with extend_spec' core.clone.CloneI32 (fun _ => rfl) r s (by rw [hs]; omega) as ⟨o, ho⟩
    try refine ⟨_, rfl, ?_⟩
    refine ⟨?_, by rw [ho, hs, List.length_append]; omega⟩
    rw [Nat.mul_succ, List.take_add, ← h1, ho, hs]
    simp only [ints, List.map_append, List.append_cancel_left_eq]
    refine List.ext_getElem (by rw [List.length_map, la, List.length_take, List.length_drop, List.length_ofFn]; omega) fun j j1 j2 => ?_
    have hj : j < 256 := by simpa [la] using j1
    have ej := congrArg (·[j]) ha1
    simp only [si, Vector.getElem_ofFn, intProduct] at ej
    rw [getElem!_pos a1.val j (by omega)] at ej
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn, ej, hintShifts, Common.scale, Common.ringMul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have d : (⟨256 * i.val + j, by omega⟩ : Fin (6 * 256)).divNat = ⟨i.val, hi⟩ := Fin.ext (by simp only [Fin.coe_divNat]; omega)
    have m : (⟨256 * i.val + j, by omega⟩ : Fin (6 * 256)).modNat = ⟨j, hj⟩ := Fin.ext (by simp only [Fin.coe_modNat]; omega)
    rw [d, m]
    have t0k : (si t0)[k.val]'k.isLt =
        Common.low (vector q 6 (flat g.t.val)) (finProdFinEquiv ((⟨i.val, hi⟩ : Fin 6), k) : Fin (6 * 256)) := by
      have uk : (flat g.t.val).getD (k.val + 256 * i.val) 0 = (a.val[k.val]!).val := by
        rw [u k.val k.isLt, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, Nat.add_comm]; rfl
      rw [e0, Common.low_form, vector, finProdFinEquiv_apply_val, uk]
      simp only [Vector.getElem_map, rq, Vector.getElem_ofFn, Fips204.power2Round]
      rfl
    rw [← t0k]
    simp only [chal_nats, Int.cast_id, si, Fin.getElem_fin, Vector.getElem_ofFn]
  · rintro it it' r e ⟨h1, -⟩
    simp only [sign.hint_shifts_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h1, List.take_of_length_le (by rw [List.length_ofFn]; rfl)]
end Read

variable [X : Engine] {S : Type}
omit X in
theorem opened_all (y : Replies) (l : List Public) (m : List (List ℕ)) (h : l.mapM (y.residues q) = some m) (P : List ℕ → Prop)
    (hP : ∀ p a, y.residues q p = some a → P a) : m.length = l.length ∧ ∀ a ∈ m, P a := by
  induction l generalizing m with
  | nil => cases h; simp
  | cons c l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, e, m', e', rfl⟩ := h
    obtain ⟨i1, i2⟩ := ih m' e'
    exact ⟨by simp [i1], by simpa using ⟨hP _ _ e, i2⟩⟩
theorem opened_under (I : sign.Shown S) (c : sign.Script) (x : S) {v : List ℕ} (h : (Script.of c).opened (shownBy I x) = some v) :
    ∀ a ∈ v, a < q := by
  unfold Script.opened at h
  split_ifs at h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
  intro a ha
  obtain ⟨l, hl, ha⟩ := List.mem_flatten.1 ha
  exact (opened_all _ _ _ hm (∀ a ∈ ·, a < q) fun p a h => (shown_residues h).choose_spec.2.2.2).2 l hl a ha
theorem opened_short (I : sign.Shown S) (c : sign.Script) (x : S) {v : List ℕ} (h : (Script.of c).opened (shownBy I x) = some v) :
    v.length ≤ 2 ^ 29 := by
  unfold Script.opened at h
  split_ifs at h with hl
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := opened_all _ _ _ hm (·.length ≤ 2 ^ 24) fun p a h => by
    obtain ⟨s, -, rfl, hs, -⟩ := shown_residues h
    simpa [nats, lanes] using hs.le
  have := List.sum_le_card_nsmul (m.map List.length) (2 ^ 24) (by simpa using h2)
  rw [List.length_flatten]
  simp only [List.length_map, smul_eq_mul] at this
  omega
theorem tallies_follows (I : sign.Shown S) (c : sign.Script) (g : key.Group) (x : S) (hp : (Profile.of c.p).Valid)
    (ht : Residues q 1536 (flat g.t.val)) :
    Moves (sign.Script.impl.count I c g x) (Script.tallies (shownBy I x) (flat g.t.val) (.of c)) IsScript := by
  intro t hb
  simp only [Script.tallies, run_bind, run_get, run_reply, run_attempt, run_need, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨_, _, ⟨rfl, rfl⟩, v, _, ⟨_, hv, rfl, rfl⟩, _, _, ⟨h0, rfl, rfl⟩, _, _, ⟨⟨h1, h2⟩, -, rfl⟩, e⟩ := hb
  cases e
  have hi : c.current.val < c.tries.val.length := by simpa [Script.of] using h0
  have et : (Script.of c).tries[(Script.of c).current] = Try.of c.tries.val[c.current.val] := by simp [Script.of]
  rw [et] at h2 ⊢
  have hq := opened_under I c x hv
  unfold sign.Script.impl.count
  step with opened_follows I c x v hv as ⟨o, ho⟩
  subst ho
  step as ⟨t, ht'⟩
  rw [← ht'] at h2 ⊢
  step with hint_shifts_reads g t.c h2 ht as ⟨e, he⟩
  step as ⟨t1, ht1⟩
  rw [← ht'] at ht1
  subst ht1
  simp only [lift, bind_tc_ok]
  step with flattened t1.w1 as ⟨w, hw, lw⟩
  step as ⟨R, hR⟩
  have lo : o.val.length = 1536 := by simpa [nats] using h1
  have le : e.val.length = 1536 := by
    have := congrArg List.length he
    rw [List.length_ofFn, ints, List.length_map] at this
    exact this
  step with Proof.count_spec o.deref w e.deref R c.limits.hints
    (fun a ha => (hq _ (List.mem_map_of_mem (by simpa using ha))).trans (by norm_num [q])) (hR ▸ range_small hp) (by simp; omega)
    (by simp; omega) as ⟨k, hk⟩
  rw [show o.deref.val = o.val by simp, show e.deref.val = e.val by simp, hw, he, hR] at hk
  simp only [IsScript, Script.of, Try.of, hk, he]
theorem banded_follows (I : sign.Shown S) (c : sign.Script) (x : S) (hp : (Profile.of c.p).Valid) {P : Prop} {s : Script}
    (h : Script.banded (shownBy I x) (.of c) = some (P, s)) : s = .of c ∧ sign.Script.band I c x ⦃ b => (b = true ↔ P) ⦄ := by
  simp only [Script.banded, run_bind, run_get, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  unfold sign.Script.band
  have ec : (Script.of c).count = Tally.of c.count := rfl
  rw [ec] at h
  cases hc : c.count with
  | Closed => simp only [hc, Tally.of, run_pure, Option.some.injEq, Prod.mk.injEq] at h; simp [← h.1, ← h.2]
  | Decided => simp only [hc, Tally.of, run_pure, Option.some.injEq, Prod.mk.injEq] at h; simp [← h.1, ← h.2]
  | Band sure doubt =>
    simp only [hc, Tally.of, run_bind, run_attempt, run_reply, run_need, run_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, ⟨h0, rfl, rfl⟩, m, _, ⟨_, hm, rfl, rfl⟩, _, _, ⟨⟨h1, h2, h3, h4, h5⟩, -, rfl⟩, rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    have hi : c.current.val < c.tries.val.length := by simpa [Script.of] using h0
    have et : (Script.of c).tries[(Script.of c).current] = Try.of c.tries.val[c.current.val] := by simp [Script.of]
    rw [et]
    have lv : c.v.val.length = 1536 := by simpa [Script.of, nats] using h1.1
    have le : c.shifts.val.length = 1536 := by simpa [Script.of, ints] using h2
    have lm := opened_short I c x hm
    have big := usize_big
    dsimp only
    step with full_range c.v as ⟨s, hs⟩
    step with full_range c.shifts as ⟨s1, hs1⟩
    step as ⟨t, ht⟩
    simp only [lift, bind_tc_ok]
    step with flattened t.w1 as ⟨w, hw, lw⟩
    step with opened_follows I c x m hm as ⟨o, ho⟩
    subst ho
    step as ⟨R, hR⟩
    have dd : doubt.deref.val = doubt.val := by simp
    have od : o.deref.val = o.val := by simp
    have ld : doubt.val.length ≤ o.val.length := by simpa [nats] using h4
    have lo : o.val.length ≤ 2 ^ 29 := by simpa [nats] using lm
    simp only [lanes] at h5
    refine spec_mono (Proof.band_spec s w s1 R doubt.deref o.deref sure c.limits.hints
      (fun a ha => (h1.2 _ (List.mem_map_of_mem (hs ▸ ha))).trans (by norm_num [q])) (by rw [hs, hs1]; omega) (by rw [hs]; omega)
      (fun i hi => by rw [hs, lv]; exact h3 _ (List.mem_map_of_mem (dd ▸ hi))) (by rw [dd, od]; exact ld) (by rw [dd]; omega)) fun b hb => ?_
    rw [hb, hs, hs1, hw, dd, od, hR, ht]
    rfl

end Refine.Yedoma.Sign
