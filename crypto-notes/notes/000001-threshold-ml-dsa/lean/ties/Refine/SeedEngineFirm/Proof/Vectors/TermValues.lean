import Refine.SeedEngineFirm.Proof.Vectors.TermBits
import Refine.SeedEngineFirm.Proof.Vectors.TermWideLay
import Refine.SeedEngine.Proof.Bundle.FieldS
import Refine.SeedEngine.Proof.Gr.Weights
import Refine.SeedEngine.Proof.Images
/-! # Terms on residues and modulo 2^n -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open Refine.SeedEngine.Batch.Check (upto)
open Refine.SeedEngine.Proof.Gr (pt)
variable {P : Plan} {s : store.Store} {x : Mem} {l : Load} {most : ℕ} {R : Type} [CommRing R]

/-- The field f computes on words under M, which ρ reads. -/
structure Computes (f : bundle.Field) (M : ℕ) (ρ : U32 → R) : Prop where
  zero : ρ 0#u32 = 0 ∧ 0 < M
  scaled : ∀ {y : R} (sum x : Slice U32) (a : U32), a.val < M ∧ ρ a = y → (∀ z ∈ sum.val, z.val < M) → (∀ z ∈ x.val, z.val < M) →
    x.val.length ≤ sum.val.length → bundle.Field.add_scaled f sum x a ⦃ r => r.val.length = sum.val.length ∧ (∀ z ∈ r.val, z.val < M) ∧
      ∀ i : ℕ, ρ r.val[i]! = ρ sum.val[i]! + y * ρ x.val[i]! ⦄
theorem computesQ : Computes ⟨false⟩ q res := ⟨⟨rfl, by decide⟩, field_scaled_spec⟩
theorem computesS : Computes ⟨true⟩ 1021 resS := ⟨⟨rfl, by decide⟩, field_scaledS_spec⟩
variable {f : bundle.Field} {M : ℕ} {ρ : U32 → R} {v : ℕ → List R}
/-- The words hold n values g under M. -/
def Holding (M : ℕ) (ρ : U32 → R) (n : ℕ) (w : List U32) (g : ℕ → R) : Prop := w.length = n ∧ (∀ z ∈ w, z.val < M) ∧ ∀ i < n, ρ w[i]! = g i
theorem Computes.get (h : Computes f M ρ) (w : List U32) (i : ℕ) : ρ w[i]! = (w.map ρ).getD i 0 := by
  by_cases c : i < w.length
  · simp [List.getD_eq_getElem?_getD, c]
  · rw [getElem!_neg w i c, List.getD_eq_default _ _ (by simpa using c)]; exact h.zero.1

theorem add_slot_spec (h : Computes f M ρ) (steps : Slice (Usize × Usize × Usize)) (hB : IsBundle P l (triples steps.val) most)
    (hp : ∀ e ∈ triples steps.val, bundle.firm.part P s (step P e.1) ⦃ d => (residuesIn d).map ρ = v e.1 ∧ (∀ z ∈ residuesIn d, z.val < M) ∧
      (residuesIn d).length = (step P e.1).count.val ⦄) (a : Usize) (n : U32) {y : R} (hc : n.val < M ∧ ρ n = y) (sum : Slice U32) {g}
    (hs : Holding M ρ most sum.val g) : bundle.firm.add_slot P s steps (a, f, n) sum ⦃ r =>
      Holding M ρ most r.val fun i => g i + y * (slotOf v (triples steps.val) a.val).getD i 0 ⦄ := by
  unfold bundle.firm.add_slot bundle.firm.add_slot_loop
  refine slot_loop v steps hB a.val _ (fun L (b : Slice U32) => Holding M ρ most b.val fun i => g i + y * L.getD i 0) _ (by simpa using hs) ?_ ?_
  · rintro i p t o it it' b L e ei ⟨g1, g2, g3⟩ mem hl
    obtain ⟨p1, -, -, -, -, p2⟩ := hB.places _ mem
    have hp := hp _ mem
    dsimp only at p1 p2 hp g3
    simp only [bundle.firm.add_slot_loop.body, e, ei, bind_tc_ok, uncurry_apply_pair]
    split <;> rename_i c
    · replace c : t.val = a.val := by rw [c]
      have hl := hl c
      step with step_at p p1 as ⟨st, es⟩
      subst es
      step with hp as ⟨d, d1, d2, d3⟩
      step as ⟨u, back, u1, u2, u3⟩
      have u2 : u.val.length = b.val.length - o.val := u2
      step as ⟨w, hw⟩
      rw [← hw] at d1 d2 d3
      refine spec_bind (h.scaled u w _ hc (fun z hz => g2 z (List.mem_of_mem_drop (u1 ▸ hz))) d2 (by omega)) fun z ⟨z1, z2, z3⟩ => ?_
      have get : ∀ i < most, (back z).val[i]! = if i < o.val then b.val[i]! else z.val[i - o.val]! := fun i hi => by
        rw [u3]
        split
        · exact List.getElem!_setSlice!_same _ _ _ _ (by omega)
        · exact List.getElem!_setSlice!_middle _ _ _ _ (by omega)
      have len : (back z).val.length = most := by rw [u3, List.length_setSlice!, g1]
      refine (spec_ok _).2 ⟨_, rfl, fun _ => ⟨⟨len, fun w hw => ?_, fun i hi => ?_⟩, by rw [← d1, List.length_map, d3]⟩, fun d => (d c).elim⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        rw [← getElem!_pos _ i hi, get i (len ▸ hi)]
        split
        · exact g2 _ (getElem!_pos b.val i (by omega) ▸ List.getElem_mem _)
        · exact z2 _ (getElem!_pos z.val (i - o.val) (by omega) ▸ List.getElem_mem _)
      · rw [get i hi]
        beta_reduce
        split
        · rw [g3 i hi, List.getD_append _ _ _ _ (by omega)]
        · rw [z3, u1, List.getD_append_right _ _ _ _ (by omega), h.get w.val, d1, hl, show (b.val.drop o.val)[i - o.val]! = b.val[i]! by
            simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]; rw [show o.val + (i - o.val) = i by omega], g3 i hi,
            List.getD_eq_default L _ (by omega), mul_zero, add_zero]
    · exact (spec_ok _).2 ⟨_, rfl, fun d => (c (UScalar.eq_of_val_eq d)).elim, fun _ => ⟨g1, g2, g3⟩⟩
  · intro it it' b e
    simp only [bundle.firm.add_slot_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem residue_term_spec (h : Computes f M ρ) (ht : Valid P.terms) (steps : Slice (Usize × Usize × Usize))
    (hB : IsBundle P l (triples steps.val) most) (hp : ∀ e ∈ triples steps.val, bundle.firm.part P s (step P e.1) ⦃ d =>
      (residuesIn d).map ρ = v e.1 ∧ (∀ z ∈ residuesIn d, z.val < M) ∧ (residuesIn d).length = (step P e.1).count.val ⦄)
    (ask : firm.words.Ask) (hf : f = ⟨decide (ask.class = .Short)⟩) (hc : ask.count.val = most) (hs : (ask.slots.1.val, ask.slots.2.val) = l.slots)
    (j : Usize) (hj : j.val < P.terms.n.val) (w : Weights → R) (hw : ∀ a u, IsFactor (deg P) ask.class a u → a.val < M ∧ ρ a = w u) :
    bundle.firm.residue_term P s steps ask j ⦃ r => Holding M ρ most r.val fun i =>
      ∑ a ∈ Ico l.slots.1 (l.slots.1 + l.slots.2), w (indicatorAt P.terms l.slots j.val a) * (slotOf v (triples steps.val) a).getD i 0 ⦄ := by
  have sl := hB.slots
  rw [← hs] at sl ⊢
  obtain ⟨c, n, a, b⟩ := ask
  dsimp only at *
  have := P.terms.slots.hBounds
  unfold bundle.firm.residue_term
  rw [class_eq, bind_tc_ok]
  refine spec_bind (fromElem_spec _ _ rfl n) fun sum h0 => ?_
  refine spec_bind (Usize.add_spec (x := a) (y := b) (by scalar_tac)) fun z hz => ?_
  unfold bundle.firm.residue_term_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U32) => a.val ≤ k ∧ Holding M ρ most y.val fun i => ∑ u ∈ Ico a.val k,
    w (indicatorAt P.terms (a.val, b.val) j.val u) * (slotOf v (triples steps.val) u).getD i 0) _ _ _ _ (by omega)
    ⟨le_rfl, by simp [h0, hc], fun z hz => List.eq_of_mem_replicate (h0 ▸ hz) ▸ h.zero.2, fun i hi => by simp [h0, hc, hi, h.zero.1]⟩ ?_ ?_
  · rintro u it it' o hu nx ⟨g0, g1⟩
    simp only [bundle.firm.residue_term_loop.body, nx, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, Plan.impl.terms]
    refine spec_bind (((factors P.terms j a b 0#u32 ht hj sl (by simp)).2.2 u (by omega)).1 c) fun y hy => ?_
    rw [← hf]
    refine spec_bind (add_slot_spec h steps hB hp u y (hw _ _ hy) o.slice g1) fun o' ho => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    simp only [Finset.sum_Ico_succ_top g0]
    exact ho
  · rintro it it' o nx ⟨-, g⟩
    simp only [bundle.firm.residue_term_loop.body, nx, bind_tc_ok]
    rw [hz] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem pointsZ_eq (m n count : ℕ) (w : List U64) : pointsZ m n m count w = (List.range count).map (pt m count (zetaL m n) w) := by
  simp only [pointsZ, along, Gr.nats_at]; rfl
theorem spec_of_map {α β : Type} {c : Result α} {g : α → β} {Q : β → Prop} (h : (do let a ← c; ok (g a)) ⦃ Q ⦄) : c ⦃ a => Q (g a) ⦄ := by
  cases c
  · simpa using h
  all_goals simp at h
theorem Parted.wide {p} {n : Usize} {e} (h : Parted P s x (.Z n) p) (hr : (step P p).ring = .Z n) (he : keys.Terms.small P.terms = ok e) :
    bundle.firm.wide_part e s (step P p) n ⦃ w => w.val.length = deg P * (step P p).count.val ∧ (List.range (step P p).count.val).map
      (pt (deg P) (step P p).count.val (zetaL (deg P) n.val) w.val) = (masked x.points (step P p) .none).ls n.val ⦄ := by
  unfold Parted bundle.firm.part at h
  rw [hr] at h
  simp only [he, bind_tc_ok] at h
  refine spec_mono (spec_of_map h) ?_
  rintro w ⟨_, ⟨⟩, a, b⟩
  exact ⟨a, by rw [← pointsZ_eq]; exact (eq_of_heq (Sigma.mk.inj (Vec.sized.inj b)).2).symm⟩

theorem lay_wide_slot_spec (W : Words64) (ht : Valid P.terms) (steps : Slice (Usize × Usize × Usize))
    (hB : IsBundle P l (triples steps.val) most) {n : Usize} (hr : l.ring = .Z n) (hp : ∀ e ∈ triples steps.val, Parted P s x (.Z n) e.1)
    (a points : Usize) (room : most ≤ deg P * points.val) (small : points.val < 2 ^ 40) (blocks : Slice U64)
    (hb : Wides (deg P) (zetaL (deg P) n.val) points.val blocks.val []) : bundle.firm.lay_wide_slot P s steps (a, points, n) blocks ⦃ r =>
      Wides (deg P) (zetaL (deg P) n.val) points.val r.val
        (slotOf (fun p => (masked x.points (step P p) .none).ls n.val) (triples steps.val) a.val) ⦄ := by
  obtain ⟨e', ee, he⟩ := spec_imp_exists (small_spec P.terms ht)
  unfold bundle.firm.lay_wide_slot bundle.firm.lay_wide_slot_loop
  refine slot_loop _ steps hB a.val _ (fun L (b : Slice U64) => Wides (deg P) (zetaL (deg P) n.val) points.val b.val L) _ hb ?_ ?_
  · intro i p t o it it' b L e ei g mem hl
    obtain ⟨p1, p3, -, -, -, p2⟩ := hB.places _ mem
    have hp := (hp _ mem).wide (p3.trans hr) ee
    dsimp only at p1 p2 hp
    simp only [bundle.firm.lay_wide_slot_loop.body, e, ei, ee, bind_tc_ok, uncurry_apply_pair]
    split <;> rename_i c
    · replace c : t.val = a.val := by rw [c]
      step with step_at p p1 as ⟨st, es⟩
      subst es
      step with hp as ⟨w, w1, w2⟩
      refine spec_bind (lay_wide_spec (m := deg P) W e' b w.deref o _ points he g (hl c) (by rw [deref_val, w1]) (by omega) small) fun b' hb' => ?_
      rw [deref_val, w2] at hb'
      refine spec_bind (Bits.wipe w) fun _ _ => (spec_ok _).2 ⟨_, rfl, fun _ => ⟨hb', by rw [← w2]; simp⟩, fun d => (d c).elim⟩
    · exact (spec_ok _).2 ⟨_, rfl, fun d => (c (UScalar.eq_of_val_eq d)).elim, fun _ => g⟩
  · intro it it' b e
    simp only [bundle.firm.lay_wide_slot_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem wide_bundle_spec (W : Words64) (ht : Valid P.terms) (steps : Slice (Usize × Usize × Usize)) (hB : IsBundle P l (triples steps.val) most)
    {n : Usize} (hr : l.ring = .Z n) (hp : ∀ e ∈ triples steps.val, Parted P s x (.Z n) e.1) (ask : firm.words.Ask) (hc : ask.count.val = l.count)
    (hs : (ask.slots.1.val, ask.slots.2.val) = l.slots) (j : Usize) (hj : j.val < P.terms.n.val) :
    bundle.firm.wide_bundle P s steps (ask, n) j ⦃ r => r.val.length = deg P * l.count ∧ ∀ i < l.count,
      pt (deg P) l.count (zetaL (deg P) n.val) r.val i = ∑ a ∈ Ico l.slots.1 (l.slots.1 + l.slots.2), (indicatorAt P.terms l.slots j.val a).l n.val *
        folded (deg P) (zetaL (deg P) n.val) l.count (slotOf (fun p => (masked x.points (step P p) .none).ls n.val) (triples steps.val) a) i ⦄ := by
  have M := umax W
  have hd : Degree (deg P) := (degree_of ht).1
  obtain ⟨h2, h8, -⟩ := hd.bounds
  obtain ⟨r1, r2⟩ := upto_room (a := most) (m := deg P) (by omega)
  have cnt : l.count = upto most (deg P) := by rw [hB.count, hr]; rfl
  obtain ⟨n1, n2⟩ : 1 ≤ n.val ∧ n.val ≤ 41 := by
    obtain c | ⟨k, c, d⟩ := hB.ring
    · simp [LaneRing, hr] at c
    · cases hr.symm.trans c; exact d
  have root : Gr.Root (deg P) (zetaL (deg P) n.val) := ⟨two_pow_L (by omega), (zetaL_spec hd n1).1⟩
  have full := hB.full.2
  have sl := hB.slots
  rw [cap_eq] at full
  rw [← cnt, ← hc] at r1 r2
  rw [← hs] at sl ⊢
  rw [← hc]
  obtain ⟨c, k, a, b⟩ := ask
  dsimp only at *
  have := P.terms.slots.hBounds
  have b1 : deg P * k.val ≤ 8 * k.val := Nat.mul_le_mul_right _ h8
  have b2 : deg P * deg P ≤ 8 * 8 := Nat.mul_le_mul h8 h8
  have b3 : deg P * deg P * k.val ≤ 8 * 8 * k.val := Nat.mul_le_mul_right _ b2
  unfold bundle.firm.wide_bundle
  step as ⟨t, et⟩
  subst et
  step as ⟨e, he⟩
  replace he : IsSmall e (deg P) := he
  have hm := he.2.1
  refine spec_bind (Usize.mul_spec (x := e.m) (y := k) (by rw [hm]; omega)) fun i0 e0 => spec_bind (fromElem_spec _ _ rfl i0) fun sum hsum => ?_
  refine spec_bind (Usize.mul_spec (x := e.m) (y := e.m) (by rw [hm]; omega)) fun i1 e1 => ?_
  refine spec_bind (Usize.mul_spec (x := i1) (y := k) (by rw [e1, hm]; omega)) fun i2 e2 => spec_bind (fromElem_spec _ _ rfl i2) fun bl hbl => ?_
  rw [hm] at e0
  rw [e1, hm] at e2
  refine spec_bind (Usize.add_spec (x := a) (y := b) (by scalar_tac)) fun z hz => ?_
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U64 × alloc.vec.Vec U64 => o.1.val.length = deg P * k.val ∧ ∀ i < k.val,
    pt (deg P) k.val (zetaL (deg P) n.val) o.1.val i = ∑ u ∈ Ico a.val (a.val + b.val), (indicatorAt P.terms (a.val, b.val) j.val u).l n.val *
      folded (deg P) (zetaL (deg P) n.val) k.val (slotOf (fun p => (masked x.points (step P p) .none).ls n.val) (triples steps.val) u) i) ?_ ?_
  swap
  · rintro ⟨o, b⟩ g
    exact spec_bind (Bits.wipe b) fun _ _ => (spec_ok _).2 g
  unfold bundle.firm.wide_bundle_loop0
  refine index_loop _ (fun t (o : alloc.vec.Vec U64 × alloc.vec.Vec U64) => a.val ≤ t ∧ o.2.val.length = deg P * deg P * k.val ∧
    o.1.val.length = deg P * k.val ∧ ∀ i < k.val,
    pt (deg P) k.val (zetaL (deg P) n.val) o.1.val i = ∑ u ∈ Ico a.val t, (indicatorAt P.terms (a.val, b.val) j.val u).l n.val *
      folded (deg P) (zetaL (deg P) n.val) k.val (slotOf (fun p => (masked x.points (step P p) .none).ls n.val) (triples steps.val) u) i)
    _ _ _ _ (by omega) ⟨le_rfl, by simp [hbl, e2], by simp [hsum, e0],
      fun i _ => by rw [pt_zero fun y hy => List.eq_of_mem_replicate (hsum ▸ hy)]; simp⟩ ?_ ?_
  · rintro u it it' ⟨o, bl⟩ hu nx ⟨g0, g1, g2, g3⟩
    dsimp only at g1 g2 g3
    simp only [bundle.firm.wide_bundle_loop0.body, nx, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind ((factors P.terms j a b 0#u32 ht hj sl (by simp)).2.2 u (by omega)).2.1 fun f hf => ?_
    refine spec_bind (Gr.columns_spec root he f) fun cols ⟨_, hcols, _⟩ => ?_
    refine spec_bind (core.slice.Slice.fill.spec _ _ _ ((spec_ok _).2 rfl)) fun y ⟨_, hy⟩ => ?_
    refine spec_bind (lay_wide_slot_spec W ht steps hB hr hp u k r1 (by omega) y (wides_zero (by rw [hy, List.length_replicate]; exact g1)
      fun w hw => List.eq_of_mem_replicate (hy ▸ hw))) fun b' hb' => spec_bind (in_slot_spec steps u) fun there hth => ?_
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 × Usize => r.1 = ⟨b'⟩ ∧ r.2.val = if there then deg P else 0) ?_ ?_
    · cases there <;> exact (spec_ok _).2 ⟨rfl, by simp [hm]⟩
    rintro ⟨_, top⟩ ⟨rfl, htop⟩
    dsimp only at htop
    have fy : Gr.el (deg P) (zetaL (deg P) n.val) f.val = (indicatorAt P.terms (a.val, b.val) j.val u.val).l n.val :=
      (Gr.along_el ..).symm.trans (hf.2 _ n1 (by omega))
    refine spec_bind (add_blocks_spec root e he o ⟨b'⟩ cols top n k (fun c => two_pow_L c) (by rw [htop]; split <;> omega) g2 hb'
      fun d hd => fy ▸ hcols d hd) fun o' ⟨p1, p2⟩ => (spec_ok _).2 ⟨_, rfl, by omega, hb'.1, p1, fun i hi => ?_⟩
    rw [p2 i hi, g3 i hi, Finset.sum_Ico_succ_top g0, htop]
    split
    · rfl
    · rename_i c
      rw [slotOf, List.filter_eq_nil_iff.2 fun e he d => c (hth.2 ⟨e, he, of_decide_eq_true d⟩)]
      simp [folded]
  · rintro it it' ⟨o, bl⟩ nx ⟨-, -, g⟩
    simp only [bundle.firm.wide_bundle_loop0.body, nx, bind_tc_ok]
    rw [hz] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩

end Refine.SeedEngineFirm.Proof.Vectors
