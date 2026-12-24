import Refine.OutsideTables.Proof.Values.Base
/-! # Vectors, and products modulo X^4 - 31 -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open Finset

theorem elK_inj {a b : seed_engine.k.K} (h : elK a = elK b) : a = b :=
  Aeneas.Std.Array.ext _ _ (wide_inj (by simp) (digits_gen_inj (wide_four a) (wide_four b) h))
theorem Has.inj {l : Lens} {x x' : Both} {v : Vals} (h : Has l x v) (h' : Has l x' v) : x = x' := by
  obtain ⟨p, k⟩ := x; obtain ⟨p', k'⟩ := x'
  have a : p.val = p'.val := List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (h.1.trans h'.1.symm)
  have b : k.val = k'.val := List.map_injective_iff.2 (fun _ _ => elK_inj) (h.2.trans h'.2.symm)
  congr 1 <;> exact alloc.vec.Vec.ext _ _ ‹_›
theorem zeros_has {l : Lens} (a) (ha : IsLens a l) : Both.zeros a ⦃ r => Has l r 0 ⦄ := by
  obtain ⟨x, y, e, ex, ey⟩ := lens_eq ha
  unfold Both.zeros
  step as ⟨i, ei⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 i rfl as ⟨v, ev⟩
  step as ⟨j, ej⟩
  step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO j rfl as ⟨w, ew⟩
  simp only [e, List.getElem_cons_zero, List.getElem_cons_succ] at ei ej
  rw [has_iff, ev, ew, ei, ej, ex, ey]
  exact ⟨.replicate _ fun _ => isP_zero, .replicate _ fun _ => elK_zero⟩

theorem add_has {l l' : Lens} {x y v v' r} {w : Vals} (hx : Has l x v) (hy : Has l' y v') (a : l'.1 ≤ l.1) (b : l'.2 ≤ l.2) (hw : IsWeight r w) :
    Both.add x y r ⦃ z => Has l z (v + upTo l' v' * scalar (w.1 0) (w.2 0)) ⦄ := by
  obtain ⟨x1, x2⟩ := has_iff.1 hx; obtain ⟨y1, y2⟩ := has_iff.1 hy
  obtain ⟨r1, r2⟩ := r
  unfold Both.add Both.add_loop0 Both.add_loop1
  refine spec_bind (write_loop (ρ := IsP) (fun z : Both => z.p.val) (fun _ z => z.k = x.k) 0 v.1 (fun i => v.1 i + v'.1 i * w.1 0) _
    (fun z => z.2 = (r1, r2) ∧ z.1.k = x.k ∧ Each IsP l.1 z.1.p.val fun i => v.1 i + (upTo l' v').1 i * w.1 0) _ _ (by simpa [y1.1]) x1 rfl ?_ ?_) ?_
  · intro i it it' z hi hb e j _ h
    simp only [Nat.zero_add] at hi h ⊢
    have hb : i.val < y.p.val.length := by simpa using hb
    simp only [Both.add_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, eu⟩
    step as ⟨t, et⟩
    refine spec_bind (mulP t r1 (et ▸ y1.2 _ hb) hw.1) fun m hm => spec_bind (addP u m (eu ▸ h) hm) fun s hs => ?_
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec z.p i hi) ?_
    rintro ⟨_, back⟩ ⟨-, rfl⟩
    exact (spec_ok _).2 ⟨_, s, rfl, by simp, hs, j⟩
  · intro it it' z e j h
    simp only [Both.add_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, rfl, j, h.congr fun i _ => ?_⟩
    simp only [patch, upTo, alloc.vec.Vec.len_val, alloc.vec.Vec.length, y1.1]
    split <;> rename_i c
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), zero_mul, add_zero]
  rintro ⟨z, _⟩ ⟨rfl, zk, z1⟩
  refine write_loop (ρ := IsK) (fun z : Both => z.k.val) (fun _ u => u.p = z.p) 0 v.2 (fun i => v.2 i + v'.2 i * w.2 0) _ _ _ _
    (by simpa [y2.1]) (by rw [show z.k = x.k from zk]; exact x2) rfl ?_ ?_
  · intro i it it' u hi hb e j _ h
    simp only [Nat.zero_add] at hi h ⊢
    have hb : i.val < y.k.val.length := by simpa using hb
    simp only [Both.add_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨c, ec⟩
    step as ⟨t, et⟩
    step as ⟨m, hm⟩
    step as ⟨s, hs⟩
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec u.k i hi) ?_
    rintro ⟨_, back⟩ ⟨-, rfl⟩
    refine (spec_ok _).2 ⟨_, s, rfl, by simp, ?_, j⟩
    rw [IsK, hs, hm, ec, et, h, y2.2 _ hb, hw.2]
  · intro it it' u e j h
    simp only [Both.add_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, has_iff.2 ⟨j ▸ z1, h.congr fun i _ => ?_⟩⟩
    simp only [patch, upTo, alloc.vec.Vec.len_val, alloc.vec.Vec.length, y2.1, Prod.snd_add, Prod.snd_mul, Pi.add_apply, Pi.mul_apply, scalar]
    split <;> rename_i c
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), zero_mul, add_zero]
/-- The same for vectors of one length. -/
theorem add_same {l : Lens} {x y v v' r} {w : Vals} (hx : Has l x v) (hy : Has l y v') (hw : IsWeight r w) :
    Both.add x y r ⦃ z => Has l z (v + v' * scalar (w.1 0) (w.2 0)) ⦄ :=
  spec_mono (add_has hx hy le_rfl le_rfl hw) fun _ h => Has.congr h (fun i hi => by simp [upTo, hi]) fun i hi => by simp [upTo, hi]

/-- One term of the product. -/
def term4 (a b : ℕ → Fp) (i j c : ℕ) : Fp := if i + j = c then a i * b j else if i + j = c + 4 then 31 * (a i * b j) else 0
theorem times_each (W : Words64) (a b : Slice U64) {x y : ℕ → Fp} (ha : ∀ i < 4, ∃ h : i < a.val.length, IsP a.val[i] (x i))
    (hb : ∀ i < 4, ∃ h : i < b.val.length, IsP b.val[i] (y i)) : four.times a b ⦃ r => Each IsP 4 r.val (times4 x y) ⦄ := by
  have M := umax W
  unfold four.times four.times_loop0
  refine index_loop _ (fun i (o : Array U64 4#usize) => Each IsP 4 o.val fun c => ∑ i ∈ range i, ∑ j ∈ range 4, term4 x y i j c) _ _ _ _
    (by simp) (by simpa using Each.replicate (ρ := IsP) (x := fun _ => 0) 4 fun _ => isP_zero) ?_ ?_
  · intro i it it' o hi e h
    have hi : i.val < 4 := by simpa using hi
    simp only [four.times_loop0.body, e, bind_tc_ok, uncurry_apply_pair, four.times_loop0_loop0]
    refine spec_bind (index_loop _ (fun j (o : Array U64 4#usize) => Each IsP 4 o.val fun c =>
      ∑ i ∈ range i.val, ∑ j ∈ range 4, term4 x y i j c + ∑ j ∈ range j, term4 x y i.val j c)
      (fun o : Array U64 4#usize => Each IsP 4 o.val fun c => ∑ i ∈ range (i.val + 1), ∑ j ∈ range 4, term4 x y i j c) _ _ _ (by simp)
      (by simpa using h) ?_ ?_) fun o h => (spec_ok _).2 ⟨_, rfl, h⟩
    · intro j jt jt' o hj e h
      have hj : j.val < 4 := by simpa using hj
      obtain ⟨la, pa⟩ := ha _ hi; obtain ⟨lb, pb⟩ := hb _ hj
      simp only [four.times_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨u, eu⟩
      step as ⟨v, ev⟩
      refine spec_bind (mulP u v (eu ▸ pa) (ev ▸ pb)) fun m hm => ?_
      step as ⟨s, es⟩
      step as ⟨c, ec⟩
      step as ⟨t, et⟩
      step as ⟨s', es'⟩
      have lc : c.val < 4 := by omega
      refine spec_bind (Pₘ := fun z => IsP z (term4 x y i.val j.val c.val)) ?_ fun z hz => ?_
      · unfold term4
        split <;> rename_i d
        · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 hm
        · rw [if_neg (by scalar_tac), if_pos (by scalar_tac), mul_comm]
          exact mulP m 31#u64 hm (isP_small (n := 31) rfl (by norm_num))
      refine spec_bind (addP t z (et ▸ h.2 _ _) hz) fun w hw => ?_
      step as ⟨s'', es''⟩
      step as ⟨c', ec'⟩
      step as ⟨o', eo⟩
      have cc : c' = c := by scalar_tac
      refine ⟨_, rfl, ?_⟩
      rw [eo, cc, Array.set_val_eq]
      refine h.set _ (by rwa [sum_range_succ, ← add_assoc]) fun d hd ne => ?_
      rw [sum_range_succ, term4, if_neg (by omega), if_neg (by omega), add_zero]
    · intro jt jt' o e h
      simp only [four.times_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [sum_range_succ] using h⟩
  · intro it it' o e h
    simp only [four.times_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem circ_each (W : Words64) (a b : Slice U64) {x y : ℕ → Fp} (ha : ∀ i < 8, ∃ h : i < a.val.length, IsP a.val[i] (x i))
    (hb : ∀ i < 4, ∃ h : i < b.val.length, IsP b.val[i] (y i)) : four.circ a b ⦃ r => Each IsP 6 r.val (circ x y) ⦄ := by
  obtain ⟨la, -⟩ := ha 7 (by norm_num)
  unfold four.circ
  step as ⟨s, es⟩
  refine spec_bind (times_each W s b (x := x) (fun i hi => ?_) hb) fun u hu => ?_
  · obtain ⟨l, h⟩ := ha i (by omega)
    exact ⟨by simp [es]; omega, by simpa [es, List.slice] using h⟩
  step as ⟨t, et⟩
  refine spec_bind (times_each W t b (x := fun i => x (4 + i)) (fun i hi => ?_) hb) fun v hv => ?_
  · obtain ⟨l, h⟩ := ha (4 + i) (by omega)
    exact ⟨by simp [et, List.slice]; omega, by simpa [et, List.slice] using h⟩
  step*
  refine ⟨rfl, fun i hi => ?_⟩
  have hi : i < 6 := hi
  subst_vars
  interval_cases i
  exacts [hu.2 0 _, hu.2 1 _, hu.2 2 _, hu.2 3 _, hv.2 0 _, hv.2 1 _]
theorem red_at {l : List U64} (h : RedP l) {n : ℕ} (hn : n ≤ l.length) : ∀ i < n, ∃ h : i < l.length, IsP l[i] (cast (nats l) i) :=
  fun i hi => ⟨by omega, (holdsP.1 (holds_self h)).2 i (by omega)⟩
theorem vectors_all : Vectors := fun W _ _ _ => ⟨fun _ _ _ h => ⟨Has.self h, Has.inj h⟩, zeros_has, fun _ _ _ _ _ _ _ => add_has,
  fun a b ha hb lb => ⟨fun la => spec_mono (times_each W a b (red_at ha la) (red_at hb lb)) fun _ => holdsP.2,
    fun la => spec_mono (circ_each W a b (red_at ha la) (red_at hb lb)) fun _ => holdsP.2⟩⟩

end Refine.OutsideTables.Proof
