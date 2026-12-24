import Refine.NunatakCores.Proof.Batch.Tags.Slots
import Refine.SeedEngine.Proof.ListsK
import Refine.SeedEngine.Proof.K.Pack
/-! # The elements that W fills, and the forms on them -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
open seed_engine (run.Run)
open Refine.SeedEngine.Batch.Proof (cell_spec)
variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : run.Run} {x x' : Party}
open Refine.SeedEngine.Proof

theorem flat_at {α β : Type} [Inhabited α] [Inhabited β] (f : α → List β) (n : ℕ) (l : List α) (h : ∀ a ∈ l, (f a).length = n) {i : ℕ}
    (hi : i < l.length * n) : (l.flatMap f)[i]! = (f l[i / n]!)[i % n]! := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha := h a (by simp)
    rw [List.length_cons, Nat.succ_mul] at hi
    rw [List.flatMap_cons]
    by_cases c : i < n
    · rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, List.getElem!_append_left _ _ _ (by omega)]; rfl
    · have hn : 0 < n := by by_contra z; simp [show n = 0 by omega] at hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + n := ⟨i - n, by omega⟩
      rw [List.getElem!_append_right _ _ _ (by omega), ha, Nat.add_sub_cancel, ih (fun a m => h a (by simp [m])) (by omega),
        Nat.add_div_right _ hn, Nat.add_mod_right]
      rfl
theorem no_bit (k i : ℕ) : bit (List.replicate k 0#u64) i = false := by
  have : wide (List.replicate k 0#u64) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, wide, nats, List.map_cons, Nat.ofDigits_cons]; exact congrArg (0 + 2 ^ 64 * ·) ih
  rw [bit, this, Nat.zero_testBit]
theorem dot_take {R : Type} [CommRing R] (a b : List R) : dot (a.take b.length) b = dot a b := by
  unfold dot
  induction a generalizing b with
  | nil => simp
  | cons x a ih => cases b <;> simp [ih]

/-- The planes of the four digits of attempt k, joined. -/
theorem joined_planes (L : Live r x) (l : Slot) (m k n len : Usize) {total : ℕ} {W : List (List K)} (hm : m.val = Batch.deg x.plan)
    (h8 : 0 < m.val ∧ m.val ≤ 8) (hw : l.w.val.length = 4) (e : (nats l.w.val).mapM (planes x · total) = .ok W) (hk : (k.val + 1) * n.val ≤ total)
    (hl : 4 * n.val ≤ 64 * len.val) (ht : total < 2 ^ 24) (hn : len.val < 2 ^ 24) :
    batch.joined r l m k n len ⦃ z => z.val.val.length = m.val * len.val ∧ ∀ j < 64 * len.val, lane m.val len.val z.val.val j =
      if j < 4 * n.val then (W.flatMap fun d => (d.drop (k.val * n.val)).take n.val)[j]! else 0 ⦄ := by
  have M := Copy.usize_max L.W
  obtain ⟨w1, w2⟩ := mapM_ok e
  rw [nats, List.length_map, hw] at w1 w2
  have ml : m.val * len.val < 2 ^ 32 := lt_of_le_of_lt (Nat.mul_le_mul_right _ h8.2) (by omega)
  rw [Nat.succ_mul] at hk
  unfold batch.joined
  step as ⟨i, hi⟩
  refine spec_bind (Batch.Proof.fromElem_spec _ _ rfl _) fun z hz => ?_
  step as ⟨runs, hr⟩
  have er : pairs runs = [(0, n.val)] := by simp [pairs, hr]
  have es : spread (pairs runs) = List.range' 0 n.val := by simp [er, spread]
  refine spec_bind (Pₘ := fun u : alloc.vec.Vec U64 => u.val.length = m.val * len.val ∧
    (∀ c < m.val, ∀ j < 64 * len.val, 4 * n.val ≤ j → plane u.val len.val c j = false) ∧
    ∀ j < 4 * n.val, lane m.val len.val u.val j = (W[j / n.val]!)[k.val * n.val + j % n.val]!) ?_ fun u ⟨u1, u2, u3⟩ => ?_
  · unfold batch.joined_loop
    refine index_loop _ (fun e u => u.val.length = m.val * len.val ∧
      (∀ c < m.val, ∀ j < 64 * len.val, e * n.val ≤ j → plane u.val len.val c j = false) ∧
      ∀ j < e * n.val, lane m.val len.val u.val j = (W[j / n.val]!)[k.val * n.val + j % n.val]!) _ _ _ _ (by simp)
      ⟨by simp [hz, hi], fun c _ j _ _ => by rw [plane, hz]; exact no_bit .., by simp⟩ ?_ ?_
    · intro e it it' u he en ⟨u1, u2, u3⟩
      have he : e.val < 4 := he
      have e4 : e.val * n.val + n.val ≤ 4 * n.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ he
      simp only [batch.joined_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, alloc.vec.Vec.index_slice_index]
      step as ⟨a, ha⟩
      refine spec_bind (cell_spec l.w e (by omega)) fun w hw => ?_
      have ew := w2 e.val he
      rw [show List.map _ l.w.val = nats l.w.val from rfl, nats_get, ← hw] at ew
      refine spec_bind (planes_spec' L w ew) fun s ⟨s1, _, s3⟩ => ?_
      rw [← hm] at s1 s3
      step as ⟨c, hc⟩
      refine spec_bind (gather_bits_spec L.W len.val ((total + 63) / 64) _ a s c m runs h8.1 u1 s1 ml
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ h8.2) (by omega)) (by rw [es, List.length_range']; omega)
        (by rw [er]; simp; omega) fun d hd j hj => u2 d hd _ (by rw [es, List.length_range'] at hj; omega) (by omega)) fun g ⟨g1, g2⟩ => ?_
      rw [es, List.length_range'] at g2
      refine (spec_ok _).2 ⟨_, rfl, g1.trans u1, fun d hd j hj h => ?_, fun j hj => ?_⟩
      · rw [Nat.succ_mul] at h
        exact (g2 d hd j hj).trans ((if_neg (by omega)).trans (u2 d hd j hj (by omega)))
      · rw [Nat.succ_mul] at hj
        by_cases b : j < e.val * n.val
        · rw [← u3 j b]
          show lane _ _ g.val _ = _
          exact Finset.sum_congr rfl fun d hd => by
            rw [show bit _ _ = _ from (g2 d (Finset.mem_range.1 hd) j (by omega)).trans (if_neg (by omega))]; rfl
        · obtain ⟨t, rfl⟩ : ∃ t, j = e.val * n.val + t := ⟨j - e.val * n.val, by omega⟩
          have tn : t < n.val := by omega
          show lane _ _ g.val _ = _
          rw [Nat.mul_comm e.val, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt tn, Nat.mod_eq_of_lt tn, Nat.add_zero, s3,
            getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range, Nat.mul_comm n.val]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [show bit _ _ = _ from (g2 d (Finset.mem_range.1 hd) (e.val * n.val + t) (by omega)).trans (if_pos (by omega)), ha, Nat.add_sub_cancel_left,
            getElem!_pos _ _ (by simpa using tn), List.getElem_range', hc]
          simp [plane, bitK]
    · intro it it' u en h
      simp only [batch.joined_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · step as ⟨v, hv⟩
    refine ⟨hv ▸ u1, fun j hj => ?_⟩
    rw [hv]
    have len (d : List K) (hd : d ∈ W) : d.length = total := by
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hd
      have := w2 t (w1 ▸ ht)
      simp only [planes, bind_ok, pure_ok, need_ok] at this
      obtain ⟨_, ⟨⟨h1, h2, h3⟩, th⟩, ev⟩ := this
      obtain ⟨s, -, hs⟩ := spec_imp_exists (((tells L.W r x L.ok L.runs).2.2.2.2 (l.w.val[t]!)).1 (nats_get _ t ▸ h1)).1
      rw [← nats_get, AsBits, if_pos ⟨h2, th⟩] at hs
      rw [← getElem!_pos W t ht, ← ev]
      exact (congrArg List.length hs.2.2).trans (by rw [List.length_map, List.length_range]; exact h3)
    split
    · rename_i c
      have hn0 : 0 < n.val := by omega
      have := Nat.mod_lt j hn0
      have d4 : j / n.val < W.length := by rw [w1]; exact (Nat.div_lt_iff_lt_mul hn0).2 c
      have ld := len _ (List.getElem_mem d4)
      rw [u3 j c, flat_at _ n.val W (fun d hd => by simp [len d hd]; omega) (w1 ▸ c), getElem!_pos W _ d4,
        getElem!_pos (List.take _ _) _ (by simp; omega), List.getElem_take, List.getElem_drop, getElem!_pos _ _ (by omega)]
    · exact Finset.sum_eq_zero fun d hd => by
        rw [show bit _ _ = false from u2 d (Finset.mem_range.1 hd) j hj (by omega)]; simp

/-- The elements of one slot, appended. -/
theorem packs_spec (W : Words64) {d : ℕ} (m len c : Usize) (z : Array seed_engine.k.K 8#usize) (packed : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
    (u : zeroize.Zeroizing (alloc.vec.Vec U64)) {n : ℕ} {w : ℕ → K} (hd : Degree d) (hm : m.val = d) (hz : ArePowers d z)
    (hc : c.val = (n + 255) / 256) (hl : len.val = 4 * c.val) (hn : n < 2 ^ 24) (hp : packed.val.val.length < 2 ^ 32)
    (hu : u.val.val.length = m.val * len.val) (hv : ∀ j < 64 * len.val, lane m.val len.val u.val.val j = if j < n then w j else 0) :
    batch.Batch.bit_tags_loop0_loop0 ⟨0#usize, c⟩ m z packed len u ⦃ v => elsK v.val.val = elsK packed.val.val ++ bar (List.range n) w ⦄ := by
  have M := Copy.usize_max W
  have bl : (bar (List.range n) w).length = c.val := by simp [bar, hc]
  unfold batch.Batch.bit_tags_loop0_loop0
  refine index_loop _ (fun i v => elsK v.val.val = elsK packed.val.val ++ (bar (List.range n) w).take i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi en hv'
    have vl := congrArg List.length hv'
    simp only [elsK, List.length_map, List.length_append, List.length_take] at vl
    simp only [batch.Batch.bit_tags_loop0_loop0.body, en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨a, ha⟩
    refine spec_bind (pack_spec z m _ len a hd hz (by rcases hd with h | h | h <;> omega) hm.le (by rwa [deref_val]) (by omega)) fun k hk => ?_
    rw [deref_val] at hk
    step as ⟨v', e'⟩
    refine ⟨_, rfl, ?_⟩
    show elsK v'.val = _
    rw [e', elsK, List.map_append, show v.val.val.map elK = _ from hv', List.take_succ_eq_append_getElem (by omega), List.append_assoc,
      List.map_singleton, hk]
    simp only [bar, List.getElem_map, List.getElem_range, List.append_cancel_left_eq, List.cons.injEq, and_true]
    rw [Finset.filter_true_of_mem fun t ht => by have := Finset.mem_range.1 ht; omega]
    refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.1 ht
    have e := hv (64 * a.val + t) (by omega)
    rw [lane, hm] at e
    rw [mul_comm, hm, show (∑ c ∈ Finset.range d, _) = _ from e, show 64 * a.val + t = 256 * i.val + t by omega]
    split <;> simp [*]
  · intro it it' v en hv'
    simp only [batch.Batch.bit_tags_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hv', ← bl, List.take_length]⟩

/-- The forms under one key, where E k s lists the elements of attempt k in slot s. -/
theorem bit_forms_spec (L : Live r x) (place : Usize) (key packed : Slice seed_engine.k.K) (words : Slice Usize) (count : Usize) {S : ℕ} {wd : ℕ → ℕ}
    {E : ℕ → ℕ → List K} (hp : place.val < x.plan.steps.val.length) (hS : S = x.plan.terms.slots.val) (h16 : S ≤ 16)
    (hw : nats words.val = (List.range (S + 1)).map wd) (mono : Monotone wd) (hk : wd S ≤ key.val.length) (h64 : count.val ≤ 64)
    (hs : wd S < 2 ^ 16) (hl : packed.val.length = wd S * count.val)
    (hE : ∀ k < count.val, ∀ s < S, ((elsK packed.val).drop (wd S * k + wd s)).take (wd (s + 1) - wd s) = E k s) :
    batch.bit_forms r place key packed words count ⦃ z => elsK z.val = (List.range count.val).map fun k => ∑ s ∈ Finset.range S,
      let panel := (Batch.step x.plan place.val).senders.val
      dot ((elsK key.val).drop (wd s)) (E k s) * (weightE x.plan.terms panel x.me s * Ring.inverse (weightE x.plan.terms panel x.me 0)) ⦄ := by
  have M := Copy.usize_max L.W
  have wl : words.val.length = S + 1 := by simpa [nats] using congrArg List.length hw
  have word (i : Usize) (hi : i.val ≤ S) : Slice.index_usize words i ⦃ a => a.val = wd i.val ⦄ := by
    step as ⟨a, ha⟩
    rw [ha, ← getElem!_pos words.val _ (by omega), ← nats_get, hw, getElem!_pos _ _ (by simp; omega)]
    simp
  generalize hf : (fun s => weightE x.plan.terms (Batch.step x.plan place.val).senders.val x.me s *
    Ring.inverse (weightE x.plan.terms (Batch.step x.plan place.val).senders.val x.me 0)) = fac
  unfold batch.bit_forms
  step as ⟨n, hn⟩
  have en : n.val = S := by rw [hn]; simp [wl]
  refine spec_bind (Pₘ := fun f : alloc.vec.Vec seed_engine.k.K => elsK f.val = (List.range S).map fac) ?_ fun f ef => ?_
  · unfold batch.bit_forms_loop0
    refine index_loop _ (fun i f => elsK f.val = (List.range i).map fac) _ _ _ _ (by simp) (by simp [elsK]) ?_ ?_
    · intro i it it' f hi e h
      have fl : f.val.length = i.val := by simpa [elsK] using congrArg List.length h
      simp only [batch.bit_forms_loop0.body, e, bind_tc_ok]
      refine spec_bind ((((tells L.W r x L.ok L.runs).2.2.2.2 place).2.2.1 hp).2.2 i (by omega)) fun a ha => ?_
      step as ⟨g, hg⟩
      exact ⟨_, rfl, by rw [hg, elsK, List.map_append, show f.val.map elK = _ from h, List.range_succ, List.map_append, List.map_singleton,
        List.map_singleton, ha, ← hf]⟩
    · intro it it' f e h
      simp only [batch.bit_forms_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, en ▸ h⟩
  have fl : f.val.length = S := by simpa [elsK] using congrArg List.length ef
  unfold batch.bit_forms_loop1
  refine index_loop _ (fun i z => elsK z.val = (List.range i).map fun k => ∑ s ∈ Finset.range S, dot ((elsK key.val).drop (wd s)) (E k s) * fac s)
    _ _ _ _ (by simp) (by simp [elsK, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro k it it' z hk' e h
    have zl : z.val.length = k.val := by simpa [elsK] using congrArg List.length h
    have big : wd S * k.val + wd S ≤ wd S * count.val := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk'
    have cap : wd S * count.val ≤ 2 ^ 16 * 64 := Nat.mul_le_mul hs.le h64
    simp only [batch.bit_forms_loop1.body, e, bind_tc_ok]
    refine spec_bind (word n en.le) fun a ha => ?_
    rw [en] at ha
    step as ⟨t, ht⟩
    rw [ha] at ht
    refine spec_bind (Pₘ := fun g : seed_engine.k.K => elK g = ∑ s ∈ Finset.range S, dot ((elsK key.val).drop (wd s)) (E k.val s) * fac s) ?_
      fun g eg => ?_
    · unfold batch.bit_forms_loop1_loop0
      refine index_loop _ (fun i g => elK g = ∑ s ∈ Finset.range i, dot ((elsK key.val).drop (wd s)) (E k.val s) * fac s) _ _ _ _ (by simp)
        (by simp) ?_ ?_
      · intro s it it' g hs' e h
        have m1 := mono (show s.val ≤ s.val + 1 by omega)
        have m2 := mono (show s.val + 1 ≤ S by omega)
        simp only [batch.bit_forms_loop1_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
        refine spec_bind (word s (by omega)) fun a1 e1 => ?_
        step as ⟨s1, e2⟩
        refine spec_bind (word s1 (by omega)) fun a2 e3 => ?_
        rw [e2] at e3
        step as ⟨p1, p2, p3⟩
        refine spec_bind (word s (by omega)) fun a3 e4 => ?_
        step as ⟨a4, e5⟩
        step as ⟨s2, e6⟩
        refine spec_bind (word s2 (by omega)) fun a5 e7 => ?_
        rw [e6] at e7
        step as ⟨a6, e8⟩
        step as ⟨q1, q2, q3⟩
        refine spec_bind (dotK_spec p1 q1 (by simp only [Slice.length] at p3 q3; omega)) fun d ed => ?_
        refine spec_bind (cell_spec f s (by omega)) fun c ec => ?_
        step as ⟨d', ed'⟩
        step as ⟨g', eg'⟩
        refine ⟨_, rfl, ?_⟩
        have eq : elsK q1.val = E k.val s.val := by
          rw [← hE k.val hk' s.val (by omega), q2, List.slice, elsK, elsK, List.map_take, List.map_drop]
          rw [show a6.val - a4.val = wd (s.val + 1) - wd s.val by omega, show a4.val = wd S * k.val + wd s.val by omega]
        have ec' : elK c = fac s.val := by
          rw [ec, getElem!_pos _ _ (by omega), ← List.getElem_map elK (h := by simp; omega)]
          simp only [show f.val.map elK = _ from ef, List.getElem_map, List.getElem_range]
        rw [Finset.sum_range_succ, ← h, eg', ed', ed, ec', eq, ← dot_take (List.drop _ _), ← eq, p2, List.slice, elsK, elsK, elsK,
          List.map_take, List.map_drop, List.length_map, show q1.val.length = a2.val - a1.val by simp only [Slice.length] at q3; omega, e1]
      · intro it it' g e h
        simp only [batch.bit_forms_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, en ▸ h⟩
    step as ⟨z', ez⟩
    refine spec_bind (show zeroize.Zeroize.Blanket.zeroize _ g ⦃ r => r = seed_engine.k.K.ZERO ⦄ from defaultK_spec) fun _ _ => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rw [ez, elsK, List.map_append, show z.val.map elK = _ from h, List.range_succ, List.map_append,
      List.map_singleton, List.map_singleton, eg]⟩
  · intro it it' z e h
    simp only [batch.bit_forms_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h, ← hf]⟩

end Refine.NunatakCores.Prep
