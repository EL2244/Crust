import Refine.MoulinHelped.Proof.Engine.CheckCalls
import Refine.MoulinHelped.Proof.Engine.Join
import Refine.MoulinHelped.Proof.Packed.Interp
import Refine.MoulinHelped.Proof.Packed.State
import Refine.MoulinHelped.Proof.Packed.Weights
import Rust.MoulinMajority.Funs.PackedVerify
open Refine.Moulin Moulin MoulinMajority MoulinMajority.Check MoulinHelped MoulinHelped.Packed
/-! # verify.rs: the weights over slots, and the parts of the check's claim -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Helped.Eng (ClaimIs KsAre MClaim)
open Refine.Helped.Fold (Tab tab_vec tab_slice)
open MoulinMajority.Check (weightAt)
open Refine.Helped.Pk (weightG)
variable {G : Setup} {t : MoulinHelped.Task G} {l : packed.layout.Layout} {σ r w : Kp}
abbrev K := extension.Ext field.Fp 8#usize

theorem over_slots_spec {s : K} (hs : KIs s σ) (values : Slice K) {n : ℕ} {f : ℕ → Kp} (hv : KsAre values.val n f) :
    packed.verify.over_slots s values ⦃ z => KIs z (∑ e ∈ range n, σ ^ (e + 1) * f e) ⦄ := by
  unfold packed.verify.over_slots packed.verify.over_slots_loop
  refine spec_bind k_zero fun z hz => ?_
  refine index_loop _ (fun k (x : K × K) => KIs x.1 (∑ e ∈ range k, σ ^ (e + 1) * f e) ∧ KIs x.2 (σ ^ (k + 1))) _ 0#usize values.len _ (by simp)
    ⟨by simpa using hz, by simpa using hs⟩ ?_ ?_
  · rintro i it it' ⟨a, p⟩ hi e ⟨h1, h2⟩
    simp only [packed.verify.over_slots_loop.body, e, bind_tc_ok]
    refine spec_bind (tab_slice (R := KIs) values i hv (by simpa [← hv.1] using hi)) fun y hy => spec_bind (k_mul h2 hy) fun u hu =>
      spec_bind (k_add h1 hu) fun a' ha => spec_bind (k_mul h2 hs) fun p' hp => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [sum_range_succ]; exact ha
    · rw [pow_succ]; exact hp
  · rintro it it' ⟨a, p⟩ e ⟨h1, -⟩
    simp only [packed.verify.over_slots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hv.1] using h1⟩
/-- A table of weights, read entry by entry. -/
theorem weight_rows {r : alloc.vec.Vec (alloc.vec.Vec U64)} {xs : List Fp} {count : ℕ} {φ : Fp → ℕ → Fp} (hg : ∀ row ∈ r.val, Goods fpLaws row.val)
    (e : r.val.map (·.val.map fpLaws.val) = xs.map fun x => (List.range count).map (φ x)) :
    Tab (fun (row : alloc.vec.Vec U64) s => Fps row.val count (φ (xs.getD s 0))) r.val xs.length id := by
  have n : r.val.length = xs.length := by simpa using congrArg List.length e
  refine ⟨n, fun s hs => ?_⟩
  have := congrArg (·[s]?) e
  simp only [List.getElem?_map, List.getElem?_eq_getElem hs, List.getElem?_eq_getElem (n ▸ hs), Option.map_some, Option.some.injEq] at this
  have l : r.val[s].val.length = count := by simpa using congrArg List.length this
  refine Fps.of l fun a ha => ⟨hg _ (List.getElem_mem hs) _ (List.getElem_mem ha), ?_⟩
  have := congrArg (·[a]?) this
  simp only [List.getElem?_map, List.getElem?_eq_getElem ha, List.getElem?_range (l ▸ ha), Option.map_some, Option.some.injEq] at this
  rw [id, List.getD_eq_getElem _ _ (n ▸ hs)]; exact this
theorem algebra_mul (c : Fp) (a : Kp) : a * algebraMap Fp Kp c = c • a := by rw [Algebra.smul_def, mul_comm]
local instance : moulin_core.Ext := ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ => 0⟩
/-- The weight of party i in a sum over all slots. -/
theorem slot_weight_spec (ok : Ok t) {i : Party G} (hi : i ∈ t.parties) (points : Slice U8) (hp : nats points.val = t.partyList.map G.point)
    (place k : Usize) (he : place.val = t.partyList.idxOf i) (hk : k.val = t.slots) {s : K} (hs : KIs s σ) :
    packed.verify.slot_weight points place k s ⦃ z => KIs z (mu t i σ) ⦄ := by
  have k63 := ok.facts.k63
  have m := mem_olds.2 hi
  have lt : place.val < t.partyList.length := he ▸ List.idxOf_lt_length_of_mem m
  have pl : points.val.length = t.partyList.length := by simpa using congrArg List.length hp
  unfold packed.verify.slot_weight packed.verify.slot_weight_loop
  refine spec_bind (points_numbers_spec fpLaws points) fun v ⟨v1, v2⟩ => spec_bind (slots_spec fpLaws 0#usize k (by simp) (by omega)) fun u ⟨u1, u2⟩ => ?_
  have vl : v.val.length = points.val.length := by simpa [numL] using congrArg List.length v2
  refine spec_bind (weights_spec fpLaws v.deref points.len u.deref (by rwa [deref_val]) (by rwa [deref_val]) (by simp [vl])) fun W ⟨w1, w2⟩ => ?_
  have T := weight_rows w1 w2
  rw [deref_val, deref_val, u2, v2] at T
  simp only [List.length_map, List.length_range'] at T
  refine spec_bind (index_loop _ (fun n (o : alloc.vec.Vec K) => KsAre o.val n fun s => algebraMap Fp Kp (weight G.point t.parties i (slotAt s)).1)
    (fun o : alloc.vec.Vec K => KsAre o.val k.val fun s => algebraMap Fp Kp (weight G.point t.parties i (slotAt s)).1) 0#usize k _ (by simp)
    (Tab.nil _) ?_ ?_) fun o ho => ?_
  · intro n it it' o hn e h
    have := h.1
    simp only [packed.verify.slot_weight_loop.body, e, bind_tc_ok]
    refine spec_bind (tab_vec W n T (by simpa using hn)) fun row hrow => spec_bind (fps_vec hrow place (by simp; omega)) fun y hy =>
      spec_bind (k_of y hy.1) fun z hz => ?_
    step as ⟨o', ho⟩
    refine ⟨_, rfl, ho ▸ Tab.push (R := KIs) h ?_⟩
    have e1 := weight_fst_list G.point (L := t.partyList) (Finset.sort_nodup ..) (s := t.parties) (fun j => mem_olds.symm) lt (slotAt n.val)
    simp only [he, List.getElem_idxOf] at e1
    rw [e1, ← he]
    convert hz using 2
    rw [show fpOf y = _ from hy.2, List.getD_eq_getElem _ _ (by simpa using hn)]
    simp [numL, show points.val.map (·.val) = _ from hp, Function.comp_def]
  · intro it it' o e h
    simp only [packed.verify.slot_weight_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · refine spec_mono (over_slots_spec hs o.deref (by rwa [deref_val])) fun z hz => ?_
    simpa only [mu, algebra_mul, hk] using hz
theorem unmixers_spec (h : LayoutIs l t) {a s : K} (ha : KIs a r) (hs : KIs s σ) (x : U8) :
    packed.verify.unmixers l a s x ⦃ z => KsAre z.val (polysPerUnit t) fun e => mixWeight t r σ e x.val ⦄ := by
  have F := h.facts; have ck := F.c_k; have k63 := F.k63; have c128 := F.c_le; have cp := F.c_pos; have mx := h.max
  have lc := h.c; have lk := h.k
  let u (p : ℕ) : Kp := r ^ (p % polysPerUnit t) * σ ^ (p / polysPerUnit t + 1)
  have lck : l.c.val * l.k.val = polysPerUnit t * t.slots := by rw [lc, lk]
  unfold packed.verify.unmixers packed.verify.unmixers_loop0 packed.verify.unmixers_loop1
  step as ⟨i, hi⟩
  refine spec_bind k_zero fun z hz => spec_bind (alloc.vec.from_elem_spec _ z l.c (Ext.clone_eq fpLaws z)) fun out hout =>
    spec_bind over_256_spec fun ov hov => ?_
  step as ⟨i1, hi1⟩
  refine spec_bind (index_loop _ (fun n (o : alloc.vec.Vec K) => KsAre o.val n u) (fun o : alloc.vec.Vec K => KsAre o.val i1.val u) 0#usize i1 _
    (by simp) (Tab.nil _) ?_ ?_) fun un hun => ?_
  · intro p it it' o hp e h1
    have := h1.1
    simp only [packed.verify.unmixers_loop0.body, e, bind_tc_ok]
    step as ⟨j1, hj1⟩
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (k_pow ha _) fun e1 he1 => ?_
    step as ⟨j3, hj3⟩
    have : j3.val ≤ p.val := hj3 ▸ Nat.div_le_self ..
    step as ⟨j4, hj4⟩
    refine spec_bind (k_pow hs _) fun e2 he2 => spec_bind (k_mul he1 he2) fun e3 he3 => ?_
    step as ⟨o', ho⟩
    refine ⟨_, rfl, ho ▸ Tab.push (R := KIs) h1 ?_⟩
    simpa only [usize_cast_u64, hj1, hj4, hj3, lc] using he3
  · intro it it' o e h1
    simp only [packed.verify.unmixers_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (sylvester_spec _ _ _ KIs (fun _ _ _ _ => k_add) (fun _ _ _ _ => k_sub) _ u (by have := hun.1; show 256 ≤ un.val.length; omega)
    (fun p hp => hun.2 p hp)) fun s1 ⟨s1l, hs1⟩ => spec_bind (slots_spec fpLaws 0#usize l.k (by simp) (by omega)) fun v ⟨v1, v2⟩ =>
    spec_bind (points_numbers_spec fpLaws _) fun v' ⟨v3, v4⟩ => ?_
  have vl : v.val.length = l.k.val := by simpa using congrArg List.length v2
  refine spec_bind (weights_spec fpLaws v.deref l.k v'.deref (by rwa [deref_val]) (by rwa [deref_val]) (by simp [vl])) fun W ⟨w1, w2⟩ =>
    spec_bind (k_inv hs) fun back hback => ?_
  have T := weight_rows w1 w2
  rw [deref_val, deref_val, v2, v4] at T
  have U : KsAre s1.val (polysPerUnit t * t.slots) (mix u) := ⟨by rw [s1l]; have := hun.1; show un.val.length = _; omega, hs1⟩
  let term (e s : ℕ) : Kp := (weight slotAt (range t.slots) s x.val).1 • (unmix u (polysPerUnit t * s + e) * (σ ^ (s + 1))⁻¹)
  refine index_loop _ (fun n (y : alloc.vec.Vec K × K) => KsAre y.1.val (polysPerUnit t) (fun e => ∑ s ∈ range n, term e s) ∧ KIs y.2 (σ ^ (n + 1))⁻¹) _
    0#usize l.k _ (by simp) ⟨by rw [hout.1, lc]; exact Tab.replicate (R := KIs) fun _ _ => hz, by rw [show (0#usize).val + 1 = 1 from rfl, pow_one σ]; exact hback⟩ ?_ ?_
  · rintro s it it' ⟨o, os⟩ hs' e ⟨h1, h2⟩
    simp only [packed.verify.unmixers_loop1.body, e, bind_tc_ok]
    unfold packed.verify.unmixers_loop1_loop0
    refine spec_bind (index_loop _ (fun n (o : alloc.vec.Vec K) => KsAre o.val (polysPerUnit t) fun e => ∑ s' ∈ range (if e < n then s.val + 1 else s.val), term e s')
      (fun o : alloc.vec.Vec K => KsAre o.val (polysPerUnit t) fun e => ∑ s' ∈ range (s.val + 1), term e s') 0#usize l.c _ (by simp) (by simpa using h1) ?_ ?_)
      fun o' ho' => spec_bind (k_mul h2 hback) fun os' hos => (spec_ok _).2 ⟨_, rfl, ho', by rw [pow_succ σ (s.val + 1), mul_inv]; exact hos⟩
    · intro n it it' o hn e h3
      have b1 : polysPerUnit t * s.val + n.val < polysPerUnit t * t.slots := by
        have : polysPerUnit t * (s.val + 1) ≤ polysPerUnit t * t.slots := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at this; omega
      have b0 : l.c.val * s.val = polysPerUnit t * s.val := by rw [lc]
      have := h3.1
      simp only [packed.verify.unmixers_loop1_loop0.body, e, bind_tc_ok]
      step as ⟨j, hj⟩
      step as ⟨p, hp⟩
      refine spec_bind (tab_vec (R := KIs) o n h3 (by omega)) fun e1 he1 => spec_bind (tab_vec (R := KIs) ⟨s1⟩ p U (by omega)) fun e2 he2 =>
        spec_bind (k_mul he2 h2) fun e3 he3 => ?_
      have wt := weight_fst_list slotAt (L := List.range t.slots) List.nodup_range (s := range t.slots) (by simp) (a := s.val) (by simp; omega) x.val
      rw [List.getElem_range] at wt
      have row : (do
          let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U64)) W 0#usize
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) v s) ⦃ f => Fp1 f (weight slotAt (range t.slots) s.val x.val).1 ⦄ :=
        spec_bind (tab_vec W 0#usize T (by simp [numL])) fun row hrow => spec_mono (fps_vec hrow s hs') fun y hy => by
          rw [wt]; simpa [numL, lk, List.range_eq_range'] using hy
      refine spec_bind (Pₘ := fun f => Fp1 f (if p.val < 256 then (weight slotAt (range t.slots) s.val x.val).1 * (256 : Fp)⁻¹
        else (weight slotAt (range t.slots) s.val x.val).1)) ?_ fun f hf => spec_bind (k_scale he3 f hf.1) fun e4 he4 =>
          spec_bind (k_add he1 he4) fun e5 he5 => ?_
      · have : ntt.N.val = 256 := by simp [ntt.N]
        split
        · rw [if_pos (by scalar_tac), ← bind_assoc]; exact spec_bind row fun f hf => Circ.mul_spec _ _ _ _ hf hov
        · rw [if_neg (by scalar_tac)]; exact row
      step as ⟨_, back', _, hb⟩
      refine ⟨_, rfl, ?_⟩
      rw [hb, alloc.vec.Vec.set_val_eq]
      refine Tab.set (R := KIs) h3 ?_ fun j _ hj' => by
        by_cases c : j < n.val
        · simp only [if_pos c, if_pos (show j < n.val + 1 by omega)]
        · simp only [if_neg c, if_neg (show ¬ j < n.val + 1 by omega)]
      rw [if_pos (by omega), sum_range_succ]
      rw [if_neg (lt_irrefl _), show fpOf f = _ from hf.2] at he5
      convert he5 using 2
      simp only [term, unmix, hp, hj, b0]
      split
      · rw [mul_smul, smul_mul_assoc]
      · rw [mix, if_neg ‹_›]
    · intro it it' o e h3
      simp only [packed.verify.unmixers_loop1_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, Tab.congr (R := KIs) h3 fun j hj => by rw [if_pos (by omega)]⟩
  · rintro it it' ⟨o, os⟩ e ⟨h1, -⟩
    simp only [packed.verify.unmixers_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [lk] at h1; exact h1⟩
theorem sum_grid {A : Type} [AddCommMonoid A] (k : ℕ) (φ : ℕ → ℕ → A) : ∀ m, ∑ p ∈ range (m * k), φ (p / k) (p % k) = ∑ j ∈ range m, ∑ n ∈ range k, φ j n
  | 0 => by simp
  | m + 1 => by
    rw [Nat.succ_mul, sum_range_add, sum_grid k φ m, sum_range_succ]
    congr 1
    refine sum_congr rfl fun n hn => ?_
    have := mem_range.1 hn
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, Nat.add_zero]
/-- A sum over the pieces of a vector that is zero outside the places a to a + c. -/
theorem wide_sum {k1 k2 a c : ℕ} (h : a + c ≤ k1 * k2) (g : ℕ → ℕ → Kp) (y : ℕ → Kp) :
    ∑ n ∈ range k2, ∑ j ∈ range k1, g j n * (if a ≤ j * k2 + n ∧ j * k2 + n < a + c then y (j * k2 + n) else 0) =
      ∑ e ∈ range c, g ((a + e) / k2) ((a + e) % k2) * y (a + e) := by
  rw [sum_comm, ← sum_grid k2 fun j n => g j n * (if a ≤ j * k2 + n ∧ j * k2 + n < a + c then y (j * k2 + n) else 0)]
  simp only [Nat.div_add_mod', mul_ite, mul_zero]
  rw [← sum_filter, show (range (k1 * k2)).filter (fun p => a ≤ p ∧ p < a + c) = Ico a (a + c) by ext; simp; omega, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]
theorem ext_eq (P : Plan) (v : ℕ → Kp) (ρ : Kp) (n : ℕ) :
    P.second.ext v ρ n = ∑ j ∈ range P.k1, weightAt (range P.k1) P.second.at j ρ * v (j * P.k2 + n) := rfl
theorem split_y (y : ℕ → Kp) (a c e : ℕ) : y e = (if a ≤ e ∧ e < a + c then 0 else y e) + if a ≤ e ∧ e < a + c then y e else 0 := by
  split <;> simp
theorem columns_spec {P : Plan} (hP : Eng.Sized P) {Q : packed.verify.Part} {M : MClaim} (hc : ClaimIs Q.claim w r M) {k1 k2 : Usize}
    (h1 : k1.val = P.k1) (h2 : k2.val = P.k2) (first count : Usize) (hf : first.val + count.val ≤ P.k2) :
    Q.columns (Array.make 2#usize [k1, k2]) first count ⦃ z => KsAre (show alloc.vec.Vec K from z).val (P.k1 * count.val)
      fun n => M.x (n / count.val * P.k2 + first.val + n % count.val) ⦄ := by
  obtain ⟨b1, b2, b3, b4⟩ := Fold.bounds hP
  have := Rust.usize_big
  have kc : P.k1 * count.val ≤ P.k1 * P.k2 := Nat.mul_le_mul_left _ (by omega)
  unfold packed.verify.Part.columns packed.verify.Part.columns_loop
  step as ⟨a1, e1⟩
  step as ⟨a2, e2⟩
  have e1 : a1 = k1 := e1
  have e2 : a2 = k2 := e2
  subst e1 e2
  refine spec_bind (Fold.step_spec hc) fun mat hm => spec_bind k_one fun one ho =>
    spec_bind (alloc.vec.from_elem_spec _ one a1 (Ext.clone_eq fpLaws one)) fun v hv =>
    spec_bind (Fold.readers_from hc first a2 (n := P.k1) (f := fun _ => 1) (by rw [deref_val, hv.1, h1]; exact Tab.replicate fun _ _ => ho)
      (by rw [h2, mul_comm]; omega)) fun rs hrs => ?_
  have : a1.val * count.val = P.k1 * count.val := by rw [h1]
  step as ⟨i, hi⟩
  simp only [secret_new, bind_tc_ok]
  step as ⟨i1, hi1⟩
  refine index_loop _ (fun n (s : alloc.vec.Vec relations.Reader × alloc.vec.Vec K) =>
    Tab (fun a j => Fold.ReaderIs Q.claim w r 1 a (first.val + j * P.k2 + min count.val (n - j * count.val))) s.1.val P.k1 id ∧
    KsAre s.2.val n fun n => M.x (n / count.val * P.k2 + first.val + n % count.val)) _ 0#usize i1 _ (by simp)
    ⟨hrs.mono fun a j u => by simpa [h2] using u, Tab.nil _⟩ ?_ ?_
  · rintro n it it' ⟨rs, o⟩ hn e ⟨h3, h4⟩
    have c0 : 0 < count.val := Nat.pos_of_ne_zero fun u => by rw [u] at this hi1; omega
    have lj : n.val / count.val < P.k1 := (Nat.div_lt_iff_lt_mul c0).2 (by omega)
    have dm := Nat.div_add_mod' n.val count.val; have ml := Nat.mod_lt n.val c0
    have := h3.1; have := h4.1
    dsimp only at *
    simp only [packed.verify.Part.columns_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨a, back, ha, hb⟩
    have R := h3.2 j.val (by omega)
    have jk : j.val * P.k2 + P.k2 ≤ P.k1 * P.k2 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    rw [← show a = rs.val[j.val] from ha, id, show min count.val (n.val - j.val * count.val) = n.val % count.val by rw [hj]; omega] at R
    refine spec_bind (Fold.read_spec hc R (by omega) hm) ?_
    rintro ⟨⟨wt, x, y⟩, a'⟩ ⟨r1, -, s, u, r2, r3, r4⟩
    refine spec_bind (k_scale r2 x r3.1) fun z hz => spec_bind (secret_push _ o z (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hb, alloc.vec.Vec.set_val_eq]
      refine ⟨by simpa, fun q hq => ?_⟩
      rw [List.getElem_set]
      split
      · subst q; rw [id, show min count.val (n.val + 1 - j.val * count.val) = n.val % count.val + 1 by rw [hj]; omega]; exact r1
      · have q1 : q < rs.val.length := by simpa using hq
        have : min count.val (n.val + 1 - q * count.val) = min count.val (n.val - q * count.val) := by
          rcases Nat.lt_or_gt_of_ne (Ne.symm ‹_›) with c | c
          · have : (q + 1) * count.val ≤ j.val * count.val := Nat.mul_le_mul_right _ c
            rw [Nat.succ_mul, hj] at this; omega
          · have : (j.val + 1) * count.val ≤ q * count.val := Nat.mul_le_mul_right _ c
            rw [Nat.succ_mul, hj] at this; omega
        rw [id, this]; exact h3.2 q q1
    · rw [ho']
      refine Tab.push (R := KIs) h4 ?_
      rw [show fpOf x = u from r3.2, r4, one_mul, hj] at hz
      rwa [show n.val / count.val * P.k2 + first.val = first.val + n.val / count.val * P.k2 by omega]
  · rintro it it' ⟨rs, o⟩ e ⟨-, h4⟩
    simp only [packed.verify.Part.columns_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [← this, ← hi1]; exact h4⟩
variable {P : Plan} (hP : Eng.Sized P) {ks : Array Usize 2#usize} (hk : ks.val.map (·.val) = [P.k1, P.k2]) {Q : packed.verify.Part} {M : MClaim}
  (hQ : PartIs Q w r M (P.k1, P.k2))
include hP hk hQ
omit hk hQ hP in
theorem masked_split (M : MClaim) {a c : ℕ} (h : a + c ≤ P.k1 * P.k2) (z : Kp) (m : ℕ) : P.second.masked M 0 m =
    P.second.H ⟨M.x, fun e => if a ≤ e ∧ e < a + c then 0 else M.y e, z⟩ (algebraMap Fp Kp (P.second.at (m + 1))) + ∑ e ∈ range c,
      P.second.ext M.x (algebraMap Fp Kp (P.second.at (m + 1))) ((a + e) % P.k2) *
        weightAt (range P.k1) P.second.at ((a + e) / P.k2) (algebraMap Fp Kp (P.second.at (m + 1))) * M.y (a + e) := by
  show P.second.H M (algebraMap Fp Kp (P.second.at (m + 1))) - 0 = _
  generalize algebraMap Fp Kp (P.second.at (m + 1)) = ρ
  rw [← wide_sum h (fun j n => P.second.ext M.x ρ n * weightAt (range P.k1) P.second.at j ρ) M.y]
  show ∑ n ∈ range P.k2, P.second.ext M.x ρ n * P.second.ext M.y ρ n - 0 = ∑ n ∈ range P.k2, P.second.ext M.x ρ n * _ + _
  rw [sub_zero, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [mul_assoc, ← mul_sum, ← mul_add]
  rw [ext_eq P M.y, ext_eq P fun e => if a ≤ e ∧ e < a + c then 0 else M.y e, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun j _ => by rw [← mul_add]; exact congrArg _ (split_y M.y _ _ _))
/-- The claim that holds the products with the factors in the extension, up to place n. -/
def moreOf (P : Plan) (M : MClaim) (a c n : ℕ) : MClaim :=
  ⟨fun p => if p < n then M.x (p / c * P.k2 + (a + p % c) % P.k2) * M.y (a + p % c) else 0,
    fun p => if p < n then (if p / c = (a + p % c) / P.k2 then 1 else 0) else 0, 0⟩
omit hk hQ hP in
theorem more_H (M : MClaim) {a c : ℕ} (h : a + c ≤ P.k1 * P.k2) (b2 : 0 < P.k2) (ρ : Kp) :
    ({ P.second with size := c } : Fold).H (moreOf P M a c (P.k1 * c)) ρ =
      ∑ e ∈ range c, P.second.ext M.x ρ ((a + e) % P.k2) * weightAt (range P.k1) P.second.at ((a + e) / P.k2) ρ * M.y (a + e) := by
  refine sum_congr rfl fun e he => ?_
  have he := mem_range.1 he
  have at' (j) (hj : j ∈ range P.k1) : j * c + e < P.k1 * c ∧ (j * c + e) / c = j ∧ (j * c + e) % c = e := by
    have : (j + 1) * c ≤ P.k1 * c := Nat.mul_le_mul_right _ (mem_range.1 hj)
    rw [Nat.succ_mul] at this
    exact ⟨by omega, by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he]; rfl, by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]⟩
  have lt : (a + e) / P.k2 ∈ range P.k1 := mem_range.2 ((Nat.div_lt_iff_lt_mul b2).2 (by omega))
  have e1 : ∑ j ∈ range P.k1, weightAt (range P.k1) P.second.at j ρ * (moreOf P M a c (P.k1 * c)).x (j * c + e) =
      P.second.ext M.x ρ ((a + e) % P.k2) * M.y (a + e) := by
    rw [ext_eq, sum_mul]
    exact sum_congr rfl fun j hj => by simp only [moreOf, if_pos (at' j hj).1, (at' j hj).2.1, (at' j hj).2.2, mul_assoc]
  have e2 : ∑ j ∈ range P.k1, weightAt (range P.k1) P.second.at j ρ * (moreOf P M a c (P.k1 * c)).y (j * c + e) =
      weightAt (range P.k1) P.second.at ((a + e) / P.k2) ρ := by
    rw [sum_congr rfl fun j hj => show _ = if j = (a + e) / P.k2 then weightAt (range P.k1) P.second.at j ρ else 0 by
      simp only [moreOf, if_pos (at' j hj).1, (at' j hj).2.1, (at' j hj).2.2, mul_ite, mul_one, mul_zero], sum_ite_eq', if_pos lt]
  rw [mul_right_comm, ← e1, ← e2]; rfl
omit hk hQ in
/-- The entry of piece j in the column of factor number f. -/
theorem pick_spec {x : ℕ → Kp} {a : ℕ} {count near j f : Usize} {fs sn : alloc.vec.Vec K} (hc : count.val ≤ P.k2)
    (hn : near.val = min count.val (P.k2 - a % P.k2))
    (hfs : KsAre fs.val (P.k1 * near.val) fun n => x (n / near.val * P.k2 + a % P.k2 + n % near.val))
    (hsn : KsAre sn.val (P.k1 * (count.val - near.val)) fun n => x (n / (count.val - near.val) * P.k2 + 0 + n % (count.val - near.val)))
    (hj : j.val < P.k1) (hf : f.val < count.val) :
    (if f < near then do
        let i1 ← near * j
        let i2 ← i1 + f
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice K) fs i2
      else do
        let i1 ← count - near
        let i2 ← i1 * j
        let i3 ← i2 + f
        let i4 ← i3 - near
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice K) sn i4) ⦃ y => KIs y (x (j.val * P.k2 + (a + f.val) % P.k2)) ⦄ := by
  obtain ⟨b1, b2, b3, b4⟩ := Fold.bounds hP
  have := Rust.usize_big
  have dm := Nat.div_add_mod a P.k2; have cl := Nat.mod_lt a b2
  split
  · have lt : f.val < near.val := ‹f < near›
    have : near.val * (j.val + 1) ≤ near.val * P.k1 := Nat.mul_le_mul_left _ (by omega)
    have : near.val * P.k1 ≤ P.k2 * P.k1 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_succ, mul_comm P.k2] at *
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    refine spec_mono (tab_vec (R := KIs) fs v hfs (by rw [mul_comm]; omega)) fun y hy => ?_
    rwa [hv, hu, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, Nat.add_zero, add_assoc,
      show a % P.k2 + f.val = (a + f.val) % P.k2 by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (a := a % P.k2 + f.val) (by omega)]] at hy
  · have lt : near.val ≤ f.val := not_lt.1 ‹¬ f < near›
    step as ⟨far, hfar⟩
    rw [← hfar] at hsn
    have : far.val * (j.val + 1) ≤ far.val * P.k1 := Nat.mul_le_mul_left _ (by omega)
    have : far.val * P.k1 ≤ P.k2 * P.k1 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_succ, mul_comm P.k2] at *
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨v', hv'⟩
    have e' : v'.val = far.val * j.val + (f.val - near.val) := by omega
    have lt' : f.val - near.val < far.val := by omega
    refine spec_mono (tab_vec (R := KIs) sn v' hsn (by rw [mul_comm]; omega)) fun y hy => ?_
    rwa [e', Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt lt', Nat.mod_eq_of_lt lt', Nat.add_zero, Nat.add_zero,
      show f.val - near.val = (a + f.val) % P.k2 by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (a := f.val) (by omega), show a % P.k2 + f.val = P.k2 + (f.val - near.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]] at hy
omit hk hQ in
theorem more_spec {a k2 count near tot : Usize} {wide fs sn : alloc.vec.Vec K} (h2 : k2.val = P.k2) (hc : count.val ≤ P.k2) (c0 : 0 < count.val)
    (ha : a.val + count.val ≤ P.k1 * P.k2) (hn : near.val = min count.val (P.k2 - a.val % P.k2)) (hw : KsAre wide.val count.val fun e => M.y (a.val + e))
    (hfs : KsAre fs.val (P.k1 * near.val) fun n => M.x (n / near.val * P.k2 + a.val % P.k2 + n % near.val))
    (hsn : KsAre sn.val (P.k1 * (count.val - near.val)) fun n => M.x (n / (count.val - near.val) * P.k2 + 0 + n % (count.val - near.val)))
    (ht : tot.val = P.k1 * count.val) {em : relations.Claim} (hem : ClaimIs em 0 0 ⟨0, 0, 0⟩) (lem : em.y.val.length = 0) :
    packed.verify.Part.products_loop0 ⟨0#usize, tot⟩ a wide k2 count near fs sn em ⦃ m => ClaimIs m 0 0 (moreOf P M a.val count.val (P.k1 * count.val)) ⦄ := by
  obtain ⟨b1, b2, b3, b4⟩ := Fold.bounds hP
  have := Rust.usize_big
  have kc : P.k1 * count.val ≤ P.k1 * P.k2 := Nat.mul_le_mul_left _ hc
  unfold packed.verify.Part.products_loop0
  refine index_loop _ (fun n (m : relations.Claim) => m.y.val.length = n ∧ ClaimIs m 0 0 (moreOf P M a.val count.val n)) _ 0#usize tot _ (by simp)
    ⟨lem, hem⟩ ?_ ?_
  · rintro n it it' m hn' e ⟨l1, h3⟩
    have lj : n.val / count.val < P.k1 := (Nat.div_lt_iff_lt_mul c0).2 (by omega)
    have ml := Nat.mod_lt n.val c0
    simp only [packed.verify.Part.products_loop0.body, e, secret_deref, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨f, hf⟩
    refine spec_bind (pick_spec hP hc hn hfs hsn (by omega) (by omega)) fun y hy => spec_bind (tab_vec (R := KIs) wide f hw (by omega)) fun v hv =>
      spec_bind (k_mul hy hv) fun u hu => ?_
    step as ⟨s, hs⟩
    step as ⟨q, hq⟩
    have fin (y : U64) (c : Fp) (hy : Fp1 y c) (ec : algebraMap Fp Kp c = if n.val / count.val = (a.val + n.val % count.val) / P.k2 then 1 else 0) : (do
        let more1 ← relations.Claim.push m u y
        .ok (ControlFlow.cont (it', more1)) : Result (ControlFlow (Span × relations.Claim) relations.Claim)) ⦃ r => ∃ m' : relations.Claim,
          r = .cont (it', m') ∧ m'.y.val.length = n.val + 1 ∧ ClaimIs m' 0 0 (moreOf P M a.val count.val (n.val + 1)) ⦄ := by
      refine spec_bind (Eng.push_spec h3 hu y hy.1 (by omega)) fun m' ⟨g1, g2, _⟩ => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [l1, show fpOf y = c from hy.2, ec, hj, hf] at g1
      have up {β : Type} (φ : ℕ → β) (z : β) : Function.update (fun p => if p < n.val then φ p else z) n.val (φ n.val) =
          fun p => if p < n.val + 1 then φ p else z := by
        funext p; rw [Function.update_apply]; split_ifs <;> first | rfl | omega | (subst p; rfl)
      unfold moreOf at g1 ⊢
      rw [← up, ← up]; exact g1
    have eq : j = q ↔ n.val / count.val = (a.val + n.val % count.val) / P.k2 := by rw [← hj, ← hf, ← hs, ← h2, ← hq]; exact UScalar.eq_equiv ..
    split
    · exact fin _ 1 Circ.one_fp (by rw [if_pos (eq.1 ‹_›), map_one])
    · exact fin _ 0 Circ.zero_fp (by rw [if_neg (mt eq.2 ‹_›), map_zero])
  · rintro it it' m e ⟨-, h3⟩
    simp only [packed.verify.Part.products_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht ▸ h3⟩
/-- H of the first fold on a part. -/
theorem products_spec : Q.products ks ⦃ z => KsAre z.val (2 * P.k1 - 2) fun m => P.second.masked M 0 m ⦄ := by
  obtain ⟨b1, b2, b3, b4⟩ := Fold.bounds hP
  obtain ⟨⟨z, hc⟩, hw, i1, i2, i3⟩ := hQ
  have := Rust.usize_big
  dsimp only at i2 i3
  obtain ⟨k1, k2, ek⟩ : ∃ a c, ks.val = [a, c] := by
    have := congrArg List.length hk
    match h : ks.val, this with | [a, c], _ => exact ⟨a, c, rfl⟩
  have ⟨h1, h2⟩ : k1.val = P.k1 ∧ k2.val = P.k2 := by simpa [ek] using hk
  have wl : Q.wide.len.val = Q.wide.val.length := vec_len_val _
  rw [← wl] at hc hw i1 i3
  have key := masked_split M (i1.trans i2) z
  unfold packed.verify.Part.products
  step as ⟨a1, e1⟩
  step as ⟨a2, e2⟩
  have e1 : a1 = k1 := by simpa [ek] using e1
  have e2 : a2 = k2 := by simpa [ek] using e2
  subst e1 e2
  refine spec_bind (Fold.first_products hP le_rfl (ks := Array.make 2#usize [a1, a2]) (by simp [h1, h2]) hc) fun h hh => ?_
  step as ⟨col, hcol⟩
  rw [h2] at hcol
  have cl : col.val < P.k2 := hcol ▸ Nat.mod_lt _ b2
  generalize Q.wide.len = c at *
  split
  · have : c.val = 0 := congrArg UScalar.val ‹c = 0#usize›
    exact (spec_ok _).2 (Tab.congr (R := KIs) hh fun m _ => by rw [key, this, sum_range_zero]; exact (add_zero _).symm)
  have c0 : 0 < c.val := Nat.pos_of_ne_zero fun u => ‹¬ c = 0#usize› (UScalar.eq_of_val_eq u)
  step as ⟨i, hi⟩
  refine spec_bind (Pₘ := fun near : Usize => near.val = min c.val (P.k2 - col.val)) ?_ fun near hnear => ?_
  · split
    · have : i.val < c.val := ‹i < c›
      step as ⟨y, hy⟩; omega
    · have : ¬ i.val < c.val := ‹¬ i < c›
      rw [spec_ok]; omega
  refine spec_bind (columns_spec hP hc h1 h2 col near (by omega)) fun fs hfs => ?_
  step as ⟨far, hfar⟩
  refine spec_bind (columns_spec hP hc h1 h2 0#usize far (by simp; omega)) fun sn hsn => spec_bind Eng.empty_spec fun em ⟨hem, lem⟩ => ?_
  have kc : P.k1 * c.val ≤ P.k1 * P.k2 := Nat.mul_le_mul_left _ i3
  have : a1.val * c.val = P.k1 * c.val := by rw [h1]
  step as ⟨tot, htot⟩
  refine spec_bind (more_spec hP h2 i3 c0 (i1.trans i2) (hcol ▸ hnear) hw (hcol ▸ hfs) (hfar ▸ hsn) (htot.trans this) hem lem) fun more hmore =>
    spec_bind (Fold.first_products hP i3 (ks := Array.make 2#usize [a1, c]) (by simp [h1]) hmore) fun g hg => ?_
  simp only [secret_deref, bind_tc_ok]
  unfold packed.verify.Part.products_loop1
  refine index_loop _ (fun n (o : alloc.vec.Vec K) => KsAre o.val (2 * P.k1 - 2) fun m => if m < n then P.second.masked M 0 m else
    P.second.H ⟨M.x, fun e => if Q.at.val ≤ e ∧ e < Q.at.val + c.val then 0 else M.y e, z⟩ (algebraMap Fp Kp (P.second.at (m + 1)))) _ 0#usize
    (alloc.vec.Vec.len h) _ (by simp) hh ?_ ?_
  · intro n it it' o hn e h3
    have hn : n.val < 2 * P.k1 - 2 := by rw [← hh.1]; simpa using hn
    have := h3.1
    simp only [packed.verify.Part.products_loop1.body, e, secret_deref, secret_deref_mut, bind_tc_ok]
    refine spec_bind (tab_vec (R := KIs) o n h3 hn) fun u hu => spec_bind (tab_vec (R := KIs) g n hg hn) fun v hv => spec_bind (k_add hu hv) fun s hs => ?_
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq]
    refine Tab.set (R := KIs) h3 ?_ fun j _ hj => if_congr (by omega) rfl rfl
    rw [if_pos (by omega), key, ← more_H M (i1.trans i2) b2]
    rwa [if_neg (lt_irrefl _)] at hs
  · intro it it' o e h3
    simp only [packed.verify.Part.products_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, Tab.congr (R := KIs) h3 fun m hm => if_pos (by rw [← hh.1] at hm; simpa using hm)⟩
/-- X and Y of the first fold on a part, after the pair that starts the row of values. -/
theorem fold_spec {a : K} {ρ : Kp} (ha : KIs a ρ) (pair : Slice U64) {n : ℕ} {f : ℕ → Fp} (hp : Fps pair.val n f) (hn : 16 ≤ n) (μ τ) :
    Q.fold ks a pair ⦃ z => FoldedIs z P.k2 ((P.second.folded M μ τ ρ).cons (ofCoords fun c => f c)
      (ofCoords fun c => f (8 + c))) ⦄ := by
  obtain ⟨b1, b2, b3, b4⟩ := Fold.bounds hP
  obtain ⟨⟨z, hc⟩, hw, i1, i2, i3⟩ := hQ
  have := Rust.usize_big
  dsimp only at i2 i3
  obtain ⟨k1, k2, ek⟩ : ∃ a c, ks.val = [a, c] := by
    have := congrArg List.length hk
    match h : ks.val, this with | [a, c], _ => exact ⟨a, c, rfl⟩
  have ⟨h1, h2⟩ : k1.val = P.k1 ∧ k2.val = P.k2 := by simpa [ek] using hk
  set c := Q.wide.val.length with hcw
  unfold packed.verify.Part.fold
  step as ⟨a1, e1⟩
  step as ⟨a2, e2⟩
  have e1 : a1 = k1 := by simpa [ek] using e1
  have e2 : a2 = k2 := by simpa [ek] using e2
  subst e1 e2
  refine spec_bind (Check.at_fps hp 0#usize (by simp; omega)) fun x0 hx0 => spec_bind (Check.at_fps hp 1#usize (by simp; omega)) fun y0 hy0 =>
    spec_bind (Eng.first_fold_spec P hP (ks := Array.make 2#usize [a1, a2]) (by simp [h1, h2]) hc i2 ha (pair := Array.make 2#usize [x0, y0])
      (x₀ := Check.quadAt f (8 * (0#usize).val)) (y₀ := Check.quadAt f (8 * (1#usize).val)) ⟨by simpa only [Array.make_val, List.getElem_cons_zero] using hx0, by simpa only [Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero] using hy0⟩)
      fun both ⟨g1, g2⟩ => spec_bind (Fold.first_weights a1 h1 ha) fun W hW => ?_
  step as ⟨ys, back, hys, hb⟩
  simp only [secret_deref_mut, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  let base (i : ℕ) : Kp := if i = 0 then Check.quadAt f (8 * (1#usize).val) else
    P.second.ext (fun e => if Q.at.val ≤ e ∧ e < Q.at.val + c then 0 else M.y e) ρ (i - 1)
  let more (n i : ℕ) : Kp := ∑ e ∈ range n, (if (Q.at.val + e) % P.k2 + 1 = i then weightAt (range P.k1) P.second.at ((Q.at.val + e) / P.k2) ρ else 0) *
    M.y (Q.at.val + e)
  unfold packed.verify.Part.add_wide packed.verify.Part.add_wide_loop
  refine spec_bind (index_loop _ (fun n (s : Slice K) => KsAre s.val (P.k2 + 1) fun i => base i + more n i)
    (fun s : Slice K => KsAre s.val (P.k2 + 1) fun i => base i + more c i) 0#usize Q.wide.len _ (by simp)
    (by rw [hys]; exact Tab.congr (R := KIs) g2 fun i _ => by simp [base, more]) ?_ ?_) fun s hs => (spec_ok _).2 ?_
  · intro n it it' s hn e h3
    have hn : n.val < c := by simpa using hn
    have := h3.1
    simp only [packed.verify.Part.add_wide_loop.body, e, bind_tc_ok]
    step as ⟨p, hp'⟩
    step as ⟨j1, hj1⟩
    have m1 : j1.val < P.k2 := by rw [hj1, h2]; exact Nat.mod_lt _ b2
    step as ⟨j2, hj2⟩
    refine spec_bind (tab_slice (R := KIs) s j2 h3 (by omega)) fun u hu => ?_
    step as ⟨j3, hj3⟩
    refine spec_bind (tab_slice (R := KIs) W.deref j3 hW.deref (by rw [hj3, h2]; exact (Nat.div_lt_iff_lt_mul b2).2 (by omega))) fun v hv =>
      spec_bind (tab_vec (R := KIs) Q.wide n hw hn) fun y hy => spec_bind (k_mul hv hy) fun m hm => spec_bind (k_add hu hm) fun s' hs' => ?_
    step as ⟨j4, hj4⟩
    step as ⟨j5, hj5⟩
    step as ⟨s2, hs2⟩
    refine ⟨_, rfl, ?_⟩
    have e5 : j5.val = j2.val := by omega
    rw [hs2, Slice.set_val_eq, e5]
    have ej : (Q.at.val + n.val) % P.k2 + 1 = j2.val := by rw [hj2, hj1, hp', h2]
    refine Tab.set (R := KIs) h3 ?_ fun j _ hj => by simp only [more, sum_range_succ, ej, if_neg (Ne.symm hj), zero_mul, add_zero]
    simp only [more, sum_range_succ, ej, if_true, ← add_assoc]
    rwa [hj3, hp', h2] at hs'
  · intro it it' s e h3
    simp only [packed.verify.Part.add_wide_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h3⟩
  · simp only [FoldedIs, hb, Array.set_val_eq, List.getElem_set]
    refine ⟨Tab.congr (R := KIs) g1 fun i hi => ?_, Tab.congr (R := KIs) hs fun i hi => ?_⟩
    · rcases i with _ | i
      · simp [Check.quadAt, InnerProduct.cons]
      · exact (if_pos (show i < P.k2 by omega)).symm
    · rcases i with _ | i
      · simp [base, more, Check.quadAt, InnerProduct.cons]
      · show _ = if i < P.k2 then P.second.ext M.y ρ i else 0
        have ws := wide_sum (i1.trans i2) (fun j n => if n + 1 = i + 1 then weightAt (range P.k1) P.second.at j ρ else 0) M.y
        simp only [more, ← ws, base, if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel, if_pos (show i < P.k2 by omega), Nat.add_right_cancel_iff]
        rw [sum_eq_single i (fun n _ hn => by simp [hn]) (fun u => absurd (mem_range.2 (by omega)) u), ext_eq, ext_eq, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [if_pos rfl, ← mul_add, ← split_y]
end Refine.Helped.Packed
