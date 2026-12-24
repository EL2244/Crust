import Refine.SeedEngine.Proof.Plan.Seals
/-! # The sizes that a plan gives -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof
open Common (Bytes)
variable (W : Words64) (P : Plan)

/-- The bits of a check ring over 2^n, or 0. -/
def bitsL : Ring → ℕ | .L n => n.val | _ => 0
theorem checkBits_all : checkBits P = ((checkRings P).map bitsL).foldr max (P.firm.elim 0 (·.wide.val)) := by
  rw [checkBits, checkRings, List.map_map]
  refine congrArg _ (List.map_congr_left fun f _ => ?_)
  simp only [Function.comp]; cases f.ring <;> rfl
theorem checkBits_eq (h : P.firm = none) : checkBits P = ((checkRings P).map bitsL).foldr max 0 := by rw [checkBits_all, h]; rfl
theorem one_L (h : Regular P) : ∃ n, ∀ x ∈ checkRings P, bitsL x = 0 ∨ bitsL x = n := by
  obtain ⟨-, n, -, -, c⟩ := h.rings
  refine ⟨n.val, fun x hx => ?_⟩
  have := c.subset hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [bitsL]
theorem foldr_max_le {l : List ℕ} {n : ℕ} (h : ∀ x ∈ l, x ≤ n) : l.foldr max 0 ≤ n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih => exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a l ih => rcases List.mem_cons.1 h with rfl | h; exacts [le_max_left .., (ih h).trans (le_max_right ..)]
/-- The check ring over 2^n of a plan has these bits. -/
theorem bits_of_fold (h : Regular P) {n : Usize} (hn : .L n ∈ checkRings P) : checkBits P = n.val := by
  obtain ⟨k, hk⟩ := one_L P h
  have pos := (RingOk.bits (.inr (h.rings_whole hn).ok)).1
  have e : n.val = k := (hk _ hn).resolve_left (by show n.val ≠ 0; omega)
  rw [checkBits_eq P h.kind.1]
  refine le_antisymm (foldr_max_le fun x hx => ?_) (le_foldr_max (List.mem_map_of_mem (f := bitsL) hn))
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have := hk y hy; omega
theorem checkBits_le (h : Regular P) : checkBits P ≤ 41 := by
  rw [checkBits_eq P h.kind.1]
  refine foldr_max_le fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rcases h.rings_whole hy with rfl | rfl | ⟨n, rfl, -, c⟩ | rfl | rfl | rfl <;> simp [bitsL, *]
/-- Some of these checks run over 2^n. -/
def AnyL (l : List Folds) : Prop := ∃ f ∈ l, ∃ k, f.ring = .L k
theorem foldr_max_zero {l : List ℕ} (a : ℕ) (h : ∀ x ∈ l, x = 0) : l.foldr max a = a := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons, ih fun x hx => h x (by simp [hx]), h b (by simp), Nat.zero_max]
/-- The bits in which points are held, if all check rings over 2^n have the bits that the plan names. -/
theorem held_of (n : Usize) (h : ∀ k, .L k ∈ checkRings P → checkBits P = k.val) : Plan.held P n ⦃ x => x.val = held P n.val ⦄ := by
  unfold Plan.held Plan.held_loop
  refine spec_bind (Pₘ := fun x : Usize => x.val = if P.parties.folds then P.firm.elim 0 (·.wide.val) else 0) ?_ fun w hw => ?_
  · unfold firm.Plan.folded_bits firm.Plan.firm_bits
    cases P.parties.folds <;> cases P.firm <;> simp
  refine spec_bind (larger_spec n w) fun o ho => ?_
  refine list_loop P.folds.val _ (fun l (x : Usize) => x.val = if AnyL l then held P n.val else o.val) _ _ _ (by simp)
    (by simp [AnyL]) ?_ ?_
  · rintro i it it' s hi e hs -
    simp only [Plan.held_loop.body, e, bind_tc_ok]
    refine spec_bind (cell_spec _ _ hi) ?_
    rintro _ rfl
    rw [getElem!_pos P.folds.val _ hi]
    have mem := List.mem_map_of_mem (f := (·.ring)) (List.getElem_mem hi)
    have same : (∀ k, P.folds.val[i.val].ring ≠ .L k) → s.val = if AnyL (P.folds.val.take i.val ++ [P.folds.val[i.val]])
        then held P n.val else o.val := fun c => hs.trans (if_congr (by
      simp only [AnyL, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, c, exists_false, or_false]) rfl rfl)
    cases c : P.folds.val[i.val].ring <;> rw [c] at same <;> try exact (spec_ok _).2 ⟨_, rfl, same nofun⟩
    rename_i k
    have yes : AnyL (P.folds.val.take i.val ++ [P.folds.val[i.val]]) := ⟨_, List.mem_append_right _ (List.mem_singleton_self _), k, c⟩
    have b := h k (c ▸ mem)
    simp only [if_pos yes]
    cases q : P.parties.folds
    · exact (spec_ok _).2 ⟨_, rfl, by rw [hs, held, ho, hw, q]; simp⟩
    · exact spec_bind (larger_spec n k) fun x hx => (spec_ok _).2 ⟨_, rfl, by rw [hx, held, q, b]; rfl⟩
  · rintro it it' s e hs
    simp only [Plan.held_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hs.trans ?_⟩
    split
    · rfl
    · rename_i c
      have : checkBits P = P.firm.elim 0 (·.wide.val) := checkBits_all P ▸ foldr_max_zero _ fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hy
        cases q : f.ring <;> first | rfl | exact (c ⟨f, hf, _, q⟩).elim
      rw [ho, hw, held, this]
      split <;> simp
@[step] theorem held_spec (n : Usize) (h : Regular P) : Plan.held P n ⦃ x => x.val = held P n.val ⦄ := held_of P n fun _ => bits_of_fold P h
@[step] theorem modulus_spec (t : Usize) (h : TiesOk P) (ht : t.val < P.ties.val.length) : Plan.modulus P t ⦃ x => x.val = modOf P t.val ⦄ := by
  unfold Plan.modulus
  refine spec_bind (sides_at P t ht) fun v hv => ?_
  step as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun c => c = true ↔ ∃ w ∈ (sides P t.val).head?, (node P w).ring = .Short) ?_ ?_
  · split
    · have : sides P t.val = [] := by rw [← hv]; simp_all [nats]
      exact (spec_ok _).2 (by simp [this])
    · have l : 0 < (sides P t.val).length := by
        rw [← hv, nats_length, List.length_pos_iff]; simp_all
      refine spec_bind (sides_at P t ht) fun v1 hv1 => spec_bind (nats_at hv1 0#usize l) fun w hw => ?_
      obtain ⟨a, -⟩ := (h _ ht).2 w.val (hw ▸ List.getElem_mem _)
      refine spec_bind (node_at w a) ?_
      rintro _ rfl
      rw [ringEq_eq, spec_ok, List.head?_eq_getElem?, List.getElem?_eq_getElem l]
      simp [hw]
  · intro c hc
    refine (spec_ok _).2 ?_
    rw [modOf]
    cases c
    · rw [if_neg fun a => by simpa using hc.2 a]; rfl
    · rw [if_pos (hc.1 rfl)]; simp
/-- A plan on fields has ties modulo q alone. -/
theorem gapIn_plain {P : Plan} (h : OnFields P) (T : TiesOk P) (ring : Ring) : (∃ t, GapIn P ring t) ↔ ring = .F ∧ P.ties.val ≠ [] := by
  have z : ∀ t < P.ties.val.length, modOf P t = 0 := fun t ht => if_neg fun ⟨w, hw, e⟩ => by
    have := h.fields.1 _ (List.getElem_mem ((T t ht).2 w (List.mem_of_mem_head? hw)).1)
    rw [node_eq, e] at this
    simp [PlainRing] at this
  exact ⟨fun ⟨t, a, b⟩ => ⟨by rw [← b, z t a]; rfl, List.ne_nil_of_length_pos (by omega)⟩,
    fun ⟨a, b⟩ => have := List.length_pos_of_ne_nil b; ⟨0, this, by rw [z 0 this, a]; rfl⟩⟩
theorem tie_plain {P : Plan} (h : OnFields P) {w m : ℕ} (hw : w < P.nodes.val.length) (e : (node P w).ring = tieRing m) : m = 0 := by
  by_contra c
  have := h.fields.1 _ (List.getElem_mem hw)
  rw [node_eq, e, tieRing, if_neg c] at this
  simp [PlainRing] at this
theorem modOf_le (t : ℕ) : modOf P t ≤ 1 := by unfold modOf; split <;> omega
theorem linked_inner (h : TiesOk P) (t n : Usize) (ht : t.val < P.ties.val.length) (hn : n.val = (sides P t.val).length) (b : Bool) :
    Plan.linked_loop0_loop0 ⟨0#usize, n⟩ P.nodes P.ties b t ⦃ x => (x = true ↔ b = true ∨ ∃ w ∈ sides P t.val, 0 < (node P w).slot.val) ⦄ := by
  unfold Plan.linked_loop0_loop0
  refine list_loop (sides P t.val) _ (fun l x => (x = true ↔ b = true ∨ ∃ w ∈ l, 0 < (node P w).slot.val)) _ _ _ hn (by simp) ?_ ?_
  · intro i it it' s hi e hs _
    simp only [Plan.linked_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (sides_at P t ht) fun v hv => spec_bind (nats_at hv i hi) fun w hw => ?_
    refine spec_bind (node_at w ((h _ ht).2 w.val (hw ▸ List.getElem_mem _)).1) ?_
    rintro _ rfl
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have : (node P w.val).slot > 0#usize ↔ 0 < (node P w.val).slot.val := Iff.rfl
    simp only [Bool.or_eq_true, decide_eq_true_eq, hs, this, ← hw, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
      or_assoc]
  · intro it it' s e hs
    simp only [Plan.linked_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
@[step] theorem linked_spec (ring : Ring) (h : TiesOk P) : Plan.linked P ring ⦃ a b => (a = true ↔ ∃ t, GapIn P ring t) ∧
    (b = true ↔ ∃ t, GapIn P ring t ∧ ∃ w ∈ sides P t, 0 < (node P w).slot.val) ⦄ := by
  unfold Plan.linked Plan.linked_loop0
  refine index_loop _ (fun k (x : Bool × Bool) => (x.1 = true ↔ ∃ t < k, gapRing (modOf P t) = ring) ∧
    (x.2 = true ↔ ∃ t < k, gapRing (modOf P t) = ring ∧ ∃ w ∈ sides P t, 0 < (node P w).slot.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨ha, hb⟩
    have hi : i.val < P.ties.val.length := by simpa using hi
    dsimp only at ha hb
    simp only [Plan.linked_loop0.body, e, bind_tc_ok]
    refine spec_bind (modulus_spec P i h hi) fun m hm => ?_
    refine spec_bind (Pₘ := fun x : Modulus => x.check = gapRing (modOf P i.val)) ?_ fun x hx => ?_
    · have := modOf_le P i.val
      step as ⟨x, hx⟩
      rw [← hm] at this ⊢
      rcases (show m.val = 0 ∨ m.val = 1 by omega) with c | c <;> simp [hx, c, MODULI, gapRing]
    rw [hx, ringEq_eq, bind_tc_ok]
    by_cases c : gapRing (modOf P i.val) = ring
    · rw [if_pos (by simpa using c)]
      refine spec_bind (sides_at P i hi) fun v hv => spec_bind (linked_inner P h i _ hi (len_nats hv) b) fun y hy => ?_
      refine (spec_ok _).2 ⟨_, rfl, ⟨fun _ => ⟨_, Nat.lt_succ_self _, c⟩, fun _ => rfl⟩, ?_⟩
      simp only [hy, hb, c, true_and, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]
    · rw [if_neg (by simpa using c)]
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩ <;>
        simp only [ha, hb, c, false_and, or_false, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]
  · rintro it it' ⟨a, b⟩ e ⟨ha, hb⟩
    simp only [Plan.linked_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [GapIn] using ha, by simpa [GapIn, and_assoc] using hb⟩
/-! ## The bundles modulo 2^n, from the claims on words -/
section
variable {P} {r : ℕ}
theorem roundOk (h : Framed P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) : Words.RoundOk P r :=
  ⟨h.terms, h.preparers_lt, ⟨h1, h2⟩, ⟨(h.places_le h1 h2).trans_lt h.lengths.2.1, h.counts_lt h1 h2 (.refl _)⟩, fun _ hp =>
    have lt := ((h.mem_places h1 h2).1 hp).1
    ⟨lt, fun _ e => (h.packed lt e).2.1, fun _ e => RingOk.bits (.inl (e ▸ (h.sized lt).ring))⟩⟩
theorem ring_zRing (ring : Ring) {n : ℕ} (h1 : 1 ≤ n) (h : n < 2 ^ 32) : ring = zRing n ↔ Words.bitsIn ring = n := by
  cases ring <;> first | exact zRing_val h | (simp only [Words.bitsIn, zRing, reduceCtorEq, false_iff]; omega)
theorem packed_eq {n : ℕ} (h1 : 1 ≤ n) (h : n < 2 ^ 32) (s : ℕ) (l : List ℕ) : packedIn P (zRing n) s l = Words.packedZ P n s l :=
  List.filter_congr fun p _ => by simp only [ring_zRing _ h1 h]
theorem bundle_eq {n : ℕ} (h1 : 1 ≤ n) (h : n < 2 ^ 32) : bundle P r (zRing n) = Words.mostZ P r n := by
  simp only [bundle, zRing, reduceCtorEq, if_false, Words.mostZ, Words.lanesZ, lanesIn, ← packed_eq h1 h]
theorem ringBundles_eq (h : Framed P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) : ringBundles P r = Words.ringBundles P r := by
  have z : bundle P r (zRing 0) = 0 := h.bundle_other h1 h2 (by simp [zRing]) (by simp [zRing]) (fun c => by
    have := (RingOk.bits (.inl c)).1
    rw [(zRing_val (by norm_num)).1 rfl] at this
    omega) (by simp [zRing])
  rw [ringBundles, show (List.range 42).reverse = (List.range' 1 41).reverse ++ [0] by decide, List.filter_append,
    List.filter_cons_of_neg (by simp [z]), List.filter_nil, List.append_nil, Words.ringBundles]
  have e : ∀ n ∈ (List.range' 1 41).reverse, bundle P r (zRing n) = Words.mostZ P r n := fun n hn => by
    have := List.mem_range'_1.1 (List.mem_reverse.1 hn)
    exact bundle_eq this.1 (by omega)
  rw [List.filter_congr fun n hn => by rw [e n hn]]
  exact List.map_congr_left fun n hn => by rw [e n (List.mem_filter.1 hn).1]; rfl
end
@[step] theorem ring_bundles_spec (W : Words64) (r : Usize) (h : Framed P) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) :
    Plan.ring_bundles P r ⦃ x => x.val.map (fun b => (b.1.val, b.2.val)) = ringBundles P r.val ⦄ :=
  ringBundles_eq h h1 h2 ▸ Words.Rings.bundles_spec W r (roundOk h h1 h2)
@[step] theorem ring_bundled_spec (W : Words64) (r : Usize) (h : Framed P) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) :
    Plan.ring_bundled P r ⦃ x => x.val = ringBundled P (ringBundles P r.val) ⦄ :=
  ringBundles_eq h h1 h2 ▸ Words.Rings.bundled_spec' W r (roundOk h h1 h2)
include W
@[step] theorem verdict_bytes_spec (h : Regular P) : Plan.verdict_bytes P ⦃ x => x.val = eachBytes (checkRings P) ⦄ := by
  have := umax W
  have lr := h.each_le
  unfold Plan.verdict_bytes Plan.verdict_bytes_loop
  refine index_loop _ (fun k (x : Usize) => x.val = eachBytes ((checkRings P).take k)) _ _ _ _ (by simp) rfl (fun i it it' s hi e hs => ?_) fun it it' s e hs => ?_
  · have hi : i.val < P.folds.val.length := by simpa using hi
    simp only [Plan.verdict_bytes_loop.body, e, bind_tc_ok]
    refine spec_bind (cell_spec _ _ hi) ?_
    rintro _ rfl
    rw [getElem!_pos P.folds.val _ hi]
    have c := h.rings_whole (List.mem_map_of_mem (List.getElem_mem hi))
    refine spec_bind (ringBytes_spec W _ _ c.ok (by decide)) fun b hb => ?_
    have := eachBytes_take (rings := checkRings P) (i := i.val) (by simpa [checkRings] using hi)
    have := eachBytes_mono (checkRings P) (i.val + 1)
    have hb : b.val = ringBytes (checkRings P)[i.val]! 1 := by rw [hb]; simp [checkRings, hi]
    rw [getElem!_pos _ _ (by simpa [checkRings] using hi)] at hb
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by omega⟩
  · simp only [Plan.verdict_bytes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [checkRings])] at hs⟩
@[step] theorem tied_spec (t : Usize) (h : TiesOk P) (ht : t.val < P.ties.val.length) : Plan.tied P t ⦃ x => x.val = tied P t.val ⦄ := by
  have := umax W
  unfold Plan.tied Plan.tied_loop
  refine spec_bind (sides_at P t ht) fun v hv => ?_
  refine list_loop (sides P t.val) _ (fun l (x : Usize) => x.val = (l.map fun w => (node P w).count.val).sum) _ _ _ (len_nats hv) rfl
    (fun i it it' s hi e hs sub => ?_) fun it it' s e hs => ?_
  · simp only [Plan.tied_loop.body, e, bind_tc_ok]
    refine spec_bind (sides_at P t ht) fun v hv => spec_bind (nats_at hv i hi) fun w hw => ?_
    refine spec_bind (count_spec P w ((h _ ht).2 w.val (hw ▸ List.getElem_mem _)).1) ?_
    rintro _ rfl
    have a : _ ≤ tied P t.val := (sub.map fun w => (node P w).count.val).sum_le_sum fun _ _ => Nat.zero_le _
    have b := (h _ ht).1
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← hs, ← hw] at a ⊢
    rw [cap_eq] at b
    step as ⟨y, hy⟩
    exact ⟨_, rfl, hy⟩
  · simp only [Plan.tied_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
omit W in
theorem sup_step {n k : ℕ} {f g : ℕ → ℕ} (hk : k < n) (h : ∀ u, u ≠ k → g u = f u) (hg : f k ≤ g k) :
    (Finset.range n).sup g = max ((Finset.range n).sup f) (g k) := by
  refine le_antisymm (Finset.sup_le fun u hu => ?_) (max_le (Finset.sup_mono_fun fun u _ => ?_) (Finset.le_sup (Finset.mem_range.2 hk)))
  · by_cases c : u = k
    · exact c ▸ le_max_right ..
    · exact h u c ▸ (Finset.le_sup hu).trans (le_max_left ..)
  · by_cases c : u = k
    · exact c ▸ hg
    · exact (h u c).ge
theorem most_spec (r : Usize) (ring : Ring) (h : Framed P) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (n : Usize) (a : alloc.vec.Vec Usize)
    (hn : n.val = (places P r.val).length) (ha : a.val = List.replicate P.terms.slots.val 0#usize) :
    Plan.bundle_loop ⟨0#usize, n⟩ P.steps P.rounds r ring a 0#usize
      ⦃ x => x.val = (Finset.range P.terms.slots.val).sup fun s => lanesIn P ring s (places P r.val) ⦄ := by
  have := umax W
  unfold Plan.bundle_loop
  refine list_loop (places P r.val) _ (fun l (x : alloc.vec.Vec Usize × Usize) => x.1.val.length = P.terms.slots.val ∧
    (∀ s (hs : s < x.1.val.length), x.1.val[s].val = lanesIn P ring s l) ∧
    x.2.val = (Finset.range P.terms.slots.val).sup fun s => lanesIn P ring s l) _ _ _ hn
    ⟨by simp [ha], fun s hs => by simp [ha, lanesIn, packedIn], by simp [lanesIn, packedIn]⟩ ?_ ?_
  · rintro i it it' ⟨c, m⟩ hi e ⟨lc, hc, hm⟩ sub
    dsimp only at lc hc hm
    simp only [Plan.bundle_loop.body, e, bind_tc_ok]
    refine place_at h r i h1 h2 hi fun p e1 hp _ => spec_bind (step_at p hp) ?_
    rintro _ rfl
    have lt := fun s => h.lanesIn_lt h1 h2 ring s sub
    simp only [ringEq_eq, bind_tc_ok, lanesIn_append, ← e1, cap_eq] at lt ⊢
    split
    · rename_i k
      exact (spec_ok _).2 ⟨_, rfl, lc, by simpa [k] using hc, by simpa [k] using hm⟩
    rename_i s k
    by_cases q : (step P p.val).ring = ring
    · have sl : s.val < P.terms.slots.val := by
        obtain ⟨-, -, -, -, -, -, -, a, -, -, -, -, -, -, -, -, b, -⟩ := h.steps p hp
        exact (b s k).1 ▸ a
      have lt := lt s.val
      simp only [q, k, Option.map_some, Option.some.injEq, true_and, and_self, if_true, decide_true] at lt ⊢
      have old := hc s.val (by omega)
      step as ⟨x, back, hx, hb⟩
      step as ⟨y, hy⟩
      have eb : (back y).val = c.val.set s.val y := by rw [hb]; simp
      step as ⟨z, hz⟩
      have hz : z = y := by simp [hz, eb]
      step as ⟨w, hw⟩
      refine ⟨_, rfl, by simp [eb, lc], fun u hu => ?_, ?_⟩
      · simp only [eb, List.getElem_set]
        split
        · rename_i c; subst c; rw [hy, hx, old]
        · exact hc ..
      · rw [sup_step sl (f := fun s => lanesIn P ring s (List.take i.val (places P r.val))) (fun u hu => by simp [hu.symm]) (by simp), hw, hm,
          hz, hy, hx, old, if_pos rfl]
    · rw [if_neg (by simpa using q)]
      exact (spec_ok _).2 ⟨_, rfl, lc, by simpa [q] using hc, by simpa [q] using hm⟩
  · rintro it it' ⟨c, m⟩ e ⟨-, -, hm⟩
    simp only [Plan.bundle_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm⟩
@[step] theorem bundle_spec (r : Usize) (ring : Ring) (h : Framed P) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) :
    Plan.bundle P r ring ⦃ x => x.val = bundle P r.val ring ⦄ := by
  have := umax W
  have := h.deg_bounds
  have lt := h.bundle_lt h1 h2 ring
  unfold Plan.bundle
  refine spec_bind (fromElem_spec _ _ rfl _) fun a ha => ?_
  step as ⟨i, hi⟩
  refine spec_bind (places_at i hi h1 h2) fun l hl => spec_bind (most_spec W P r ring h h1 h2 _ a (len_nats hl) ha) fun m hm => ?_
  simp only [ringEq_eq, bind_tc_ok, bundle, ← hm, cap_eq] at lt ⊢
  by_cases c : ring = .Bit
  · rw [if_pos c] at lt
    rw [if_pos (by simpa using c), if_pos c]
    refine spec_bind (small_spec _ h.terms) fun e he => ?_
    have he : e.m.val = deg P := he.2.1
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [e2, he] at e3
    step as ⟨y, hy⟩
    rw [hy, e3]
  · rw [if_neg (by simpa using c), if_neg c]
    exact (spec_ok _).2 rfl
@[step] theorem bundled_spec (r : Usize) (h : Framed P) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) :
    Plan.bundled P r ⦃ x => x.val = bundled P r.val ⦄ := by
  have := umax W
  have := h.deg_bounds
  have a := h.bundle_lt h1 h2 .Bit
  have b := h.bundle_lt h1 h2 .Residue
  have b' := h.bundle_lt h1 h2 .Short
  have c := h.bundled_lt h1 h2
  have := Nat.mul_le_mul_right (bundle P r.val .Bit) this.2
  rw [cap_eq] at a b b'
  unfold Plan.bundled
  refine spec_bind (small_spec _ h.terms) fun e he => spec_bind (bundle_spec W P r _ h h1 h2) fun i hi => ?_
  have hm : e.m.val = deg P := he.2.1
  step as ⟨i1, e1⟩
  step as ⟨bits, e2⟩
  refine spec_bind (bundle_spec W P r _ h h1 h2) fun i2 e3 => spec_bind (ringBytes_spec W _ _ okQ (by omega)) fun q e4 => ?_
  have e5 : bits.val + q.val + ringBytes .Short (bundle P r.val .Short) = bundledFirst P r.val := by rw [e2, e1, hm, hi, e4, e3, bundledFirst]
  unfold bundled at c ⊢
  step as ⟨i3, e6⟩
  refine spec_bind (bundle_spec W P r _ h h1 h2) fun i4 e7 => ?_
  refine spec_bind (ringBytes_spec W _ _ okS (by omega)) fun i5 e8 => ?_
  rw [e7] at e8
  step as ⟨i6, e9⟩
  refine spec_bind (ring_bundled_spec P W r h h1 h2) fun i7 e10 => ?_
  step as ⟨y, hy⟩
  omega
@[step] theorem sent_spec (r j : Usize) (h : Regular P) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (hj : j.val < 32) :
    Plan.sent P r j ⦃ x => x.val = sentIn P r.val j.val + tagBytes P r.val j.val ⦄ := by
  have := umax W
  have tl := h.tail_le r.val
  have := h.preparers_card
  have := members_le (preparers P)
  have := h.bundled_lt h1 h2
  have := tagBytes_le P r.val j.val
  unfold Plan.sent Plan.sent_loop
  simp only [h.kind.1, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
  step as ⟨c, hc⟩
  step as ⟨c1, e1⟩
  have e1 : c1.val = (members (preparers P)).card := by rw [e1, U32.cast_Usize_val_eq, hc]; rfl
  step as ⟨o, e2⟩
  step as ⟨i2, e3⟩
  step as ⟨i3, e4⟩
  step as ⟨i4, e5⟩
  have e5 : i4.val = ((preparers P).testBit j.val).toNat := by rw [e5, U32.cast_Usize_val_eq]; exact bit_one e3 (by rw [e4])
  refine spec_bind (bundled_spec W P r h h1 h2) fun i5 e6 => spec_bind (tail_spec P W r h) fun i6 e7 => ?_
  have eo : o.val = (members (preparers P)).card - 1 := by omega
  have big := Nat.mul_le_mul (show o.val ≤ 32 by omega) (e7 ▸ tl)
  step as ⟨i7, e8⟩
  step as ⟨i8, e9⟩
  obtain ⟨T, hT, T1⟩ : ∃ T, T = (if (preparers P).testBit j.val then ((members (preparers P)).card - 1) * tailBytes P r.val else 0) ∧ T ≤ 3104 :=
    ⟨_, rfl, by rw [← eo, ← e7]; split <;> omega⟩
  have e10 : i4.val * i8.val = sentBy P r.val j.val [] + T := by
    rw [e5, e9, e8, e6, e7, eo, hT, sentBy]; cases (preparers P).testBit j.val <;> simp
  rw [sentIn, ← hT]
  have := h.sentBy_lt h1 h2 j.val (List.nil_sublist _)
  step as ⟨z, hz⟩
  step as ⟨i, hi⟩
  refine spec_bind (places_at i hi h1 h2) fun l hl => ?_
  refine spec_bind (list_loop (places P r.val) _ (fun l (x : Usize) => x.val = sentBy P r.val j.val l + T)
    (fun x : Usize => x.val = sentBy P r.val j.val (places P r.val) + T) _ _ (len_nats hl) (hz.trans e10)
    (fun i it it' s hi e hs sub => ?_) fun it it' s e hs => ?_) fun s hs => spec_bind (tags_sent_spec r j h h1 h2 hj) fun t ht => ?_
  · simp only [Plan.sent_loop.body, e, bind_tc_ok]
    refine place_at h r i h1 h2 hi fun p e1 hp _ => spec_bind (step_at p hp) ?_
    rintro _ rfl
    step as ⟨j3, f3⟩
    step as ⟨j4, f4⟩
    step as ⟨j5, f5⟩
    have f5 : j5.val = ((step P p.val).senders.val.testBit j.val).toNat := by
      rw [f5, U32.cast_Usize_val_eq]; exact bit_one f3 (by rw [f4])
    refine spec_bind (stepSent_spec W _ (h.sized hp)) fun b hb => ?_
    have f6 : j5.val * b.val = if Sends (step P p.val) j.val then sent (step P p.val) else 0 := by
      rw [f5, hb, Sends]; cases (step P p.val).senders.val.testBit j.val <;> simp
    have a := h.sentBy_lt h1 h2 j.val sub
    rw [sentBy_append, ← e1, ← f6] at a ⊢
    step as ⟨j7, f7⟩
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by omega⟩
  · simp only [Plan.sent_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · have := h.sentBy_lt h1 h2 j.val (.refl _)
    step as ⟨y, hy⟩
    omega
omit W in
theorem enterPart_le {l : List ℕ} {s : Step} (hl : l.length ≤ 32) (hs : s.unseen.val ≠ 0 → s.part.val < 32) : (enterPart l s).length ≤ 32 := by
  unfold enterPart
  split
  · exact hl
  · have := hs ‹_›
    simp only [List.length_set, List.length_append, List.length_replicate]; omega
theorem parts_in_spec (r : Usize) (h : Framed P) (hp : ∀ p < P.steps.val.length, (step P p).unseen.val ≠ 0 → (step P p).part.val < 32)
    (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) :
    parts.Plan.parts_in P r ⦃ x => nats x.val = unseenSets P r.val ∧ x.val.length ≤ 32 ⦄ := by
  have := umax W
  unfold parts.Plan.parts_in parts.Plan.parts_in_loop
  step as ⟨i, hi⟩
  refine spec_bind (places_at i hi h1 h2) fun l hl => ?_
  refine list_loop (places P r.val) _ (fun l (x : alloc.vec.Vec U32) => nats x.val = (l.map (step P)).foldl enterPart [] ∧ x.val.length ≤ 32) _ _ _
    (len_nats hl) ⟨rfl, by simp⟩ (fun i it it' s hi e hs sub => ?_) fun it it' s e hs => ?_
  · simp only [parts.Plan.parts_in_loop.body, e, bind_tc_ok]
    refine place_at h r i h1 h2 hi fun p e1 lp _ => spec_bind (step_at p lp) ?_
    rintro _ rfl
    rw [List.map_append, List.foldl_append, ← hs.1, List.map_singleton, List.foldl_cons, List.foldl_nil, ← e1]
    have ls := hs.2
    split
    · rename_i d
      have d : (step P p.val).unseen.val ≠ 0 := by simpa [UScalar.eq_equiv] using d
      have := hp _ lp d
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step with alloc.vec.Vec.resize_spec core.clone.CloneU32 s b 0#u32 (by simp) as ⟨o, ho⟩
      have lb : s.val.length ≤ b.val := by rw [hb]; simp
      have eo : o.val = s.val ++ List.replicate ((step P p.val).part.val + 1 - s.val.length) 0#u32 := by
        rw [ho, List.resize, if_pos (by simp), List.take_of_length_le lb, hb, ha]; congr 2; simp; omega
      have lo : (step P p.val).part.val < o.val.length := by rw [eo]; simp; omega
      step as ⟨y, back, _, hy⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · simp [hy, enterPart, d, eo, nats, List.map_set]
      · simp [hy, eo]; omega
    · rename_i d
      have d : (step P p.val).unseen.val = 0 := by simpa [UScalar.eq_equiv] using d
      exact (spec_ok _).2 ⟨_, rfl, by simp [enterPart, d], ls⟩
  · simp only [parts.Plan.parts_in_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem seen_spec (r v : Usize) (h : Regular P) (hp : ∀ p < P.steps.val.length, (step P p).unseen.val ≠ 0 → (step P p).part.val < 32)
    (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (hv : v.val < 32) :
    Plan.replied P r v ⦃ x => x.val = seenBy P r.val v.val + tailBytes P r.val + sumBytes P r.val v.val ⦄ := by
  have := umax W
  have tl := h.tail_le r.val
  unfold Plan.replied
  refine spec_bind (tail_spec P W r h) fun z hz => ?_
  refine spec_bind (parts_in_spec W P r h hp h1 h2) fun u hu => ?_
  have first : Plan.replied_loop0 ⟨0#usize, u.len⟩ v z u ⦃ x => x.val = tailBytes P r.val + 64 * (unseenSets P r.val).countP (·.testBit v.val) ⦄ := by
    unfold Plan.replied_loop0
    refine list_loop (nats u.val) _ (fun l (x : Usize) => x.val = tailBytes P r.val + 64 * l.countP (·.testBit v.val)) _ _ _ (by simp) (by simpa using hz)
      (fun i it it' s hi e hs sub => ?_) fun it it' s e hs => ?_
    · have hi' : i.val < u.val.length := by simpa using hi
      have c : ((nats u.val).take i.val).countP (·.testBit v.val) ≤ 32 := List.countP_le_length.trans (by simp; omega)
      simp only [Plan.replied_loop0.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨c1, h3⟩
      step as ⟨d, hd⟩
      have e3 : d.val = (a.val.testBit v.val).toNat := by rw [hd, U32.cast_Usize_val_eq]; exact bit_one hb (by rw [h3])
      have := Bool.toNat_le (a.val.testBit v.val)
      step as ⟨f, hf⟩
      step as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      have ea : (nats u.val)[i.val] = a.val := by simp [nats, ha]
      have e4 : [a.val].countP (·.testBit v.val) = (a.val.testBit v.val).toNat := by
        rw [List.countP_singleton]; cases a.val.testBit v.val <;> rfl
      rw [List.countP_append, ea, e4]
      show y.val = _
      omega
    · simp only [Plan.replied_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hu.1 ▸ hs⟩
  have c32 : (unseenSets P r.val).countP (·.testBit v.val) ≤ 32 := List.countP_le_length.trans (by rw [← hu.1]; simpa using hu.2)
  simp only [h.kind.1, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false, bind_tc_ok]
  refine spec_bind first fun z1 hz1 => ?_
  unfold Plan.replied_loop1
  step as ⟨i, hi⟩
  refine spec_bind (places_at i hi h1 h2) fun l hl => ?_
  have top {l : List ℕ} (sub : l.Sublist (places P r.val)) : (l.map fun p => seenBytes (step P p) v.val).sum < 2 ^ 44 :=
    (List.sum_le_sum (g := fun p => replied (step P p) v.val) fun p _ => by dsimp only [seenBytes]; split <;> omega).trans_lt
      (h.replies_lt h1 h2 v.val sub)
  refine spec_bind (list_loop (places P r.val) _ (fun l (x : Usize) => x.val = (l.map fun p => seenBytes (step P p) v.val).sum + z1.val)
    (fun x : Usize => x.val = ((places P r.val).map fun p => seenBytes (step P p) v.val).sum + z1.val) _ _ (len_nats hl) (by simp)
    (fun i it it' s hi e hs sub => ?_) fun it it' s e hs => ?_) fun s hs => spec_bind (sum_replied_spec r v h h1 h2 hv) fun t ht => ?_
  · simp only [Plan.replied_loop1.body, e, bind_tc_ok]
    refine place_at h r i h1 h2 hi fun p e1 hp _ => spec_bind (step_at p hp) ?_
    rintro _ rfl
    refine spec_bind (stepSeen_spec W _ v (h.sized hp) hv) fun b hb => ?_
    have a := top sub
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← e1, ← hb] at a ⊢
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by omega⟩
  · simp only [Plan.replied_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · have := top (.refl _)
    have := sumBytes_le P r.val v.val
    step as ⟨y, hy⟩
    rw [seenBy]; omega
omit W in
theorem unseenSets_plain (h : Plain P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) : unseenSets P r = [] := by
  refine List.foldlRecOn (motive := (· = [])) _ enterPart rfl fun l e s hs => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
  rw [enterPart, if_pos (h.seen ((h.mem_places h1 h2).1 hp).1), e]
omit W in
theorem seenBy_plain (h : Plain P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (v : ℕ) : seenBy P r v = repliedTo P r v := by
  rw [seenBy, unseenSets_plain P h h1 h2, repliedTo, List.countP_nil, Nat.mul_zero, Nat.add_zero]
  exact congrArg _ (List.map_congr_left fun p hp => seenBytes_of (h.seen ((h.mem_places h1 h2).1 hp).1) v)
/-- A plain plan has no parts. -/
theorem parts_in_none (r : Usize) (h : Plain P) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) : parts.Plan.parts_in P r ⦃ x => x.val = [] ⦄ :=
  spec_mono (parts_in_spec W P r h (fun _ hp d => absurd (h.seen hp) d) h1 h2) fun x hx => by
    simpa [nats, unseenSets_plain P h h1 h2] using hx.1
@[step] theorem replied_spec (r v : Usize) (h : Plain P) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (hv : v.val < 32) :
    Plan.replied P r v ⦃ x => x.val = repliedTo P r.val v.val + tailBytes P r.val + sumBytes P r.val v.val ⦄ :=
  seenBy_plain P h h1 h2 v.val ▸ seen_spec W P r v h (fun _ hp d => absurd (h.seen hp) d) h1 h2 hv

end Refine.SeedEngine.Batch.Proof
