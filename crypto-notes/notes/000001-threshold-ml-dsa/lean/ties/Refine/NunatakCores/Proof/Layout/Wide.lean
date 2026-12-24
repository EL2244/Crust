import Refine.NunatakCores.Statement.Parts
import Refine.NunatakCores.Proof.Layout.Upper
import Refine.NunatakCores.Proof.Layout.Fresh
/-! # fresh for blocks and top return on all profiles with chains and slots -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable {p : Profile} {r : Roles} {M n : ℕ} {c : circuit.Builder}

/-- The slot holds the vectors that an origin of a block names. -/
def Supplies (c : circuit.Builder) (p : Profile) (l : Slot) : Origin → Prop
  | .New _ => ∃ z ∈ l.blocks, keeps p ≤ z.kept.val.length ∧ ∀ w ∈ z.kept.val, ∃ m, Bits m c w
  | .Carried .. => keeps p ≤ ((lists l.carried.val)[1]!).length ∧ ∀ w ∈ (lists l.carried.val)[1]!, ∃ m, Bits m c w
theorem ExtJ.supplies {J c c' l y} (e : ExtJ J c c') (h : Supplies c p l y) : Supplies c' p l y := by
  cases y with
  | New x => obtain ⟨z, a, b, d⟩ := h; exact ⟨z, a, b, fun w hw => (d w hw).imp fun _ => e.bits⟩
  | Carried x y => exact ⟨h.1, fun w hw => (h.2 w hw).imp fun _ => e.bits⟩

/-! ## Chains, dealers and runs -/
theorem wide_chain (h : Cores p) : NamesEarlier (chain p) (chain p).D ∧ weight (chain p).inner + weight (chain p).lines ≤ 40 ∧ 0 < (chain p).D ∧
    (chain p).D = dealers p + if lines p = 1 then 1 else 0 :=
  h.onChain (P := fun _ f c => NamesEarlier c c.D ∧ weight c.inner + weight c.lines ≤ 40 ∧ 0 < c.D ∧
    c.D = (if c.lines.length = 1 then f else c.D) + if c.lines.length = 1 then 1 else 0) (by unfold NamesEarlier; decide) (by unfold NamesEarlier; decide)
theorem Deals.dealer_lt (hr : Deals p r) (h : Cores p) (s i : ℕ) : dealer p r s i < p.n.val := by
  have := h.n_le
  unfold dealer
  by_cases e : firstDealer p s + i < (nats r.order.val).length
  · rw [getElem!_pos (nats r.order.val) _ e]
    obtain ⟨x, hx, e'⟩ := List.mem_map.1 (List.getElem_mem e)
    exact e' ▸ hr.2 x hx
  · rw [getElem!_neg (nats r.order.val) _ e]; show 0 < _; omega
theorem Deals.within_lt (hr : Deals p r) (h : Cores p) (s i : ℕ) : (word32 (within p r s i)).val < 2 ^ p.n.val := by
  have lt : within p r s i < 2 ^ p.n.val := by
    unfold within
    split
    · induction i with
      | zero => simp
      | succ i ih =>
        rw [List.range_succ, List.foldl_append]
        exact Nat.or_lt_two_pow ih (Nat.pow_lt_pow_right (by norm_num) (Deals.dealer_lt hr h s i))
    · simp
  rwa [set_val (lt.trans_le (Nat.pow_le_pow_right (by norm_num) (h.n_le.2.trans (by norm_num))))]
theorem length_le_sum (l : List (ℕ × ℕ)) (h : ∀ y ∈ l, 0 < y.2) : l.length ≤ (l.map (·.2)).sum := by
  simpa using List.card_nsmul_le_sum (l.map (·.2)) 1 (List.forall_mem_map.2 h)
theorem idle (l : List ℕ) (k : ℕ) (x : ℕ → Build Wire) (c : circuit.Builder) : l.mapM (fun j => times k (times 0 (x j))) c ⦃ _u c' => c' = c ⦄ :=
  mapM_spec l _ (fun _ _ d => d = c) c rfl fun _ _ _ _ _ _ e =>
    weaken (mapM_spec (List.range k) _ (fun _ _ d => d = c) _ e fun _ _ _ _ _ _ e => pure_spec e) fun _ _ e => e

section
variable (W : Words64) (h : St M c n) (hM : 10000 ≤ M)
include W h hM
theorem byPlace_total {count m : ℕ} {runs : List (ℕ × ℕ)} {l : List Wire} (hr : l.length = runs.length) (hp : ∀ y ∈ runs, 0 < y.2)
    (hk : count * (runs.map (·.2)).sum ≤ M) (hg : count * runs[0]!.2 ≤ M) (hl : ∀ w ∈ l, Bits m c w) (hn : n + 3 * M < 2 ^ 31) :
    byPlace count runs l c ⦃ w c' => St M c' (n + 3 * M) ∧ Ext c c' ∧ Bits (count * (runs.map (·.2)).sum) c' w ⦄ := by
  unfold byPlace
  set parts := (List.range count).flatMap fun x => List.zipWith (fun w a => (w, x * runs[0]!.2, a.2)) l runs with hq
  have one (x : ℕ) : (List.zipWith (fun (w : Wire) (a : ℕ × ℕ) => (w, x * runs[0]!.2, a.2)) l runs).map (·.2.2) = runs.map (·.2) := by
    apply List.ext_getElem <;> simp [hr]
  have sum : (parts.map (·.2.2)).sum = count * (runs.map (·.2)).sum := by
    rw [hq, List.map_flatMap]; simp only [one]
    generalize count = t
    induction t with
    | zero => simp
    | succ t ih => rw [List.range_succ, List.flatMap_append, List.sum_append, ih]; simp [Nat.add_mul]
  have len : parts.length = count * runs.length := by simp [hq, List.length_flatMap, hr]
  have len' : parts.length ≤ M := len ▸ (Nat.mul_le_mul_left _ (length_le_sum runs hp)).trans hk
  refine weaken (concat_ok W h sum (by omega) fun y hy => ?_) fun _ _ u => ⟨u.1.mono (by omega), u.2.1, u.2.2.1⟩
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  simp only [List.getElem_zipWith]
  have := (Nat.mul_le_mul_right runs[0]!.2 (List.mem_range.1 hx).le).trans hg
  exact ⟨⟨m, hl _ (List.getElem_mem _)⟩, by omega⟩
omit hM in
theorem ofParts_total {parts : List (List Origin)} {l : Slot} {places k i : ℕ} (hN : Numbered parts)
    (hc : (nats l.counts.val)[1]! = places ∧ 0 < places ∧ places ≤ 1536) (hk : (parts.flatMap (·.drop 1)).length * places = k ∧ k ≤ M)
    (hs : ∀ y ∈ parts.flatMap (·.drop 1), Supplies c p l y) (hi : i < keeps p) (hn : n + (2 * M + 1) < 2 ^ 31) :
    ofParts parts l 1 i c ⦃ w c' => St M c' (n + (2 * M + 1)) ∧ Ext c c' ∧ Bits k c' w ⦄ := by
  have lb : (parts.flatMap (·.drop 1)).length ≤ M := (Nat.le_mul_of_pos_right _ hc.2.1).trans (hk.1 ▸ hk.2)
  unfold ofParts
  simp only [hc.1, Nat.one_ne_zero, if_false]
  refine then_spec (list_ok _ 0 _ (fun _ (x : Wire × ℕ × ℕ) c => ((∃ m, Bits m c x.1) ∧ x.2.1 < 2 ^ 32) ∧ x.2.2 = places)
    h (by omega) (fun _ _ _ _ e ⟨⟨⟨m, u⟩, v⟩, w⟩ => ⟨⟨⟨m, e.bits u⟩, v⟩, w⟩) fun y hy d m e h1 _ => ?_) fun out d ⟨h1, e1, l1, r1⟩ => ?_
  · have sup := ExtJ.supplies e (hs y hy)
    have num : numberOf y * places < 2 ^ 32 := by
      obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
      have := Nat.mul_le_mul ((hN.2 a ha).2.2 y (List.mem_of_mem_drop hy)).le hc.2.2
      omega
    cases y with
    | New x =>
      obtain ⟨z, hz, a, b⟩ := sup
      simp only [Option.mem_def.1 hz, Option.elim]
      exact bind_item (by omega) fun w hw => pure_spec ⟨h1, .refl _, ⟨b w hw, num⟩, rfl⟩
    | Carried x y => exact bind_item (hi.trans_le sup.1) fun w hw => pure_spec ⟨h1, .refl _, ⟨sup.2 w hw, num⟩, rfl⟩
  have all : ∀ x ∈ out, ((∃ m, Bits m d x.1) ∧ x.2.1 < 2 ^ 32) ∧ x.2.2 = places := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact r1 j (l1 ▸ hj) hj
  have sum : (out.map (·.2.2)).sum = k := by
    rw [List.sum_eq_card_nsmul _ places (by simpa using fun a b c h => (all _ h).2), ← hk.1]; simp [l1]
  exact weaken (concat_ok W h1 sum (by omega) fun x hx => (all x hx).1) fun _ _ u => ⟨u.1.mono (by omega), e1.trans u.2.1, u.2.2.1⟩
end

theorem fresh_total (W : Words64) {count s : ℕ} (hp : Cores p) (hr : Deals p r) (hs : s < p.slots.val) (ht : c.P.terms.n = p.n) (hc : 0 < count)
    (hM : 10000 ≤ M) (h1 : count * placesIn p 1 s ≤ M) (h2 : count * groupsIn p 1 s ≤ M) (h : St M c n) (hn : n + 7000 * M < 2 ^ 31) :
    fresh p r count 1 s c ⦃ x c' => St M c' (n + 7000 * M) ∧ Ext c c' ∧ Makes c'.P p r 1 s count x ∧
      ∀ w ∈ x.kept.val, Bits (count * placesIn p 1 s) c' w ⦄ := by
  obtain ⟨f1, f2, f3, f4⟩ := wide_chain hp
  have := hp.lines_le; have := hp.f_le; have dg := hp.digits; have := hp.n_le
  have hb : below p 1 = p.block_digits.val := rfl
  have sum : ((runs p (size p 1) s).map (·.2)).sum = placesIn p 1 s := by rw [placesIn, ← hp.spread_runs (sized p 1) hs, spread_length]
  set k := count * groupsIn p 1 s
  unfold fresh
  dsimp only
  refine bind_then ((countedSt M).mapM' _ _ (fun i w d => Live d w ∧ Source d.P w .Residue k (family p r s i)) (2 * M + 3) 20 (41 * M) h
    (by simp; omega) (by omega) (by omega) (fun _ _ _ _ e x => ⟨e.live x.1, e.grows.source x.2⟩) fun i _ d m e hd hm => ?_) ?_
  · refine weaken (source_ok W hd (by omega) (.inr rfl) ?_) fun _ _ ⟨a, b⟩ => ⟨a.mono (by omega), b⟩
    have := Deals.dealer_lt hr hp s i
    unfold family; split
    · show (word _).val < 32
      rw [word_val (by omega)]; omega
    · show (word32 _).val < _
      rw [e.grows.terms, ht]; exact Deals.within_lt hr hp s i
  rintro xi d1 ⟨s1, e1, l1, b1, b1'⟩
  simp only [List.length_range, List.getElem_range] at l1 b1
  have len : (xi.take (dealers p)).zipIdx.length = dealers p := by simp; omega
  refine bind_then ((countedSt M).mapM' _ _ (fun (x : Wire × ℕ) (y : List Wire × List Wire) d => y.1.length = 22 + (3 + 1) ∧
    (∀ w ∈ y.1, Input d.P w (dealer p r s x.2) k) ∧ y.2.length = below p 1 + (3 + 1) ∧ ∀ w ∈ y.2, Bits k d w) (61 * M) 20 (1220 * M) s1
    (by omega) (by omega) (by omega) (fun _ _ _ _ e x => ⟨x.1, fun w hw => e.grows.input (x.2.1 w hw), x.2.2.1, fun w hw => e.bits (x.2.2.2 w hw)⟩)
    fun x hx d m e hd hm => ?_) ?_
  · have := Deals.dealer_lt hr hp s x.2
    obtain ⟨_, -, a, b⟩ := b1' _ (List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx hx))
    exact dealt_ok W hd hM h2 (by omega) (.inr rfl) (by omega) (e.live a) (e.grows.isWire b.1.1) hm
  rintro dealt d2 ⟨s2, e2, l2, b2, b2'⟩
  refine bind_then (times_ok _ _ (fun w d => Bits k d w ∧ Wired d.P w .Bit k 0 (knowers d.P (.One (word32 (within p r s (dealers p))))) ∧
      (node d.P w.val).op = .OfSet (word32 (within p r s (dealers p)))) (M + 1) 24 (25 * M) s2 (by split <;> omega) (by omega) (by omega)
    (fun _ _ _ e x => ⟨e.bits x.1, e.grows.knowers _ ▸ e.grows.wired x.2.1, (e.grows.op x.1.2.1.1).trans x.2.2⟩) fun d m e hd hm =>
      weaken (of_set_ok W hd (by omega) (by rw [(e1.trans (e2.trans e)).grows.terms, ht]; exact Deals.within_lt hr hp ..))
        fun _ _ ⟨a, b⟩ => ⟨a.mono (by omega), b⟩) ?_
  rintro set d3 ⟨s3, e3, l3, b3⟩
  simp only [Nat.one_ne_zero, if_false, List.range_zero, List.length_nil, List.map_nil]
  refine bind_then (idle _ _ _ d3) ?_
  rintro u _ rfl
  have w2 : (weight (chain p).inner + weight (chain p).lines) * (below p 1 + (3 + 1)) ≤ 40 * 23 := Nat.mul_le_mul f2 (by omega)
  have w1 : (((List.range (lines p)).map fun _ => ([] : List (List Wire))).map weight).sum = 0 := by simp [weight]
  have w3 : 6 * ((weight (chain p).inner + weight (chain p).lines) * (below p 1 + (3 + 1)) + 0) * (M + 8 + 1) ≤ 5520 * (M + 8 + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have lw : (dealt.map (·.2) ++ if lines p = 1 then [set] else []).length = (chain p).D := by
    rw [List.length_append, List.length_map, l2, len, f4]; split <;> rfl
  refine bind_then (lines_total (steady W h2) (chain p) _ _ (below p 1 + (3 + 1)) s3 (by rw [w1]; omega) (by omega) (lw ▸ f1)
    (List.ne_nil_of_length_pos (by omega)) (fun l hl => ?_) (by simp [lines]) (by simp)) ?_
  · rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
      obtain ⟨_, -, -, -, a, b⟩ := b2' x hx
      exact ⟨a, fun w hw => e3.bits (b w hw)⟩
    · split at hl
      · obtain rfl := List.mem_singleton.1 hl
        exact ⟨by rw [l3, if_pos ‹_›], fun w hw => (b3 w hw).1⟩
      · simp at hl
  rintro sums d5 ⟨s5, e5, l5, b5⟩
  rw [w1] at s5
  refine bind_then ((countedSt M).mapM' _ _ (fun _ w e => Bits (count * placesIn p 1 s) e w) (3 * M) 24 (72 * M) s5 (by simp; omega) (by omega) (by omega)
    (fun _ _ _ _ e x => e.bits x) fun i hi e m x he hm => ?_) ?_
  · have : i < below p 1 + (3 + 1) := by simp at hi; omega
    refine bind_then (items_mem e fun l hl => (b5 l hl).1 ▸ this) ?_
    rintro out _ ⟨rfl, a, b⟩
    refine sum ▸ byPlace_total W he hM (m := k) (by rw [a, l5, runs_length]; rfl) (hp.run_pos (sized p 1) hs) (sum ▸ h1) h2 (fun w hw => ?_) hm
    obtain ⟨l, u, v⟩ := b w hw
    exact x.bits ((b5 l u).2 w v)
  rintro digits d6 ⟨s6, e6, l6, -, b6'⟩
  have b6 : ∀ w ∈ digits, Bits (count * placesIn p 1 s) d6 w := fun w hw => (b6' w hw).choose_spec.2
  simp only [List.length_range'] at l6
  refine bind_then (pairs_ok W s6 hM h1 (by omega) (by omega) b6 (by omega)) ?_
  rintro pairs d7 ⟨s7, e7, l7, b7⟩
  rw [pure_bind]
  set kept := digits.drop p.middle.val ++ digits.take p.middle.val ++ pairs with hkept
  have lk : kept.length = keeps p := by simp [hkept, keeps, l6, l7]; omega
  have bk : ∀ w ∈ kept, Bits (count * placesIn p 1 s) d7 w := fun w hw => by
    simp only [hkept, List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    exacts [e7.bits (b6 w (List.mem_of_mem_drop hw)), e7.bits (b6 w (List.mem_of_mem_take hw)), b7 w hw]
  have kp : keeps p ≤ 28 := by unfold keeps; omega
  refine bind_then (outputs_ok W s7 hM (lk.trans_le kp) bk (by omega)) ?_
  rintro _ d8 ⟨s8, e8, b8⟩
  have e38 := e5.trans (e6.trans (e7.trans e8))
  have e28 := e3.trans e38
  have := Nat.le_mul_of_pos_left (placesIn p 1 s) hc; have := Nat.le_mul_of_pos_left (groupsIn p 1 s) hc
  have v1 : (vec xi).val = xi := vec_val (by omega)
  have v2 : (Batch.Build.vec (dealt.map fun x => Batch.Build.vec x.1)).val = dealt.map fun x => Batch.Build.vec x.1 := vec_val (by simp; omega)
  have v3 : (vec set).val = set := vec_val (by rw [l3]; split <;> omega)
  have v4 : (vec kept).val = kept := vec_val (by omega)
  refine pure_spec ⟨s8.mono (by omega), e1.trans (e2.trans e28), ⟨⟨word_val (by omega), word_val (by omega), word_val (by omega), word_val (by omega)⟩,
    ?_, ?_, ?_, ?_, by simp, by simp⟩, fun w hw => e8.bits (bk w (v4 ▸ hw))⟩
  · simp only [v1]; exact ⟨l1, fun i hi => (e2.trans e28).grows.source (b1 i (l1 ▸ hi) hi).2⟩
  · simp only [v2, List.length_map, List.getElem_map]
    refine ⟨l2.trans len, fun i hi => ?_⟩
    have := b2 i (l2 ▸ hi) hi
    rw [vec_val (by rw [this.1]; omega)]
    exact ⟨this.1, fun w hw => e28.grows.input (by simpa using this.2.1 w hw)⟩
  · simp only [v3]; exact ⟨l3, fun w hw => ⟨e38.grows.knowers _ ▸ e38.grows.wired (b3 w hw).2.1, (e38.grows.op (b3 w hw).1.2.1.1).trans (b3 w hw).2.2⟩⟩
  · simp only [v4]; exact ⟨lk, b8⟩

theorem top_total (W : Words64) {parts : List (List Origin)} {l : Slot} {known places k : ℕ} (hp : Cores p) (hN : Numbered parts)
    (hc : (nats l.counts.val)[1]! = places ∧ 0 < places ∧ places ≤ 1536) (hk : (parts.flatMap (·.drop 1)).length * places = k ∧ k ≤ M)
    (hs : ∀ y ∈ parts.flatMap (·.drop 1), Supplies c p l y) (hd : l.dithers.val.length = 4 * T p ∧ ∀ w ∈ l.dithers.val, Bits k c w)
    (hl : known ≤ latest c.P) (hM : 10000 ≤ M) (h : St M c n) (hn : n + 730 * M < 2 ^ 31) :
    top p parts known l c ⦃ x c' => St M c' (n + 730 * M) ∧ ExtJ (· ∈ nats x.j.val) c c' ∧ x = { l with j := x.j, w := x.w } ∧
      (x.j.val.length = p.middle.val ∧
        ∀ u ∈ x.j.val, IsShown c'.P u.val .Bit k ∧ (shown c'.P u.val).given = true ∧ (shown c'.P u.val).ready.val = known) ∧
      x.w.val.length = 4 ∧ ∀ w ∈ x.w.val, Bits k c' w ⦄ := by
  have hT : 2 ≤ T p ∧ T p ≤ 9 := by have := hp.f_le; unfold T; omega
  have dg := hp.digits
  have kn := hl.trans (h.latest_le hM (by omega))
  have kp : keeps p ≤ 28 ∧ keeps p = 4 + p.middle.val + p.middle.val / 2 := by unfold keeps; omega
  unfold top
  refine bind_item (by omega) fun x hx => ?_
  refine bind_same (count_ok W h (hd.2 x hx).2.1) fun _ e => ?_
  rw [e]
  refine bind_then (times_ok _ _ (fun (u : Public) c => IsShown c.P u.val .Bit k ∧ (shown c.P u.val).given = true ∧
    (shown c.P u.val).ready.val = known) (24 * M) 16 (384 * M) h (by omega) (by omega) (by omega)
    (fun _ _ _ e a => ⟨e.grows.isShown a.1, (e.grows.shown _ a.1.1).2 ▸ a.2⟩) fun d m _ a b =>
      weaken (given_public_ok W a (by omega)) fun _ _ u => ⟨u.1.mono (by omega), u.2⟩) fun j c2 ⟨h2, e2, l2, r2⟩ => ?_
  refine bind_then ((countedSt M).mapM' _ _ (fun _ w c => Bits k c w) (2 * M + 1) 28 (57 * M) h2 (by simp; omega) (by omega) (by omega)
    (fun _ _ _ _ e a => e.bits a) fun i hi d q e a b => ofParts_total W a hN hc hk (fun y hy => ExtJ.supplies (e2.trans e) (hs y hy))
      (List.mem_range.1 hi) b) fun core c3 ⟨h3, e3, l3, _, r3⟩ => ?_
  have cb : ∀ w ∈ core, Bits k c3 w := fun w hw => (r3 w hw).choose_spec.2
  simp only [List.length_range] at l3
  have yl : ((core.drop 4).take p.middle.val).length = p.middle.val := by simp; omega
  have : 4 * p.middle.val * (M + 8 + 2) ≤ 4 * 16 * (M + 8 + 2) := Nat.mul_le_mul_right _ (by omega)
  refine bind_then (carry_total (steadyJ W (· ∈ nats j) hk.2) _ _ j h3 (by rw [yl]; omega) (List.ne_nil_of_length_pos (by omega)) (by rw [yl]; simp; omega)
    (by omega) (fun w hw => cb w ((List.mem_append.1 hw).elim (fun a => List.mem_of_mem_drop (List.mem_of_mem_take a)) List.mem_of_mem_drop))
    fun u hu => ⟨ExtJ.pubs e3 ⟨(r2 u hu).1, (r2 u hu).2.2.trans_le (hl.trans e2.grows.latest)⟩, List.mem_map_of_mem hu⟩) fun carry c4 ⟨h4, e4, r4⟩ => ?_
  rw [yl] at h4
  have e := (e2.trans e3).any.trans e4
  refine bind_then (range_ok 4 0 _ (fun _ (x : List Wire) c => x.length ≤ 11 ∧ x ≠ [] ∧ ∀ w ∈ x, Bits k c w) h4 (by omega)
    (fun _ _ _ _ e a => ⟨a.1, a.2.1, fun w hw => e.bits (a.2.2 w hw)⟩) fun i hi d q ed a _ => ?_) fun columns c5 ⟨h5, e5, l5, r5⟩ => ?_
  · refine bind_item (by omega) fun y hy => ?_
    refine bind_then (range_ok (T p) 0 _ (fun _ w c => Bits k c w) a (by omega) (fun _ _ _ _ e a => e.bits a)
      fun t ht d2 q1 e1 h6 _ => weaken (item_mem d2 (by omega)) fun w d3 a => ⟨a.2 ▸ h6, a.2 ▸ .refl _,
        a.2 ▸ (e.trans (ed.trans e1).any).bits (hd.2 w a.1)⟩) fun us d2 ⟨h6, e6, l6, r6⟩ => ?_
    refine pure_spec ⟨h6.mono (by omega), e6, by simp; split <;> simp <;> omega, by simp, fun w hw => ?_⟩
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | hw | hw
    · exact (e4.trans (ed.trans e6).any).bits (cb _ hy)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw; exact r6 i hi
    · split at hw <;> simp at hw; exact hw ▸ (ed.trans e6).bits r4
  have all : ∀ x ∈ columns, x.length ≤ 11 ∧ x ≠ [] ∧ ∀ w ∈ x, Bits k c5 w := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact r5 i hi
  have : 5 * weight columns * (M + 8 + 1) ≤ 5 * 44 * (M + 8 + 1) := by
    have := weight_le columns 11 fun x hx => (all x hx).1
    exact Nat.mul_le_mul_right _ (by omega)
  refine bind_then (add_total (steady W hk.2) columns h5 (by omega) (by omega) fun x hx => (all x hx).2) fun w c6 ⟨h6, e6, l6, r6⟩ => ?_
  have v1 := vec_val (l := j) (by omega)
  have v2 := vec_val (l := w) (by omega)
  have g := (e3.any.trans (e4.trans (e5.trans e6).any)).grows
  refine pure_spec ⟨h6.mono (by omega), by simpa only [v1] using e.trans (e5.trans e6).any, rfl, ?_, ?_⟩
  · simp only [v1]; exact ⟨l2, fun u hu => ⟨g.isShown (r2 u hu).1, (g.shown _ (r2 u hu).1.1).2 ▸ (r2 u hu).2⟩⟩
  · simp only [v2]; exact ⟨by omega, r6⟩

end Refine.NunatakCores.Proof
