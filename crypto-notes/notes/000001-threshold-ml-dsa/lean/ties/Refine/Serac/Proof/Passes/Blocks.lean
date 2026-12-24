import Refine.NunatakCores.Proof.Layout.Passes.Ends
import Refine.NunatakCores.Proof.Layout.Passes.Upper
import Refine.Serac.Proof.Passes.Depth
/-! # New blocks and the top are not refused, on all profiles with chains -/
noncomputable section
namespace Refine.Serac.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Wire Public)
open Refine.SeedEngine.Batch (IsWire IsShown shown)
open Refine.SeedEngine.Batch.Build (word vec word_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Slot)
open Refine.NunatakCores Refine.NunatakCores.Build Refine.NunatakCores.Proof.Pass
open Refine.NunatakCores.Proof (bind_then bind_item bind_same weaken pure_spec wide_chain sized runs_length spread_length idle
  items_mem add_graded carry_half weight_le item_mem then_spec forall₂_out)
variable [Sl] {p : Profile} {r : Roles} {M n j : ℕ} {B : ℕ → ℕ} {c : circuit.Builder} (W : Words64) (h : St ⟨p, r, j, B⟩ M c n) (hM : 10000 ≤ M)
include W h hM

theorem fresh_passes {count s : ℕ} (hs : s < p.slots.val) (tc : 94 ≤ Sl.cap) (hc : 0 < count ∧ count ≤ 384) (g0 : 0 < groupsIn p 1 s ∧ groupsIn p 1 s ≤ placesIn p 1 s)
    (h1 : count * placesIn p 1 s ≤ M) (hn : n + 7000 * M < 2 ^ 31) :
    fresh p r count 1 s c ⦃ x c' => St ⟨p, r, j, fun i => B i + M⟩ M c' (n + 7000 * M) ∧ Ext c c' ∧ x.kept.val.length = keeps p ∧
      ∀ w ∈ x.kept.val, BitsAt 94 (count * placesIn p 1 s) c' w ⦄ := by
  have hp : Cores p := h.2.row.1
  have hr : Deals p r := h.2.deals
  obtain ⟨f1, f2, f3, f4⟩ := wide_chain hp
  have := hp.lines_le; have := hp.f_le; have dg := hp.digits; have := hp.n_le
  have hb : below p 1 = p.block_digits.val := rfl
  have sum : ((runs p (size p 1) s).map (·.2)).sum = placesIn p 1 s := by rw [placesIn, ← hp.spread_runs (sized p 1) hs, spread_length]
  have h2 := (Nat.mul_le_mul_left count g0.2).trans h1
  have k0 := Nat.mul_pos hc.1 g0.1
  have k1 := Nat.mul_pos hc.1 (g0.1.trans_le g0.2)
  set k := count * groupsIn p 1 s with ek
  unfold fresh
  dsimp only
  letI : Dp := ⟨1, le_rfl⟩
  refine bind_then ((countedSt _ M).mapM' _ _ (fun _ w d => Live d w ∧ IsWire d.P w.val .Residue k) (2 * M + 3) 20 (41 * M) h
    (by simp; omega) (by omega) (by omega) (fun _ _ _ _ e x => ⟨e.live x.1, e.grows.isWire x.2⟩) fun i hi d m e hd hm => ?_) ?_
  · refine weaken (source_ok W hd (by omega) (.inr rfl) ?_ k0 (hd.family s (List.mem_range.1 hi))) fun _ _ ⟨a, b, x, y⟩ => ⟨a.mono (by omega), b, x, y.1.1⟩
    have := NunatakCores.Proof.Deals.dealer_lt hr hp s i
    unfold family; split
    · show (word _).val < 32
      rw [word_val (by omega)]; omega
    · show (word32 _).val < _
      rw [hd.2.terms.2.1]; exact NunatakCores.Proof.Deals.within_lt hr hp s i
  rintro xi d1 ⟨s1, e1, l1, -, b1⟩
  simp only [List.length_range] at l1
  have len : (xi.take (dealers p)).zipIdx.length = dealers p := by simp; omega
  have lt : ∀ x ∈ (xi.take (dealers p)).zipIdx, x.2 < dealers p := fun x hx => by
    have := List.snd_lt_of_mem_zipIdx hx; simp at this; omega
  have z : (xi.take (dealers p)).zipIdx.length * (61 * M) ≤ 20 * (61 * M) := Nat.mul_le_mul_right _ (by omega)
  refine bind_then (owners_ok _ (fun x => dealer p r s x.2) (61 * M) k j _ (fun _ (y : List Wire × List Wire) d =>
    y.2.length = below p 1 + (3 + 1) ∧ ∀ w ∈ y.2, Bits k d w) s1 (by omega) ?_ (fun _ => le_rfl)
    (fun _ _ _ _ e x => ⟨x.1, fun w hw => e.bits (x.2 w hw)⟩) fun x hx d m i B' hi e hd hm => ?_) ?_
  · refine List.Nodup.map_on (fun a ha b hb e => ?_) (List.Nodup.of_map (·.2) (by simpa using List.nodup_range'))
    have := h.2.dealer_inj s (lt a ha) (lt b hb) e
    have u := List.mem_zipIdx_iff_getElem?.1 ha; have v := List.mem_zipIdx_iff_getElem?.1 hb
    rw [this, v] at u; exact Prod.ext (Option.some.inj u).symm this
  · have := NunatakCores.Proof.Deals.dealer_lt hr hp s x.2
    obtain ⟨_, -, a, b⟩ := b1 _ (List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx hx))
    obtain rfl : i = j := hi.elim id id
    exact weaken (dealt_ok W hd hM h2 k0 (h.2.dealer_prep s (lt x hx)) (by omega) (.inr rfl) (by omega) (e.live a) (e.grows.isWire b) hm)
      fun _ _ u => ⟨u.1, u.2.1, u.2.2.2.2⟩
  rintro dealt d2 ⟨s2, e2, b2⟩
  have l2 := b2.length_eq.symm
  replace b2 := forall₂_out (Q := fun y : List Wire × List Wire => y.2.length = below p 1 + (3 + 1) ∧ ∀ w ∈ y.2, Bits k d2 w) b2 fun _ _ a => a
  replace s2 := (s2.more le_rfl (B := fun i => B i + M) fun _ => Nat.add_le_add_left h2 _).mono (m := n + 1261 * M) (by omega)
  refine bind_then (P := fun set d3 => St ⟨p, r, j, fun i => B i + M⟩ M d3 (n + 1286 * M) ∧ Ext d2 d3 ∧
    set.length = (if lines p = 1 then below p 1 + (3 + 1) else 0) ∧ ∀ w ∈ set, Bits k d3 w) ?_ ?_
  · split
    · exact weaken (times_ok _ _ (fun w d => Bits k d w) (M + 1) 24 (25 * M) s2 (by omega) (by omega) (by omega) (fun _ _ _ e x => e.bits x)
        fun d m e hd hm => weaken (of_set_ok W hd (by omega) (by rw [hd.2.terms.2.1]; exact NunatakCores.Proof.Deals.within_lt hr hp ..) k0 (hd.one s ‹_›))
          fun _ _ ⟨a, b, x, _⟩ => ⟨a.mono (by omega), b, x⟩) fun _ _ u => ⟨u.1.mono (by omega), u.2⟩
    · exact .ret ⟨s2.mono (by omega), .refl _, rfl, by simp⟩
  rintro set d3 ⟨s3, e3, l3, b3⟩
  simp only [Nat.one_ne_zero, if_false, List.range_zero, List.length_nil, List.map_nil]
  refine bind_then (idle _ _ _ d3) ?_
  rintro u _ rfl
  have w2 : (NunatakCores.weight (chain p).inner + NunatakCores.weight (chain p).lines) * (below p 1 + (3 + 1)) ≤ 40 * 23 := Nat.mul_le_mul f2 (by omega)
  have w1 : (((List.range (lines p)).map fun _ => ([] : List (List Wire))).map NunatakCores.weight).sum = 0 := by simp [NunatakCores.weight]
  have w3 : 6 * ((NunatakCores.weight (chain p).inner + NunatakCores.weight (chain p).lines) * (below p 1 + (3 + 1)) + 0) * (M + 8 + 1) ≤
      5520 * (M + 8 + 1) := Nat.mul_le_mul_right _ (by omega)
  have lw : (dealt.map (·.2) ++ if lines p = 1 then [set] else []).length = (chain p).D := by
    rw [List.length_append, List.length_map, l2, len, f4]; split <;> rfl
  refine bind_then (lines_levelled (steady W h2 k0) (t := 1) (chain p) _ _ (below p 1 + (3 + 1)) s3 (by rw [w1]; omega) (by omega) (lw ▸ f1)
    (levelled hp) lw (by omega)
    (List.ne_nil_of_length_pos (by omega)) (fun l hl => ?_) (by simp [lines]) (by simp)) ?_
  · rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
      exact ⟨(b2 x hx).1, fun w hw => e3.bits ((b2 x hx).2 w hw)⟩
    · split at hl
      · obtain rfl := List.mem_singleton.1 hl
        exact ⟨by rw [l3, if_pos ‹_›], b3⟩
      · simp at hl
  rintro sums d5 ⟨s5, e5, l5, b5⟩
  rw [w1] at s5
  letI : Dp := ⟨93, by omega⟩
  refine bind_then ((countedSt _ M).mapM' _ _ (fun _ w e => Bits (count * placesIn p 1 s) e w) (2 * M) 24 (48 * M) s5 (by simp; omega) (by omega) (by omega)
    (fun _ _ _ _ e x => e.bits x) fun i hi e m x he hm => ?_) ?_
  · have : i < below p 1 + (3 + 1) := by simp at hi; omega
    refine bind_then (items_mem e fun l hl => (b5 l hl).1 ▸ this) ?_
    rintro out _ ⟨rfl, a, b⟩
    refine weaken (byPlace_ok W he hM (m := k) hc (by rw [a, l5, runs_length]; rfl) (by rw [runs_length]; omega) (by rw [sum]) h1 h2 (fun w hw => ?_)
      k1 rfl (first_run h.2 1 hs) hm) fun _ _ y => ⟨y.1, y.2.1, y.2.2.1⟩
    obtain ⟨l, u, v⟩ := b w hw
    exact x.bits (((b5 l u).2 w v).up (by show _ ≤ 93; omega))
  rintro digits d6 ⟨s6, e6, l6, -, b6'⟩
  have b6 : ∀ w ∈ digits, Bits (count * placesIn p 1 s) d6 w := fun w hw => (b6' w hw).choose_spec.2
  simp only [List.length_range'] at l6
  refine bind_then (pairs_ok W s6 hM h1 k1 (by show 93 < _; omega) (by omega) (by omega) b6 (by omega)) ?_
  rintro pairs d7 ⟨s7, e7, l7, b7⟩
  rw [pure_bind]
  set kept := digits.drop p.middle.val ++ digits.take p.middle.val ++ pairs with hkept
  have lk : kept.length = keeps p := by simp [hkept, keeps, l6, l7]; omega
  have bk : ∀ w ∈ kept, BitsAt 94 (count * placesIn p 1 s) d7 w := fun w hw => by
    simp only [hkept, List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    exacts [(e7.bits (b6 w (List.mem_of_mem_drop hw))).up (Nat.le_succ 93), (e7.bits (b6 w (List.mem_of_mem_take hw))).up (Nat.le_succ 93), b7 w hw]
  have kp : keeps p ≤ 28 := by unfold keeps; omega
  refine bind_then (letI : Dp := ⟨94, by omega⟩; outputs_ok W s7 hM (lk.trans_le kp) bk (by omega)) ?_
  rintro _ d8 ⟨s8, e8, -⟩
  have v4 : (vec kept).val = kept := NunatakCores.Proof.vec_val (by omega)
  exact pure_spec ⟨s8.mono (by omega), e1.trans (e2.trans (e3.trans (e5.trans (e6.trans (e7.trans e8))))), (congrArg _ v4).trans lk, fun w hw => e8.bits (bk w (v4 ▸ hw))⟩

/-- The slot holds the part that an origin names. -/
def Fills (c : circuit.Builder) (p : Profile) (l : Slot) (places : ℕ) : Origin → Prop
  | .New x => ∃ z ∈ l.blocks, keeps p ≤ z.kept.val.length ∧ ∃ m, x.val < m ∧ ∀ w ∈ z.kept.val, BitsAt 94 (m * places) c w
  | .Carried x _ => keeps p ≤ ((lists l.carried.val)[1]!).length ∧ ∃ m, x.val < m ∧ ∀ w ∈ (lists l.carried.val)[1]!, BitsAt 94 (m * places) c w
omit W h hM in
theorem Fills.later {J c' l places y} (e : ExtJ J c c') (h : Fills c p l places y) : Fills c' p l places y := by
  cases y with
  | New x => obtain ⟨z, a, b, m, d, f⟩ := h; exact ⟨z, a, b, m, d, fun w hw => e.bits (f w hw)⟩
  | Carried x _ => obtain ⟨b, m, d, f⟩ := h; exact ⟨b, m, d, fun w hw => e.bits (f w hw)⟩
variable {parts : List (List Origin)} {l : Slot} {places k : ℕ} (hN : Numbered parts)
  (hc : (nats l.counts.val)[1]! = places ∧ 0 < places ∧ places ≤ 1536) (hk : (parts.flatMap (·.drop 1)).length * places = k ∧ k ≤ M) (k0 : 0 < k)
  (hs : ∀ y ∈ parts.flatMap (·.drop 1), Fills c p l places y)
include hN hc hk k0 hs
omit hM in
theorem ofParts_passes {i : ℕ} (hi : i < keeps p) (hn : n + (2 * M + 1) < 2 ^ 31) :
    ofParts parts l 1 i c ⦃ w c' => St ⟨p, r, j, B⟩ M c' (n + (2 * M + 1)) ∧ Ext c c' ∧ BitsAt 94 k c' w ⦄ := by
  letI : Dp := ⟨94, by omega⟩
  have lb : (parts.flatMap (·.drop 1)).length ≤ M := (Nat.le_mul_of_pos_right _ hc.2.1).trans (hk.1 ▸ hk.2)
  unfold ofParts
  simp only [hc.1, Nat.one_ne_zero, if_false]
  refine then_spec (list_ok _ 0 _ (fun _ (x : Wire × ℕ × ℕ) c => (∃ m, Bits m c x.1 ∧ x.2.1 + x.2.2 ≤ m) ∧ x.2.1 < 2 ^ 32 ∧ x.2.2 = places)
    h (by omega) (fun _ _ _ _ e ⟨⟨m, u, v⟩, w⟩ => ⟨⟨m, e.bits u, v⟩, w⟩) fun y hy d m e h1 _ => ?_) fun out d ⟨h1, e1, l1, r1⟩ => ?_
  · have sup := Fills.later e (hs y hy)
    have num : numberOf y * places < 2 ^ 32 := by
      obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
      have := Nat.mul_le_mul ((hN.2 a ha).2.2 y (List.mem_of_mem_drop hy)).le hc.2.2
      omega
    have le : ∀ {x m : ℕ}, x < m → x * places + places ≤ m * places := fun h => Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ h
    cases y with
    | New x =>
      obtain ⟨z, hz, a, m, lt, b⟩ := sup
      simp only [Option.mem_def.1 hz, Option.elim]
      exact bind_item (by omega) fun w hw => pure_spec ⟨h1, .refl _, ⟨_, b w hw, le lt⟩, num, rfl⟩
    | Carried x y =>
      obtain ⟨a, m, lt, b⟩ := sup
      exact bind_item (hi.trans_le a) fun w hw => pure_spec ⟨h1, .refl _, ⟨_, b w hw, le lt⟩, num, rfl⟩
  have all : ∀ x ∈ out, (∃ m, Bits m d x.1 ∧ x.2.1 + x.2.2 ≤ m) ∧ x.2.1 < 2 ^ 32 ∧ x.2.2 = places := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact r1 j (l1 ▸ hj) hj
  have sum : (out.map (·.2.2)).sum = k := by
    rw [List.sum_eq_card_nsmul _ places (by simpa using fun a b c h => (all _ h).2.2), ← hk.1]; simp [l1]
  exact weaken (concat_ok W h1 sum (by omega) (fun x hx => ⟨(all x hx).1.imp fun _ a => a.1, (all x hx).2.1⟩) k0
    fun x hx => let ⟨_, a, b⟩ := (all x hx).1; a.2.1.2.2 ▸ b) fun _ _ u => ⟨u.1.mono (by omega), e1.trans u.2.1, u.2.2.1⟩
theorem top_passes {known : ℕ} (hd : l.dithers.val.length = 4 * T p ∧ ∀ w ∈ l.dithers.val, BitsAt 94 k c w) (hl : known ≤ latest c.P) (kt : known ≤ 94) (tc : 106 ≤ Sl.cap)
    (hn : n + 730 * M < 2 ^ 31) : top p parts known l c ⦃ x c' => St ⟨p, r, j, B⟩ M c' (n + 730 * M) ∧ ExtJ (fun _ => True) c c' ∧
      c'.P.lines.val ≠ [] ∧ x.w.val.length = 4 ∧ ∀ w ∈ x.w.val, BitsAt 106 k c' w ⦄ := by
  letI : Dp := ⟨94, by omega⟩
  have hp : Cores p := h.2.row.1
  have hT : 2 ≤ T p ∧ T p ≤ 9 := by have := hp.f_le; unfold T; omega
  have dg := hp.digits
  have kn := hl.trans (h.latest_le hM (by omega))
  have kp : keeps p ≤ 28 ∧ keeps p = 4 + p.middle.val + p.middle.val / 2 := by unfold keeps; omega
  unfold top
  refine bind_item (by omega) fun x hx => ?_
  refine bind_same (count_ok W h (hd.2 x hx).2.1) fun _ e => ?_
  rw [e]
  refine bind_then (times_ok _ _ (fun (u : Public) c => IsShown c.P u.val .Bit k ∧ (shown c.P u.val).ready.val = known) (24 * M) 16 (384 * M) h
    (by omega) (by omega) (by omega) (fun _ _ _ e a => ⟨e.grows.isShown a.1, (e.grows.shown _ a.1.1).2 ▸ a.2⟩) fun d m _ a b =>
      weaken (given_public_ok W a (by omega) (by omega)) fun _ _ u => ⟨u.1.mono (by omega), u.2.1, u.2.2.1, u.2.2.2.2⟩) fun js c2 ⟨h2, e2, l2, r2⟩ => ?_
  refine bind_then ((countedSt _ M).mapM' _ _ (fun _ w c => Bits k c w) (2 * M + 1) 28 (57 * M) h2 (by simp; omega) (by omega) (by omega)
    (fun _ _ _ _ e a => e.bits a) fun i hi d q e a b => ofParts_passes W a hN hc hk k0 (fun y hy => (hs y hy).later (e2.trans e))
      (List.mem_range.1 hi) b) fun core c3 ⟨h3, e3, l3, _, r3⟩ => ?_
  have cb : ∀ w ∈ core, Bits k c3 w := fun w hw => (r3 w hw).choose_spec.2
  simp only [List.length_range] at l3
  have yl : ((core.drop 4).take p.middle.val).length = p.middle.val := by simp; omega
  have : 4 * p.middle.val * (M + 8 + 2) ≤ 4 * 16 * (M + 8 + 2) := Nat.mul_le_mul_right _ (by omega)
  refine bind_then (carry_half (gradedJ W (fun _ => True) hk.2 k0) (fun d => d.P.lines.val ≠ []) (fun t a b x y z =>
      weaken (keep_ok W hk.2 k0 t a (by simpa using b) (by simp) (by simpa using ⟨x, y⟩) (by simpa using z)) fun _ _ u => u.2.2.2)
    _ _ js h3 (by rw [yl]; omega) (by omega) (t := 94) (by rw [yl]; omega) (by rw [yl]; simp; omega) (by omega)
    (fun w hw => cb w ((List.mem_append.1 hw).elim (fun a => List.mem_of_mem_drop (List.mem_of_mem_take a)) List.mem_of_mem_drop))
    fun u hu => ⟨⟨NunatakCores.Proof.ExtJ.pubs e3 ⟨(r2 u hu).1, (r2 u hu).2.trans_le (hl.trans e2.grows.latest)⟩,
      by rw [(e3.grows.shown _ (r2 u hu).1.1).2, (r2 u hu).2]; exact kt⟩, trivial⟩) fun carry c4 ⟨h4, e4, r4, q4⟩ => ?_
  rw [yl] at h4 r4
  replace r4 := r4.up (u := 102) (by omega)
  have e := (e2.trans e3).any.trans e4
  refine bind_then (range_ok 4 0 _ (fun _ (x : List Wire) c => x.length ≤ 11 ∧ x ≠ [] ∧ ∀ w ∈ x, BitsAt 102 k c w) h4 (by omega)
    (fun _ _ _ _ e a => ⟨a.1, a.2.1, fun w hw => e.bits (a.2.2 w hw)⟩) fun i hi d q ed a _ => ?_) fun columns c5 ⟨h5, e5, l5, r5⟩ => ?_
  · refine bind_item (by omega) fun y hy => ?_
    refine bind_then (range_ok (T p) 0 _ (fun _ w c => Bits k c w) a (by omega) (fun _ _ _ _ e a => e.bits a)
      fun t ht d2 q1 e1 h6 _ => weaken (item_mem d2 (by omega)) fun w d3 a => ⟨a.2 ▸ h6, a.2 ▸ .refl _,
        a.2 ▸ (e.trans (ed.trans e1).any).bits (hd.2 w a.1)⟩) fun us d2 ⟨h6, e6, l6, r6⟩ => ?_
    refine pure_spec ⟨h6.mono (by omega), e6, by simp; split <;> simp <;> omega, by simp, fun w hw => ?_⟩
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | hw | hw
    · exact ((e4.trans (ed.trans e6).any).bits (cb _ hy)).up (by show 94 ≤ _; omega)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw; exact (r6 i hi).up (by show 94 ≤ _; omega)
    · split at hw <;> simp at hw; exact hw ▸ (ed.trans e6).bits r4
  have all : ∀ x ∈ columns, x.length ≤ 11 ∧ x ≠ [] ∧ ∀ w ∈ x, BitsAt 102 k c5 w := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact r5 i hi
  have : 5 * NunatakCores.weight columns * (M + 8 + 1) ≤ 5 * 44 * (M + 8 + 1) := by
    have := weight_le columns 11 fun x hx => (all x hx).1
    exact Nat.mul_le_mul_right _ (by omega)
  refine bind_then (add_graded (steady W hk.2 k0) columns h5 (by omega) (by omega) (by omega) fun x hx => (all x hx).2) fun w c6 ⟨h6, e6, l6, r6⟩ => ?_
  rw [l5] at r6
  have v2 := NunatakCores.Proof.vec_val (l := w) (by omega)
  exact pure_spec ⟨h6.mono (by omega), e.trans (e5.trans e6).any, ExtJ.lined (e5.trans e6) q4, by simp only [v2]; exact ⟨by omega, r6⟩⟩

end Refine.Serac.Proof.Pass
