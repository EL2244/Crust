import Refine.FrazilRobust.Proof.Rebuild.MaskParts
/-! # The masks of a dispute, set by set -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open Refine.Frazil.Sources (window window_read at_spec cast128)
open frazil_robust.rebuild (Masks)
open Refine.Mldsa (read)
variable {σ : Source} {S : U32} {J : List ℕ}

/-- What stays in all turns: the field, the runs of all pairs of signers, and the factors. -/
structure Laid (σ : Source) (S : U32) (J : List ℕ) (x : Masks) : Prop where
  small : IsSmall x.e σ.deg ∧ x.n = σ.keys.terms.n ∧ x.signers = S
  pairs : Pairs (rising S.val) (rising S.val).length 0 x.runs.val x.place.val
  factors : x.factors.val.length = J.length * x.n.val ∧ ∀ i < J.length, ∀ u < x.n.val, Factor σ.deg σ.me J[i]! u x.factors.val[i * x.n.val + u]!
/-- The words hold the pieces of set number a. -/
def Filled (σ : Source) (a : ℕ) (runs : List (Usize × Usize)) (upto : ℕ) (w : List U64) : Prop := w.length = 10 * runs.length ∧ ∀ r (h : r < runs.length),
  ∀ c < 10, (w[10 * r + c]!).val = if 4 ≤ c ∧ r < upto then σ.value P a (4 * (runs[r].1.val + 2) + 2 * (c - 4)) else number (read (σ.tape a) (16 * runs[r].1.val + 8 * c) 8)
/-- The planes and sums of prover i hold f i and g i, and the sums lie under b i times 2^103. -/
def Tally (m n : ℕ) (f : ℕ → K) (g : ℕ → ℕ → Fp) (b : ℕ → ℕ) (x : Masks) : Prop := x.planes.val.length = 8 * n ∧ x.sums.val.length = 6 * n ∧ ∀ i < n,
  planed m (x.planes.val[8 * i + ·]!) = f i ∧ ∀ c < 6, (x.sums.val[6 * i + c]!).val ≤ b i * 2 ^ 103 ∧ ((x.sums.val[6 * i + c]!).val : Fp) = g i c
/-- What set number a adds for the prover j. -/
def overK (σ : Source) (S a j : ℕ) : K := phi (pointE σ.deg) (pointE σ.deg j) (σ.set a) σ.me * ((beyond S (σ.set a) j).map fun l => σ.pieceK (pairBlock j l) a).sum
def overP (σ : Source) (S a j c : ℕ) : Fp := ((beyond S (σ.set a) j).map fun l =>
  (if j < l then 1 else -1) * (σ.value P a (4 * (pairBlock j l + 2) + 2 * c) : Fp)).sum * phi pointP (pointP j) (σ.set a) σ.me
theorem span_spec : rebuild.SPAN ⦃ r => r.val = 2 ^ 14 ⦄ := by
  have hb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hb
  unfold rebuild.SPAN rebuild.MOST
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [Usize.size, Usize.numBits]; simp only [UScalarTy.numBits]; omega)]
  rfl
theorem prod_rising {R : Type} [CommMonoid R] (U : ℕ) (f : ℕ → R) : ((rising U).map f).prod = ∏ u ∈ members U, f u := by
  rw [← rising_toFinset, List.prod_toFinset _ (rising_nodup U)]
theorem named_of {all : List ℕ} {runs place} (h : Pairs all all.length 0 runs place) {j l} (hj : j ∈ all) (hl : l ∈ all) (ne : l ≠ j) : Named runs place j l := by
  obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hj
  obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hl
  rw [← getElem!_pos all x hx, ← getElem!_pos all y hy]
  rcases lt_trichotomy x y with c | rfl | c
  · exact (h.2.2.2 x y c hy (.inl hx)).1
  · exact absurd rfl ne
  · exact (h.2.2.2 y x c hx (.inl hy)).2
theorem add_spec (W : Words64) (hk : Seeded σ.keys) {x : Masks} (L : Laid σ S J x) {a} (F : Filled σ a x.runs.val x.runs.val.length x.words.val) {f g b}
    (T : Tally σ.deg J.length f g b x) (U : U32) (hU : U.val = σ.set a) (hn : U.val < 2 ^ σ.keys.terms.n.val) (inside : Slice Usize)
    (hi : nats inside.val = rising U.val) (i j : Usize) (li : i.val < J.length) (l32 : J.length ≤ 32) (hj : j.val = J[i.val]!) (js : j.val ∈ rising S.val)
    (hb : b i.val ≤ 2 ^ 15) : Masks.add x (U, inside) (i, j) ⦃ y => Laid σ S J y ∧ y.runs = x.runs ∧ y.words = x.words ∧
      Tally σ.deg J.length (fun t => f t + if t = i.val then overK σ S.val a j.val else 0) (fun t c => g t c + if t = i.val then overP σ S.val a j.val c else 0)
        (fun t => b t + if t = i.val then 1 else 0) y ⦄ := by
  have := huge W
  have n31 := hk.valid.2.2.1
  obtain ⟨he, en, es⟩ := L.small
  obtain ⟨t1, t2, t3⟩ := T
  have j32 := (mem_rising.1 js).1
  have m8 := he.1.bounds.2.1
  have up : (i.val + 1) * x.n.val ≤ J.length * x.n.val := Nat.mul_le_mul_right _ li
  have : J.length * x.n.val ≤ 32 * 32 := Nat.mul_le_mul l32 (by rw [en]; omega)
  rw [Nat.succ_mul] at up
  simp only [Masks.add, zeroize.Zeroizing.new, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, es, alloc.vec.Vec.index_mut, bind_assoc_eq, pure]
  refine spec_bind (outside_spec S U j j32) fun o ho => ?_
  step as ⟨c, hc⟩
  refine spec_bind (from_spec x.factors.slice c (by show _ ≤ x.factors.val.length; rw [L.factors.1]; omega)) fun s hs => ?_
  replace hs : s.val = x.factors.val.drop c.val := hs
  refine spec_bind (weights_spec he s inside (a := fun u => (pointE σ.deg σ.me - pointE σ.deg u) * Ring.inverse (pointE σ.deg j.val - pointE σ.deg u))
    (b := fun u => (pointP σ.me - pointP u) * Ring.inverse (pointP j.val - pointP u)) fun u hu => ?_) fun ⟨e, w⟩ ⟨h1, h2⟩ => ?_
  · have lu : u.val < x.n.val := en ▸ rising_lt hn (hi ▸ List.mem_map_of_mem hu)
    rw [hs, List.length_drop, List.getElem!_drop, L.factors.1, hc, hj]
    exact ⟨by omega, L.factors.2 _ li _ lu⟩
  rw [hi, prod_rising, hU] at h1 h2
  have lo : o.val.length ≤ 32 := by
    rw [← nats_length, ho]; exact (List.length_filter_le ..).trans (List.length_erase_le.trans (rising_le _))
  refine spec_bind (add_pieces_spec W x.words.deref x.place.deref j o.deref _ _ j32 (by simpa using lo) (by simpa using L.pairs.1) (a := fun l => σ.pieceK (pairBlock j.val l) a)
    (b := fun l c => σ.value P a (4 * (pairBlock j.val l + 2) + 2 * c)) (fun l hl => ?_) fun c hc => by rw [Array.repeat_val, List.getElem!_replicate _ (by simpa using hc)]; rfl) fun ⟨k, p⟩ ⟨h3, h4⟩ => ?_
  · have m : l.val ∈ beyond S.val U.val j.val := ho ▸ List.mem_map_of_mem (deref_val o ▸ hl)
    obtain ⟨ne, ls⟩ := (rising_nodup _).mem_erase_iff.1 (List.mem_of_mem_filter m)
    obtain ⟨r, r1, r2⟩ := named_of L.pairs js ls ne
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 r1
    simp only [deref_val]
    refine ⟨(mem_rising.1 ls).1, by rw [F.1]; omega, ?_, fun c hc => ⟨?_, Nat.mod_lt _ Large.P_pos⟩⟩
    · rw [Source.pieceK, Sources.kOf_read, ← r2]
      simp only [Sources.whole, F.2 _ lt 0 (by omega), F.2 _ lt 1 (by omega), F.2 _ lt 2 (by omega), F.2 _ lt 3 (by omega)]
      simp
    · rw [add_assoc, F.2 _ lt _ (by omega), if_pos ⟨by omega, lt⟩, r2, Nat.add_sub_cancel_left]
  rw [deref_val, ho, hU] at h3 h4
  simp only [uncurry_apply_pair]
  step as ⟨c1, e1⟩
  step as ⟨c2, e2⟩
  step as ⟨c3, e3⟩
  refine spec_bind (window x.planes.slice c1 c3 8 (by omega) (by show _ ≤ x.planes.val.length; omega)) fun ⟨u, back⟩ ⟨u1, u2, u3⟩ => ?_
  simp only [uncurry_apply_pair, bind_tc_ok]
  refine spec_bind (add_planes_spec u x.e.m (by rw [he.2.1]; omega) u1 e (he.2.1 ▸ h1) k) fun u' ⟨v1, v2⟩ => ?_
  step as ⟨d1, f1⟩
  step as ⟨d2, f2⟩
  step as ⟨d3, f3⟩
  refine spec_bind (window x.sums.slice d1 d3 6 (by omega) (by show _ ≤ x.sums.val.length; omega)) fun ⟨z, back'⟩ ⟨z1, z2, z3⟩ => ?_
  simp only [uncurry_apply_pair, bind_tc_ok]
  refine spec_bind (add_sums_spec z z1 p w h2.1 hb fun c hc => ⟨by rw [z2 c hc, f1]; exact ((t3 _ li).2 c hc).1, (h4 c hc).1⟩) fun z' ⟨y1, y2⟩ => ?_
  obtain ⟨p1, p2⟩ := u3 u' v1
  obtain ⟨q1, q2⟩ := z3 z' y1
  refine (spec_ok _).2 ⟨⟨⟨he, en, rfl⟩, L.pairs, L.factors⟩, rfl, rfl, p1.trans t1, q1.trans t2, fun t ht => ⟨?_, fun c hc => ?_⟩⟩
  · show planed _ ((back u').val[8 * t + ·]!) = _
    beta_reduce
    rw [← (t3 t ht).1]
    split
    · subst t
      rw [he.2.1, h3, SeedEngine.Proof.elK_zero, zero_add] at v2
      refine .trans (sum_congr rfl fun c hc => ?_) (v2.trans (congrArg₂ _ (sum_congr rfl fun c hc => ?_) rfl)) <;> have := mem_range.1 hc <;> beta_reduce
      · rw [p2, if_pos (by omega), show 8 * i.val + c - c1.val = c by omega]
      · rw [u2 c (by omega), e1]; rfl
    · exact (sum_congr rfl fun c hc => by have := mem_range.1 hc; beta_reduce; rw [p2, if_neg (by omega)]; rfl).trans (add_zero _).symm
  · show ((back' z').val[6 * t + c]!).val ≤ _ ∧ (((back' z').val[6 * t + c]!).val : Fp) = _
    beta_reduce
    rw [q2]
    by_cases q : t = i.val
    · subst t
      rw [if_pos (by omega), if_pos rfl, if_pos rfl, show 6 * i.val + c - d1.val = c by omega, (y2 c hc).2, z2 c hc, f1, (h4 c hc).2, h2.2, ← ((t3 _ li).2 c hc).2]
      exact ⟨(y2 c hc).1, rfl⟩
    · rw [if_neg (by omega), if_neg q, if_neg q, add_zero, add_zero]
      exact (t3 t ht).2 c hc

variable [X : Ext]
theorem mend_spec (R : Sound σ.aes) (hk : Seeded σ.keys) {p} (hp : SeedEngine.Opens p σ.keys σ.title) (a block : Usize) (ha : a.val < σ.keys.sets.val.length)
    (hb : block.val < 2 ^ 56) (x : Slice U64) (hl : x.val.length = 6) (hx : ∀ c < 6, (x.val[c]!).val = number (read (σ.tape a.val) (16 * block.val + 8 * c) 8)) :
    rebuild.mend p a block x ⦃ r => r.val.length = 6 ∧ ∀ c < 6, (r.val[c]!).val = σ.value P a.val (4 * block.val + 2 * c) ⦄ := by
  unfold rebuild.mend rebuild.mend_loop
  refine spec_bind Large.room_spec fun ρ hρ => spec_bind (Sources.mend_spec R hk hp a block x ρ ha hb (by omega) (by rw [hρ, Large.room_eq]; norm_num)) fun y hy => ?_
  have ly : y.val.length = 6 := by simpa [hl] using congrArg List.length hy
  refine spec_mono (SeedEngine.Proof.Gr.each_loop _ (fun c (r : U64) => r.val = (y.val[c]!).val % P) _ _ (by simp) ?_ ?_) fun r ⟨l, q, _⟩ =>
    ⟨l.trans ly, fun c hc => ?_⟩
  · intro c it it' z hc en lz same
    have hc : c.val < y.val.length := by simpa using hc
    simp only [rebuild.mend_loop.body, en, bind_tc_ok, uncurry_apply_pair, SeedEngine.Proof.Roots.sget z c (by omega), same, lift]
    refine spec_bind (Large.reduceP_spec _ (by rw [cast128]; exact (y.val[c.val]!).hBounds.trans (by simp))) fun t ht => ?_
    step as ⟨z', hz⟩
    exact ⟨_, by rw [ht, cast128], by rw [hz]⟩
  · intro it it' z en
    simp [rebuild.mend_loop.body, en]
  · rw [q c (by simpa [ly] using hc), ← nats_get, hy, getElem!_pos _ c (by simpa [hl] using hc), List.getElem_mapIdx, ← getElem!_pos _ c (by simpa [hl] using hc),
      nats_get, hx c hc, Source.value, Source.eight, hρ, show 4 * (4 * block.val + 2 * c) = 16 * block.val + 8 * c by omega]
theorem add_set_spec (R : Sound σ.aes) (hk : Seeded σ.keys) {p} (hp : SeedEngine.Opens p σ.keys σ.title) (a : Usize) (ha : a.val < σ.keys.sets.val.length) {x : Masks}
    (provers : Slice Usize) (hJ : nats provers.val = J) (l32 : J.length ≤ 32) (js : ∀ j ∈ J, j ∈ rising S.val) (L : Laid σ S J x)
    (lw : x.words.val.length = 10 * x.runs.val.length) {f g} (T : Tally σ.deg J.length f g (fun _ => a.val % 2 ^ 14 + 1) x) :
    Masks.add_set x p a provers ⦃ y p' => SeedEngine.Opens p' σ.keys σ.title ∧ Laid σ S J y ∧ y.words.val.length = 10 * y.runs.val.length ∧
      Tally σ.deg J.length (fun i => f i + overK σ S.val a.val J[i]!) (fun i c => g i c + overP σ S.val a.val J[i]! c) (fun _ => (a.val + 1) % 2 ^ 14 + 1) y ⦄ := by
  have W := R.words
  have := huge W
  have H := (Sources.hands W _ _ R.cipher _ hk).2
  obtain ⟨-, r1, r2, -⟩ := L.pairs
  have := rising_le S.val
  have lJ : provers.val.length = J.length := by simp [← hJ]
  have := hk.seeds.2
  let wants := x.runs.val.map fun r => (⟨r.1, 0#usize, 0#u32⟩ : frazil.sources.Want)
  have er : SeedEngine.runsOf x.runs.val = wants.map fun w => (w.block.val, 5) := by
    rw [List.map_map]; exact List.map_congr_left fun r hr => Prod.ext rfl (r2 r hr).2
  have eb : blocksIn (SeedEngine.runsOf x.runs.val) = 5 * x.runs.val.length := by simp [er, blocksIn, Function.comp_def, wants, mul_comm]
  unfold Masks.add_set
  refine spec_bind (H p _ hp).1 fun s hs => ?_
  rw [SeedEngine.Proof.Roots.sget s a (hs ▸ ha), bind_tc_ok, hs]
  refine spec_bind (rising_spec _) fun inside hi => spec_bind (((H p _ hp).2.2 a ha).1 _ _ (by
    rw [deref_val]
    exact ⟨fun r hr => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr; have := r2 u hu; omega, by omega⟩) (by rw [deref_val]; omega)) fun ⟨p', v⟩ ⟨hp', hv⟩ => ?_
  rw [deref_val, List.drop_of_length_le (by simp; omega), List.append_nil, er] at hv
  have lb := Sources.runs_length (pieceTape σ.aes σ.keys σ.title a.val) 5 wants
  rw [show wants.length = x.runs.val.length by simp [wants]] at lb
  unfold Masks.add_set_loop0 Masks.add_set_loop1 Masks.add_set_loop2
  refine spec_bind (index_loop _ (fun r (w : alloc.vec.Vec U64) => Filled σ a.val x.runs.val r w.val) (fun w => Filled σ a.val x.runs.val x.runs.val.length w.val)
    _ _ _ (by simp) ⟨by rw [← nats_length, hv, SeedEngine.wordsOf, List.length_map, List.length_range, lb]; omega, fun r h c hc => ?_⟩ ?_ ?_) fun w F => ?_
  · rw [if_neg (by simp), ← nats_get, hv, SeedEngine.wordsOf, getElem!_pos _ _ (by simp [lb]; omega), List.getElem_map, List.getElem_range,
      show 8 * (10 * r + c) = 16 * 5 * r + 8 * c by omega]
    have := Sources.runs_part (pieceTape σ.aes σ.keys σ.title a.val) 5 wants [] (i := r) (o := 8 * c) (by simpa [wants] using h) (by omega)
    rw [List.append_nil] at this
    rw [this, getElem!_pos wants r (by simpa [wants] using h)]
    simp [wants, Source.tape]
  · rintro r it it' w hr en ⟨w1, w2⟩
    have hr : r.val < x.runs.val.length := by simpa using hr
    have := r2 _ (List.getElem_mem hr)
    simp only [Masks.add_set_loop0.body, en, bind_tc_ok, uncurry_apply_pair, vix, vat _ r hr, alloc.vec.Vec.index_mut, bind_assoc_eq, pure]
    refine spec_bind (Usize.add_spec (x := x.runs.val[r.val].1) (y := 2#usize) (by scalar_tac)) fun b hb => ?_
    step as ⟨c1, e1⟩
    step as ⟨c2, e2⟩
    step as ⟨c3, e3⟩
    step as ⟨c4, e4⟩
    refine spec_bind (window w.slice c2 c4 6 (by omega) (by show _ ≤ w.val.length; omega)) fun ⟨u, back⟩ ⟨u1, u2, u3⟩ => ?_
    simp only [uncurry_apply_pair, bind_tc_ok]
    have hb : b.val = x.runs.val[r.val].1.val + 2 := by simpa using hb
    refine spec_bind (mend_spec R hk hp' a b ha (by omega) u u1 fun c hc => ?_) fun u' ⟨v1, v2⟩ => ?_
    · rw [u2 c hc, show c2.val + c = 10 * r.val + (4 + c) by omega]
      exact (w2 _ hr _ (by omega)).trans (by rw [if_neg (by omega)]; congr 2; omega)
    obtain ⟨q1, q2⟩ := u3 u' v1
    refine (spec_ok _).2 ⟨_, rfl, q1.trans w1, fun t ht c hc => ?_⟩
    show ((back u').val[10 * t + c]!).val = _
    rw [q2]
    split
    · obtain rfl : t = r.val := by omega
      rw [if_pos (by omega), v2 _ (by omega), hb, show 10 * r.val + c - c2.val = c - 4 by omega]
    · exact (w2 t ht c hc).trans (if_congr (by omega) rfl rfl)
  · rintro it it' w en h
    simp only [Masks.add_set_loop0.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩
  refine spec_bind (index_loop _ (fun i (y : Masks) => Laid σ S J y ∧ y.runs = x.runs ∧ y.words = w ∧ Tally σ.deg J.length
    (fun t => f t + if t < i then overK σ S.val a.val J[t]! else 0) (fun t c => g t c + if t < i then overP σ S.val a.val J[t]! c else 0)
    (fun t => a.val % 2 ^ 14 + 1 + if t < i then 1 else 0) y) (fun y => Laid σ S J y ∧ y.words.val.length = 10 * y.runs.val.length ∧ Tally σ.deg J.length
    (fun t => f t + overK σ S.val a.val J[t]!) (fun t c => g t c + overP σ S.val a.val J[t]! c) (fun _ => a.val % 2 ^ 14 + 2) y) _ _ _ (by simp)
    ⟨⟨L.small, L.pairs, L.factors⟩, rfl, rfl, by simp only [show (0#usize : Usize).val = 0 from rfl, Nat.not_lt_zero, if_false, add_zero]; exact T⟩ ?_ ?_) fun y ⟨L1, lw1, t1, t2, t3⟩ => ?_
  · rintro i it it' y hi' en ⟨L1, e1, e2, T1⟩
    have hi' : i.val < provers.val.length := by simpa using hi'
    have ej : provers.val[i.val].val = J[i.val]! := by rw [← hJ, nats_at hi']
    simp only [Masks.add_set_loop1.body, en, bind_tc_ok, uncurry_apply_pair, sat _ i hi']
    refine spec_bind (add_spec W hk L1 (e1 ▸ e2 ▸ F) T1 _ (nats_get ..).symm ((Sources.sets_facts hk).2 _ ha) _ (by simpa using hi) i _ (lJ ▸ hi') l32 ej
      (js _ (hJ ▸ List.mem_map_of_mem (List.getElem_mem hi'))) (by simp; omega)) fun z ⟨L2, f1, f2, T2⟩ => (spec_ok _).2 ⟨_, rfl, L2, f1.trans e1, f2.trans e2, ?_⟩
    have key {R : Type} [AddMonoid R] (u : R) (v : ℕ → R) (t : ℕ) :
        u + (if t < i.val + 1 then v J[t]! else 0) = u + (if t < i.val then v J[t]! else 0) + if t = i.val then v provers.val[i.val].val else 0 := by
      rcases lt_trichotomy t i.val with q | rfl | q
      · rw [if_pos q, if_pos (by omega), if_neg q.ne, add_zero]
      · rw [if_pos (by omega), if_neg (lt_irrefl _), if_pos rfl, add_zero, ej]
      · rw [if_neg (by omega), if_neg (by omega), if_neg q.ne', add_zero, add_zero]
    simpa only [key _ (overK σ S.val a.val), fun u c => key u (overP σ S.val a.val · c), key _ fun _ => 1] using T2
  · rintro it it' y en ⟨L1, e1, e2, t1, t2, t3⟩
    simp only [Masks.add_set_loop1.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, L1, by rw [e1, e2, F.1], t1, t2, fun t ht => by simpa [lJ, ht] using t3 t ht⟩
  step as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun (n : Usize) => n.val = 2 ^ 14) span_spec fun n hn => ?_
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, hn, hb, bind_tc_ok, beq_iff_eq]
  refine spec_bind (Pₘ := fun (z : Masks × Usize) => z.1 = y ∧ z.2.val = if (a.val + 1) % 2 ^ 14 = 0 then y.sums.val.length else 0) (by split <;> simp) ?_
  rintro ⟨y', c⟩ ⟨e', hc⟩
  obtain rfl : y = y' := e'.symm
  refine spec_bind (set_loop (fun (z : Masks) => z.sums.val) _ (fun j (v : U128) => v.val = (y.sums.val[j]!).val % P)
    (fun z => z = { y with sums := z.sums }) _ c y (by simp) (by rw [hc]; split <;> omega) rfl ?_ ?_) fun z ⟨z1, z2, z3, z4⟩ => ?_
  · intro i it it' z _ hi en lz ez same
    have hi : i.val < z.sums.val.length := by rw [lz]; dsimp only at hc; split at hc <;> omega
    simp only [Masks.add_set_loop2.body, en, bind_tc_ok, uncurry_apply_pair, vix, vmx, vmut _ i hi, SeedEngine.Proof.Roots.vget' _ i hi, same, lift]
    refine spec_bind (Large.reduce_long_spec _) fun r hr => (spec_ok _).2 ⟨_, _, rfl, alloc.vec.Vec.set_val_eq .., by rw [cast128, hr], by rw [ez]⟩
  · intro it it' z en
    simp [Masks.add_set_loop2.body, en]
  rw [z2]
  refine (spec_ok _).2 ⟨hp', ⟨L1.small, L1.pairs, L1.factors⟩, lw1, t1, z1.trans t2, fun i hi => ⟨(t3 i hi).1, fun u hu => ?_⟩⟩
  obtain ⟨s1, s2⟩ := (t3 i hi).2 u hu
  dsimp only at hc s1 s2 ⊢
  split at hc
  · rw [z3 _ (by simp) (by omega), ZMod.natCast_mod]
    exact ⟨(Nat.mod_lt _ Large.P_pos).le.trans (le_mul_of_one_le_of_le (by omega) (by decide)), s2⟩
  · rw [z4 _ (.inr (by omega))]
    exact ⟨s1.trans (Nat.mul_le_mul_right _ (by omega)), s2⟩
end Refine.FrazilRobust.Proof.Parts
