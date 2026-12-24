import Refine.SeedEngine.Proof.Check.Levels
import Refine.SeedEngine.Proof.Check.Fold
import Refine.SeedEngine.Proof.Check.Tested
import Refine.SeedEngine.Proof.Check.Residues
import Refine.SeedEngine.Proof.Check.Bits
import Refine.SeedEngine.Proof.Check.Six
import Refine.SeedEngine.Proof.Check.Short
import Refine.SeedEngine.Proof.Check.LargeBatch
import Refine.SeedEngine.Proof.Ring.Arms
/-! # The check -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Polys.Ring (arm_batch arm_values arm_fold arm_left arm_tested ringChecked_holds weighs_wide ends_wide)
variable {P : Plan} {f : Folds} {s : store.Store} {x : Mem}

theorem ring_of (hP : Regular P) (hf : f ∈ allFolds P) : CheckRing f.ring := hP.folds_whole hf
theorem okK (h : CheckOk P) (hf : f ∈ allFolds P) (e : f.ring = .K) : FoldsOk checkK P f := by simpa [e] using h.2 f hf
theorem okF (h : CheckOk P) (hf : f ∈ allFolds P) (e : f.ring = .F) : FoldsOk checkF P f := by simpa [e] using h.2 f hf
theorem okSix (h : CheckOk P) (hf : f ∈ allFolds P) (e : f.ring = .Six) : FoldsOk checkSix P f ∧ f.further.val = [] := by
  simpa [e] using h.2 f hf
theorem okP (h : CheckOk P) (hf : f ∈ allFolds P) (e : f.ring = .P26) : FoldsOk checkP P f := by simpa [e] using h.2 f hf
theorem okLarge (h : CheckOk P) (hf : f ∈ allFolds P) (e : f.ring = .Large6) :
    FoldsOk checkLarge P f ∧ f.further.val = [] ∧ f.whole.val = [] := by simpa [e] using h.2 f hf
theorem okL (h : CheckOk P) (hf : f ∈ allFolds P) {N : Usize} (e : f.ring = .L N) : WideOk P f N.val := by simpa [e] using h.2 f hf
theorem most_bits (hP : Regular P) (hf : f ∈ allFolds P) {N : Usize} (e : f.ring = .L N) : N.val ≤ 41 := by
  rcases ring_of hP hf with r | r | ⟨n, r, -, h⟩ | r | r | r <;> rw [e] at r <;> cases r
  exact h
theorem blocks_at (l : Usize) (h : l.val < f.blocks.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) f.blocks l ⦃ r => r.val = blocks f l.val ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (cell_spec _ _ h) fun r e => by rw [e, blocks, Residue.nats_get]
theorem values_length {R} [CommRing R] (C : Checks R) (p : Parts R) (b : ℕ) : (p.values C b).length = 2 * b - 2 := by simp [Parts.values]

theorem whole_of (hP : Plain P) (hf : f ∈ allFolds P) : f.by_slot.val = [] ∧ f.alone = false := by
  rcases List.mem_append.1 hf with m | m
  · exact hP.whole.2.2.1 f m
  · obtain ⟨c, hc, m⟩ := List.mem_flatMap.1 m
    exact hP.whole.2.2.2 c hc f m
/-- What the calls need of a ring. -/
structure Good {R} [CommRing R] (C : Checks R) (P : Plan) (f : Folds) : Prop where
  fits : All.Fits C P f
  blocks : All.Blocks C P f
  levels : f.levels.val.length = f.blocks.val.length ∧ (P.run = false → f.weighed = P.weighed) ∧ ∀ l < f.blocks.val.length,
    Handed C P (nats f.levels.val)[l]! .Kept (2 * Check.blocks f l - 2) (if P.run then P.parties.preparers else P.parties.wide) ∧
      (step P (nats f.levels.val)[l]!).round.val = f.weighed.val + 1 + l
structure Fine (P : Plan) (f : Folds) : Prop where
  whole : f.by_slot.val = [] ∧ f.alone = false
  k : f.ring = .K → Good checkK P f
  f' : f.ring = .F → Good checkF P f
  six : f.ring = .Six → Good checkSix P f
  p : f.ring = .P26 → Good checkP P f
  large : f.ring = .Large6 → Good checkLarge P f ∧ FoldsOk checkLarge P f ∧ f.further.val = [] ∧ f.whole.val = []
  l : ∀ {N}, f.ring = .L N → WideOn P f N.val
theorem good_of {R} [CommRing R] {C : Checks R} (hP : Regular P) (rg : Rings C) (h : FoldsOk C P f) (k : f.blocks.val ≠ [] → f.further.val = []) :
    Good C P f := ⟨h.fits' hP rg k, h.counts.blocks, h.levels⟩
theorem good_on {R} [CommRing R] {C : Checks R} (hP : Regular P) (rg : Rings C) (h : FoldsOn P f C) : Good C P f := by
  unfold FoldsOn at h
  split at h
  · next b => exact good_of hP rg h fun c => absurd b c
  obtain ⟨⟨g, h⟩, e, z⟩ := h
  have pl := h.places hP
  have bl := h.counts.blocks
  refine ⟨⟨fun _ => small_mem h, fun _ => whole_mem h, fun i m => ?_, h.size, ⟨⟨pl.lengths.1, pl.lengths.2.1, by simp [e, cap]⟩, pl.last⟩,
    fun _ _ => e, nofun⟩, ⟨bl.bounds, bl.first, bl.split⟩, h.levels⟩
  refine line_fits (n := 1 + f.further.val.length) rg (h.lines i m) ((List.mem_append.1 m).imp (fun k => (small_mem h k).2) fun k => (whole_mem h k).2)
    (fun s es => by have := (z i m).1 s es; omega) (fun a ea => by have := (z i m).2 a ea; omega) fun _ => ?_
  have := hP.terms.2.2.2.2.1
  simp [e]; omega
theorem fine_of (hP : Plain P) (h : CheckOk P) (hf : f ∈ allFolds P) : Fine P f := by
  have one {R} [CommRing R] {C : Checks R} (k : FoldsOk C P f) (b : f.blocks.val ≠ []) : f.further.val = [] := by
    have := h.1 (folds_of k b)
    have := k.further.1
    exact List.eq_nil_of_length_eq_zero (by omega)
  exact ⟨whole_of hP hf, fun r => good_of hP ringsK (okK h hf r) (one (okK h hf r)), fun r => good_of hP ringsF (okF h hf r) (one (okF h hf r)),
    fun r => good_of hP ringsSix (okSix h hf r).1 fun _ => (okSix h hf r).2, fun r => good_of hP ringsP (okP h hf r) (one (okP h hf r)),
    fun r => ⟨good_of hP Big.ringsLarge (okLarge h hf r).1 fun _ => (okLarge h hf r).2.1, okLarge h hf r⟩, fun r => (okL h hf r).on⟩
theorem fine_on (hP : Regular P) (h : OnOk P f) : Fine P f := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨⟨a, b⟩, fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩ <;> simp only [r] at h
  exacts [good_on hP ringsK h, good_on hP ringsF h, good_of hP ringsSix h.1 fun _ => h.2, good_on hP ringsP h,
    ⟨good_of hP Big.ringsLarge h.1 fun _ => h.2.1, h⟩, h]
theorem claim_batch (W : Words64) (hP : Regular P) (h : Fine P f) (hf : f ∈ allFolds P) (hs : Stands P s x) {st t i σ j} (without : U64)
    (ht : RowsThere P f x) (g : Gives st t i) (e : batch P f x t i = some (σ, j)) :
    check.Claim.batch P f s st without ⦃ c st' => Claims P f 0 c σ ∧ Gives st' t j ⦄ := by
  obtain ⟨b0, a0⟩ := h.whole
  rcases ring_of hP hf with r | r | ⟨n, r, -, h41⟩ | r | r | r
  · unfold check.Claim.batch
    simp only [batch, r, Option.map_eq_some_iff, alloc.vec.Vec.is_empty, b0, List.isEmpty_nil, bind_tc_ok, if_true] at e ⊢
    obtain ⟨⟨σ, j⟩, e, ⟨⟩⟩ := e
    refine spec_bind (batch_of W (lawsK W) hP.base (h.k r).fits a0 hs ht g e without) ?_
    rintro ⟨c, st'⟩ hc
    exact (spec_ok _).2 ⟨⟨r, hc.1⟩, hc.2⟩
  · unfold check.Claim.batch
    simp only [batch, r, Option.map_eq_some_iff, alloc.vec.Vec.is_empty, b0, List.isEmpty_nil, bind_tc_ok, if_true] at e ⊢
    obtain ⟨⟨σ, j⟩, e, ⟨⟩⟩ := e
    refine spec_bind (batch_of W (lawsF W) hP.base (h.f' r).fits a0 hs ht g e without) ?_
    rintro ⟨c, st'⟩ hc
    exact (spec_ok _).2 ⟨⟨r, hc.1⟩, hc.2⟩
  · exact arm_batch W r h41 (h.l r) hs without b0 a0 ht g e
  · unfold check.Claim.batch
    simp only [batch, r, Option.map_eq_some_iff, alloc.vec.Vec.is_empty, b0, List.isEmpty_nil, bind_tc_ok, if_true] at e ⊢
    obtain ⟨⟨σ, j⟩, e, ⟨⟩⟩ := e
    refine spec_bind (batch_of W (lawsSix W) hP.base (h.six r).fits a0 hs ht g e without) ?_
    rintro ⟨c, st'⟩ hc
    exact (spec_ok _).2 ⟨⟨r, hc.1⟩, hc.2⟩
  · unfold check.Claim.batch
    simp only [batch, r, Option.map_eq_some_iff, alloc.vec.Vec.is_empty, b0, List.isEmpty_nil, bind_tc_ok, if_true] at e ⊢
    obtain ⟨⟨σ, j⟩, e, ⟨⟩⟩ := e
    refine spec_bind (batch_of W (lawsP W) hP.base (h.p r).fits a0 hs ht g e without) ?_
    rintro ⟨c, st'⟩ hc
    exact (spec_ok _).2 ⟨⟨r, hc.1⟩, hc.2⟩
  · unfold check.Claim.batch
    simp only [batch, r, Option.map_eq_some_iff, alloc.vec.Vec.is_empty, b0, List.isEmpty_nil, bind_tc_ok, if_true] at e ⊢
    obtain ⟨⟨σ, j⟩, e, ⟨⟩⟩ := e
    refine spec_bind (Big.batch_large W (h.large r).2.1 (h.large r).1.fits
      (h.large r).2.2.1 (h.large r).2.2.2 hs ht g e without) ?_
    rintro ⟨c, st'⟩ hc
    exact (spec_ok _).2 ⟨⟨r, hc.1⟩, hc.2⟩

theorem claim_values (W : Words64) (hP : Regular P) (h : Fine P f) (hf : f ∈ allFolds P) (hs : Stands P s x) (l : Usize) {c σ}
    (hl : l.val < f.blocks.val.length) (hc : Claims P f l.val c σ) (hg : GroupsThere P f x l.val) : check.Claim.values c P f s l
      ⦃ d c' => c' = c ∧ IsVec (deg P) 1 f.ring (2 * blocks f l.val - 2) d (values P f x l.val σ) ⦄ := by
  unfold check.Claim.values
  match c, σ, hc with
  | .K c, .k σ, ⟨r, hc⟩ =>
    refine spec_bind (blocks_at l hl) fun b eb => spec_bind (values_of W (lawsK W).toLevelLaws hP.base (h.k r).blocks hs hc hl hg b eb) fun v hv => ?_
    refine spec_bind ((lawsK W).whole.wrap (deg P) 1 v hv.1) fun d hd => (spec_ok _).2 ⟨rfl, ?_⟩
    rwa [hv.length, values_length, hv.2, eb, show checkK.whole = f.ring from r.symm] at hd
  | .F c, .f σ, ⟨r, hc⟩ =>
    refine spec_bind (blocks_at l hl) fun b eb => spec_bind (values_of W (lawsF W).toLevelLaws hP.base (h.f' r).blocks hs hc hl hg b eb) fun v hv => ?_
    refine spec_bind ((lawsF W).whole.wrap (deg P) 1 v hv.1) fun d hd => (spec_ok _).2 ⟨rfl, ?_⟩
    rwa [hv.length, values_length, hv.2, eb, show checkF.whole = f.ring from r.symm] at hd
  | .Six c, .six σ, ⟨r, hc⟩ =>
    refine spec_bind (blocks_at l hl) fun b eb => spec_bind (values_of W (lawsSix W).toLevelLaws hP.base (h.six r).blocks hs hc hl hg b eb) fun v hv => ?_
    refine spec_bind ((lawsSix W).whole.wrap (deg P) 1 v hv.1) fun d hd => (spec_ok _).2 ⟨rfl, ?_⟩
    rwa [hv.length, values_length, hv.2, eb, show checkSix.whole = f.ring from r.symm] at hd
  | .P c, .p26 σ, ⟨r, hc⟩ =>
    refine spec_bind (blocks_at l hl) fun b eb => spec_bind (values_of W (lawsP W).toLevelLaws hP.base (h.p r).blocks hs hc hl hg b eb) fun v hv => ?_
    refine spec_bind ((lawsP W).whole.wrap (deg P) 1 v hv.1) fun d hd => (spec_ok _).2 ⟨rfl, ?_⟩
    rwa [hv.length, values_length, hv.2, eb, show checkP.whole = f.ring from r.symm] at hd
  | .Large c, .large σ, ⟨r, hc⟩ =>
    refine spec_bind (blocks_at l hl) fun b eb => spec_bind (values_of W (Big.levelsLarge W) hP.base (h.large r).1.blocks hs hc hl hg b eb) fun v hv => ?_
    have hd := (spec_ok _).1 ((Big.wholeLarge W).wrap (deg P) 1 v hv.1)
    refine (spec_ok _).2 ⟨rfl, ?_⟩
    rwa [hv.length, values_length, hv.2, eb, show checkLarge.whole = f.ring from r.symm] at hd
  | .Narrow c, .two ⟨n, σ⟩, ⟨⟨N, r, en, k⟩, hc⟩ =>
    obtain rfl : N.val = n := en
    exact spec_bind (blocks_at l hl) fun b eb => spec_bind (arm_values r (most_bits hP hf r) (h.l r) hs (ringChecked_holds W).1 k hl hc hg b eb)
      fun d hd => (spec_ok _).2 ⟨rfl, hd⟩
  | .Wide c, .two ⟨n, σ⟩, ⟨⟨N, r, en, k⟩, hc⟩ =>
    obtain rfl : N.val = n := en
    have := most_bits hP hf r
    exact spec_bind (blocks_at l hl) fun b eb => spec_bind (arm_values r this (h.l r) hs (ringChecked_holds W).2 (by omega) hl hc hg b eb)
      fun d hd => (spec_ok _).2 ⟨rfl, hd⟩

/-- The kept wire of a level. -/
theorem kept_at {R β} [CommRing R] {C : Checks R} (hP : Regular P) (hs : Stands P s x) (l : Usize)
    (hl : l.val < f.blocks.val.length) {U a} {b : ℕ → Prop} (hf : f.levels.val.length = f.blocks.val.length ∧ a ∧ ∀ l < f.blocks.val.length,
      Handed C P (nats f.levels.val)[l]! .Kept (2 * blocks f l - 2) U ∧ b l) {k : Bool → store.Data → Result β} {none' : Result β} {post}
    (h : ∀ d, IsVec (deg P) (deg P) C.whole (2 * blocks f l.val - 2) d (keptAt P x (nats f.levels.val)[l.val]!) →
      k (f.split && l.val == 0) d ⦃ post ⦄) :
    (do let p ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Place) f.levels l
        let st ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Step) P.steps p
        match st.out with
        | none => none'
        | some kept => do
          let wait ← if f.split then ok (decide (l = 0#usize)) else ok false
          let shown ← store.Store.point s kept
          k wait shown) ⦃ post ⦄ := by
  obtain ⟨⟨hp, kind, ring, count, -⟩, -⟩ := hf.2.2 l.val hl
  simp only [alloc.vec.Vec.index_slice_index]
  refine spec_bind (cell_spec _ l (hf.1 ▸ hl)) fun p ep => ?_
  have ep : (nats f.levels.val)[l.val]! = p.val := by rw [ep, Residue.nats_get]
  rw [ep] at hp kind ring count h
  refine spec_bind (step_at p hp) fun st est => ?_
  subst est
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, out, -, -, -, -, m⟩ := hP.steps p.val hp
  rw [kind] at m
  obtain ⟨⟨_, o, _, -, eo, -⟩, -⟩ := m
  obtain ⟨ho, ro, co⟩ := out o eo
  simp only [eo]
  refine spec_bind (Pₘ := fun w => w = (f.split && l.val == 0)) ?_ fun w ew => spec_bind (point_is hs o ho) fun d hd => ?_
  · cases f.split
    · simp
    · simp only [if_true, spec_ok, Bool.true_and]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, UScalar.eq_equiv]; simp
  · rw [ro, co, ring, count] at hd
    subst ew
    exact h d (by rwa [keptAt, eo])

open Classical in
theorem fold_eq {R} [CommRing R] {C : Checks R} (σ : Side R) (l : ℕ) {t i z j} (e : C.draw t 1 i = some ([z], j)) :
    σ.fold C P f x l t i = some (if Meets C.nodes z then none else some ⟨fun now => (σ.main (if (f.split && l == 0) then now else x.points)).next C
      (blocks f l) (f.split && l == 0) (C.values (keptAt P x (nats f.levels.val)[l]!)) z, σ.others⟩, j) := by
  rw [Side.fold, e]; rfl

theorem claim_fold (W : Words64) (hP : Regular P) (h : Fine P f) (hf : f ∈ allFolds P) (hs : Stands P s x) (l : Usize) {c σ}
    (hl : l.val < f.blocks.val.length) (hc : Claims P f l.val c σ) (hg : GroupsThere P f x l.val) {st t i r j} (hk : KeptThere P f x l.val)
    (g : Gives st t i) (e : foldAt P f x l.val t i σ = some (r, j)) : check.Claim.fold c P f s l st ⦃ b c' st' => Gives st' t j ∧ match (generalizing := false) r with
      | some σ' => b = true ∧ Claims P f (l.val + 1) c' σ'
      | none => b = false ∧ c' = c ⦄ := by
  unfold check.Claim.fold
  match c, σ, hc with
  | .K c, .k σ, ⟨q, hc⟩ =>
    refine kept_at hP hs l hl (h.k q).levels fun d hd => ?_
    simp only [q, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind ((lawsK W).whole.of _ _ _ _ _ hd hk) fun v hv => spec_bind (drawK_spec st g) ?_
    rintro ⟨z, st'⟩ ⟨hz, g'⟩
    refine spec_bind (fold_spec W (lawsK W).toLevelLaws hP.base (h.k q).blocks hs hc hl hg _ rfl hv.1 hv.2 ⟨trivial, hz⟩) ?_
    rintro ⟨b, c'⟩ k
    rw [foldAt, fold_eq σ _ (z := kOf (read t i 32)) (j := i + 32) rfl, Option.map_some] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine (spec_ok _).2 ⟨g', ?_⟩
    split at k
    · next m => rw [if_pos m]; exact ⟨k.1, congrArg _ k.2⟩
    · next m => rw [if_neg m]; exact ⟨k.1, q, k.2⟩
  | .F c, .f σ, ⟨q, hc⟩ =>
    refine kept_at hP hs l hl (h.f' q).levels fun d hd => ?_
    simp only [q, bind_tc_ok, uncurry_apply_pair]
    obtain ⟨⟨a, j'⟩, e0⟩ : ∃ a, manyBelowQ t 11 i = some a := by
      refine Option.ne_none_iff_exists'.1 fun n => ?_
      simp [foldAt, Side.fold, checkF, n] at e
    rw [foldAt, fold_eq σ _ (z := fOf (a.take 11)) (j := j') (by simp [checkF, e0]), Option.map_some] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine spec_bind ((lawsF W).whole.of _ _ _ _ _ hd hk) fun v hv => spec_bind (drawF_spec st g e0) ?_
    rintro ⟨z, st'⟩ ⟨hz, g'⟩
    have facts := manyBelowQ_facts e0
    have hz' : Is (fun a : fq.F => Red a.val) elF z (fOf (a.take 11)) :=
      ⟨fun u hu => facts.2.1 _ (hz ▸ List.mem_map_of_mem hu), by rw [elF, hz, List.take_of_length_le facts.1.le]⟩
    refine spec_bind (fold_spec W (lawsF W).toLevelLaws hP.base (h.f' q).blocks hs hc hl hg _ rfl hv.1 hv.2 hz') ?_
    rintro ⟨b, c'⟩ k
    refine (spec_ok _).2 ⟨g', ?_⟩
    split at k
    · next m => rw [if_pos m]; exact ⟨k.1, congrArg _ k.2⟩
    · next m => rw [if_neg m]; exact ⟨k.1, q, k.2⟩
  | .Six c, .six σ, ⟨q, hc⟩ =>
    refine kept_at hP hs l hl (h.six q).levels fun d hd => ?_
    simp only [q, bind_tc_ok, uncurry_apply_pair]
    obtain ⟨⟨a, j'⟩, e0⟩ : ∃ a, manyBelowWide t 6 i = some a := by
      refine Option.ne_none_iff_exists'.1 fun n => ?_
      simp [foldAt, Side.fold, checkSix, n] at e
    rw [foldAt, fold_eq σ _ (z := sixFrom a) (j := j') (by simp [checkSix, e0]), Option.map_some] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine spec_bind ((lawsSix W).whole.of _ _ _ _ _ hd hk) fun v hv => spec_bind (drawSix st g e0) ?_
    rintro ⟨z, st'⟩ ⟨hz, g'⟩
    refine spec_bind (fold_spec W (lawsSix W).toLevelLaws hP.base (h.six q).blocks hs hc hl hg _ rfl hv.1 hv.2 hz) ?_
    rintro ⟨b, c'⟩ k
    refine (spec_ok _).2 ⟨g', ?_⟩
    split at k
    · next m => rw [if_pos m]; exact ⟨k.1, congrArg _ k.2⟩
    · next m => rw [if_neg m]; exact ⟨k.1, q, k.2⟩
  | .P c, .p26 σ, ⟨q, hc⟩ =>
    refine kept_at hP hs l hl (h.p q).levels fun d hd => ?_
    simp only [q, bind_tc_ok, uncurry_apply_pair]
    obtain ⟨⟨a, j'⟩, e0⟩ : ∃ a, manyBelowP t 26 i = some a := by
      refine Option.ne_none_iff_exists'.1 fun n => ?_
      simp [foldAt, Side.fold, checkP, n] at e
    rw [foldAt, fold_eq σ _ (z := pOf (a.take 26)) (j := j') (by simp [checkP, e0, pList]), Option.map_some] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine spec_bind ((lawsP W).whole.of _ _ _ _ _ hd hk) fun v hv => spec_bind (fp.P.draw_spec st g e0) ?_
    rintro ⟨z, st'⟩ ⟨hz, g'⟩
    have facts := manyBelowP_facts e0
    have hz' : Is (fun a : fp.P => RedS a.val) elP z (pOf (a.take 26)) :=
      ⟨fun u hu => facts.2.1 _ (hz ▸ List.mem_map_of_mem hu), by rw [elP, hz, List.take_of_length_le facts.1.le]⟩
    refine spec_bind (fold_spec W (lawsP W).toLevelLaws hP.base (h.p q).blocks hs hc hl hg _ rfl hv.1 hv.2 hz') ?_
    rintro ⟨b, c'⟩ k
    refine (spec_ok _).2 ⟨g', ?_⟩
    split at k
    · next m => rw [if_pos m]; exact ⟨k.1, congrArg _ k.2⟩
    · next m => rw [if_neg m]; exact ⟨k.1, q, k.2⟩
  | .Large c, .large σ, ⟨q, hc⟩ =>
    refine kept_at hP hs l hl (h.large q).1.levels fun d hd => ?_
    simp only [q, bind_tc_ok, uncurry_apply_pair]
    obtain ⟨⟨a, j'⟩, e0⟩ : ∃ a, Large.manyBelowP t 6 i = some a := by
      refine Option.ne_none_iff_exists'.1 fun n => ?_
      simp [foldAt, Side.fold, checkLarge, n] at e
    rw [foldAt, fold_eq σ _ (z := Large.sixFrom a) (j := j') (by simp [checkLarge, e0]), Option.map_some] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine spec_bind ((Big.wholeLarge W).of _ _ _ _ _ hd hk) fun v hv => spec_bind (Large.drawSix st g e0) ?_
    rintro ⟨z, st'⟩ ⟨hz, g'⟩
    refine spec_bind (fold_spec W (Big.levelsLarge W) hP.base (h.large q).1.blocks hs hc hl hg _ rfl hv.1 hv.2 hz) ?_
    rintro ⟨b, c'⟩ k
    refine (spec_ok _).2 ⟨g', ?_⟩
    split at k
    · next m => rw [if_pos m]; exact ⟨k.1, congrArg _ k.2⟩
    · next m => rw [if_neg m]; exact ⟨k.1, q, k.2⟩
  | .Narrow c, .two ⟨n, σ⟩, ⟨⟨N, q, en, k⟩, hc⟩ =>
    obtain rfl : N.val = n := en
    refine kept_at hP hs l hl (h.l q).levels fun d hd => ?_
    simp only [q, bind_tc_ok, uncurry_apply_pair]
    refine arm_fold W (most_bits hP hf q) (h.l q) hs (ringChecked_holds W).1 k hl hc hg hk g e hd ?_
    rintro b c' st' g' (⟨rfl, rfl, rfl⟩ | ⟨σ', rfl, rfl, hc'⟩)
    · exact (spec_ok _).2 ⟨g', rfl, rfl⟩
    · exact (spec_ok _).2 ⟨g', rfl, ⟨N, q, rfl, k⟩, hc'⟩
  | .Wide c, .two ⟨n, σ⟩, ⟨⟨N, q, en, k⟩, hc⟩ =>
    obtain rfl : N.val = n := en
    have := most_bits hP hf q
    refine kept_at hP hs l hl (h.l q).levels fun d hd => ?_
    simp only [q, bind_tc_ok, uncurry_apply_pair]
    refine arm_fold W this (h.l q) hs (ringChecked_holds W).2 (by omega) hl hc hg hk g e hd ?_
    rintro b c' st' g' (⟨rfl, rfl, rfl⟩ | ⟨σ', rfl, rfl, hc'⟩)
    · exact (spec_ok _).2 ⟨g', rfl, rfl⟩
    · exact (spec_ok _).2 ⟨g', rfl, ⟨N, q, rfl, k⟩, hc'⟩

theorem claim_left (W : Words64) (hP : Regular P) (hs : Stands P s x) (h : Fine P f) (hf : f ∈ allFolds P) {c σ} (hc : Claims P f f.blocks.val.length c σ)
    (h0 : f.blocks.val ≠ []) : check.Claim.left c ⦃ d => IsVec (deg P) 1 f.ring 1 d (left P x σ) ⦄ := by
  unfold check.Claim.left
  match c, σ, hc with
  | .K c, .k σ, ⟨q, hc⟩ =>
    obtain ⟨x0, eX, -⟩ := last_entry (h.k q).blocks hc h0 x.points
    refine spec_bind (vec_at (are_self (el := elK) hc.goods.2.1) 0#usize (by simpa using x0)) fun a ha => ?_
    simp only [lift, bind_tc_ok]
    refine spec_mono ((lawsK W).whole.wrap (deg P) 1 _ (by simp)) fun d hd => ?_
    rw [left, Side.left, eX, q]
    simpa [checkK, alloc.slice.Slice.into_vec, ha.2] using hd
  | .F c, .f σ, ⟨q, hc⟩ =>
    obtain ⟨x0, eX, -⟩ := last_entry (h.f' q).blocks hc h0 x.points
    refine spec_bind (vec_at (are_self (el := elF) hc.goods.2.1) 0#usize (by simpa using x0)) fun a ha => ?_
    simp only [lift, bind_tc_ok]
    refine spec_mono ((lawsF W).whole.wrap (deg P) 1 _ (by simpa [alloc.slice.Slice.into_vec] using ha.1)) fun d hd => ?_
    rw [left, Side.left, eX, q]
    simpa [checkF, alloc.slice.Slice.into_vec, ha.2] using hd
  | .Six c, .six σ, ⟨q, hc⟩ =>
    obtain ⟨x0, eX, -⟩ := last_entry (h.six q).blocks hc h0 x.points
    refine spec_bind (vec_at (are_self (el := elSix) hc.goods.2.1) 0#usize (by simpa using x0)) fun a ha => ?_
    simp only [lift, bind_tc_ok]
    refine spec_mono ((lawsSix W).whole.wrap (deg P) 1 _ (by simpa [alloc.slice.Slice.into_vec] using ha.1)) fun d hd => ?_
    rw [left, Side.left, eX, q]
    simpa [checkSix, alloc.slice.Slice.into_vec, ha.2] using hd
  | .P c, .p26 σ, ⟨q, hc⟩ =>
    obtain ⟨x0, eX, -⟩ := last_entry (h.p q).blocks hc h0 x.points
    refine spec_bind (vec_at (are_self (el := elP) hc.goods.2.1) 0#usize (by simpa using x0)) fun a ha => ?_
    simp only [lift, bind_tc_ok]
    refine spec_mono ((lawsP W).whole.wrap (deg P) 1 _ (by simpa [alloc.slice.Slice.into_vec] using ha.1)) fun d hd => ?_
    rw [left, Side.left, eX, q]
    simpa [checkP, alloc.slice.Slice.into_vec, ha.2] using hd
  | .Large c, .large σ, ⟨q, hc⟩ =>
    obtain ⟨x0, eX, -⟩ := last_entry (h.large q).1.blocks hc h0 x.points
    refine spec_bind (vec_at (are_self (el := Large.elSix) hc.goods.2.1) 0#usize (by simpa using x0)) fun a ha => ?_
    simp only [lift, bind_tc_ok]
    refine spec_mono ((Big.wholeLarge W).wrap (deg P) 1 _ (by simpa [alloc.slice.Slice.into_vec] using ha.1)) fun d hd => ?_
    rw [left, Side.left, eX, q]
    simpa [checkLarge, alloc.slice.Slice.into_vec, ha.2] using hd
  | .Narrow c, .two ⟨n, σ⟩, ⟨⟨N, q, en, k⟩, hc⟩ =>
    obtain rfl : N.val = n := en
    exact arm_left q (most_bits hP hf q) (h.l q) hs (ringChecked_holds W).1 k hc h0
  | .Wide c, .two ⟨n, σ⟩, ⟨⟨N, q, en, k⟩, hc⟩ =>
    obtain rfl : N.val = n := en
    have := most_bits hP hf q
    exact arm_left q this (h.l q) hs (ringChecked_holds W).2 (by omega) hc h0

theorem claim_tested (W : Words64) (hP : Regular P) (h : Fine P f) (hf : f ∈ allFolds P) (hs : Stands P s x) {c σ}
    (hc : Claims P f f.blocks.val.length c σ) (ho : OpenThere P f x) :
    check.Claim.tested c P f s ⦃ d => IsVec (deg P) 1 f.ring (testedCount f) d (tested P f x σ) ⦄ := by
  unfold check.Claim.tested
  match c, σ, hc with
  | .K c, .k σ, ⟨q, hc⟩ =>
    refine spec_bind (tested_spec W (lawsK W).toLevelLaws (h.k q).blocks (h.k q).fits.places hs hc ho) fun v ⟨y, hy, ly, ey⟩ => ?_
    refine spec_mono ((lawsK W).whole.wrap (deg P) 1 v hy.1) fun d hd => ?_
    rwa [hy.length, ly, hy.2, ← ey, show checkK.whole = f.ring from q.symm] at hd
  | .F c, .f σ, ⟨q, hc⟩ =>
    refine spec_bind (tested_spec W (lawsF W).toLevelLaws (h.f' q).blocks (h.f' q).fits.places hs hc ho) fun v ⟨y, hy, ly, ey⟩ => ?_
    refine spec_mono ((lawsF W).whole.wrap (deg P) 1 v hy.1) fun d hd => ?_
    rwa [hy.length, ly, hy.2, ← ey, show checkF.whole = f.ring from q.symm] at hd
  | .Six c, .six σ, ⟨q, hc⟩ =>
    refine spec_bind (tested_spec W (lawsSix W).toLevelLaws (h.six q).blocks (h.six q).fits.places hs hc ho) fun v ⟨y, hy, ly, ey⟩ => ?_
    refine spec_mono ((lawsSix W).whole.wrap (deg P) 1 v hy.1) fun d hd => ?_
    rwa [hy.length, ly, hy.2, ← ey, show checkSix.whole = f.ring from q.symm] at hd
  | .P c, .p26 σ, ⟨q, hc⟩ =>
    refine spec_bind (tested_spec W (lawsP W).toLevelLaws (h.p q).blocks (h.p q).fits.places hs hc ho) fun v ⟨y, hy, ly, ey⟩ => ?_
    refine spec_mono ((lawsP W).whole.wrap (deg P) 1 v hy.1) fun d hd => ?_
    rwa [hy.length, ly, hy.2, ← ey, show checkP.whole = f.ring from q.symm] at hd
  | .Large c, .large σ, ⟨q, hc⟩ =>
    refine spec_bind (tested_spec W (Big.levelsLarge W) (h.large q).1.blocks (h.large q).1.fits.places hs hc ho) fun v ⟨y, hy, ly, ey⟩ => ?_
    refine spec_mono ((Big.wholeLarge W).wrap (deg P) 1 v hy.1) fun d hd => ?_
    rwa [hy.length, ly, hy.2, ← ey, show checkLarge.whole = f.ring from q.symm] at hd
  | .Narrow c, .two ⟨n, σ⟩, ⟨⟨N, q, en, k⟩, hc⟩ =>
    obtain rfl : N.val = n := en
    exact arm_tested q (most_bits hP hf q) (h.l q) hs (ringChecked_holds W).1 k hP hc ho
  | .Wide c, .two ⟨n, σ⟩, ⟨⟨N, q, en, k⟩, hc⟩ =>
    obtain rfl : N.val = n := en
    have := most_bits hP hf q
    exact arm_tested q this (h.l q) hs (ringChecked_holds W).2 (by omega) hP hc ho

theorem _root_.Refine.SeedEngine.Batch.Proof.checked_holds : Checked := fun W _ hP h _ hf _ _ hs =>
  have h := fine_of hP h hf
  ⟨fun _ _ _ without _ _ ht g e => claim_batch W hP h hf hs without ht g e,
    fun l _ _ hl hc hg => ⟨claim_values W hP h hf hs l hl hc hg, fun _ _ _ _ _ hk g e => claim_fold W hP h hf hs l hl hc hg hk g e⟩,
    fun _ _ hc => ⟨claim_left W hP hs h hf hc, claim_tested W hP h hf hs hc⟩⟩
theorem _root_.Refine.SeedEngine.Batch.Proof.checkedOn_holds : CheckedOn := fun W _ hP _ hf h _ _ hs =>
  have h := fine_on hP h
  ⟨fun _ _ _ without _ _ ht g e => claim_batch W hP h hf hs without ht g e,
    fun l _ _ hl hc hg => ⟨claim_values W hP h hf hs l hl hc hg, fun _ _ _ _ _ hk g e => claim_fold W hP h hf hs l hl hc hg hk g e⟩,
    fun _ _ hc => ⟨claim_left W hP hs h hf hc, claim_tested W hP h hf hs hc⟩⟩

theorem _root_.Refine.SeedEngine.Batch.Proof.ends_holds : Ends := fun P h f hf => by
  have := h.2 f hf
  split <;> rename_i r <;> simp only [*] at this
  · exact ends_in (by decide) ringsK.ne nofun this h.1
  · exact ends_wide this
  · exact ends_in (by decide) ringsSix.ne nofun this.1 h.1
  · exact ends_in (by decide) ringsP.ne nofun this h.1
  · exact Big.ends_whole this.1 this.2.2
  · exact ends_in (by decide) ringsF.ne nofun this h.1
theorem _root_.Refine.SeedEngine.Batch.Proof.weighsRows_holds : Weighs := fun P hP h f hf s x hs ht => by
  have := h.2 f hf
  split <;> rename_i r <;> simp only [*] at this
  · exact weighs_in (by decide) ringsK hP this h.1 hs ht lanesK
  · exact weighs_wide this hs ht
  · exact weighs_in (by decide) ringsSix hP this.1 h.1 hs ht lanesSix
  · exact weighs_in (by decide) ringsP hP this h.1 hs ht lanesP
  · exact Big.weighs_whole this.1 hs ht
  · exact weighs_in (by decide) ringsF hP this h.1 hs ht lanesF

end Refine.SeedEngine.Batch.Check.Proof
