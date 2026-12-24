import Refine.Freshet.Proof.Prepare.Group
/-! # shape.rs: the sizes of a shape that fits -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open Refine.RangeKeys (packed_spec)
attribute [local step] view_len seal_len key_body_len

/-- The numbers that the sizes of a shape read. -/
theorem shape_fields (x : shape.Shape) : (shapeOf x).views = x.views.val ∧ (shapeOf x).span = x.span.val ∧
    (shapeOf x).spareNonces = x.spare_nonces.val ∧ (shapeOf x).spareKeys = x.spare_keys.val := ⟨rfl, rfl, rfl, rfl⟩
@[step] theorem keys_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) :
    x.keys ⦃ r => r.val = (shapeOf x).keys ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have y := shape_fields x
  unfold shape.Shape.keys
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  rw [hc, hb, ha]; rfl
@[step] theorem key_lots_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) :
    x.key_lots ⦃ r => r.val = (shapeOf x).keyLots ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have y := shape_fields x; have := hx.2.2.2.2
  have e : (shapeOf x).keyLots = (shapeOf x).keys * (1 + x.spare_keys.val) := rfl
  unfold shape.Shape.key_lots
  step with keys_spec hw h hx as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [← ha, ← hb] at e
  step*
@[step] theorem kept_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) :
    x.kept grp ⦃ r => r.val = (shapeOf x).kept g ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have y := shape_fields x; have u := h.setting.ok.sizes
  have hn := h.setting.n; have hf := h.setting.f
  unfold shape.Shape.kept
  step as ⟨a, ha⟩
  have := Nat.mul_le_mul (show x.views.val ≤ 16384 by omega) (show a.val ≤ 43 by omega)
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  rw [he, hd, hc, hb, ha, hn, hf]; rfl
@[step] theorem lots_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) :
    x.lots grp ⦃ r => r.val = (shapeOf x).lots g ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok
  have e : (shapeOf x).lots g = (shapeOf x).keyLots + (shapeOf x).kept g + x.spare_nonces.val := rfl
  unfold shape.Shape.lots
  step with key_lots_spec hw h hx as ⟨a, ha⟩
  step with kept_spec hw h hx as ⟨b, hb⟩
  step*
@[step] theorem spares_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) :
    x.spares ⦃ r => r.val = (shapeOf x).spares ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok
  have e : (shapeOf x).spares = (shapeOf x).keys * x.spare_keys.val + x.spare_nonces.val := rfl
  unfold shape.Shape.spares
  step with keys_spec hw h hx as ⟨a, ha⟩
  rw [← ha] at e
  step*
@[step] theorem opened_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) :
    x.opened ⦃ r => r.val = (shapeOf x).opened ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have := seed_val
  have e : (shapeOf x).spares = (shapeOf x).keys * x.spare_keys.val + x.spare_nonces.val := rfl
  have e' : (shapeOf x).opened = 17 * ((shapeOf x).spares + (shapeOf x).keys * x.spare_keys.val) := rfl
  unfold shape.Shape.opened
  step with spares_spec hw h hx as ⟨s, hs⟩
  step with keys_spec hw h hx as ⟨a, ha⟩
  rw [← ha] at e e'
  step*
@[step] theorem openings_at_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) :
    x.openings_at grp ⦃ r => r.val = (shapeOf x).openingsAt g ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have := seed_val
  unfold shape.Shape.openings_at Shape.openingsAt
  step with lots_spec hw h hx as ⟨a, ha⟩
  step*
@[step] theorem master_at_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) :
    x.master_at grp ⦃ r => r.val = (shapeOf x).masterAt g ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have := seed_val
  have e : (shapeOf x).openingsAt g = 17 * (shapeOf x).lots g := rfl
  unfold shape.Shape.master_at Shape.masterAt
  step with openings_at_spec hw h hx as ⟨a, ha⟩
  step with key_lots_spec hw h hx as ⟨b, hb⟩
  step*
theorem Shape.low_eq (sh : Shape) (g : Group) : sh.masterAt g = 17 * sh.lots g + 17 * sh.keyLots ∧ sh.locksAt g = sh.masterAt g + 17 ∧
    sh.low g = sh.locksAt g + 36 * sh.views + 16 := ⟨rfl, rfl, rfl⟩
@[step] theorem locks_at_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) :
    x.locks_at grp ⦃ r => r.val = (shapeOf x).locksAt g ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have := seed_val; have := (shapeOf x).low_eq g
  unfold shape.Shape.locks_at
  step with master_at_spec hw h hx as ⟨a, ha⟩
  step*
@[step] theorem low_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) :
    x.low grp ⦃ r => r.val = (shapeOf x).low g ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have := low_tests; have := (shapeOf x).low_eq g; have y := shape_fields x
  unfold shape.Shape.low
  step with locks_at_spec hw h hx as ⟨a, ha⟩
  step*
@[step] theorem high_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) :
    x.high grp ⦃ r => r.val = (shapeOf x).high g ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have := high_tests
  have e : (shapeOf x).high g = g.s.width * (shapeOf x).lots g + 10 := rfl
  unfold shape.Shape.high
  step with width_spec h as ⟨a, ha⟩
  step with lots_spec hw h hx as ⟨b, hb⟩
  rw [← ha, ← hb] at e
  step*
@[step] theorem front_len_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) :
    x.front_len grp ⦃ r => r.val = (shapeOf x).frontLen g ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have := Group.sizes h.setting.ok
  unfold shape.Shape.front_len Shape.frontLen
  step with header_len_spec h as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step with key_lots_spec hw h hx as ⟨d, hd⟩
  step*
@[step] theorem showing_len_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) :
    x.showing_len grp ⦃ r => r.val = (shapeOf x).showingLen g ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have u := h.setting.ok.sizes; have := leaf_len
  have e : g.s.shareLen = 736 * g.s.groups := rfl
  unfold shape.Shape.showing_len Shape.showingLen
  step with lots_spec hw h hx as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with share_len_spec h.setting as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step with spares_spec hw h hx as ⟨s, hs⟩
  have := Nat.mul_le_mul (show d.val ≤ 2240 by omega) (show s.val ≤ 2 ^ 15 by omega)
  step as ⟨m, hm⟩
  step as ⟨r, hr⟩
  rw [hr, hm, hd, hc, hs, hb, ha, leaf_len]
@[step] theorem nonces_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (p : Usize) (hp : p.val ≤ 256) :
    x.nonces grp p ⦃ r => r.val = (shapeOf x).nonces g p.val ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have u := h.setting.ok.sizes; have hf := h.setting.f
  unfold shape.Shape.nonces Shape.nonces
  step with kept_spec hw h hx as ⟨a, ha⟩
  have := Nat.mul_le_mul hp (show a.val ≤ 8192 by omega)
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨m, hm⟩
  rw [← ha, ← hf, ← hb, ← hc, ← hm]
  split <;> exact (spec_ok _).2 (by simp only [shapeOf]; scalar_tac)
@[step] theorem body_at_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (a : Usize)
    (ha : a.val ≤ (shapeOf x).lots g) : x.body_at grp a ⦃ r => r.val = (shapeOf x).bodyAt g a.val ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have u := h.setting.ok.sizes; have hb := h.setting.bits
  unfold shape.Shape.body_at Shape.bodyAt
  step with key_lots_spec hw h hx as ⟨k, hk⟩
  split
  · rw [if_pos (by scalar_tac)]
    step*
  · rw [if_neg (by scalar_tac)]
    step with key_lots_spec hw h hx as ⟨x1, h1⟩
    step as ⟨x2, h2⟩
    step as ⟨x3, h3⟩
    step with body_len grp.setting.bits (by omega) (by omega) as ⟨x4, h4⟩
    step with key_lots_spec hw h hx as ⟨x5, h5⟩
    step as ⟨x6, h6⟩
    have := Nat.mul_le_mul (show x4.val ≤ 4416 by omega) (show x6.val ≤ 2 ^ 15 by omega)
    step as ⟨x7, h7⟩
    step as ⟨x8, h8⟩
    rw [h8, h7, h6, h5, h4, h3, h2, h1, hb]
theorem Shape.Fits.back_lt (h : sh.Fits g) (hs : g.s.Ok) {a : ℕ} (ha : a ≤ sh.lots g) : sh.bodyAt g a < 2 ^ 28 ∧ sh.listedAt g a < 2 ^ 28 := by
  have z := h.sizes hs; have u := hs.sizes
  have b (c : ℕ) (hc : c ≤ sh.lots g) : sh.bodyAt g c < 2 ^ 28 - 2 ^ 21 := by
    have := Nat.mul_le_mul (show 192 * g.s.bits ≤ 2688 by omega) (show c - sh.keyLots ≤ 2 ^ 15 by omega)
    unfold Shape.bodyAt
    split <;> omega
  have := b a ha; have := b _ le_rfl
  unfold Shape.listedAt
  omega
@[step] theorem listed_at_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (a : Usize)
    (ha : a.val ≤ (shapeOf x).lots g) (hk : (shapeOf x).keyLots ≤ a.val) :
    x.listed_at grp a ⦃ r => r.val = (shapeOf x).listedAt g a.val ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have := opening_len; have := (hx.back_lt h.setting.ok le_rfl).1
  unfold shape.Shape.listed_at Shape.listedAt
  step with lots_spec hw h hx as ⟨l, hl⟩
  step with body_at_spec hw h hx l hl.le as ⟨b, hb⟩
  step with key_lots_spec hw h hx as ⟨k, hk⟩
  rw [hl] at hb
  step*
@[step] theorem parcel_len_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (i l : Usize)
    (hi : i.val ∈ g.s.parties) (hl : l.val ∈ g.s.parties) : x.parcel_len grp i l ⦃ r => r.val = (shapeOf x).parcelLen g i.val l.val ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have := kem_len
  unfold shape.Shape.parcel_len Shape.parcelLen
  step with streams_spec h i l hi hl as ⟨b, hb⟩
  split
  · rw [if_pos (hb.1 ‹_›)]
    exact (spec_ok _).2 kem_len
  rw [if_neg (mt hb.2 ‹_›)]
  step with low_spec hw h hx as ⟨a, ha⟩
  step with high_spec hw h hx as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step with packed_spec as ⟨p, hp⟩
  rw [← ha, ← hc, ← hd, ← hp]
  unfold packedLen at hp
  step*
@[step] theorem fresh_count_spec (hw : Wide) (h : GroupIs grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) :
    deal.fresh_count grp x ⦃ r => r.val = (shapeOf x).fresh g ⦄ := by
  have w := max_eq hw; have z := hx.sizes h.setting.ok; have u := h.setting.ok.sizes; have y := shape_fields x
  have := seed_val; have := low_tests; have := high_tests; have := h.setting.slots
  unfold deal.fresh_count Shape.fresh
  step with lots_spec hw h hx as ⟨a, ha⟩
  step*
@[step] theorem on_spec (h : GroupIs grp g) (fit : g.m.Fit g.s) (x : party.Session) :
    x.on grp ⦃ r => r = if bytes x.group.val = g.mark then .Ok () else .Err .Session ⦄ := by
  unfold party.Session.on
  step with mark_spec h as ⟨a, ha⟩
  have e : x.group = a ↔ bytes x.group.val = g.mark :=
    ⟨fun e => e ▸ ha, fun e => Aeneas.Std.Array.ext _ _ (bytes_inj.1 (e.trans ha.symm))⟩
  simp only [array_eq, bind_tc_ok, decide_eq_true_eq, e, fit_eq h.setting, h.members, fit, if_true]
  split <;> exact (spec_ok _).2 rfl
theorem groups (O : Oracles) : Groups O := by
  refine ⟨fun x s m domain U => ?_, fun note first views span => ?_, fun x => ⟨fun keys => spec_mono (shape_terms_spec x keys) fun _ h => h.1,
    fun hw h => spec_mono (shape_encode_spec hw x h) fun _ h => h.1, fun grp g hw h => shape_fits_spec hw h x⟩⟩
  · unfold shape.Group.new
    simp only [lift, bind_tc_ok]
    step as ⟨y, hy⟩
    subst hy
    apply spec_bind (Refine.Nilas.under_spec U.runs.range.nilas _ _)
    rintro b ⟨b1, b2, b3, b4⟩
    rw [show bytes _ = label "freshet/rho" by decide, to_slice_val] at b1
    exact (spec_ok _).2 ⟨⟨U.setting, rfl, b1, b1 ▸ b2⟩, b3, b1 ▸ b4⟩
  · unfold shape.Shape.new
    step as ⟨v, hv⟩
    simp only [shapeOf, hv]
    rfl
theorem sizes (g : Group) : Sizes g := fun hw _ h => ⟨mark_spec h, roots_at_spec h, scores_at_spec h, scores_spec h,
  header_len_spec h, width_spec h, shown_join_len_spec h, rising_spec h,
  fun i hi => ⟨spec_mono (low_base_spec h i hi) fun _ r => ⟨r.1, r.2.2.1⟩, spec_mono (high_base_spec h i hi) fun _ r => ⟨r.1, r.2.1⟩,
    fun l hl => streams_spec h i l hi hl⟩,
  fun _ hx => ⟨keys_spec hw h hx, key_lots_spec hw h hx, kept_spec hw h hx, lots_spec hw h hx, spares_spec hw h hx,
    opened_spec hw h hx, openings_at_spec hw h hx, master_at_spec hw h hx, locks_at_spec hw h hx, low_spec hw h hx,
    high_spec hw h hx, front_len_spec hw h hx, showing_len_spec hw h hx, nonces_spec hw h hx,
    fun a ha => ⟨body_at_spec hw h hx a ha, listed_at_spec hw h hx a ha⟩, parcel_len_spec hw h hx⟩⟩

end Refine.Freshet.Prepare
