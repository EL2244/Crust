import Refine.SeedEngine.Proof.LargeTerms.Bridge
import Refine.SeedEngine.Proof.Terms.Pieces
/-! # The term of a place modulo the large prime -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Larges
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Words.Rings Refine.SeedEngine.Proof.Residue
open seed_engine.program hiding Ring Unit
variable {c : ℕ} {y : ℕ → Large.Fp}

/-- Coefficient i mod 6 of element i / 6. -/
def coeff (x : List large.Six) (i : ℕ) : Large.Fp := Large.resP (x[i / 6]!).val[i % 6]!
theorem coeff_at {β : Type} (x : Slice large.Six) (hx : Large.RedSix x.val) (i : Usize) (hi : i.val < 6 * x.val.length) {f : U64 → Result β}
    {post : β → Prop} (hf : ∀ u, Large.IsP u (coeff x.val i.val) → f u ⦃ post ⦄) :
    (do let a ← i / 6#usize; let b ← i % 6#usize; let s ← Slice.index_usize x a; let u ← Array.index_usize s b; f u) ⦃ post ⦄ := by
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have la : a.val < x.val.length := by omega
  refine spec_bind (slice_at_spec x a la) fun s es => ?_
  step as ⟨u, hu⟩
  refine hf u ?_
  have r : Large.RedP s.val := es ▸ getElem!_pos x.val a.val la ▸ hx _ (List.getElem_mem la)
  rw [coeff, ← ha, ← hb, ← es, hu]
  first | exact Large.isP_self (Large.redP_get r _) | (rw [← getElem!_pos]; exact Large.isP_self (Large.redP_get r _))
theorem put_elements_spec (W : Words64) (out : Slice U64) (x : Slice large.Six) (h : Ls c y out.val) (hx : Large.RedSix x.val)
    (hc : 6 * x.val.length ≤ c) : terms.large.put_elements out x ⦃ r => Ls c (fun i => if i < 6 * x.val.length then coeff x.val i else y i) r.val ⦄ := by
  unfold terms.large.put_elements terms.large.put_elements_loop
  have := out.property
  have := h.1
  step as ⟨n, hn⟩
  have hn : n.val = 6 * x.val.length := by simpa using hn
  refine spec_mono (some_words (·.val) (z := coeff x.val) _ n out h (by omega) (fun i it it' o hi e hl eo => ?_) fun it it' o e => ?_)
    fun r k => hn ▸ k
  all_goals simp only [terms.large.put_elements_loop.body, e, bind_tc_ok]
  · refine coeff_at x hx i (by omega) fun t ht => ?_
    exact put_lane o i t (by omega) (f := fun w => ok (cont (it', w))) fun w ew => (spec_ok _).2 ⟨t, w, ht, rfl, ew⟩
  · exact (spec_ok _).2 rfl
theorem unmask_spec (W : Words64) {d z} (out : Slice U64) (mask : store.Data) (h : Ls c y out.val) (h1 : Ls d z (wideOf mask)) (hd : d ≤ c)
    (h2 : Large.RedSix (largeOf mask)) (hc : 6 * (largeOf mask).length ≤ c) : terms.large.unmask out mask ⦃ r => Ls c (fun i =>
      (if i < d then y i - z i else y i) - if i < 6 * (largeOf mask).length then coeff (largeOf mask) i else 0) r.val ⦄ := by
  unfold terms.large.unmask terms.large.unmask_loop
  refine spec_bind (wide_spec mask) fun s es => spec_bind (take_residues_spec out s h (es ▸ h1) hd) fun o1 k1 => ?_
  refine spec_bind (large_spec mask) fun x ex => ?_
  rw [← ex] at h2 hc ⊢
  have := o1.property
  have := k1.1
  step as ⟨n, hn⟩
  have hn : n.val = 6 * x.val.length := by simpa using hn
  refine spec_mono (some_words (·.val) (z := fun i => (if i < d then y i - z i else y i) - coeff x.val i) _ n o1 k1 (by omega)
    (fun i it it' o hi e hl eo => ?_) fun it it' o e => ?_) fun r k => k.congr fun i _ => by rw [hn]; split <;> simp
  all_goals simp only [terms.large.unmask_loop.body, e, bind_tc_ok]
  · refine spec_bind (word_is o o1 k1 i (by omega) hl eo) fun p hp => coeff_at x h2 i (by omega) fun u hu => ?_
    refine spec_bind (Large.subP p u hp hu) fun t ht => ?_
    exact put_lane o i t (by omega) (f := fun w => ok (cont (it', w))) fun w ew => (spec_ok _).2 ⟨t, w, ht, rfl, ew⟩
  · exact (spec_ok _).2 rfl

/-- The words after formed, less the mask and times the weight. -/
theorem term_words (W : Words64) (s : store.Store) (t : Step) (handed : store.Data) (w : U64) {a} (hw : Large.IsP w a)
    (h0 : terms.large.formed s t ⦃ r => Ls c y r.val ⦄) (hh : Large.RedSix (largeOf handed) ∧ 6 * (largeOf handed).length ≤ c)
    {d z} {b : List large.Six} (hb : Large.RedSix b ∧ 6 * b.length ≤ c ∧ d ≤ c)
    (hm : match t.mask with
      | none => d = 0 ∧ b = []
      | some m => ∃ h : m.val < s.points.val.length, Ls d z (wideOf s.points.val[m.val]) ∧ largeOf s.points.val[m.val] = b) :
    terms.large.term s t handed w ⦃ r => ∃ l, r = .Large l ∧ Ls c (fun i =>
      let u := if i < 6 * (largeOf handed).length then coeff (largeOf handed) i else y i
      ((if i < d then u - z i else u) - if i < 6 * b.length then coeff b i else 0) * a) l.val ⦄ := by
  unfold terms.large.term
  refine spec_bind h0 fun o ho => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (large_spec handed) fun x ex => spec_bind (put_elements_spec W o.slice x ho (ex ▸ hh.1) (ex ▸ hh.2)) fun o1 h1 => ?_
  rw [ex] at h1
  refine spec_bind (Pₘ := fun r => Ls c (fun i =>
      let u := if i < 6 * (largeOf handed).length then coeff (largeOf handed) i else y i
      (if i < d then u - z i else u) - if i < 6 * b.length then coeff b i else 0) r.val) ?_ fun o2 h2 =>
    spec_bind (scale_spec o2 h2 w hw) fun o3 h3 => (spec_ok _).2 ⟨o3, rfl, h3⟩
  split <;> rename_i e <;> rw [e] at hm
  · obtain ⟨rfl, rfl⟩ := hm
    exact (spec_ok _).2 (h1.congr fun i _ => by simp)
  · obtain ⟨lt, k1, rfl⟩ := hm
    refine spec_bind (point_spec s _ lt) ?_
    rintro _ rfl
    exact spec_bind (unmask_spec W o1 _ h1 k1 hb.2.2 hb.1 hb.2.1) fun r k => (spec_ok _).2 k

theorem ls_nil : Ls 0 y [] := ⟨rfl, nofun⟩
theorem elSix_coeff {x : List large.Six} {i : ℕ} (hi : i < x.length) :
    (Large.elsSix x)[i]'(by simpa [Large.elsSix] using hi) = ∑ a ∈ range 6, Large.inSix (coeff x (6 * i + a)) * Large.genS ^ a := by
  simp only [Large.elsSix, List.getElem_map, Large.elSix_sum]
  refine sum_congr rfl fun a ha => ?_
  have := mem_range.1 ha
  rw [coeff, show (6 * i + a) / 6 = i by omega, show (6 * i + a) % 6 = a by omega, getElem!_pos x i hi]
theorem isPart_rows {l : alloc.vec.Vec U64} (h : Ls (6 * c) y l.val) {x : List Large.Six} (hx : x.length = c)
    (e : ∀ i (hi : i < x.length), x[i] = ∑ a ∈ range 6, Large.inSix (y (6 * i + a)) * Large.genS ^ a) :
    IsPart .Large6 c (.Large l) (.large6 x) := by
  refine ⟨h.1, h.red, ?_⟩
  rw [Terms.wholeLarge_rows]
  refine congrArg Vec.large6 (List.ext_getElem (by simpa [Terms.rows] using hx) fun i h1 h2 => ?_)
  rw [e i h1]
  simp only [Terms.rows, List.getElem_map, List.getElem_range, along]
  refine sum_congr rfl fun a ha => ?_
  have := mem_range.1 ha
  rw [← (h.2 (6 * i + a) (by omega)).2, Large.inSix_resP, nats_get]

open Bridge in
theorem _root_.Refine.SeedEngine.Batch.Proof.weighedLarge_holds : WeighedLarge := by
  intro W P s x hP hs p hp
  dsimp only
  intro handed v w j hr hy t hw
  obtain ⟨h1, -, hc, -, -, -, -, -, hdot, -, -, -, hm, -, -, hf, -⟩ := hP.steps p hp
  have hd : (step P p).dot = none := Option.eq_none_iff_forall_ne_some.2 fun d e => by
    rcases hr with c | c <;> simpa [c] using (hdot d e).1.1
  have form : (step P p).form = none ↔ (step P p).ring = .Large6 := by
    rcases h1 with h1 | ⟨-, -, form, -⟩ | ⟨h1, -⟩
    · rcases hr with c | c <;> rcases h1 with e | e | e | e <;> simp [c] at e
    · rcases hr with c | c <;> simpa [c] using form
    · rcases hr with c | c <;> simp [c, ShortRing] at h1
  have mask (a) (ha : a ∈ (step P p).mask) : ∃ h : a.val < s.points.val.length,
      IsVec (deg P) (deg P) (step P p).ring (step P p).count.val s.points.val[a.val] (x.points a.val) :=
    have lt : a.val < s.points.val.length := hs.points.1 ▸ (hm a ha).1.1
    ⟨lt, (hm a ha).1.2.1 ▸ (hm a ha).1.2.2 ▸ hs.points.2 _ lt⟩
  rcases hr with c | c
  · obtain ⟨f, e⟩ := Option.ne_none_iff_exists'.1 (mt form.1 (by simp [c]))
    have t2 : ∀ a ∈ reads f, (x.points a).There := by simpa [e, dotWires, hd] using t.2
    have ok := c ▸ (hf f e).1
    have tw := fun a ha => wire_large hs (ok.2.2 a ha) (t2 a (List.mem_append_left _ ha))
    have ts := fun a (ha : a ∈ f.star) => star_large hs (ok.1 a ha) (t2 _ (List.mem_append_right _ (by simp [starWires, Option.mem_def.1 ha])))
      (t2 _ (List.mem_append_right _ (by simp [starWires, Option.mem_def.1 ha])))
    have tm := fun a ha => wire_large hs (c ▸ (hm a ha).1) (t.1 a ha)
    have all := (readsL _).masked e hd c rfl v (fun a ha => (tw a ha).2) (fun a ha => (tm a ha).2) fun a ha => (ts a ha).2
    have none : largeOf handed = [] := by
      rw [c] at hy
      by_cases tv : v.There
      · obtain ⟨_, rfl, -⟩ := hy.large tv; rfl
      · rw [(Terms.none_of hy tv).1]; rfl
    refine spec_mono (term_words W s _ handed w hw (c := (step P p).count.val)
      (y := formAt (wordAt Large.Fp s.points.val) (polys 1 s.points.val) f) ?_ (by simp [none, Large.RedSix])
      (d := if (step P p).mask.isSome then (step P p).count.val else 0)
      (z := fun i => (step P p).mask.elim 0 fun a => wordAt Large.Fp s.points.val a.val i) (b := [])
      ⟨nofun, by simp, by split <;> omega⟩ ?_) ?_
    · unfold terms.large.formed
      simp only [e]
      refine spec_mono (evaluate_spec s _ f true (fun a ha => (tw _ (linear_wire ha)).1) fun _ => ⟨fun a ha => ?_, fun a ha => (ts a ha).1⟩)
        fun r k => by simpa using k
      exact ⟨(tw _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, by simp⟩))).1,
        (tw _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, by simp⟩))).1⟩
    · split <;> rename_i e'
      · simp [e']
      · obtain ⟨lt, k⟩ := mask _ e'
        obtain ⟨u, eu, -⟩ := (c ▸ k).large (t.1 _ e')
        refine ⟨lt, ?_, by rw [eu]; rfl⟩
        simpa [e', words_eq lt] using (tm _ e').1.ls
    · rintro _ ⟨l, rfl, k⟩
      rw [term, all, c, if_neg nofun]
      refine ⟨k.1, k.red, congrArg Vec.large ?_⟩
      rw [k.map, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      have := List.mem_range.1 hi
      rw [Function.comp, maskedAt, e]
      cases (step P p).mask <;> simp [none, weightsAt, mul_comm, this]
  · have e := form.2 c
    have tv : v.There := by simpa [e] using t.2
    obtain ⟨a, rfl, rfl, la, ra⟩ := (c ▸ hy).large6 tv
    have big := umax W
    rw [cap_eq] at hc
    obtain ⟨b, rb, lb, hb, eb⟩ : ∃ b : List large.Six, Large.RedSix b ∧ (b = [] ∨ b.length = a.val.length) ∧
        (match (step P p).mask with
          | none => b = []
          | some m => ∃ h : m.val < s.points.val.length, wideOf s.points.val[m.val] = [] ∧ largeOf s.points.val[m.val] = b) ∧
        masked x.points (step P p) (.large6 (Large.elsSix a.val)) =
          .large6 ((List.range a.val.length).map fun i => (Large.elsSix a.val).getD i 0 - (Large.elsSix b).getD i 0) := by
      rw [masked, e, Option.elim_none]
      cases q : (step P p).mask with
      | none =>
        exact ⟨[], nofun, .inl rfl, rfl, congrArg Vec.large6 (List.ext_getElem (by simp [Large.elsSix]) fun i h1 _ => by
          simp [show i < a.val.length by simpa [Large.elsSix] using h1, Large.elsSix])⟩
      | some m =>
        obtain ⟨lt, k⟩ := mask _ q
        obtain ⟨b, e1, e2, lb, rb⟩ := (c ▸ k).large6 (t.1 _ q)
        refine ⟨b.val, rb, .inr (by omega), ⟨lt, by rw [e1]; rfl, by rw [e1]; rfl⟩, ?_⟩
        rw [Option.elim_some, e2]
        exact congrArg Vec.large6 (List.ext_getElem (by simp [Large.elsSix, la, lb]) fun i h1 h2 => by
          have : i < a.val.length := by simpa using h2
          simp [Large.elsSix, this, show i < b.val.length by omega, sub_eq_add_neg])
    refine spec_mono (term_words W s _ (.Large a) w hw (c := 6 * (step P p).count.val) (y := fun _ => 0) ?_ ⟨ra, by simp [largeOf, la]⟩
      (d := 0) (z := fun _ => 0) (b := b) ⟨rb, by rcases lb with rfl | lb <;> simp [*], by simp⟩ ?_) ?_
    · unfold terms.large.formed
      simp only [e]
      step as ⟨n, hn⟩
      refine spec_mono (fromElem_spec _ _ rfl n) fun o eo => ⟨by simp [eo, hn], fun i hi => ?_⟩
      rw [eo, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]
      exact Large.isP_zero
    · split <;> rename_i e' <;> rw [e'] at hb
      · exact ⟨rfl, hb⟩
      · obtain ⟨lt, k1, k2⟩ := hb
        exact ⟨lt, k1 ▸ ls_nil, k2⟩
    · rintro _ ⟨l, rfl, k⟩
      rw [term, eb, c, if_neg nofun]
      refine isPart_rows k (by simp [la]) fun i hi => ?_
      have hi : i < a.val.length := by simpa using hi
      have ea := elSix_coeff hi
      have eb : (Large.elsSix b).getD i 0 = ∑ k ∈ range 6, Large.inSix (if 6 * i + k < 6 * b.length then coeff b (6 * i + k) else 0) *
          Large.genS ^ k := by
        rcases lb with rfl | lb
        · simp [Large.elsSix, Large.inSix_zero]
        · rw [List.getD_eq_getElem _ _ (by simpa [Large.elsSix, lb] using hi), elSix_coeff (lb ▸ hi)]
          exact sum_congr rfl fun k hk => by rw [if_pos (by have := mem_range.1 hk; omega)]
      simp only [List.getElem_map, List.getElem_range, weightsAt]
      rw [List.getD_eq_getElem _ _ (by simpa [Large.elsSix] using hi), ea, eb, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.1 hk
      have lt : 6 * i + k < 6 * (largeOf (.Large a)).length := by show _ < 6 * a.val.length; omega
      simp only [Nat.not_lt_zero, if_false, if_pos lt, Large.inSix_mul, Large.inSix_sub]
      show _ = (Large.inSix (coeff a.val _) - _) * _ * _
      ring

end Refine.SeedEngine.Batch.Words.Larges
