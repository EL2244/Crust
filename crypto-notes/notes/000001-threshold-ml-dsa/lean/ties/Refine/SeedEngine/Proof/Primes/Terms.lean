import Refine.SeedEngine.Proof.Primes.TermLaws
import Refine.SeedEngine.Proof.Rings.Words
/-! # Terms modulo P -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Primes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Words.Rings Refine.SeedEngine.Proof.Residue TermLaws
open seed_engine.program hiding Ring Unit
namespace Terms

/-- The c words l are the residues y. -/
def Ps (c : ℕ) (y : ℕ → Fp) (l : List U64) : Prop := l.length = c ∧ ∀ i < c, IsP l[i]! (y i)
theorem Ps.congr {c y y' l} (h : Ps c y l) (e : ∀ i < c, y i = y' i) : Ps c y' l := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem wordAt_eq (l : List store.Data) (w : ℕ) : wordAt Fp l w = fun i => resP (words l w)[i]! :=
  funext fun i => by rw [wordAt, nats_get, resP]
theorem has_get {l w c} (h : HasP l w c) (i : ℕ) : IsP (words l w)[i]! (wordAt Fp l w i) := wordAt_eq l w ▸ isP_self (redP_get h.2 i)
theorem word_is {c y} (x v : alloc.vec.Vec U64) (h : Ps c y v.val) (i : Usize) (hi : i.val < c) (hl : x.val.length = v.val.length)
    (e : x.val[i.val]! = v.val[i.val]!) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) x i ⦃ r => IsP r (y i.val) ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (cell_spec x i (by rw [hl, h.1]; exact hi)) fun r er => by rw [er, e]; exact h.2 _ hi
theorem lane_is {l w c} (h : HasP l w c) (a : Slice U64) (e : a.val = words l w) (i : Usize) (hi : i.val < c) :
    Slice.index_usize a i ⦃ r => IsP r (wordAt Fp l w i.val) ⦄ :=
  spec_mono (slice_at_spec a i (by rw [e, h.1.2]; exact hi)) fun r er => by rw [er, e]; exact has_get h _
/-- A loop over all c words. -/
theorem all_words {y z : ℕ → Fp} (body : Span × alloc.vec.Vec U64 → Result (ControlFlow (Span × alloc.vec.Vec U64) (alloc.vec.Vec U64)))
    (n : Usize) (v : alloc.vec.Vec U64) (h : Ps n.val y v.val)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → x.val.length = v.val.length →
      x.val[i.val]! = v.val[i.val]! → body (it, x) ⦃ r => ∃ u w, IsP u (z i.val) ∧ r = cont (it', w) ∧ w.val = x.val.set i.val u ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => Ps n.val z r.val ⦄ :=
  spec_mono (word_loop (·.val) body (fun i u => IsP u (z i)) n v hs hd h.1.ge) fun _ k => ⟨k.1.trans h.1, k.2.1⟩

variable {y : ℕ → Fp} (n : Usize) (v : alloc.vec.Vec U64) (h : Ps n.val y v.val)
include h
theorem product_spec {l a b} (x z : Slice U64) (ha : HasP l a n.val) (hb : HasP l b n.val) (ex : x.val = words l a) (ez : z.val = words l b) :
    terms.primes_loop1_loop0 ⟨0#usize, n⟩ v x z ⦃ r => Ps n.val (fun i => y i + wordAt Fp l a i * wordAt Fp l b i) r.val ⦄ := by
  unfold terms.primes_loop1_loop0
  refine all_words _ n v h (fun i it it' o hi e hl eo => ?_) fun it it' o e => ?_ <;>
    simp only [terms.primes_loop1_loop0.body, e, bind_tc_ok]
  · refine spec_bind (word_is o v h i hi hl eo) fun p hp => spec_bind (lane_is ha x ex i hi) fun q hq => ?_
    refine spec_bind (lane_is hb z ez i hi) fun r hr => spec_bind (mulP q r hq hr) fun s hs => spec_bind (addP p s hp hs) fun t ht => ?_
    exact put_word o i t (by rw [hl, h.1]; exact hi) (f := fun w => ok (cont (it', w))) fun w ew => (spec_ok _).2 ⟨t, w, ht, rfl, ew⟩
  · exact (spec_ok _).2 rfl
theorem products_spec (s : store.Store) (f : Form) (hf : ∀ a ∈ formWires f, HasP s.points.val a n.val) :
    terms.primes_loop1 ⟨0#usize, f.products.len⟩ s n f.products v ⦃ r => Ps n.val (fun i => y i +
      (f.products.val.map fun a => wordAt Fp s.points.val a.1.val i * wordAt Fp s.points.val a.2.val i).sum) r.val ⦄ := by
  unfold terms.primes_loop1
  refine index_loop _ (fun k (o : alloc.vec.Vec U64) => Ps n.val (fun i => y i +
    ((f.products.val.take k).map fun a => wordAt Fp s.points.val a.1.val i * wordAt Fp s.points.val a.2.val i).sum) o.val) _ _ _ _ (by simp)
    (by simpa using h) ?_ ?_
  · intro t it it' o ht e ho
    have ht : t.val < f.products.val.length := by simpa using ht
    obtain ⟨m1, m2⟩ := product_wires ht
    simp only [terms.primes_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ t ht) ?_
    rintro ⟨a, b⟩ ea
    rw [← ea] at m1 m2
    refine words_at s a (hf _ m1).1.1 fun x ex => spec_bind (alloc.vec.Vec.index_usize_spec _ t ht) ?_
    rintro ⟨a', b'⟩ ea'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ea'.trans ea.symm)
    refine words_at s b' (hf _ m2).1.1 fun z ez => spec_bind (product_spec n o ho x z (hf _ m1) (hf _ m2) ex ez) fun o' ho' => ?_
    refine (spec_ok _).2 ⟨_, rfl, ho'.congr fun i _ => ?_⟩
    simp only [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, add_assoc, ← ea]
  · intro it it' o e ho
    simp only [terms.primes_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
theorem linear_spec (s : store.Store) (a : Wire) (ha : HasP s.points.val a.val n.val) :
    terms.primes_loop4 ⟨0#usize, n⟩ s a v ⦃ r => Ps n.val (fun i => y i + wordAt Fp s.points.val a.val i) r.val ⦄ := by
  unfold terms.primes_loop4
  refine all_words _ n v h (fun i it it' o hi e hl eo => ?_) fun it it' o e => ?_ <;>
    simp only [terms.primes_loop4.body, e, bind_tc_ok]
  · refine spec_bind (word_is o v h i hi hl eo) fun p hp => words_at s a ha.1.1 fun x ex => ?_
    refine spec_bind (lane_is ha x ex i hi) fun q hq => spec_bind (addP p q hp hq) fun t ht => ?_
    exact put_word o i t (by rw [hl, h.1]; exact hi) (f := fun w => ok (cont (it', w))) fun w ew => (spec_ok _).2 ⟨t, w, ht, rfl, ew⟩
  · exact (spec_ok _).2 rfl
theorem scale_spec (w : U64) (hw : w.val < wideP) : terms.primes_loop3 ⟨0#usize, n⟩ w v ⦃ r => Ps n.val (fun i => y i * resP w) r.val ⦄ := by
  unfold terms.primes_loop3
  refine all_words _ n v h (fun i it it' o hi e hl eo => ?_) fun it it' o e => ?_ <;>
    simp only [terms.primes_loop3.body, e, bind_tc_ok]
  · refine spec_bind (word_is o v h i hi hl eo) fun p hp => spec_bind (mulP p w hp (isP_self hw)) fun t ht => ?_
    exact put_word o i t (by rw [hl, h.1]; exact hi) (f := fun w => ok (cont (it', w))) fun w ew => (spec_ok _).2 ⟨t, w, ht, rfl, ew⟩
  · exact (spec_ok _).2 rfl
/-- The mask and the weight. -/
theorem finish_spec (mask : store.Data) (hm : mask = .None ∨ HasP [mask] 0 n.val) (w : U64) (hw : w.val < wideP) :
    (do let s ← store.Data.wide mask
        let o ← terms.primes_loop2 ⟨0#usize, Slice.len s⟩ mask v
        terms.primes_loop3 ⟨0#usize, n⟩ w o) ⦃ r => RedP r.val ∧
      r.val.map resP = (List.range n.val).map fun i => (y i - wordAt Fp [mask] 0 i) * resP w ⦄ := by
  refine spec_bind (wide_spec mask) fun s es => spec_bind (Pₘ := fun o => Ps n.val (fun i => y i - wordAt Fp [mask] 0 i) o.val) ?_ fun o ho => ?_
  · unfold terms.primes_loop2
    obtain rfl | hm := hm
    · refine spec_mono (word_loop (·.val) _ (fun _ _ => True) s.len v (fun i _ _ _ hi => by simp [es, wideOf] at hi)
        (fun it it' o e => by simp only [terms.primes_loop2.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl) (by simp [es, wideOf])) fun o k => ?_
      refine ⟨k.1.trans h.1, fun i hi => ?_⟩
      rw [k.2.2 i (by simp [es, wideOf])]
      simpa [wordAt, words, nats] using h.2 i hi
    · have e : s.len = n := UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, es, ← words_one, hm.1.2])
      rw [e]
      refine all_words _ n v h (fun i it it' o hi e hl eo => ?_) fun it it' o e => ?_ <;>
        simp only [terms.primes_loop2.body, e, bind_tc_ok]
      · refine spec_bind (word_is o v h i hi hl eo) fun p hp => spec_bind (wide_spec mask) fun x ex => ?_
        refine spec_bind (lane_is hm x (ex.trans (words_one _).symm) i hi) fun q hq => spec_bind (subP p q hp hq) fun t ht => ?_
        exact put_word o i t (by rw [hl, h.1]; exact hi) (f := fun w => ok (cont (it', w))) fun w ew => (spec_ok _).2 ⟨t, w, ht, rfl, ew⟩
      · exact (spec_ok _).2 rfl
  · refine spec_mono (scale_spec n o ho w hw) fun r k => ⟨redP_of fun i hi => (k.2 i (k.1 ▸ hi)).1, ?_⟩
    refine List.ext_getElem (by simp [k.1]) fun i h1 h2 => ?_
    have hi : i < r.val.length := by simpa using h1
    have := (k.2 i (k.1 ▸ hi)).2
    rw [getElem!_pos r.val i hi] at this
    simpa using this
omit h

theorem form_spec (s : store.Store) (t : Step) (handed mask : store.Data) (w : U64) (hw : w.val < wideP) (f : Form) (ef : t.form = some f)
    (hf : ∀ a ∈ formWires f, HasP s.points.val a t.count.val)
    (hs : ∀ a ∈ f.star, t.count.val ≤ 256 ∧ ∃ p ≤ 32, HasP s.points.val a.1.val (256 * p) ∧ HasP s.points.val a.2.val (256 * p))
    (hm : mask = .None ∨ HasP [mask] 0 t.count.val) : terms.primes s t handed mask w ⦃ r => RedP r.val ∧ r.val.map resP =
      (List.range t.count.val).map fun i => (formAt (wordAt Fp s.points.val) (polys 1 s.points.val) f i - wordAt Fp [mask] 0 i) * resP w ⦄ := by
  unfold terms.primes
  simp only [ef]
  refine spec_bind (Pₘ := fun o => Ps t.count.val (fun i => f.star.elim 0 fun a => starAt (polys 1 s.points.val a)
    (wordAt Fp s.points.val a.1.val) (wordAt Fp s.points.val a.2.val) (i / 256) (i % 256)) o.val) ?_ fun o ho => ?_
  · cases c : f.star with
    | none =>
      refine spec_mono (fromElem_spec _ _ rfl t.count) fun o eo => ⟨by simp [eo], fun i hi => ?_⟩
      rw [eo]
      exact isP_of_val (n := 0) (replicate_zero rfl _ _) wideP_pos |>.imp id fun e => e.trans Nat.cast_zero
    | some a =>
      obtain ⟨a, b⟩ := a
      obtain ⟨hc, p, hp, h1, h2⟩ := hs _ c
      refine words_at s a h1.1.1 fun x ex => words_at s b h2.1.1 fun z ez => ?_
      have lz : z.val.length / 256 = p := by rw [ez, h2.1.2]; omega
      refine spec_mono (starP_spec x z t.count (ex ▸ h1.2) (ez ▸ h2.2) (lz ▸ hp) (by rw [lz, ex, h1.1.2]) hc) fun o k => ⟨k.1, fun i hi => ?_⟩
      have := k.2 i hi
      simp only [Option.elim, polys, wordAt_eq, Nat.div_one, ← ex, ← ez]
      rcases Nat.lt_or_ge i 256 with c | c
      · rwa [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]
      · omega
  refine spec_bind (products_spec t.count o ho s f hf) fun o1 h1 => ?_
  cases c : f.linear with
  | none => exact spec_mono (finish_spec t.count o1 h1 mask hm w hw) fun r k => by simpa only [formAt, c, Option.elim, add_zero] using k
  | some a =>
    refine spec_bind (linear_spec t.count o1 h1 s a (hf _ (linear_wire c))) fun o2 h2 => ?_
    exact spec_mono (finish_spec t.count o2 h2 mask hm w hw) fun r k => by simpa only [formAt, c, Option.elim] using k

theorem els_get {l : List prime.Six} (h : RedSix l) {i : ℕ} (hi : i < l.length) : IsSix l[i] ((elsSix l).getD i 0) :=
  ⟨h _ (List.getElem_mem hi), by simp [elsSix, List.getD_eq_getElem?_getD, hi]⟩
theorem whole_spec (W : Words64) (w : U64) (hw : w.val < wideP) (x y : Slice prime.Six) (out : alloc.vec.Vec U64) (ho : out.val = [])
    (hl : x.val.length < cap) (hx : RedSix x.val) (hy : RedSix y.val) (hm : y.val = [] ∨ y.val.length = x.val.length) :
    terms.primes_loop0 ⟨0#usize, x.len⟩ w x y out ⦃ r => nats r.val =
      (List.range x.val.length).flatMap fun i => sixCoeffs (((elsSix x.val).getD i 0 - (elsSix y.val).getD i 0) * inSix (resP w)) ⦄ := by
  have M := umax W
  rw [cap_eq] at hl
  unfold terms.primes_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec U64) => o.val.length = 6 * k ∧ nats o.val =
    (List.range k).flatMap fun i => sixCoeffs (((elsSix x.val).getD i 0 - (elsSix y.val).getD i 0) * inSix (resP w))) _ _ _ _ (by simp)
    (by simp [ho, nats]) ?_ ?_
  · rintro i it it' o hi e ⟨l, h⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [terms.primes_loop0.body, e, bind_tc_ok]
    refine spec_bind (core.slice.Slice.is_empty_spec y) fun b hb => ?_
    refine spec_bind (Pₘ := fun v => IsSix v ((elsSix x.val).getD i.val 0 - (elsSix y.val).getD i.val 0)) ?_ fun v hv => ?_
    · split <;> rename_i c
      · have : y.val = [] := by simpa [hb] using c
        exact spec_mono (Slice.index_usize_spec x i hi) fun r er => by simpa [this, elsSix, er] using els_get hx hi
      · have : y.val.length = x.val.length := hm.resolve_left (by simpa [hb] using c)
        refine spec_bind (Slice.index_usize_spec x i hi) fun a ea => spec_bind (Slice.index_usize_spec y i (hi.trans_eq this.symm)) fun b eb => ?_
        exact minusSix a b (ea ▸ els_get hx hi) (eb ▸ els_get hy (hi.trans_eq this.symm))
    refine spec_bind (scaleSix v w hv (isP_self hw)) fun u hu => ?_
    simp only [lift, bind_tc_ok]
    have lu : u.val.length = 6 := u.property
    refine spec_bind (extend_spec' core.clone.CloneU64 (fun _ => rfl) o _ (by simp [lu]; omega)) fun o' eo => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · simp [eo, lu]; omega
    · rw [eo, nats_append, h, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← hu.2, sixCoeffs_elSix u hu.1]; simp
  · rintro it it' o e ⟨-, h⟩
    simp only [terms.primes_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
end Terms

theorem termsP_holds : TermsP := by
  refine fun W s t handed mask w hc hw => ⟨fun f ef => Terms.form_spec s t handed mask w hw f ef, ?_⟩
  rintro ef x y rfl hl hx hy hm
  have M := umax W
  rw [cap_eq] at hc
  unfold terms.primes
  simp only [ef]
  refine spec_bind (six_spec _) fun a ea => spec_bind (six_spec mask) fun b eb => ?_
  have ea : a.val = x.val := ea
  have eb : b.val = y.val := by obtain ⟨rfl, e⟩ | ⟨rfl, -⟩ := hm; exacts [eb.trans e.symm, eb]
  step as ⟨i, hi⟩
  rw [← ea, ← eb]
  exact Terms.whole_spec W w hw a b _ rfl (ea ▸ hl) (ea ▸ hx) (eb ▸ hy) (by rw [ea, eb]; exact hm.imp (·.2) (·.2))

end Refine.SeedEngine.Batch.Words.Primes
