import Refine.SeedEngine.Proof.Large
import Refine.SeedEngine.Proof.Rings.Words
import Refine.SeedEngine.Proof.Primes.TermClaims
/-! # Loops on residues modulo the large prime -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Larges
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Words.Rings Refine.SeedEngine.Proof.Residue
open seed_engine.program hiding Ring Unit

/-- The c words l are the residues y. -/
def Ls (c : ℕ) (y : ℕ → Large.Fp) (l : List U64) : Prop := l.length = c ∧ ∀ i < c, Large.IsP l[i]! (y i)
/-- Vector w holds count residues. -/
def HasL (l : List store.Data) (w count : ℕ) : Prop := HasWords l w count ∧ Large.RedP (words l w)
theorem Ls.congr {c y y' l} (h : Ls c y l) (e : ∀ i < c, y i = y' i) : Ls c y' l := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem Ls.red {c y l} (h : Ls c y l) : Large.RedP l := Large.redP_of fun i hi => (h.2 i (h.1 ▸ hi)).1
theorem Ls.map {c y l} (h : Ls c y l) : l.map Large.resP = (List.range c).map y := by
  refine List.ext_getElem (by simp [h.1]) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h1
  have := (h.2 i (h.1 ▸ hi)).2
  rw [getElem!_pos l i hi] at this
  simpa using this
theorem ls_self {l : List U64} (h : Large.RedP l) : Ls l.length (fun i => Large.resP l[i]!) l :=
  ⟨rfl, fun i _ => Large.isP_self (Large.redP_get h i)⟩
theorem wordAt_eq (l : List store.Data) (w : ℕ) : wordAt Large.Fp l w = fun i => Large.resP (words l w)[i]! :=
  funext fun i => by rw [wordAt, nats_get, Large.resP]
theorem HasL.ls {l w c} (h : HasL l w c) : Ls c (wordAt Large.Fp l w) (words l w) := by
  rw [wordAt_eq, ← h.1.2]; exact ls_self h.2
theorem lane_is {c y} {a : Slice U64} (h : Ls c y a.val) (i : Usize) (hi : i.val < c) :
    Slice.index_usize a i ⦃ r => Large.IsP r (y i.val) ⦄ :=
  spec_mono (slice_at_spec a i (h.1 ▸ hi)) fun r er => er ▸ h.2 _ hi
theorem word_is {c y} (x v : Slice U64) (h : Ls c y v.val) (i : Usize) (hi : i.val < c) (hl : x.val.length = v.val.length)
    (e : x.val[i.val]! = v.val[i.val]!) : Slice.index_usize x i ⦃ r => Large.IsP r (y i.val) ⦄ :=
  spec_mono (slice_at_spec x i (by rw [hl, h.1]; exact hi)) fun r er => by rw [er, e]; exact h.2 _ hi
theorem put_lane {β : Type} (x : Slice U64) (i : Usize) (u : U64) (h : i.val < x.val.length) {f : Slice U64 → Result β}
    {post : β → Prop} (hf : ∀ y : Slice U64, y.val = x.val.set i.val u → f y ⦃ post ⦄) : (do let s ← Slice.update x i u; f s) ⦃ post ⦄ :=
  spec_bind (Slice.update_spec x i u h) fun y e => hf y (by rw [e]; simp)
/-- A loop over the first n words. -/
theorem some_words {σ : Type} (val : σ → List U64) {c} {y z : ℕ → Large.Fp} (body : Span × σ → Result (ControlFlow (Span × σ) σ))
    (n : Usize) (v : σ) (h : Ls c y (val v)) (hn : n.val ≤ c)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → (val x).length = (val v).length →
      (val x)[i.val]! = (val v)[i.val]! → body (it, x) ⦃ r => ∃ u w, Large.IsP u (z i.val) ∧ r = cont (it', w) ∧ val w = (val x).set i.val u ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => Ls c (fun i => if i < n.val then z i else y i) (val r) ⦄ :=
  spec_mono (word_loop val body (fun i u => Large.IsP u (z i)) n v hs hd (h.1 ▸ hn)) fun _ k => ⟨k.1.trans h.1, fun i hi => by
    dsimp only
    split
    · next c => exact k.2.1 i c
    · next c => rw [k.2.2 i (by omega)]; exact h.2 i hi⟩

variable {c : ℕ} {y z w : ℕ → Large.Fp}
theorem len_eq {x : Slice U64} (h : Ls c y x.val) : x.len.val = c := by simpa using h.1
theorem add_residues_spec (x a : Slice U64) (hx : Ls c y x.val) (ha : Ls c z a.val) :
    terms.large.add_residues x a ⦃ r => Ls c (fun i => y i + z i) r.val ⦄ := by
  unfold terms.large.add_residues terms.large.add_residues_loop
  have e0 := len_eq hx
  refine spec_mono (some_words (·.val) (z := fun i => y i + z i) _ x.len x hx e0.le (fun i it it' o hi e hl eo => ?_) fun it it' o e => ?_)
    fun r k => k.congr fun i hi => if_pos (e0 ▸ hi)
  all_goals simp only [terms.large.add_residues_loop.body, e, bind_tc_ok]
  · rw [e0] at hi
    refine spec_bind (word_is o x hx i hi hl eo) fun p hp => spec_bind (lane_is ha i hi) fun q hq => ?_
    refine spec_bind (Large.addP p q hp hq) fun t ht => ?_
    exact put_lane o i t (by rw [hl, hx.1]; exact hi) (f := fun w => ok (cont (it', w))) fun w ew => (spec_ok _).2 ⟨t, w, ht, rfl, ew⟩
  · exact (spec_ok _).2 rfl
/-- The first d words lose the residues of a. -/
theorem take_residues_spec {d} (x a : Slice U64) (hx : Ls c y x.val) (ha : Ls d z a.val) (hd : d ≤ c) :
    terms.large.take_residues x a ⦃ r => Ls c (fun i => if i < d then y i - z i else y i) r.val ⦄ := by
  unfold terms.large.take_residues terms.large.take_residues_loop
  have e0 := len_eq ha
  refine spec_mono (some_words (·.val) (z := fun i => y i - z i) _ a.len x hx (e0 ▸ hd) (fun i it it' o hi e hl eo => ?_) fun it it' o e => ?_)
    fun r k => k.congr fun i hi => by rw [e0]
  all_goals simp only [terms.large.take_residues_loop.body, e, bind_tc_ok]
  · rw [e0] at hi
    refine spec_bind (word_is o x hx i (by omega) hl eo) fun p hp => spec_bind (lane_is ha i hi) fun q hq => ?_
    refine spec_bind (Large.subP p q hp hq) fun t ht => ?_
    exact put_lane o i t (by rw [hl, hx.1]; omega) (f := fun w => ok (cont (it', w))) fun w ew => (spec_ok _).2 ⟨t, w, ht, rfl, ew⟩
  · exact (spec_ok _).2 rfl
theorem take_all (x a : Slice U64) (hx : Ls c y x.val) (ha : Ls c z a.val) :
    terms.large.take_residues x a ⦃ r => Ls c (fun i => y i - z i) r.val ⦄ :=
  spec_mono (take_residues_spec x a hx ha le_rfl) fun _ k => k.congr fun _ hi => if_pos hi
theorem add_lanes_spec (x a b : Slice U64) (hx : Ls c y x.val) (ha : Ls c z a.val) (hb : Ls c w b.val) :
    terms.large.add_lanes x a b ⦃ r => Ls c (fun i => y i + z i * w i) r.val ⦄ := by
  unfold terms.large.add_lanes terms.large.add_lanes_loop
  have e0 := len_eq hx
  refine spec_mono (some_words (·.val) (z := fun i => y i + z i * w i) _ x.len x hx e0.le (fun i it it' o hi e hl eo => ?_) fun it it' o e => ?_)
    fun r k => k.congr fun i hi => if_pos (e0 ▸ hi)
  all_goals simp only [terms.large.add_lanes_loop.body, e, bind_tc_ok]
  · rw [e0] at hi
    refine spec_bind (word_is o x hx i hi hl eo) fun p hp => spec_bind (lane_is ha i hi) fun q hq => ?_
    refine spec_bind (lane_is hb i hi) fun r hr => spec_bind (Large.mulP q r hq hr) fun s hs => spec_bind (Large.addP p s hp hs) fun t ht => ?_
    exact put_lane o i t (by rw [hl, hx.1]; exact hi) (f := fun w => ok (cont (it', w))) fun w ew => (spec_ok _).2 ⟨t, w, ht, rfl, ew⟩
  · exact (spec_ok _).2 rfl
theorem scale_spec (v : alloc.vec.Vec U64) (h : Ls c y v.val) (k : U64) {a} (hk : Large.IsP k a) :
    terms.large.term_loop ⟨0#usize, v.len⟩ k v ⦃ r => Ls c (fun i => y i * a) r.val ⦄ := by
  unfold terms.large.term_loop
  have e0 : v.len.val = c := by simpa using h.1
  refine spec_mono (some_words (·.val) (z := fun i => y i * a) _ v.len v h e0.le (fun i it it' o hi e hl eo => ?_) fun it it' o e => ?_)
    fun r k => k.congr fun i hi => if_pos (e0 ▸ hi)
  all_goals simp only [terms.large.term_loop.body, e, bind_tc_ok]
  · rw [e0] at hi
    refine spec_bind (cell_spec o i (by rw [hl, h.1]; exact hi)) fun p ep => ?_
    refine spec_bind (Large.mulP p k (by rw [ep, eo]; exact h.2 _ hi) hk) fun t ht => ?_
    exact put_word o i t (by rw [hl, h.1]; exact hi) (f := fun w => ok (cont (it', w))) fun w ew => (spec_ok _).2 ⟨t, w, ht, rfl, ew⟩
  · exact (spec_ok _).2 rfl

/-! ## The star -/
theorem add_products_spec (sum : U64) {a} (h : Large.IsP sum a) (x s : Slice U64) (n : Usize) (hx : Large.RedP x.val) (hs : Large.RedP s.val)
    (hn : n.val ≤ 256) (lx : n.val ≤ x.val.length) (ls : n.val ≤ s.val.length) : terms.large.add_products sum x s n ⦃ r =>
      Large.IsP r (a + ∑ b ∈ range n.val, Large.resP x.val[b]! * Large.resP s.val[b]!) ⦄ := by
  unfold terms.large.add_products terms.large.add_products_loop
  simp only [lift, bind_tc_ok]
  have p49 : Large.P < 2 ^ 49 := by decide
  refine spec_bind (Pₘ := fun r => r.val ≤ 2 ^ 49 + n.val * 2 ^ 98 ∧
    (r.val : Large.Fp) = a + ∑ b ∈ range n.val, Large.resP x.val[b]! * Large.resP s.val[b]!) ?_ fun r hr => ?_
  · refine index_loop _ (fun k (r : U128) => r.val ≤ 2 ^ 49 + k * 2 ^ 98 ∧
      (r.val : Large.Fp) = a + ∑ b ∈ range k, Large.resP x.val[b]! * Large.resP s.val[b]!) _ _ _ _ (by simp) ?_ ?_ ?_
    · have : (UScalar.cast .U128 sum).val = sum.val := by simp
      rw [this]
      exact ⟨by have := h.1; omega, by simpa [Large.resP] using h.2⟩
    · rintro b it it' r hb e ⟨h1, h2⟩
      have hb : b.val < n.val := hb
      simp only [terms.large.add_products_loop.body, e, lift, bind_tc_ok]
      refine spec_bind (slice_at_spec x b (by omega)) fun u eu => spec_bind (slice_at_spec s b (by omega)) fun v ev => ?_
      have := Large.mul_lt_P (eu ▸ Large.redP_get hx b.val) (ev ▸ Large.redP_get hs b.val : v.val < _)
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [Large.add_mul_wide _ _ _ (by omega), sum_range_succ, ← add_assoc, ← h2, ← eu, ← ev]
      exact ⟨by omega, by rw [Nat.cast_add, Nat.cast_mul]; rfl⟩
    · intro it it' r e hr
      simp only [terms.large.add_products_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · exact hr.2 ▸ Large.reduceP r (by have := hr.1; omega)
/-- The signs of one pair of polynomials. -/
theorem split_pair {R : Type} [CommRing R] (x s : ℕ → R) {i : ℕ} (hi : i < 256) :
    ∑ b ∈ range 256, (if b + i < 256 then 1 else -1) * x ((b + i) % 256) * s b =
      ∑ b ∈ range (256 - i), x (i + b) * s b - ∑ b ∈ range i, x b * s (256 - i + b) := by
  conv_lhs => rw [show 256 = 256 - i + i by omega, sum_range_add]
  rw [show 256 - i + i = 256 by omega, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1 <;> refine sum_congr rfl fun b hb => ?_ <;> have hb := mem_range.1 hb
  · rw [if_pos (by omega), one_mul, Nat.mod_eq_of_lt (by omega), add_comm]
  · rw [if_neg (by omega), show (256 - i + b + i) % 256 = b by omega]; ring
theorem coefficient_spec (first : U64) {a} (h : Large.IsP first a) (x s : Slice U64) (i : Usize) (hx : Large.RedP x.val) (hs : Large.RedP s.val)
    (lx : 256 * (s.val.length / 256) ≤ x.val.length) (hi : i.val < 256) : terms.large.coefficient first x s i ⦃ r =>
      Large.IsP r (a + starAt (s.val.length / 256) (fun k => Large.resP x.val[k]!) (fun k => Large.resP s.val[k]!) 0 i.val) ⦄ := by
  unfold terms.large.coefficient terms.large.coefficient_loop
  step as ⟨p, ep⟩
  have ep : p.val = s.val.length / 256 := by simpa using ep
  have := x.property
  refine spec_bind (Pₘ := fun r => ∃ u v, Large.IsP r.1 u ∧ Large.IsP r.2 v ∧
    u - v = a + starAt p.val (fun k => Large.resP x.val[k]!) (fun k => Large.resP s.val[k]!) 0 i.val) ?_ ?_
  · refine index_loop _ (fun k (r : U64 × U64) => ∃ u v, Large.IsP r.1 u ∧ Large.IsP r.2 v ∧ u - v = a + ∑ l ∈ range k, ∑ b ∈ range 256,
      (if b + i.val < 256 then 1 else -1) * Large.resP x.val[256 * (p.val * 0 + l) + (b + i.val) % 256]! * Large.resP s.val[256 * l + b]!)
      _ _ _ _ (by simp) ⟨a, 0, h, Large.isP_zero, by simp⟩ ?_ ?_
    · rintro l it it' ⟨r1, r2⟩ hl e ⟨u, v, hu, hv, huv⟩
      have hl : l.val < p.val := hl
      simp only [terms.large.coefficient_loop.body, e, bind_tc_ok]
      step as ⟨a1, h1⟩
      step as ⟨a2, h2⟩
      step as ⟨a3, h3⟩
      step as ⟨x1, ex, lx1⟩
      step as ⟨a4, h4⟩
      step as ⟨a5, h5⟩
      step as ⟨a6, h6⟩
      step as ⟨s1, es, ls1⟩
      have lx1 : x1.val.length = 256 := by have : x1.val.length = _ := lx1; omega
      have ls1 : s1.val.length = 256 := by have : s1.val.length = _ := ls1; omega
      have sub : ∀ {v : List U64} {a b}, Large.RedP v → Large.RedP (v.slice a b) :=
        fun h y hy => h y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
      have rx : Large.RedP x1.val := ex ▸ sub hx
      have rs : Large.RedP s1.val := es ▸ sub hs
      step as ⟨x2, ex2, lx2⟩
      step as ⟨m, hm⟩
      refine spec_bind (add_products_spec r1 hu x2 s1 m (fun y hy => rx y (List.mem_of_mem_drop (ex2 ▸ hy))) rs (by omega)
        (by rw [ex2]; simp; omega) (by omega)) fun r1' k1 => ?_
      step as ⟨m', hm'⟩
      step as ⟨s2, es2, ls2⟩
      refine spec_bind (add_products_spec r2 hv x1 s2 i rx (fun y hy => rs y (List.mem_of_mem_drop (es2 ▸ hy))) (by omega) (by omega)
        (by rw [es2]; simp; omega)) fun r2' k2 => (spec_ok _).2 ⟨_, rfl, _, _, k1, k2, ?_⟩
      have pair := split_pair (fun k => Large.resP x1.val[k]!) (fun k => Large.resP s1.val[k]!) hi
      rw [sum_range_succ, ← add_assoc, ← huv, add_sub_add_comm]
      refine congrArg (u - v + ·) ?_
      rw [hm, ex2, es2, hm']
      simp only [List.getElem!_drop]
      refine pair.symm.trans ?_
      refine sum_congr rfl fun b hb => ?_
      have hb := mem_range.1 hb
      rw [ex, es, List.getElem!_slice _ _ _ _ (by omega), List.getElem!_slice _ _ _ _ (by omega), h1, h4, mul_zero, zero_add]
    · intro it it' r e hr
      simp only [terms.large.coefficient_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · rintro ⟨r1, r2⟩ ⟨u, v, hu, hv, huv⟩
    simp only [lift, bind_tc_ok, uncurry_apply_pair]
    have e1 : (UScalar.cast .U128 r1).val = r1.val := by simp
    have p49 : Large.P < 2 ^ 49 := by decide
    refine spec_bind (Large.reduceP _ (by have : r1.val < Large.P := hu.1; rw [e1]; omega)) fun t ht => ?_
    rw [e1, show ((r1.val : ℕ) : Large.Fp) = u from hu.2] at ht
    rw [← ep, ← huv]
    exact Large.subP t r2 ht hv
theorem add_star_spec (out x s : Slice U64) (h : Ls c y out.val) (hc : c ≤ 256) (hx : Large.RedP x.val) (hs : Large.RedP s.val)
    (lx : 256 * (s.val.length / 256) ≤ x.val.length) : terms.large.add_star out x s ⦃ r => Ls c (fun i => y i +
      starAt (s.val.length / 256) (fun k => Large.resP x.val[k]!) (fun k => Large.resP s.val[k]!) 0 i) r.val ⦄ := by
  unfold terms.large.add_star terms.large.add_star_loop
  have e0 := len_eq h
  refine spec_mono (some_words (·.val) (z := fun i => y i + starAt (s.val.length / 256) (fun k => Large.resP x.val[k]!)
    (fun k => Large.resP s.val[k]!) 0 i) _ out.len out h e0.le (fun i it it' o hi e hl eo => ?_) fun it it' o e => ?_)
    fun r k => k.congr fun i hi => if_pos (e0 ▸ hi)
  all_goals simp only [terms.large.add_star_loop.body, e, bind_tc_ok]
  · rw [e0] at hi
    refine spec_bind (word_is o out h i hi hl eo) fun p hp => spec_bind (coefficient_spec p hp x s i hx hs lx (by omega)) fun t ht => ?_
    exact put_lane o i t (by rw [hl, h.1]; exact hi) (f := fun w => ok (cont (it', w))) fun w ew => (spec_ok _).2 ⟨t, w, ht, rfl, ew⟩
  · exact (spec_ok _).2 rfl

/-! ## Forms -/
theorem products_spec (s : store.Store) (l : alloc.vec.Vec (Wire × Wire)) (n : Usize) (hn : n.val ≤ l.val.length)
    (hf : ∀ a ∈ l.val.take n.val, HasL s.points.val a.1.val c ∧ HasL s.points.val a.2.val c) (v : alloc.vec.Vec U64) (h : Ls c y v.val) :
    terms.large.evaluate_loop ⟨0#usize, n⟩ s l v ⦃ r => Ls c (fun i => y i +
      ((l.val.take n.val).map fun a => wordAt Large.Fp s.points.val a.1.val i * wordAt Large.Fp s.points.val a.2.val i).sum) r.val ⦄ := by
  unfold terms.large.evaluate_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U64) => Ls c (fun i => y i +
    ((l.val.take k).map fun a => wordAt Large.Fp s.points.val a.1.val i * wordAt Large.Fp s.points.val a.2.val i).sum) o.val) _ _ _ _ (by simp)
    (by simpa using h) ?_ ?_
  · intro t it it' o ht e ho
    have ht : t.val < n.val := ht
    have ht' : t.val < l.val.length := by omega
    obtain ⟨m1, m2⟩ := hf l.val[t.val] (List.mem_take_iff_getElem.2 ⟨t.val, by omega, rfl⟩)
    simp only [terms.large.evaluate_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ t ht') ?_
    rintro ⟨a, b⟩ ea
    rw [← ea] at m1 m2
    simp only [uncurry_apply_pair, lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    refine words_at s a m1.1.1 fun x ex => words_at s b m2.1.1 fun z ez => ?_
    refine spec_bind (add_lanes_spec _ x z ho (ex ▸ m1.ls) (ez ▸ m2.ls)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'.congr fun i _ => ?_⟩
    simp only [List.take_succ_eq_append_getElem ht', List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, add_assoc, ← ea]
  · intro it it' o e ho
    simp only [terms.large.evaluate_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
/-- The points of a form, or of its linear part alone. -/
theorem evaluate_spec (s : store.Store) (n : Usize) (f : Form) (products : Bool) (hl : ∀ a ∈ f.linear, HasL s.points.val a.val n.val)
    (hp : products = true → (∀ a ∈ f.products.val, HasL s.points.val a.1.val n.val ∧ HasL s.points.val a.2.val n.val) ∧
      ∀ a ∈ f.star, n.val ≤ 256 ∧ ∃ p, HasL s.points.val a.1.val (256 * p) ∧ HasL s.points.val a.2.val (256 * p)) :
    terms.large.evaluate s n f products ⦃ r => Ls n.val (fun i => if products then formAt (wordAt Large.Fp s.points.val) (polys 1 s.points.val) f i
      else f.linear.elim 0 fun a => wordAt Large.Fp s.points.val a.val i) r.val ⦄ := by
  unfold terms.large.evaluate
  refine spec_bind (fromElem_spec _ _ rfl n) fun o eo => ?_
  refine spec_bind (Pₘ := fun r => Ls n.val (fun i => f.linear.elim 0 fun a => wordAt Large.Fp s.points.val a.val i) r.val) ?_ fun o1 h1 => ?_
  · cases c : f.linear with
    | none =>
      refine (spec_ok _).2 ⟨by simp [eo], fun i hi => ?_⟩
      rw [eo, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]
      exact Large.isP_zero
    | some a =>
      have ha := hl a c
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      refine words_at s a ha.1.1 fun x ex => ?_
      step as ⟨r, er⟩
      · have : o.slice.val = o.val := rfl
        simp [this, eo, ex, ha.1.2]
      · simpa [er, ex] using ha.ls
  cases products
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    refine spec_bind (products_spec s f.products 0#usize (by simp) (by simp) o1 h1) fun o2 h2 => ?_
    split <;> exact (spec_ok _).2 (by simpa using h2)
  · obtain ⟨h1', h2'⟩ := hp rfl
    simp only [if_true, bind_tc_ok]
    refine spec_bind (products_spec s f.products f.products.len (by simp) (by simpa using h1') o1 h1) fun o2 h2 => ?_
    split
    · next c => exact (spec_ok _).2 (h2.congr fun i _ => by simp [formAt, c, add_comm])
    · next p c =>
      obtain ⟨a, b⟩ := p
      obtain ⟨hc, p, k1, k2⟩ := h2' _ c
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      refine words_at s a k1.1.1 fun x ex => words_at s b k2.1.1 fun z ez => ?_
      have lz : z.val.length / 256 = p := by rw [ez, k2.1.2]; omega
      refine spec_bind (add_star_spec _ x z h2 hc (ex ▸ k1.2) (ez ▸ k2.2) (by rw [lz, ex, k1.1.2])) fun o3 h3 => (spec_ok _).2 ?_
      refine h3.congr fun i hi => ?_
      simp only [formAt, c, Option.elim, polys, wordAt_eq, Nat.div_one, ← ex, ← ez, Nat.div_eq_of_lt (show i < 256 by omega),
        Nat.mod_eq_of_lt (show i < 256 by omega), alloc.vec.Vec.len_val, alloc.vec.Vec.length, List.take_length]
      ring

end Refine.SeedEngine.Batch.Words.Larges
