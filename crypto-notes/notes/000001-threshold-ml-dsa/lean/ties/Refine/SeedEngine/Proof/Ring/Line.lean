import Refine.SeedEngine.Proof.Ring.Glue
import Refine.SeedEngine.Proof.Ring.Rows
import Refine.SeedEngine.Proof.Lam
import Refine.SeedEngine.Proof.Ring.StarAt
/-! # The weighted rows of one line -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blocks Parts Factor blend inSlot)
open Refine.SeedEngine.Batch.Check.Wide
open Refine.Mldsa (Gives read)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
variable {w n : ℕ} {val : W → ℕ} {P : Plan} {f : Folds} {s : store.Store}

/-- An equation modulo 2^k holds in the check ring after the factor 2^(n - k). -/
theorem lift_low {m k : ℕ} (hm : Degree m) (h1 : 1 ≤ n) (hk : k ≤ n) : ∃ (Q : Type) (_ : CommRing Q) (π : Lam n →+* Q) (ψ : GR m k →+* Q),
    (∀ g, ψ (along (genG m k) m g) = π (along (zetaL m n) m g)) ∧ ∀ a b, π a = π b → 2 ^ (n - k) * a = 2 ^ (n - k) * b := by
  let J : Ideal (Lam n) := Ideal.span {2 ^ k}
  let π := Ideal.Quotient.mk J
  have z : ((2 ^ k : ℕ) : Lam n ⧸ J) = 0 := by
    rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  refine ⟨_, _, π, AdjoinRoot.lift (ZMod.castHom (ringChar.dvd z) _) (π (zetaL m n)) ?_, fun g => ?_, fun a b e => ?_⟩
  · rw [← Polynomial.coe_eval₂RingHom, modulusE_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, ← modulusE_map, (zetaL_spec hm h1).1, map_zero]
  · rw [along_map, along_map, genG, AdjoinRoot.lift_root]
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 e)
    rw [← sub_eq_zero, ← mul_sub, ← ht, mul_left_comm, ← pow_add, Nat.sub_add_cancel hk, two_pow_L le_rfl, mul_zero]
theorem pt_lane {m count i : ℕ} (z : R) (l : List U64) (h : i < count) : pt z m count l i = along z m fun c => (nats l)[c * count + i]! := by
  rw [pt, if_pos h, along_sm]; exact sm_congr fun c _ => rd_w64 _ _
theorem star_low {m k p G i : ℕ} (hm : Degree m) (h1 : 1 ≤ n) (hk : k ≤ n) {t u v : List U64} (hi : i < 256 * G)
    (e : laneG m k (256 * G) t i = starAt p (laneG m k (256 * (p * G)) u) (laneG m k (256 * p) v) (i / 256) (i % 256)) :
    2 ^ (n - k) * pt (zetaL m n) m (256 * G) t i =
      2 ^ (n - k) * starAt p (pt (zetaL m n) m (256 * (p * G)) u) (pt (zetaL m n) m (256 * p) v) (i / 256) (i % 256) := by
  obtain ⟨Q, _, π, ψ, h, h'⟩ := lift_low hm h1 hk
  refine h' _ _ ?_
  have := congrArg ψ e
  rw [starAt_map, laneG, h] at this
  rw [pt_lane _ _ hi, this, starAt_map]
  exact starAt_congr (G := G) (by omega) (fun j hj => by rw [laneG, h, pt_lane _ _ hj]) (fun j hj => by rw [laneG, h, pt_lane _ _ hj]) _

theorem store_star (s : store.Store) (a : Wire × Wire) :
    store.Store.star s a ⦃ r => r.val = [] ∨ ∃ e ∈ s.stars.val, e.1 = a ∧ r.val = Batch.Proof.wideOf e.2 ⦄ := by
  unfold store.Store.star store.Store.star_loop
  refine spec_bind (Batch.Proof.empty_spec _) fun o ho => ?_
  refine index_loop _ (fun _ (r : Slice U64) => r.val = [] ∨ ∃ e ∈ s.stars.val, e.1 = a ∧ r.val = Batch.Proof.wideOf e.2) _ _ _ _ (by simp)
    (.inl ho) ?_ ?_
  · intro j it it' v hj e hv
    have hj : j.val < s.stars.val.length := by simpa using hj
    simp only [store.Store.star_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_at s.stars j hj) ?_
    rintro ⟨p, d⟩ hp
    refine spec_bind (Pair.Insts.CoreCmpPartialEqPair.eq_spec _ _ p a _ _ rfl rfl) fun b hb => ?_
    split
    · next c =>
      refine spec_bind (vec_at s.stars j hj) ?_
      rintro ⟨p', d'⟩ hp'
      obtain ⟨rfl, rfl⟩ : p = p' ∧ d = d' := by simpa using Option.some.inj (hp.symm.trans hp')
      refine spec_bind (Batch.Proof.wide_spec d) fun r hr => (spec_ok _).2 ⟨_, rfl, .inr ⟨_, hp.mem, ?_, hr⟩⟩
      exact Prod.ext_iff.2 (by simpa [c] using hb.symm)
    · exact (spec_ok _).2 ⟨_, rfl, hv⟩
  · intro it it' v e hv
    simp only [store.Store.star_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem words_of {a : ℕ} {u} (h : s.points.val[a]? = some (.Wide u)) : words s a = u.val := by simp [words, h, Batch.Proof.wideOf]
theorem mem_wires {g : Form} {p : Wire × Wire} (h : p ∈ g.products.val) : p.1.val ∈ formWires g ∧ p.2.val ∈ formWires g :=
  ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨p, h, by simp⟩), List.mem_append_left _ (List.mem_flatMap.2 ⟨p, h, by simp⟩)⟩
theorem nil_ok {T : Type} (t : Slice T) : core.slice.Slice.is_empty t ⦃ r => r = decide (t.val = []) ⦄ := by
  unfold core.slice.Slice.is_empty
  simp [List.length_eq_zero_iff]

/-- The products and the star of row i. -/
def productsAt (x : ℕ → List (Lam n)) (L : Line) (i : ℕ) : Lam n :=
  (L.form.products.val.map fun p => (x p.1.val).getD i 0 * (x p.2.val).getD i 0).sum
def starRow (x : ℕ → List (Lam n)) (L : Line) (i : ℕ) : Lam n := L.form.star.elim 0 fun a =>
  starAt ((x a.2.val).length / 256) ((x a.1.val).getD · 0) ((x a.2.val).getD · 0) (i / 256) (i % 256)
/-- The weighted sum of the rows of a line, or of their linear parts. -/
def rowSum (x : Seen (Lam n)) (all : Bool) (l : Line × List (Lam n)) : Lam n := ∑ i ∈ range l.1.count.val,
  rowWeight l i * (plain x l.1 i + if all then productsAt x.points l.1 i + starRow x.points l.1 i else 0)

variable (w64' : Words64) (h1 : 1 ≤ n) (h64 : n < 64) {i : ℕ} (hl : LineFit n P f i) (ht : RowsThere P f s) (hi : i ∈ nats f.small.val)
include w64' h1 h64 hl ht hi

/-- The words that stand for the star of a line. -/
theorem star_words {β : Type} (e : small.Small) (he : IsSmall e (deg P)) (all : Bool) 
    {g : Result (Slice U64)} {post : β → Prop} {lin : Slice U64 → Prop} (hg : g ⦃ lin ⦄) {k' : Slice U64 → alloc.vec.Vec U64 → Slice U64 → Result β}
    (h : ∀ a made t, lin a → Either t.val (deg P * (line P i).count.val) → (∀ j < (line P i).count.val,
      2 ^ (n - low (line P i).ring) * pt (zetaL (deg P) n) (deg P) (line P i).count.val t.val j =
        2 ^ (n - low (line P i).ring) * if all then starRow (seen n P s).points (line P i) j else 0) → k' a made t ⦃ post ⦄) :
    (do let sent ← check.ring.sent_star s (line P i) all
        let b ← core.slice.Slice.is_empty sent
        let made ← check.ring.new_star e s (line P i) (all && b)
        let a ← g
        let t ← check.ring.either sent (alloc.vec.Vec.deref made)
        k' a made t) ⦃ post ⦄ := by
  obtain ⟨-, ⟨c, ring, c1, cn⟩, c0, -, -, -, -, st⟩ := hl
  obtain ⟨-, -, -, there, kept⟩ := ht.1 i hi
  have hm := degree_deg P
  generalize line P i = L at *
  have none : ∀ made : alloc.vec.Vec U64, made.val = [] → (∀ j, (if all then starRow (seen n P s).points L j else 0) = 0) → ∀ sent : Slice U64,
      sent.val = [] → (do let a ← g; let t ← check.ring.either sent (alloc.vec.Vec.deref made); k' a made t) ⦃ post ⦄ := fun made e0 z sent e1 => by
    refine spec_bind hg fun a ha => ?_
    unfold check.ring.either
    simp only [bind_assoc]
    refine spec_bind (nil_ok sent) fun b hb => ?_
    simp only [hb, e1, decide_true, if_true, bind_tc_ok]
    exact h a made _ ha (.inl (by simpa using e0)) fun j _ => by rw [deref_val, e0, pt_nil, z]
  unfold check.ring.sent_star check.ring.new_star
  cases es : L.form.star with
  | none =>
    refine spec_bind (Batch.Proof.empty_spec _) fun sent e1 => spec_bind (nil_ok sent) fun b _ => ?_
    simp only [bind_tc_ok]
    exact none _ rfl (fun j => by simp [starRow, es]) sent e1
  | some a =>
    obtain ⟨G, p, ⟨p0, -⟩, eG, ⟨-, -, ca⟩, ⟨-, -, cb⟩⟩ := st a es
    obtain ⟨ta, tb⟩ := there a es
    obtain ⟨a1, a2⟩ := a
    dsimp only at ca cb ta tb
    simp only [ring]
    cases all with
    | false =>
      refine spec_bind (Batch.Proof.empty_spec _) fun sent e1 => spec_bind (nil_ok sent) fun b _ => ?_
      simp only [Bool.false_and, Bool.false_eq_true, if_false, bind_tc_ok]
      exact none _ rfl (fun j => rfl) sent e1
    | true =>
      have good : ∀ t : List U64, (∀ j < L.count.val, laneG (deg P) c.val L.count.val t j = starAt p
          (laneG (deg P) c.val (256 * (p * G)) (words s a1.val)) (laneG (deg P) c.val (256 * p) (words s a2.val)) (j / 256) (j % 256)) →
          ∀ j < L.count.val, 2 ^ (n - low L.ring) * pt (zetaL (deg P) n) (deg P) L.count.val t j =
            2 ^ (n - low L.ring) * if true = true then starRow (seen n P s).points L j else 0 := fun t et j hj => by
        have := et j hj
        rw [eG] at this hj ⊢
        rw [ring, low, star_low hm h1 cn hj this, if_pos rfl, starRow, es, Option.elim, HasPoints.length tb, funext (HasPoints.getD h1 ta),
          funext (HasPoints.getD h1 tb), cnt, cb, Nat.mul_div_cancel_left _ (by norm_num)]
        unfold pts cnt
        rw [ca, cb]
      simp only [if_true, Bool.true_and]
      refine spec_bind (store_star s (a1, a2)) fun sent hs => spec_bind (nil_ok sent) fun b hb => ?_
      have wa := HasPoints.wired ta
      have wb := HasPoints.wired tb
      by_cases e1 : sent.val = []
      · simp only [hb, e1, decide_true, if_true, uncurry_apply_pair, bind_assoc]
        refine fetch s a1 wa.1 fun u eu => fetch s a2 wb.1 fun v ev => ?_
        refine spec_bind (Polys.star_spec w64' e he c u v (p := p) (count := L.count.val) p0 (by omega) (by rw [ev, wb.2, cnt, cb])
          (by rw [eu, wa.2, cnt, ca, eG]; ring)) fun made hm' => spec_bind hg fun a' ha => ?_
        unfold check.ring.either
        simp only [bind_assoc]
        refine spec_bind (nil_ok sent) fun b hb => ?_
        simp only [hb, e1, decide_true, if_true, bind_tc_ok]
        refine h a' made _ ha (.inr (by simpa using hm'.1)) (good _ fun j hj => ?_)
        rw [deref_val, hm'.2.2 c.val (by unfold wordBits; split <;> omega) j hj, eu, ev, eG, show p * (256 * G) = 256 * (p * G) by ring]
      · simp only [hb, e1, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
        obtain ⟨⟨y, d⟩, hy, rfl, e3⟩ := hs.resolve_left e1
        obtain ⟨l, rfl, ll, hk⟩ := kept _ hy es
        obtain ⟨u, _, eu, -⟩ := ta
        obtain ⟨v, _, ev, -⟩ := tb
        have e3 : sent.val = l.val := e3
        refine spec_bind hg fun a' ha => ?_
        unfold check.ring.either
        simp only [bind_assoc]
        refine spec_bind (nil_ok sent) fun b hb => ?_
        simp only [hb, e1, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
        refine h a' _ _ ha (.inr (e3 ▸ ll)) (good _ fun j hj => ?_)
        have := hk u v eu ev j hj
        dsimp only at this
        rw [ring, low, ca, cb, Nat.mul_div_cancel_left _ (show 0 < 256 by norm_num)] at this
        rw [e3, words_of eu, words_of ev, this]

omit w64' h64 hl ht hi in
theorem points_ok (o : Option Wire) {count : ℕ} (h : ∀ a ∈ o, HasPoints P s a.val ∧ cnt P a.val = count) :
    check.ring.points s o ⦃ r => Either r.val (deg P * count) ∧ ∀ j, pt (zetaL (deg P) n) (deg P) count r.val j =
      o.elim 0 fun a => ((seen n P s).points a.val).getD j 0 ⦄ := by
  unfold check.ring.points
  cases o with
  | none => exact spec_mono (Batch.Proof.empty_spec _) fun r e => ⟨.inl e, fun j => by rw [e, pt_nil]; rfl⟩
  | some a =>
    obtain ⟨t, rfl⟩ := h a rfl
    have wa := HasPoints.wired t
    refine spec_bind (Batch.Proof.point_spec s a wa.1) fun d ed => spec_mono (Batch.Proof.wide_spec d) fun r er => ?_
    have e : r.val = words s a.val := by simp [words, wa.1, er, ed]
    exact ⟨.inr (e ▸ wa.2), fun j => by rw [e, Option.elim, HasPoints.getD h1 t]; rfl⟩
omit w64' h64 h1 in
theorem shown_ok : check.ring.shown s (line P i) ⦃ r => Either r.val (line P i).count.val ∧ ∀ j, rd (w64 (Lam n)) r.val j =
      (line P i).public.elim 0 fun u => ((seen n P s).publics u.val).getD j 0 ⦄ := by
  obtain ⟨-, -, -, -, -, -, sh, -⟩ := hl
  obtain ⟨-, -, there, -⟩ := ht.1 i hi
  unfold check.ring.shown
  cases eu : (line P i).public with
  | none => exact spec_mono (Batch.Proof.empty_spec _) fun r e => ⟨.inl e, fun j => by rw [e]; rfl⟩
  | some u =>
    obtain ⟨l, k, el, r0, ll⟩ := there u eu
    obtain ⟨hu, el'⟩ := List.getElem?_eq_some_iff.1 el
    refine spec_bind (Batch.Proof.public_spec s u hu) fun d ed => spec_mono (Batch.Proof.wide_spec d) fun r er => ?_
    rw [ed, el', Batch.Proof.wideOf] at er
    refine ⟨.inr (by rw [er, ll, (sh u eu).2.2.1]), fun j => ?_⟩
    simp only [Option.elim, seen, el, r0, rd_getD, er]; rfl

theorem rows_spec (L : Laws I (num (Lam n) val)) (hc : (line P i).count.val < 2 ^ 40) (hp : (line P i).form.products.val.length < 2 ^ 40)
    (e : small.Small) (he : IsSmall e (deg P)) (weights : Slice (Poly W)) (ω : List (Lam n)) (lw : takes P i ≤ weights.val.length)
    (hw : ∀ g < takes P i, rd (inL n val) weights.val g = ω.getD g 0 * 2 ^ (n - low (line P i).ring)) (all : Bool) (sums : check.ring.Sums W)
    (hs : Shaped (deg P) sums) : check.ring.rows I e s (line P i) weights all sums ⦃ r => Shaped (deg P) r ∧
      summed (num (Lam n) val) (genL n) (zetaL (deg P) n) (deg P) r =
        summed (num (Lam n) val) (genL n) (zetaL (deg P) n) (deg P) sums + rowSum (seen n P s) all (line P i, ω) ⦄ := by
  have hm := degree_deg P
  have em := he.2.1
  have m8 : 2 ≤ deg P ∧ deg P ≤ 8 := by rcases hm with h | h | h <;> omega
  have ⟨_, _, _, _, fw, ww, _⟩ := hl
  have ⟨tf, tw, _⟩ := ht.1 i hi
  unfold check.ring.rows
  refine spec_bind (room_new L) fun room hr => spec_bind (zero_spec L) fun a ha => spec_bind (mul_ok w64' _ _ (by simp; omega)) fun j ej => ?_
  refine spec_bind (sub_ok j _ (by simp at ej ⊢; omega)) fun j1 ej1 => zeros_ok L j1 (fun row lr _ => ?_) a ha
  refine spec_bind (zero_spec L) fun a ha => zeros_ok L _ (fun u lu _ => ?_) a ha
  refine spec_bind (zero_spec L) fun a ha => zeros_ok L _ (fun v lv _ => ?_) a ha
  refine star_words w64' h1 h64 hl ht hi e he all (points_ok (P := P) h1 (line P i).form.linear (count := (line P i).count.val)
    fun a ha => ?_) fun lin made star ⟨l1, l2⟩ s1 s2 => ?_
  · have : a.val ∈ formWires (line P i).form := by simp [formWires, show (line P i).form.linear = some a from ha]
    exact ⟨tf _ this, (fw _ this).2.2⟩
  refine spec_bind (points_ok (P := P) h1 (line P i).wire (count := (line P i).count.val) fun a ha => ⟨tw a ha, (ww a ha).2.2⟩) fun wire ⟨w1, w2⟩ => ?_
  simp only [lift, bind_tc_ok]
  have eb : (UScalar.cast_fromBool .Usize all).val = if all then 1 else 0 := by cases all <;> simp
  refine spec_bind (mul_ok w64' _ _ (by rw [eb]; simp; split <;> omega)) fun j4 e4 => ?_
  have e4 : j4.val = if all then (line P i).form.products.val.length else 0 := by rw [e4, eb]; split <;> simp
  step as ⟨pairs, ep⟩
  · rw [e4]; split <;> simp
  have ep : pairs.val = if all then (line P i).form.products.val else [] := by rw [ep, e4]; split <;> simp
  refine spec_bind (shown_ok (n := n) hl ht hi) fun shown ⟨p1, p2⟩ => spec_bind (ceil_ok _ _ (by simp)) fun stop es => ?_
  have es : stop.val = upto (line P i).count.val 256 := by simpa [upto] using es
  have pw : ∀ p ∈ (line P i).form.products.val, (HasPoints P s p.1.val ∧ cnt P p.1.val = (line P i).count.val) ∧
      HasPoints P s p.2.val ∧ cnt P p.2.val = (line P i).count.val := fun p hp =>
    have m := mem_wires hp
    ⟨⟨tf _ m.1, (fw _ m.1).2.2⟩, tf _ m.2, (fw _ m.2).2.2⟩
  refine spec_bind (rows_loop_spec w64' L (root_L n) e he (zetaL_spec hm h1).1 s _ stop hc es weights (es ▸ lw) sums hs room hr row u v
    (by simp at ej ej1; omega) (by omega) (by omega) lin star wire shown l1 s1 w1 p1 pairs fun p hp => ?_) ?_
  · have hp : p ∈ (line P i).form.products.val := by rw [ep] at hp; split at hp <;> simp_all
    exact ⟨(pw p hp).1.2 ▸ HasPoints.wired (pw p hp).1.1, (pw p hp).2.2 ▸ HasPoints.wired (pw p hp).2.1⟩
  rintro ⟨r, r1, r2, r3⟩ ⟨hr1, hr2⟩
  refine spec_bind (wipe_polys L _) fun _ _ => spec_bind (wipe_polys L _) fun _ _ => spec_bind (wipe_polys L _) fun _ _ => ?_
  refine spec_bind (plain64.onL h64.le |>.wipes.vec _) fun _ _ => (spec_ok _).2 ⟨hr1, hr2.trans (congrArg _ (sum_congr rfl fun j hj => ?_))⟩
  have hj : j < (line P i).count.val := mem_range.1 hj
  have pr : (pairs.val.map fun p => pt (zetaL (deg P) n) (deg P) (line P i).count.val (words s p.1.val) j *
      pt (zetaL (deg P) n) (deg P) (line P i).count.val (words s p.2.val) j).sum = if all then productsAt (seen n P s).points (line P i) j else 0 := by
    rw [ep]; split
    · exact congrArg _ (List.map_congr_left fun p hp => by
        rw [HasPoints.getD h1 (pw p hp).1.1, HasPoints.getD h1 (pw p hp).2.1, pts, pts, (pw p hp).1.2, (pw p hp).2.2])
    · rfl
  have := le_mul_upto (line P i).count.val (b := 256) (by norm_num)
  rw [show rd (ev _ _) weights.val (j / 256) = _ from hw _ (by unfold Check.Wide.takes; omega), pr, l2, w2, p2, rowWeight, plain]
  have := s2 j hj
  dsimp only
  split at this <;> simp only [*, if_true, if_false, Bool.false_eq_true] <;> linear_combination (ω.getD (j / 256) 0 * genL n ^ (j % 256)) * this

end Refine.SeedEngine.Polys.Ring
