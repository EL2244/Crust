import Refine.Serac.Proof.Release.Base
/-! # Terms, pads, and the part of a keeper -/
noncomputable section
namespace Refine.Serac.Proof.Release
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (block deg slotE inSlot bar keyBytes Cores)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]
open NunatakCores.Proof.Sign (wipe_vec)
abbrev Words := seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six × seed_engine.k.K

theorem els_at {l : List seed_engine.k.K} {x : List K} (h : elsK l = x) {i : ℕ} (hi : i < l.length) : elK l[i] = x[i]! := by
  subst h; simp [elsK, hi]
theorem sign_smul (add : Bool) (y : K) : (if add then (1 : ℤ) else -1) • y = y := by
  cases add <;> simp [CharTwo.neg_eq]

theorem isFour_mk {a b c d x y z w} (h1 : elK a = x) (h2 : IsF b y) (h3 : IsSix c z) (h4 : elK d = w) : IsFour (a, b, c, d) (x, y, z, w) :=
  ⟨h1, h2, h3, h4⟩
theorem isF_drawn {t i l j} {a : seed_engine.fq.F} (e : manyBelowQ t 11 i = some (l, j)) (h : nats a.val = l) : IsF a (fOf l) :=
  ⟨fun _ hw => (manyBelowQ_facts e).2.1 _ (h ▸ List.mem_map_of_mem hw), by rw [elF, h]⟩
theorem padded_spec (a b : Words) (add : Bool) {x y} (ha : IsFour a x) (hb : IsFour b y) :
    release.padded a b add ⦃ r => IsFour r (x + (if add then (1 : ℤ) else -1) • y) ⦄ := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  obtain ⟨h1, h2, h3, h4⟩ := ha
  obtain ⟨g1, g2, g3, g4⟩ := hb
  dsimp only at h1 h2 h3 h4 g1 g2 g3 g4
  unfold release.padded
  cases add
  · simp only [Bool.false_eq_true, if_false]
    step with minusF_spec a2 b2 h2.1 g2.1 as ⟨s, hs⟩
    refine spec_bind (minusSix a3 b3 h3 g3) fun t ht => spec_bind (plusK_spec a1 b1) fun u hu => spec_bind (plusK_spec a4 b4) fun v hv => ?_
    refine (spec_ok _).2 ⟨?_, ?_, ?_, ?_⟩
    · simp [hu, h1, g1, CharTwo.neg_eq]
    · simpa [h2.2, g2.2, sub_eq_add_neg] using hs
    · simpa [sub_eq_add_neg] using ht
    · simp [hv, h4, g4, CharTwo.neg_eq]
  · simp only [if_true]
    step with plusF_spec a2 b2 h2.1 g2.1 as ⟨s, hs⟩
    refine spec_bind (plusSix a3 b3 h3 g3) fun t ht => spec_bind (plusK_spec a1 b1) fun u hu => spec_bind (plusK_spec a4 b4) fun v hv => ?_
    refine (spec_ok _).2 ⟨?_, ?_, ?_, ?_⟩
    · simp [hu, h1, g1]
    · simpa [h2.2, g2.2] using hs
    · simpa using ht
    · simp [hv, h4, g4]

theorem draws_bind {α β : Type} {x : Draws α} {g : α → Draws β} {i r} (e : (x >>= g) i = some r) : ∃ a k, x i = some (a, k) ∧ g a k = some r := by
  obtain ⟨⟨a, k⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 (show (x i).bind (fun p => g p.1 p.2) = some r from e)
  exact ⟨a, k, e1, e2⟩
theorem padFour_some {t σ x i y j} (e : padFour t σ x i = some (y, j)) : ∃ l a m b, manyBelowQ t 11 (i + 32) = some (l, a) ∧
    manyBelowWide t 6 a = some (m, b) ∧ j = b + 32 ∧ y = x + σ • (kOf (read t i 32), fOf l, sixFrom m, kOf (read t b 32)) := by
  obtain ⟨_, _, e0, e⟩ := draws_bind e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e0)
  obtain ⟨_, _, e1, e⟩ := draws_bind e
  obtain ⟨⟨l, a⟩, f1, c⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
  obtain ⟨_, _, e2, e⟩ := draws_bind e
  obtain ⟨⟨m, b⟩, f2, c⟩ := Option.map_eq_some_iff.1 e2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
  obtain ⟨_, _, e3, e⟩ := draws_bind e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e3)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact ⟨l, a, m, b, f1, f2, rfl, rfl⟩
theorem mapM_cons {α β : Type} {g : α → Draws β} {a l i y j} (e : (a :: l).mapM g i = some (y, j)) :
    ∃ b k z, g a i = some (b, k) ∧ l.mapM g k = some (z, j) ∧ y = b :: z := by
  rw [List.mapM_cons] at e
  obtain ⟨b, k, e1, e⟩ := draws_bind e
  obtain ⟨z, j', e2, e⟩ := draws_bind e
  cases e
  exact ⟨b, k, z, e1, e2, rfl⟩
theorem forall₂_set {α β : Type} {R : α → β → Prop} {v y} (h : R v y) : ∀ {l : List α} {d : List β} {x r},
    List.Forall₂ R l (d ++ x :: r) → List.Forall₂ R (l.set d.length v) (d ++ y :: r)
  | [], d, _, _, t => by cases d <;> cases t
  | _ :: _, [], _, _, .cons _ t => .cons h t
  | _ :: _, _ :: _, _, _, .cons a t => .cons a (forall₂_set h t)

theorem pad_spec (all : Slice Words) (s : mldsa.keccak.Stream) (add : Bool) {t x y j} (hs : Gives s t 0) (h : List.Forall₂ IsFour all.val x)
    (e : x.mapM (padFour t (if add then 1 else -1)) 0 = some (y, j)) : release.pad all s add ⦃ r _ => List.Forall₂ IsFour r.val y ⦄ := by
  unfold release.pad release.pad_loop
  refine index_loop _ (fun k (w : Slice Words × mldsa.keccak.Stream) => ∃ done rest i, done.length = k ∧ Gives w.2 t i ∧
    List.Forall₂ IsFour w.1.val (done ++ x.drop k) ∧ (x.drop k).mapM (padFour t (if add then 1 else -1)) i = some (rest, j) ∧ y = done ++ rest)
    _ _ _ _ (by simp) ⟨[], y, 0, rfl, hs, h, e, rfl⟩ ?_ ?_
  · rintro k it it' ⟨a, s⟩ hk e ⟨done, rest, i, h1, h2, h3, h4, h5⟩
    have hk : k.val < x.length := by rw [← h.length_eq]; simpa using hk
    dsimp only at h2 h3
    rw [List.drop_eq_getElem_cons hk] at h3 h4
    obtain ⟨b, i', z, e1, e2, rfl⟩ := mapM_cons h4
    obtain ⟨l, i1, m, i2, f1, f2, rfl, rfl⟩ := padFour_some e1
    have la : k.val < a.val.length := by rw [h3.length_eq]; simp; omega
    simp only [release.pad_loop.body, e, bind_tc_ok]
    refine spec_bind (drawK_spec s h2) fun ⟨p1, s1⟩ ⟨q1, g1⟩ => spec_bind (drawF_spec s1 g1 f1) fun ⟨p2, s2⟩ ⟨q2, g2⟩ => ?_
    refine spec_bind (drawSix s2 g2 f2) fun ⟨p3, s3⟩ ⟨q3, g3⟩ => spec_bind (drawK_spec s3 g3) fun ⟨p4, s4⟩ ⟨q4, g4⟩ => ?_
    try dsimp only at q1 q2 q3 q4 g4 ⊢
    step as ⟨u, eu⟩
    have hu : IsFour u x[k.val] := by
      have := h3.get la (by simp; omega)
      simpa [eu, List.getElem_append_right h1.le, h1] using this
    refine spec_bind (padded_spec u _ add hu (isFour_mk q1 (isF_drawn f1 q2) q3 q4)) fun v hv => ?_
    step as ⟨a', ea⟩
    refine ⟨_, rfl, done ++ [_], z, _, by simp [h1], g4, ?_, e2, h5.trans (List.append_cons ..)⟩
    have := forall₂_set hv h3
    rw [h1] at this
    rw [ea, Slice.set_val_eq, List.append_assoc]
    exact this
  · rintro it it' ⟨a, s⟩ e' ⟨done, rest, i, -, -, h3, h4, rfl⟩
    rw [List.drop_eq_nil_of_le (by rw [← h.length_eq]; simp)] at h3 h4
    cases h4
    simp only [release.pad_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h3⟩

theorem put_spec (W : Words64) (all : Slice Words) (out : alloc.vec.Vec U8) {x} (h : List.Forall₂ IsFour all.val x) (hl : x.length ≤ 32)
    (ho : out.val.length < 2 ^ 59) : release.put all out ⦃ last o => bytes last.val = (x.flatMap fun y => kBytes y.2.2.2) ∧
      bytes o.val = bytes out.val ++ x.flatMap fun y => three (front y) ⦄ := by
  have M := Copy.usize_max W
  have la := h.length_eq
  unfold release.put release.put_loop
  step as ⟨n, en⟩
  refine index_loop _ (fun k (w : alloc.vec.Vec U8 × alloc.vec.Vec U8) => bytes w.2.val = ((x.take k).flatMap fun y => kBytes y.2.2.2) ∧
    bytes w.1.val = bytes out.val ++ (x.take k).flatMap (fun y => three (front y)) ∧ w.2.val.length = 32 * k ∧
    w.1.val.length = out.val.length + 101 * k) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro k it it' ⟨o, l⟩ hk e ⟨h1, h2, h3, h4⟩
    have hk : k.val < all.val.length := by simpa using hk
    dsimp only at h1 h2 h3 h4
    obtain ⟨g1, g2, g3, g4⟩ := h.get hk (la ▸ hk)
    have at' := Slice.index_usize_spec all k hk
    simp only [List.get_eq_getElem] at g1 g2 g3 g4
    generalize all.val[k.val] = u at g1 g2 g3 g4 at'
    obtain ⟨u1, u2, u3, u4⟩ := u
    simp only [release.put_loop.body, e, bind_tc_ok]
    refine spec_bind at' fun _ c => c ▸ spec_bind (encodeK_spec u1 o (by omega)) fun o1 e1 => ?_
    have l1 : o1.val.length = o.val.length + 32 := by simpa [kBytes_length] using congrArg List.length e1
    refine spec_bind at' fun _ c => c ▸ spec_bind (put_f_spec W o1 u2 (by omega) g2.1) fun o2 e2 => ?_
    have l2 : o2.val.length = o1.val.length + 32 := by simpa [fBytes_length] using congrArg List.length e2
    refine spec_bind at' fun _ c => c ▸ spec_bind (encode6 W u3 o2 (by omega) g3) fun o3 e3 => ?_
    refine spec_bind at' fun _ c => c ▸ spec_bind (encodeK_spec u4 l (by omega)) fun l1 e4 => ?_
    have l3 : o3.val.length = o2.val.length + 37 := by simpa [sixBytes_length] using congrArg List.length e3
    have l4 : l1.val.length = l.val.length + 32 := by simpa [kBytes_length] using congrArg List.length e4
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, by dsimp only; omega, by dsimp only; omega⟩
    · rw [List.take_succ_eq_append_getElem (la ▸ hk), List.flatMap_append, ← h1, List.flatMap_singleton, ← g4]; exact e4
    · rw [List.take_succ_eq_append_getElem (la ▸ hk), List.flatMap_append, ← List.append_assoc, ← h2, List.flatMap_singleton, three, front,
        ← g1, ← g2.2, ← List.append_assoc, ← List.append_assoc, ← e1, ← e2]
      exact e3
  · rintro it it' ⟨o, l⟩ e ⟨h1, h2, -⟩
    rw [List.take_of_length_le (by simp [la])] at h1 h2
    simp only [release.put_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩

theorem of_spec {y} (v : Slice U64) (hl : 6 ≤ v.val.length) (hv : RedP v.val) (e : sixFrom (nats v.val) = y) :
    seed_engine.prime.Six.of v ⦃ r => IsSix r y ⦄ := spec_mono (ofSix_spec v hl) fun r hr =>
  ⟨fun x hx => hv x (List.mem_of_mem_take (hr ▸ hx)), by
    rw [elSix_eq, ← e, hr]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [Residue.nats_get, Residue.nats_get, getElem!_pos _ i (by simp; omega), getElem!_pos v.val i (by omega), List.getElem_take]⟩
theorem two_keys {l : List seed_engine.k.K} {x y} (h : elsK l = [x, y]) : ∃ a b, l = [a, b] ∧ elK a = x ∧ elK b = y := by
  obtain ⟨a, l, rfl, h1, h⟩ := List.map_eq_cons_iff.1 h
  obtain ⟨b, l, rfl, h2, h⟩ := List.map_eq_cons_iff.1 h
  exact ⟨a, b, by rw [List.map_eq_nil_iff.1 h], h1, h2⟩
theorem one_key {l : List seed_engine.fq.F} {x} (r : RedF l) (h : elsF l = [x]) : ∃ a, l = [a] ∧ IsF a x := by
  obtain ⟨a, l, rfl, h1, h⟩ := List.map_eq_cons_iff.1 h
  exact ⟨a, by rw [List.map_eq_nil_iff.1 h], r a (by simp), h1⟩

theorem cover_spec (W : Words64) (L : view.Limits) (vw : Array U8 64#usize) (j : Usize) (w : Array seed_engine.program.Wire 3#usize) (d : seed_engine.draw.Outside)
    (last : Slice U8) (z : Slice U32) {ξ : Four} {x y} (hj : j.val < 256) (hw : HoldKeys w d.known_k d.known_f d.known_p ξ) (hz : HoldQ z.val x)
    (e : underLock (bytes vw.val) j.val (three (front ξ) ++ kBytes ξ.2.2.2) 1 x = some y) :
    release.cover L vw j w d last z ⦃ l r => bytes l.val = underWrap (bytes vw.val) j.val (three (front ξ)) (bytes last.val) ∧ HoldQ r.val y ⦄ := by
  have M := Copy.usize_max W
  obtain ⟨h0, h1, h2⟩ := hw
  unfold release.cover
  refine spec_bind first_spec fun n en => ?_
  step as ⟨n', _⟩
  refine spec_bind (Residue.at_spec w 0#usize (by simp)) fun w0 e0 => spec_bind (e0 ▸ h0) fun s hs => ?_
  obtain ⟨a, b, es, ha, hb⟩ := two_keys hs
  step as ⟨a', ea⟩
  obtain rfl : a' = a := by simp [ea, es]
  refine spec_bind (encodeK_spec a' _ (by simp [alloc.vec.Vec.with_capacity]; omega)) fun o1 e1 => ?_
  have e1 : bytes o1.val = kBytes ξ.1 := by simpa [alloc.vec.Vec.with_capacity, ha] using e1
  have l1 : o1.val.length = 32 := by simpa [kBytes_length] using congrArg List.length e1
  refine spec_bind (Residue.at_spec w 1#usize (by simp)) fun w1 e1' => spec_bind (e1' ▸ h1) fun s1 ⟨r1, hs1⟩ => ?_
  obtain ⟨c, es1, hc⟩ := one_key r1 hs1
  step as ⟨c', ec⟩
  obtain rfl : c' = c := by simp [ec, es1]
  refine spec_bind (put_f_spec W o1 c' (by omega) hc.1) fun o2 e2 => ?_
  have l2 : o2.val.length = 64 := by simpa [fBytes_length, l1] using congrArg List.length e2
  refine spec_bind (Residue.at_spec w 2#usize (by simp)) fun w2 e2' => spec_bind (e2' ▸ h2) fun s2 ⟨p1, p2, p3⟩ => ?_
  refine spec_bind (of_spec s2 p1.ge p2 p3) fun six hsix => spec_bind (encode6 W six o2 (by omega) hsix) fun o3 e3 => ?_
  have e3 : bytes o3.val = three (front ξ) := by rw [e3, e2, e1, hc.2]; rfl
  have l3 : o3.val.length = 101 := by simpa [three_length] using congrArg List.length e3
  refine spec_bind (wrap_spec L vw j _ last hj) fun l hl => ?_
  refine spec_bind (Residue.at_spec w 0#usize (by simp)) fun w0 e0 => spec_bind (e0 ▸ h0) fun s hs => ?_
  obtain ⟨a, b, es, -, hb⟩ := two_keys hs
  step as ⟨b', eb⟩
  obtain rfl : b' = b := by simp [eb, es]
  refine spec_bind (encodeK_spec b' _ (by omega)) fun o4 e4 => ?_
  refine locked_spec vw j _ z true _ hj hz (by rwa [deref_val, e4, e3, hb]) fun r s hr => ?_
  exact spec_bind (wipe_vec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => (spec_ok _).2 ⟨by rwa [deref_val, e3] at hl, hr⟩

theorem range_at {α : Type} [Inhabited α] (g : ℕ → α) {n i : ℕ} (h : i < n) : ((List.range n).map g)[i]! = g i := by simp [h]
theorem key_at {s : Slice seed_engine.k.K} {x : List K} (h : elsK s.val = x) (i : Usize) (hi : i.val < x.length) :
    Slice.index_usize s i ⦃ a => elK a = x[i.val]! ⦄ := by
  have : i.val < s.val.length := by rw [← h] at hi; simpa [elsK] using hi
  exact spec_mono (Slice.index_usize_spec s i this) fun a ea => ea ▸ els_at h this

theorem terms_spec (W : Words64) {w d n κ mine σ} (h : Drawn w d n κ mine σ) (x : release.Wires) (i : Usize) (a : seed_engine.k.K) (b : U32) (c : U64)
    {g : ℕ → K} {low gap test lq lp} (hn : n ≤ 32) (hi : i.val < n) (h1 : elsK x.top.val = (List.range κ).map g) (h2 : IsF x.low low)
    (h3 : IsP x.gap gap) (h4 : elK x.test = test) (hb : IsQ b lq) (hc : IsP c lp) :
    release.terms w d x i i (a, b, c) ⦃ r => IsFour r (∑ s ∈ Finset.range κ, σ.top s i.val * g s + (σ.keys i.val).1 * elK a,
      ((σ.blinds i.val).1 * low + (σ.keys i.val).2.1) * inF lq, ((σ.blinds i.val).2.1 * inSix gap + (σ.keys i.val).2.2.1) * inSix lp,
      (σ.blinds i.val).2.2 * test + (σ.keys i.val).2.2.2 * elK a) ⦄ := by
  have M := Copy.usize_max W
  have lt : x.top.val.length = κ := by simpa [elsK] using congrArg List.length h1
  obtain ⟨k0, k1, k2⟩ := h.keys.2 _ hi
  obtain ⟨ks, eks, eq⟩ := spec_imp_exists (vec_at w.keys i (h.keys.1 ▸ hi))
  rw [getElem!_pos w.keys.val _ (h.keys.1 ▸ hi), ← eq] at k0 k1 k2
  unfold release.terms
  simp only [eks, bind_tc_ok]
  refine spec_bind (Residue.at_spec ks 0#usize (by simp)) fun w0 e0 => spec_bind (e0 ▸ k0) fun own hown => ?_
  unfold release.terms_loop
  refine spec_bind (index_loop _ (fun k (y : seed_engine.k.K) => elK y = ∑ s ∈ Finset.range k, σ.top s i.val * g s)
    (fun y => elK y = ∑ s ∈ Finset.range κ, σ.top s i.val * g s) _ _ _ (by simp) (by simp) ?_ ?_) fun first hf => ?_
  · intro s it it' y hs e hy
    have hs : s.val < κ := by simpa [lt] using hs
    simp only [release.terms_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_at w.top s (h.top.1 ▸ hs)) fun t et => ?_
    have := h.top.2 _ hs
    rw [getElem!_pos w.top.val _ (h.top.1 ▸ hs), ← et] at this
    refine spec_bind this fun l hl => spec_bind (key_at hl i (by simpa using hi)) fun u hu => spec_bind (vec_at x.top s (lt ▸ hs)) fun v ev => ?_
    refine spec_bind (timesK_spec u v) fun p hp => spec_bind (plusK_spec y p) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hz, hp, hy, hu, ev, els_at h1, range_at _ hi, range_at _ hs, Finset.sum_range_succ]
  · intro it it' y e hy
    simp only [release.terms_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lt] using hy⟩
  refine spec_bind (Residue.at_spec w.blinds 0#usize (by simp)) fun w1 e1 => spec_bind (e1 ▸ h.low) fun s ⟨rs, hs⟩ => ?_
  have ls : i.val < s.val.length := by simpa [← (by simpa [elsF] using congrArg List.length hs : s.val.length = n)] using hi
  refine spec_bind (Slice.index_usize_spec s i ls) fun f ef => ?_
  have hf1 : IsF f (σ.blinds i.val).1 := ⟨ef ▸ rs _ (List.getElem_mem ls), by
    have := congrArg (·[i.val]?) hs
    simpa [elsF, ls, hi, ← ef] using this⟩
  refine spec_bind (timesF_spec f x.low hf1.1 h2.1) fun f1 hf2 => ?_
  refine spec_bind (Residue.at_spec ks 1#usize (by simp)) fun w2 e2 => spec_bind (e2 ▸ k1) fun s1 ⟨r1, hs1⟩ => ?_
  obtain ⟨y, es1, hy⟩ := one_key r1 hs1
  step as ⟨y', ey⟩
  obtain rfl : y' = y := by simp [ey, es1]
  refine spec_bind (plusF_spec f1 y' hf2.1 hy.1) fun second hsec => ?_
  refine spec_bind (Residue.at_spec w.blinds 1#usize (by simp)) fun w3 e3 => spec_bind (e3 ▸ h.mask) fun s2 ⟨m1, m2, m3⟩ => ?_
  step as ⟨i2, ei⟩
  step as ⟨s3, es3, ls3⟩
  refine spec_bind (of_spec s3 (y := (σ.blinds i.val).2.1) (by rw [es3, List.length_drop]; omega) (fun z hz => m2 z (List.mem_of_mem_drop (es3 ▸ hz)))
    (by rw [← m3 _ hi, es3, ei, nats, nats, List.map_drop])) fun s4 h5 => spec_bind (scaleSix s4 x.gap h5 h3) fun s5 h6 => ?_
  refine spec_bind (Residue.at_spec ks 2#usize (by simp)) fun w4 e4 => spec_bind (e4 ▸ k2) fun s6 ⟨p1, p2, p3⟩ => ?_
  refine spec_bind (of_spec s6 p1.ge p2 p3) fun s7 h7 => spec_bind (plusSix s5 s7 h6 h7) fun third h8 => ?_
  refine spec_bind (Residue.at_spec w.blinds 2#usize (by simp)) fun w5 e5 => spec_bind (e5 ▸ h.test) fun s8 h9 => ?_
  refine spec_bind (key_at h9 i (by simpa using hi)) fun u hu => spec_bind (timesK_spec u x.test) fun u1 hu1 => ?_
  refine spec_bind (key_at hown 1#usize (by simp)) fun o1 ho1 => spec_bind (timesK_spec o1 a) fun u2 hu2 => ?_
  refine spec_bind (plusK_spec u1 u2) fun last hl => spec_bind (key_at hown 0#usize (by simp)) fun o0 ho0 => ?_
  refine spec_bind (timesK_spec o0 a) fun u3 hu3 => spec_bind (plusK_spec first u3) fun u4 hu4 => ?_
  refine spec_bind (scaleF_spec second b hsec.1 hb.1) fun f3 hf3 => spec_bind (scaleSix third c h8 hc) fun s9 h10 => ?_
  refine (spec_ok _).2 (isFour_mk ?_ ?_ h10 ?_)
  · rw [hu4, hf, hu3, ho0]; rfl
  · rwa [hsec.2, hf2.2, hf1.2, h2.2, hy.2, hb.2] at hf3
  · rw [hl, hu1, hu2, hu, ho1, h4, range_at _ hi]; rfl

end Refine.Serac.Proof.Release
