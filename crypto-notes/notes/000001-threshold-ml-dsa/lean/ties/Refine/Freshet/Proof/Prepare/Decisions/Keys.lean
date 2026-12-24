import Refine.Freshet.Proof.Prepare.Decisions.Nonce
/-! # Round 8: shares of keys and of openings -/
noncomputable section
namespace Refine.Freshet.Prepare.Decide
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (Within modQ Words)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings vget sget vempty zref zmut znew vext aext dext
  vto vfrom vrange srange vpush vfill vmut flatMap_range_get nats_get fq_get fq_length fq_cut fq_drop fq_take q_val)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen lagrange points numbers blend addVals)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}

theorem range_mul {α : Type} (F : ℕ → List α) (K d : ℕ) :
    (List.range (K * d)).flatMap F = (List.range K).flatMap fun k => (List.range d).flatMap fun j => F (k * d + j) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, flat_succ, List.flatMap_map]
theorem eq_flat {v : Vals} {w K : ℕ} {F : ℕ → Vals} (hl : v.length = w * K) (hF : ∀ k, (F k).length = w)
    (h : ∀ k < K, ∀ c < w, v[w * k + c]! = (F k)[c]!) : v = (List.range K).flatMap F := by
  induction K generalizing v with
  | zero => simpa using hl
  | succ K ih =>
    rw [Nat.mul_succ] at hl
    rw [flat_succ, ← List.take_append_drop (w * K) v]
    congr 1
    · refine ih (by simp; omega) fun k hk c hc => ?_
      have : w * k + c < w * K := by have := Nat.mul_le_mul_left w hk; rw [Nat.mul_succ] at this; omega
      rw [← h k (by omega) c hc]
      simp [List.getElem!_eq_getElem?_getD, this]
    · refine Refine.RangeKeys.list_ext! (by simp [hF]; omega) fun c hc => ?_
      rw [← h K (by omega) c (by simp at hc; omega)]
      simp [List.getElem!_eq_getElem?_getD]
theorem sum_get {α : Type} [AddCommMonoid α] (l : List ℕ) (f : ℕ → α) : (l.map f).sum = ∑ j ∈ Finset.range l.length, f l[j]! := by
  rw [← Refine.RangeKeys.map_range_get]
  generalize l.length = n
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]
theorem sum_step {d : ℕ} (hd : 0 < d) (k x : ℕ) (H : ℕ → Fq) : ∑ j ∈ Finset.range d, (if k * d + j < x + 1 then H j else 0) =
    ∑ j ∈ Finset.range d, (if k * d + j < x then H j else 0) + if k = x / d then H (x % d) else 0 := by
  have e (j : ℕ) : (if k * d + j < x + 1 then H j else 0) = (if k * d + j < x then H j else 0) + if k * d + j = x then H j else 0 := by
    split_ifs <;> first | omega | simp
  simp only [e, Finset.sum_add_distrib]
  congr 1
  have m := Nat.mod_lt x hd
  have dm := Nat.div_add_mod' x d
  split
  · subst k
    rw [Finset.sum_eq_single (x % d), if_pos dm]
    · exact fun j _ hj => if_neg (by omega)
    · exact fun c => (c (Finset.mem_range.2 m)).elim
  · refine Finset.sum_eq_zero fun j hj => if_neg fun c => ‹¬ k = x / d› ?_
    rw [← c, Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (Finset.mem_range.1 hj), Nat.zero_add]
theorem in_block {w k l c : ℕ} (hc : c < w) : w * l ≤ w * k + c ∧ w * k + c < w * l + w ↔ k = l := by
  refine ⟨fun ⟨a, b⟩ => ?_, fun e => by subst e; omega⟩
  rcases Nat.lt_trichotomy k l with h | h | h
  · have := Nat.mul_le_mul_left w h; rw [Nat.mul_succ] at this; omega
  · exact h
  · have := Nat.mul_le_mul_left w h; rw [Nat.mul_succ] at this; omega
theorem ofFn_get {n c : ℕ} (f : Fin n → Fq) (h : c < n) : (List.ofFn f)[c]! = f ⟨c, h⟩ := by simp [h]
theorem seeds_one (low : Vals) (o a : ℕ) : seedsOf (low.drop o) [a] = cut low (o + 17 * a) 17 := by simp [seedsOf, cut]
/-- One call that appends the 17 values of lot a, counted from place o. -/
theorem put_one (hw : Wide) (v low : alloc.vec.Vec U32) (o a : Usize) (s : Slice U32) (hs : s.val = low.val.drop o.val) (hv : Red v.val)
    (hl : Red low.val) (h : o.val + 17 * (a.val + 1) ≤ low.val.length) (hn : v.val.length < 2 ^ 40) :
    party.put_seeds v s (Array.make 1#usize [a]).to_slice ⦃ r => Red r.val ∧ r.val.length = v.val.length + 17 ∧
      fq r.val = fq v.val ++ cut (fq low.val) (o.val + 17 * a.val) 17 ⦄ := by
  have w : 2 ^ 62 ≤ Usize.max := hw
  have e : (Array.make 1#usize [a]).to_slice.val = [a] := by simp
  refine spec_mono (put_seeds_spec v s _ hv (hs ▸ hl.drop _) (fun b hb => ?_) (by rw [e]; simp; omega)) fun r hr => ?_
  · obtain rfl : b = a.val := by simpa [e, nats] using hb
    rw [hs, List.length_drop]; omega
  · rw [e, hs, fq_drop] at hr
    exact ⟨hr.1, hr.2.1, by rw [hr.2.2, ← seeds_one]; rfl⟩

/-- The shares of the keys and of the openings of the kept key lots. -/
def keyShares (g : Group) (x : PlanEchoed) : Vals := (List.range x.earlier.earlier.session.shape.keys).flatMap fun k =>
  List.ofFn (x.plan.makers.map fun i =>
    vecAt x.earlier.earlier.held.high[i - 1]! (g.s.width * x.earlier.sorted[i - 1]!.keys[k]!) g.s.groups).sum
def keyOpens (g : Group) (x : PlanEchoed) : Vals := (List.range x.earlier.earlier.session.shape.keys).flatMap fun k =>
  x.plan.makers.flatMap fun i => cut x.earlier.earlier.held.low[i - 1]!
    (x.earlier.earlier.session.shape.openingsAt g + 17 * x.earlier.sorted[i - 1]!.keys[k]!) 17

theorem keys_loop (hw : Wide) (h : GroupIs grp g) (x : party.PlanEchoed) (hx : PlannedGood g x) (wd n : Usize) (hwd : wd.val = g.s.width)
    (hn : n.val = (shapeOf x.earlier.earlier.session.shape).keys * x.plan.makers.val.length) (z : alloc.vec.Vec U32) (z1 : Red z.val)
    (z2 : z.val.length = g.s.width * (shapeOf x.earlier.earlier.session.shape).keys) (z3 : ∀ m : ℕ, (fq z.val)[m]! = 0) :
    party.PlanEchoed.open_loop0 ⟨0#usize, n⟩ x.earlier.earlier.session.shape x.earlier.earlier.held.low x.earlier.earlier.held.high
      x.earlier.sorted x.plan.makers grp wd x.plan.makers.len ⟨z⟩ (alloc.vec.Vec.new U32) ⦃ ks v => Red ks.val.val ∧ Red v.val ∧
        ks.val.val.length = z.val.length ∧ v.val.length ≤ 2 ^ 20 ∧ fq ks.val.val = keyShares g (plannedOf x) ∧
        fq v.val = keyOpens g (plannedOf x) ⦄ := by
  have w : 2 ^ 62 ≤ Usize.max := hw
  obtain ⟨⟨⟨⟨g1, g2, g3, -, g4⟩, g5, -⟩, r1, r2, -⟩, ⟨p0, -, -, p2, p1, -⟩, -⟩ := hx
  obtain ⟨-, s1, -, -, -, -, -, -, -, -, -, s2, -⟩ := h.setting.ok.sizes
  have fits : (shapeOf x.earlier.earlier.session.shape).Fits g := g1.2
  obtain ⟨-, -, -, -, -, z0, -, -, -, -, z4, -⟩ := fits.sizes h.setting.ok
  obtain ⟨l1, l2, -⟩ := held_lengths g2
  have l6 : x.earlier.sorted.val.length = g.s.n := by simpa [sparedOf] using g5.1
  have ld : x.plan.makers.val.length = g.s.f + 1 := by simpa [planOf] using p0
  have hw' : g.s.width = 256 * g.s.groups := rfl
  have bn : n.val ≤ 16 * 43 := hn ▸ Nat.mul_le_mul z0 (by omega)
  generalize hK : (shapeOf x.earlier.earlier.session.shape).keys = K at *
  let y := plannedOf x
  let d := x.plan.makers.val.length
  let lot (k j : ℕ) := y.earlier.sorted[(x.plan.makers.val[j]!).val - 1]!.keys[k]!
  let H (k c j : ℕ) := (y.earlier.earlier.held.high[(x.plan.makers.val[j]!).val - 1]!)[g.s.width * lot k j + c]!
  let F (k j : ℕ) := cut y.earlier.earlier.held.low[(x.plan.makers.val[j]!).val - 1]!
    (y.earlier.earlier.session.shape.openingsAt g + 17 * lot k j) 17
  unfold party.PlanEchoed.open_loop0
  refine index_loop _ (fun t (s : zeroize.Zeroizing (alloc.vec.Vec U32) × alloc.vec.Vec U32) => Red s.1.val.val ∧ Red s.2.val ∧
    s.1.val.val.length = z.val.length ∧ s.2.val.length = 17 * t ∧
    (∀ k < K, ∀ c < g.s.width, (fq s.1.val.val)[g.s.width * k + c]! = ∑ j ∈ Finset.range d, if k * d + j < t then H k c j else 0) ∧
    fq s.2.val = (List.range t).flatMap fun t => F (t / d) (t % d)) _ _ _ _ (by simp) ⟨z1, by simp, rfl, rfl, by simp [z3], rfl⟩ ?_ ?_
  · rintro t it it' ⟨ks, v⟩ ht e ⟨d1, d2, d3, d4, d5, d6⟩
    dsimp only at d1 d2 d3 d4 d5 d6
    have hd : 0 < d := by omega
    have ⟨k, ek, hk⟩ : ∃ k : Usize, (t / x.plan.makers.len : Result Usize) = ok k ∧ k.val = t.val / d := by
      refine spec_imp_exists ?_
      step as ⟨k, hk⟩
      simpa using hk
    have ⟨j, ej, hj⟩ : ∃ k : Usize, (t % x.plan.makers.len : Result Usize) = ok k ∧ k.val = t.val % d := by
      refine spec_imp_exists ?_
      step as ⟨k, hk⟩
      simpa using hk
    have k1 : k.val < K := hk ▸ (Nat.div_lt_iff_lt_mul hd).2 (hn ▸ ht)
    have j1 : j.val < x.plan.makers.val.length := hj ▸ Nat.mod_lt _ hd
    have hm := p1 (p2 (nats_mem _ j1))
    obtain ⟨m1, m2⟩ := g3.2 _ hm
    obtain ⟨i, ei, hi⟩ := less8 _ m1
    obtain ⟨ll, lh⟩ := held_at g2 (g4 _ hm)
    have so := g5.2 _ hm
    have et := sorted_get x.earlier.sorted.val (i := (x.plan.makers.val[j.val]!).val - 1) (by omega)
    rw [show (sparedOf x.earlier).sorted = x.earlier.sorted.val.map sortedOf from rfl, et] at so
    have lk : (x.earlier.sorted.val[(x.plan.makers.val[j.val]!).val - 1]!).keys.val.length = K := by rw [← nats_length, ← hK]; exact so.1
    have ea : lot k.val j.val = ((x.earlier.sorted.val[(x.plan.makers.val[j.val]!).val - 1]!).keys.val[k.val]!).val := by
      rw [← nats_get]; exact congrArg (·.keys[k.val]!) et
    have ha := so.2.2.2.1 _ (nats_mem _ (lk ▸ k1))
    have rl := red_get r1 ((x.plan.makers.val[j.val]!).val - 1)
    have rh := red_get r2 ((x.plan.makers.val[j.val]!).val - 1)
    have eH (c : ℕ) : H k.val c j.val =
      (fq (x.earlier.earlier.held.high.val.val[(x.plan.makers.val[j.val]!).val - 1]!).val)[g.s.width * lot k.val j.val + c]! := by
      rw [← rows_get]; rfl
    have eF : F k.val j.val = cut (fq (x.earlier.earlier.held.low.val.val[(x.plan.makers.val[j.val]!).val - 1]!).val)
        ((shapeOf x.earlier.earlier.session.shape).openingsAt g + 17 * lot k.val j.val) 17 := by rw [← rows_get]; rfl
    have b0 : g.s.width * k.val + g.s.width ≤ ks.val.val.length := by rw [d3, z2, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ k1
    have b3 : ks.val.val.length ≤ Usize.max := ks.val.property
    obtain ⟨i4, e4, h4⟩ := Refine.RangeKeys.times wd g.s.width k (by omega) hwd
    obtain ⟨i5, e5, h5⟩ := Refine.RangeKeys.more k (by omega)
    obtain ⟨i6, e6, h6⟩ := Refine.RangeKeys.times wd g.s.width i5 (by rw [h5, Nat.mul_succ]; omega) hwd
    rw [h5, Nat.mul_succ] at h6
    unfold party.PlanEchoed.open_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, ek, ej, vget x.plan.makers rfl j1, lift, ei, vget x.earlier.sorted hi (by omega),
      vget _ rfl (lk ▸ k1), zmut, zref, e4, e5, e6, vget x.earlier.earlier.held.low.val hi (by omega),
      vget x.earlier.earlier.held.high.val hi (by omega)]
    rw [ea] at eH eF
    generalize (x.earlier.sorted.val[(x.plan.makers.val[j.val]!).val - 1]!).keys.val[k.val]! = a at *
    generalize x.earlier.earlier.held.low.val.val[(x.plan.makers.val[j.val]!).val - 1]! = low at *
    generalize x.earlier.earlier.held.high.val.val[(x.plan.makers.val[j.val]!).val - 1]! = high at *
    have ha' : a.val < (shapeOf x.earlier.earlier.session.shape).keyLots := ha
    have ll' : low.val.length = (shapeOf x.earlier.earlier.session.shape).low g := ll
    simp only [Shape.low, Shape.locksAt, Shape.masterAt] at ll'
    have b1 : g.s.width * a.val + g.s.width ≤ high.val.length := by
      rw [lh, ← Nat.mul_succ]
      exact (Nat.mul_le_mul_left _ (ha.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))).trans (Nat.le_add_right _ _)
    have b2 : high.val.length ≤ Usize.max := high.property
    apply spec_bind (part_mut' ks.val i4 i6 g.s.width (by omega) (by omega))
    rintro ⟨s1, back⟩ ⟨q1, q2⟩
    simp only [uncurry_apply_pair] at q1 q2 ⊢
    step with Refine.RangeKeys.umul wd a (by rw [hwd]; omega) as ⟨o, ho⟩
    rw [hwd] at ho
    step with vfrom as ⟨s2, q3, q4⟩
    step with Refine.RangeKeys.add_values_spec s1 s2 (q1 ▸ d1.cut _ _) (q3 ▸ rh.drop _) (by rw [q1]; simp; omega) as ⟨s3, t1, t2, t3⟩
    have t4 : s3.val.length = g.s.width := by rw [t2, q1]; simp; omega
    step with openings_at_spec hw h fits as ⟨o', ho'⟩
    step with vfrom as ⟨s4, q5, _⟩
    step with put_one hw v low o' a s4 q5 d2 rl (by omega) (by omega) as ⟨v', u1, u2, u3⟩
    rw [q1] at t3
    obtain ⟨a1, a2, a3⟩ := added d1 t1 (by omega) (by omega) t3 t4
    refine ⟨_, rfl, ?_⟩
    simp only [q2 s3 t4]
    refine ⟨a1, u1, a2.trans d3, by omega, fun k' hk' c hc => ?_, ?_⟩
    · rw [a3, d5 k' hk' c hc, sum_step hd, h4, ← hk, ← hj]
      simp only [in_block hc]
      split
      · subst k'
        rw [eH, Nat.add_sub_cancel_left, q3, fq_drop, ho]
        simp [List.getElem!_eq_getElem?_getD]
      · rfl
    · rw [flat_succ, u3, d6, ← hk, ← hj, eF, ho']
  · rintro it it' ⟨ks, v⟩ e ⟨d1, d2, d3, d4, d5, d6⟩
    unfold party.PlanEchoed.open_loop0.body
    simp only [e, bind_tc_ok]
    dsimp only at d1 d2 d3 d4 d5 d6
    refine (spec_ok _).2 ⟨_, rfl, d1, d2, d3, by show v.val.length ≤ _; omega, ?_, ?_⟩
    · show fq ks.val.val = _
      rw [keyShares, show (plannedOf x).earlier.earlier.session.shape.keys = K from hK]
      refine eq_flat (w := g.s.width) (by rw [fq_length, d3, z2]) (fun k => by simp; omega) fun k hk c hc => ?_
      rw [d5 k hk c hc, ofFn_get _ (show c < g.s.groups * 256 by omega), sum_get, Finset.sum_apply,
        show (plannedOf x).plan.makers = nats x.plan.makers.val from rfl, nats_length]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Nat.mul_le_mul_right d hk
      rw [Nat.succ_mul, show K * d = n.val from hn.symm] at this
      have hj' : j < d := Finset.mem_range.1 hj
      rw [if_pos (by omega), nats_get]; rfl
    · show fq v.val = _
      rw [keyOpens, show (plannedOf x).earlier.earlier.session.shape.keys = K from hK, d6, hn, range_mul]
      refine List.flatMap_congr fun k _ => ?_
      rw [show (plannedOf x).plan.makers = nats x.plan.makers.val from rfl, ← flat_nats]
      refine List.flatMap_congr fun j hj => ?_
      have hj' := List.mem_range.1 hj
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hj', Nat.mod_eq_of_lt hj',
        Nat.zero_add]

end Refine.Freshet.Prepare.Decide
