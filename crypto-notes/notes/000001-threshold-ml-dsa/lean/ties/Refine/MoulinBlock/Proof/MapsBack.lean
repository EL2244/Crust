import Refine.MoulinBlock.Proof.MapsSpread
import Refine.MoulinBlock.Proof.MapsPure
/-! # The transpose of the sums along lines -/
noncomputable section
namespace Refine.MoulinBlock.Maps
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin Refine.MoulinLines
open Refine.MoulinLines.Factor moulin_block moulin_block.maps.Lines.Insts.Moulin_mpcProgramOutsideLinear
open _root_.Moulin (P Fp sign)

variable {D : moulin_lines.profile.Profile} {M : Profile} {first : Fin 3 → M.Line} {N : Source M.Public M.Secret M.attempts}
  (L : Layout D M first N) (G : Good M first) (y : alloc.vec.Vec U8) (out : Slice U64) {w : ℕ → Fp} (lines : Usize) (scale : U64)
  (hw : Fps out.val (2 * M.lines) w) (hlines : lines.val = M.lines) (hscale : Fp1 scale 4⁻¹)
/-- The q words of v are reduced, and hold g c where line c of the first n is in use. -/
def Held (first : Fin 3 → M.Line) (m n : ℕ) (g : ℕ → Fp) (v : List U64) : Prop :=
  ∃ f, Fps v M.q f ∧ ∀ c < n, classAt M first (m + c) < 3 → f c = g c
theorem Held.skip {m n g v} (h : Held first m n g v) (c : ¬ classAt M first (m + n) < 3) : Held first m (n + 1) g v :=
  h.imp fun _ h => ⟨h.1, fun i hi k => h.2 i (lt_of_le_of_ne (by omega) fun e => c (e ▸ k)) k⟩
theorem Held.set {m n g v} (h : Held first m n g v) {x : U64} (hx : Fp1 x (g n)) : Held first m (n + 1) g (v.set n x) := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨_, h1.set n hx, fun i hi k => ?_⟩
  split_ifs with e
  exacts [e ▸ rfl, h2 i (by omega) k]
include L G hw hlines hscale

/-- The classes and the weights of the q lines of direction a and offset b. -/
theorem gather_spec (s t : alloc.vec.Vec U64) (kinds : alloc.vec.Vec Usize) (a b : Usize) {f g : ℕ → Fp} (hs : Fps s.val M.q f)
    (ht : Fps t.val M.q g) (hk : kinds.val.length = M.q) (ha : a.val < directions M) (hb : b.val < M.q) :
    transpose_loop0_loop0 ⟨D, y⟩ ⟨0#usize, D.prime⟩ out D.prime D.levels D.directions D.mixed D.counts D.weights D.lengths
      D.own_short D.own_long D.attempts D.variance D.noise lines scale s t kinds a b ⦃ r =>
      let m := M.q ^ 2 * a.val + M.q * b.val
      Held first m M.q (fun c => 4⁻¹ * w (lineOf M (m + c))) r.1.val ∧ Held first m M.q (fun c => w (M.lines + lineOf M (m + c))) r.2.1.val ∧
      nats r.2.2.val = (List.range M.q).map fun c => classAt M first (m + c) ⦄ := by
  have hq := L.sized.prime
  have q8 := G.q
  have lo := hw.1
  have top := out.property
  unfold transpose_loop0_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U64 × alloc.vec.Vec U64 × alloc.vec.Vec Usize) =>
    let m := M.q ^ 2 * a.val + M.q * b.val
    Held first m k (fun c => 4⁻¹ * w (lineOf M (m + c))) x.1.val ∧ Held first m k (fun c => w (M.lines + lineOf M (m + c))) x.2.1.val ∧
    x.2.2.val.length = M.q ∧ ∀ j < k, x.2.2.val[j]!.val = classAt M first (m + j)) _ _ _ _ (by simp)
    ⟨⟨f, hs, nofun⟩, ⟨g, ht, nofun⟩, hk, nofun⟩ ?_ ?_
  · rintro c it it' ⟨s, t, kinds⟩ hc en ⟨h1, h2, len, h3⟩
    dsimp only at h1 h2 len h3
    rw [hq] at hc
    have lt := place_lt hb hc
    have cap : M.q ^ 2 < 2 ^ 16 := by nlinarith
    have ls : s.val.length = M.q := h1.elim fun _ h => h.1.1
    have lt' : t.val.length = M.q := h2.elim fun _ h => h.1.1
    unfold transpose_loop0_loop0.body
    simp only [en, bind_tc_ok, profile_eta]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step with L.kind a j ha as ⟨k, hk⟩
    rw [hj, hi, hq, ← add_assoc] at hk
    step as ⟨x, back, hx, hback⟩
    have kinds' : (back k).val.length = M.q ∧ ∀ u < c.val + 1, (back k).val[u]!.val = classAt M first (M.q ^ 2 * a.val + M.q * b.val + u) := by
      rw [hback, alloc.vec.Vec.set_val_eq]
      refine ⟨by simp [len], fun u hu => ?_⟩
      rw [set_get (by omega)]
      split_ifs with e
      exacts [e ▸ hk, h3 u (by omega)]
    have lk := kinds'.1
    step as ⟨κ, hκ⟩
    have eκ : κ.val = classAt M first (M.q ^ 2 * a.val + M.q * b.val + c.val) := by
      rw [← kinds'.2 c.val (by omega), hκ, getElem!_pos _ _ (by omega)]
    have three : κ < moulin_lines.profile.KINDS ↔ κ.val < 3 := by unfold moulin_lines.profile.KINDS; rfl
    split
    · obtain ⟨l, hl⟩ := (G.kept (m := M.q ^ 2 * a.val + M.q * b.val + c.val) (by nlinarith)).1 (eκ ▸ three.1 ‹_›)
      have ll := l.isLt
      step as ⟨i', hi'⟩
      step as ⟨j', hj'⟩
      step with L.place a j' ha as ⟨u, hu, _⟩
      have eu : u.val = lineOf M (M.q ^ 2 * a.val + M.q * b.val + c.val) := by
        rw [← hl, lineOf_listed]; exact hu l (by rw [hl, hj', hi', hq, add_assoc])
      have lu : u.val < M.lines := by rw [eu, ← hl, lineOf_listed]; exact ll
      step as ⟨p, hp⟩
      step with Circ.mul_spec _ _ _ _ hscale (hp ▸ hw.get _ : Fp1 p (w u.val)) as ⟨p', hp'⟩
      step as ⟨o, ho⟩
      step as ⟨z, hz⟩
      have fz : Fp1 z (w (M.lines + u.val)) := by rw [← hlines, ← ho, hz]; exact hw.get _
      step as ⟨_, b1, _, e1⟩
      step as ⟨_, b2, _, e2⟩
      refine ⟨_, rfl, ?_, ?_, kinds'⟩
      · rw [e1, alloc.vec.Vec.set_val_eq]; exact h1.set (eu ▸ hp')
      · rw [e2, alloc.vec.Vec.set_val_eq]; exact h2.set (eu ▸ fz)
    · have no := mt three.2 ‹_›
      exact (spec_ok _).2 ⟨_, rfl, h1.skip (eκ ▸ no), h2.skip (eκ ▸ no), kinds'⟩
  · rintro it it' ⟨s, t, kinds⟩ en ⟨h1, h2, len, h3⟩
    dsimp only at h1 h2 len h3
    unfold transpose_loop0_loop0.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hq ▸ h1, hq ▸ h2, List.ext_getElem (by simp [nats, len]) fun i i1 i2 => ?_⟩
    have hi : i < kinds.val.length := by simpa [nats] using i1
    simpa [nats, getElem!_pos kinds.val i hi] using h3 i (by omega)

omit L G hw hlines hscale in
theorem held_sum {m lo hi a b : ℕ} {f g e : ℕ → Fp} {z : Common.Bytes} (h : ∀ c < M.q, classAt M first (m + c) < 3 → f c = g c) :
    ∑ c ∈ range M.q, f c * ∑ k ∈ Ico lo hi, term M first z e (classAt M first (m + c)) a b c k =
      ∑ c ∈ range M.q, g c * ∑ k ∈ Ico lo hi, term M first z e (classAt M first (m + c)) a b c k := by
  refine sum_congr rfl fun c hc => ?_
  by_cases k : classAt M first (m + c) < 3
  · rw [h c (mem_range.1 hc) k]
  · simp only [le_antisymm (classAt_le _) (not_lt.1 k), term_three, sum_const_zero, mul_zero]

/-- All lines, direction by direction and offset by offset. -/
theorem lines_spec (hy : y.val.length = publicBytes M) (n : Usize) (hn : n.val = directions M * M.q) (sums s t : alloc.vec.Vec U64)
    (kinds : alloc.vec.Vec Usize) {f g : ℕ → Fp} (h0 : sums.val = List.replicate (pointCount M) 0#u64) (hs : Fps s.val M.q f)
    (ht : Fps t.val M.q g) (hk : kinds.val.length = M.q) :
    transpose_loop0 ⟨D, y⟩ ⟨0#usize, n⟩ D.prime D.levels D.directions D.mixed D.counts D.weights D.lengths D.own_short D.own_long
      D.attempts D.variance D.noise y out D.prime D.levels D.directions D.mixed D.counts D.weights D.lengths D.own_short
      D.own_long D.attempts D.variance D.noise lines scale sums s t kinds ⦃ r => r.val.length = pointCount M ∧
      ∀ e, dot r.val (pointCount M) e = ∑ m ∈ range (directions M * M.q ^ 2), partAt first (bytes y.val) w e m ⦄ := by
  have S := L.sized
  have hq := S.prime
  have q0 := Nat.pos_of_ne_zero M.q_ne
  have four : moulin_lines.profile.SHORT.val = 4 := by unfold moulin_lines.profile.SHORT; rfl
  have few : n.val ≤ 64 * 256 := hn ▸ Nat.mul_le_mul G.directions.le G.q.le
  have zero (j : ℕ) : sums.val[j]! = 0#u64 := by
    rw [h0, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  unfold transpose_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U64 × alloc.vec.Vec U64 × alloc.vec.Vec U64 × alloc.vec.Vec Usize) =>
    x.1.val.length = pointCount M ∧ (∀ j : ℕ, x.1.val[j]!.val ≤ k * (24 * P)) ∧
    (∀ e, dot x.1.val (pointCount M) e = ∑ m ∈ range (M.q * k), partAt first (bytes y.val) w e m) ∧
    (∃ f, Fps x.2.1.val M.q f) ∧ (∃ g, Fps x.2.2.1.val M.q g) ∧ x.2.2.2.val.length = M.q) _ _ _ _ (by simp)
    ⟨by simp [h0], fun j => by simp [zero], fun e => by simp [dot, zero], ⟨f, hs⟩, ⟨g, ht⟩, hk⟩ ?_ ?_
  · rintro ab it it' ⟨u, s, t, kinds⟩ hab en ⟨len, cap, hd, ⟨f, hs⟩, ⟨g, ht⟩, hk⟩
    dsimp only at len cap hd hs ht hk
    unfold transpose_loop0.body
    simp only [en, bind_tc_ok, profile_eta, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    rw [hq] at ea eb
    have ha : a.val < directions M := ea ▸ Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hb : b.val < M.q := eb ▸ Nat.mod_lt _ q0
    step with gather_spec L G y out lines scale hw hlines hscale s t kinds a b hs ht hk ha hb as ⟨s', t', k', hf, hg, ek⟩
    obtain ⟨f', f1, f2⟩ := hf
    obtain ⟨g', g1, g2⟩ := hg
    have room : ab.val * (24 * P) + 12 * P + 12 * P < 2 ^ 64 := by
      have : ab.val * (24 * P) ≤ 64 * 256 * (24 * P) := Nat.mul_le_mul_right _ (by omega)
      unfold P at *; omega
    step with spread_spec L G y u.slice s'.deref k'.deref a b 0#usize moulin_lines.profile.SHORT hy len cap (Nat.lt_of_add_right_lt room)
      (by rwa [deref_val]) (by rwa [deref_val]) (fun _ => classAt_le _) ha hb (by simp) (four ▸ G.length.1) as ⟨u1, l1, c1, d1⟩
    step with spread_spec L G y u1 t'.deref k'.deref a b moulin_lines.profile.SHORT D.levels hy l1 c1 room
      (by rwa [deref_val]) (by rwa [deref_val]) (fun _ => classAt_le _) ha hb (by rw [four, S.levels]; exact G.length.1)
      S.levels.le as ⟨u2, l2, c2, d2⟩
    refine ⟨_, rfl, l2, fun j => (c2 j).trans (by rw [add_mul]; omega), fun e => ?_, ⟨_, f1⟩, ⟨_, g1⟩,
      by simpa [nats] using congrArg List.length ek⟩
    show dot u2.val _ e = _
    rw [d2, d1, held_sum f2, held_sum g2, four, S.levels, mul_add, mul_one, sum_range_add, add_assoc, ← sum_add_distrib]
    refine congrArg₂ _ (hd e) (sum_congr rfl fun c hc => ?_)
    rw [partAt_eq _ _ _ (mem_range.1 hc), ← ea, ← eb, part, add_assoc]
  · rintro it it' ⟨u, s, t, kinds⟩ en ⟨len, -, hd, -⟩
    unfold transpose_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, len, fun e => by rw [hd, hn, mul_comm (directions M), mul_comm (directions M), sq, mul_assoc]⟩

omit L G hw hlines hscale in
/-- The sums, reduced. -/
theorem reduce_spec (sums v : alloc.vec.Vec U64) (hv : v.val = []) :
    transpose_loop1 ⟨0#usize, sums.len⟩ sums v ⦃ r => Fps r.val sums.val.length fun j => sums.val[j]!.val ⦄ := by
  have top := sums.property
  unfold transpose_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec U64) => Fps x.val k fun j => sums.val[j]!.val) _ _ _ _ (by simp)
    ⟨by simp [hv], by simp⟩ ?_ ?_
  · intro i it it' x hi en h
    have lx := h.1
    have hi' : i.val < sums.val.length := by simpa using hi
    unfold transpose_loop1.body
    simp only [en, bind_tc_ok]
    step as ⟨u, hu⟩
    step with Circ.reduce_spec as ⟨f, hf⟩
    step as ⟨x', hx⟩
    refine ⟨_, rfl, hx ▸ (fps_push h hf).congr fun j _ => ?_⟩
    split_ifs with e
    · rw [e, hu, getElem!_pos sums.val _ hi']
    · rfl
  · intro it it' x en h
    unfold transpose_loop1.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

omit L hscale in
/-- The weights of the own signs follow. -/
theorem own_spec (v : alloc.vec.Vec U64) (n : Usize) (hn : n.val = 2 * M.lines) {m : ℕ} {f : ℕ → Fp} (hv : Fps v.val m f)
    (hm : m < 2 ^ 31) {x z : U64} {c d : Fp} (hx : Fp1 x c) (hz : Fp1 z d) :
    transpose_loop2 ⟨0#usize, n⟩ out lines v (Array.make 2#usize [x, z]) ⦃ r => Fps r.val (m + 2 * M.lines) fun j =>
      if j < m then f j else (if j - m < M.lines then c else d) * w (j - m) ⦄ := by
  have big := usize_big
  have few := G.order.2.2
  have pos : 0 < M.lines := by have := G.order.1.two_le; omega
  have lo := hw.1
  unfold transpose_loop2
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => Fps r.val (m + k) fun j =>
    if j < m then f j else (if j - m < M.lines then c else d) * w (j - m)) _ _ _ _ (by simp)
    (hv.congr fun j hj => (if_pos hj).symm) ?_ ?_
  · intro i it it' r hi en h
    have lr := h.1
    unfold transpose_loop2.body
    simp only [en, bind_tc_ok]
    step as ⟨k, hk⟩
    rw [hlines] at hk
    have two : k.val < 2 := hk ▸ Nat.div_lt_of_lt_mul (by omega)
    step as ⟨u, hu⟩
    have fu : Fp1 u (if i.val < M.lines then c else d) := by
      split_ifs with e
      · have : k.val = 0 := hk ▸ Nat.div_eq_of_lt e
        simpa [hu, this] using hx
      · have : k.val = 1 := by have := Nat.div_pos (not_lt.1 e) pos; omega
        simpa [hu, this] using hz
    step as ⟨o, ho⟩
    step with Circ.mul_spec _ _ _ _ fu (ho ▸ hw.get _ : Fp1 o (w i.val)) as ⟨p, hp⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, hr ▸ (fps_push h hp).congr fun j _ => ?_⟩
    split_ifs with e1 e2 <;> first | omega | rfl | simp_all
  · intro it it' r en h
    unfold transpose_loop2.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩

omit hlines hscale in
/-- The transpose gives weights t on points and own signs, under which any values have the weighted sum of their two sums. -/
theorem transpose_spec (hy : y.val.length = publicBytes M) (small : pointCount M < 2 ^ 31) :
    transpose ⟨D, y⟩ out ⦃ r => ∃ t, Fps r.val (outerAt M) t ∧ ∀ e, ∑ j ∈ range (outerAt M), t j * e j =
      ∑ l : M.Line, w l * short M (publicOf M (bytes y.val)) e l +
        ∑ l : M.Line, w (M.lines + l) * long M (publicOf M (bytes y.val)) e l ⦄ := by
  obtain ⟨hq, -, hd, -, points, count, -, outer, -⟩ := L.sized
  have big := usize_big
  have few := G.order.2.2
  have dq : D.directions.val * D.prime.val ≤ 64 * 256 := by rw [hq, hd]; exact Nat.mul_le_mul G.directions.le G.q.le
  obtain ⟨-, e1, e2, -⟩ := L.numbers
  unfold transpose
  step with count as ⟨lines, hlines⟩
  step with Circ.reduce_spec as ⟨f, hf⟩
  step with Circ.inv_spec _ _ hf as ⟨scale, hs⟩
  rw [show moulin_lines.profile.DIVISOR.val = 4 by unfold moulin_lines.profile.DIVISOR; rfl, Nat.cast_ofNat] at hs
  step with points as ⟨n, hn⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 n rfl as ⟨sums, h0, _⟩
  step with zeros_spec as ⟨s, es⟩
  step with zeros_spec as ⟨t, et⟩
  step as ⟨kinds, _, hk⟩
  step as ⟨m, hm⟩
  step with lines_spec L G y out lines scale hw hlines hs hy m (by rw [hm, hq, hd]) sums s t kinds (hn ▸ h0)
    (hq ▸ es) (hq ▸ et) (hk.trans hq) as ⟨u, lu, du⟩
  step with outer as ⟨o, ho⟩
  step with reduce_spec u _ (with_capacity_val o) as ⟨v, hv⟩
  step with Circ.reduce_spec as ⟨a, ha⟩
  step with Circ.mul_spec _ _ _ _ hs ha as ⟨a', ha'⟩
  step with Circ.reduce_spec as ⟨b, hb⟩
  step as ⟨k, hk'⟩
  rw [e1, Nat.cast_ofNat] at ha'
  rw [← Int.cast_natCast, e2] at hb
  refine spec_mono (own_spec G out lines hw hlines v k (by rw [hk', hlines]) (lu ▸ hv) small ha' hb) fun r hr => ⟨_, hr, fun e => ?_⟩
  rw [← parts_sum _ _ _ G, ← du, outerAt, sum_range_add, dot]
  refine congrArg₂ _ (sum_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj)]) (sum_congr rfl fun j _ => ?_)
  rw [if_neg (by omega), Nat.add_sub_cancel_left]
end Refine.MoulinBlock.Maps
