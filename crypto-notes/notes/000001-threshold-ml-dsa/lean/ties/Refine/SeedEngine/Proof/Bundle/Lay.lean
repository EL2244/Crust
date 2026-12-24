import Refine.SeedEngine.Proof.Bundle.Read
/-! # Runs of lanes and their blocks -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof
variable {m : ℕ}

/-- Run k takes the lanes d k to d (k + 1) of a place that starts at lane a of its slot, and stays in one coordinate. -/
def Runs (a count points : ℕ) (l : List (Array Usize 4#usize)) : Prop := ∃ d : ℕ → ℕ, d 0 = 0 ∧ d l.length = count ∧
  ∀ k (h : k < l.length), d k < d (k + 1) ∧ d (k + 1) ≤ count ∧ (a + d k) % points + (d (k + 1) - d k) ≤ points ∧
    nats l[k].val = [(a + d k) / points, (a + d k) % points, d k, d (k + 1) - d k]
abbrev Four := Array Usize 4#usize
theorem Runs.push {a n n' points : ℕ} {l : List Four} {x : Four} (h : Runs a n points l) (h1 : n < n')
    (h2 : (a + n) % points + (n' - n) ≤ points) (hx : nats x.val = [(a + n) / points, (a + n) % points, n, n' - n]) :
    Runs a n' points (l ++ [x]) := by
  obtain ⟨d, d0, d1, hd⟩ := h
  refine ⟨fun k => if k ≤ l.length then d k else n', by simp [d0], by simp, fun k hk => ?_⟩
  by_cases c : k < l.length
  · obtain ⟨g1, g2, g3, g4⟩ := hd k c
    simp only [if_pos c.le, if_pos (Nat.succ_le_of_lt c), List.getElem_append_left c]
    exact ⟨g1, by omega, g3, g4⟩
  · obtain rfl : k = l.length := by simp at hk; omega
    simp only [le_refl, if_true, d1, if_neg (Nat.not_succ_le_self _), List.getElem_concat_length]
    exact ⟨h1, trivial, h2, hx⟩
theorem runs_spec (a count points : Usize) (hp : 0 < points.val ∨ count.val = 0) (h : a.val + count.val ≤ Usize.max) :
    bundle.runs a count points ⦃ r => Runs a.val count.val points.val r.val ⦄ := by
  unfold bundle.runs bundle.runs_loop
  refine loop.spec_decr_nat (fun s => count.val - s.2.val)
    (fun s => s.2.val ≤ count.val ∧ s.1.val.length ≤ s.2.val ∧ Runs a.val s.2.val points.val s.1.val) _ _ _ ?_
    ⟨by simp, by simp, fun _ => 0, rfl, rfl, fun k hk => by simp at hk⟩
  rintro ⟨out, d⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [bundle.runs_loop.body]
  split
  · rename_i c
    have c : d.val < count.val := by scalar_tac
    have hp : 0 < points.val := by omega
    step as ⟨i, hi⟩
    step as ⟨b, hb⟩
    step as ⟨i1, hi1⟩
    step as ⟨first, hf⟩
    have : first.val < points.val := hf ▸ Nat.mod_lt _ hp
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    apply WP.spec_bind (Pₘ := fun (k : Usize) => k.val = min (points.val - first.val) (count.val - d.val))
    · split
      · step as ⟨k, hk⟩
        scalar_tac
      · step as ⟨k, hk⟩
        scalar_tac
    intro k hk
    step as ⟨o, ho⟩
    step as ⟨d2, hd2⟩
    refine ⟨by omega, by rw [ho, List.length_append, List.length_singleton]; omega, ?_, by omega⟩
    rw [ho]
    refine Runs.push h3 (by omega) (by rw [← hi1, ← hf]; omega) ?_
    simp [nats, Array.make, hb, hf, hi, hi1, hd2]
  · rename_i c
    have c : d.val = count.val := by scalar_tac
    rw [WP.spec_ok]
    exact c ▸ h3

/-- Writing plane d back changes plane d alone. -/
theorem bit_set_plane {w d e i : ℕ} (l s : List U64) (hs : s.length = w) (hl : d * w + w ≤ l.length) (hi : i < 64 * w) :
    bit (l.setSlice! (d * w) ((l.drop (d * w)).setSlice! 0 s)) (64 * (e * w) + i) =
      if e = d then bit s i else bit l (64 * (e * w) + i) := by
  rw [bit_eq, bit_eq, bit_eq, show (64 * (e * w) + i) / 64 = e * w + i / 64 by omega, show (64 * (e * w) + i) % 64 = i % 64 by omega]
  have hi' : i / 64 < w := by omega
  have l0 : (l.drop (d * w)).length = l.length - d * w := List.length_drop
  have len : ((l.drop (d * w)).setSlice! 0 s).length = l.length - d * w := by rw [List.length_setSlice!, l0]
  split
  · subst e
    rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.add_sub_cancel_left, List.getElem!_setSlice!_middle _ _ _ _ (by omega),
      Nat.sub_zero]
  · rcases Nat.lt_or_gt_of_ne ‹_› with c | c <;> have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt c) <;> rw [Nat.succ_mul] at this
    · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]
    · by_cases hlt : e * w + i / 64 < l.length
      · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), List.getElem!_setSlice!_same _ _ _ _ (by omega)]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
        rw [show d * w + (e * w + i / 64 - d * w) = e * w + i / 64 by omega]
      · rw [getElem!_neg _ _ (by rw [List.length_setSlice!]; exact hlt), getElem!_neg l _ hlt]
theorem part_at (part : Array Usize 4#usize) (i : Usize) {l : List ℕ} (h : nats part.val = l) (hi : i.val < 4) :
    Array.index_usize part i ⦃ r => r.val = l[i.val]! ⦄ :=
  spec_mono (Residue.at_spec part i hi) fun _ e => by rw [e, ← h, Residue.nats_get]
/-- One run, in all planes of its block. -/
theorem lay_part (W : Words64) (blocks x : Slice U64) (mm w each : Usize) (part : Array Usize 4#usize) {b t f len : ℕ} (hm : mm.val = m)
    (h8 : m ≤ 8) (hp : nats part.val = [b, t, f, len]) (hb : b < m) (hl : blocks.val.length = m * m * w.val)
    (hx : x.val.length = m * each.val) (hw : w.val < 2 ^ 40) (he : each.val < 2 ^ 50) (h1 : t + len ≤ 64 * w.val)
    (h2 : f + len ≤ 64 * each.val) (hz : ∀ c < m, ∀ i < len, bit blocks.val (64 * ((b * m + c) * w.val) + (t + i)) = false) :
    bundle.lay_loop0_loop0 ⟨0#usize, mm⟩ blocks x mm w each part ⦃ r => r.val.length = m * m * w.val ∧ ∀ e, ∀ i < 64 * w.val,
      bit r.val (64 * (e * w.val) + i) = if (b * m ≤ e ∧ e < b * m + m) ∧ t ≤ i ∧ i < t + len then
        bit x.val (64 * ((e - b * m) * each.val) + (f + (i - t))) else bit blocks.val (64 * (e * w.val) + i) ⦄ := by
  have M := Take.usize_max W
  have b1 : (b + 1) * m ≤ m * m := Nat.mul_le_mul_right _ hb
  have b2 : m * m ≤ 8 * 8 := Nat.mul_le_mul h8 h8
  have b3 : m * m * w.val ≤ 8 * 8 * w.val := Nat.mul_le_mul_right _ b2
  have b4 : m * each.val ≤ 8 * each.val := Nat.mul_le_mul_right _ h8
  rw [Nat.add_mul, one_mul] at b1
  unfold bundle.lay_loop0_loop0
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = m * m * w.val ∧ ∀ e, ∀ i < 64 * w.val,
      bit r.val (64 * (e * w.val) + i) = if (b * m ≤ e ∧ e < b * m + k) ∧ t ≤ i ∧ i < t + len then
        bit x.val (64 * ((e - b * m) * each.val) + (f + (i - t))) else bit blocks.val (64 * (e * w.val) + i)) _ _ _ _ (by simp)
      ⟨hl, fun e i _ => by rw [if_neg (by simp; omega)]⟩ ?_ ?_
  · rintro c it it' v hc n ⟨g1, g2⟩
    rw [hm] at hc
    have c1 : (b * m + c.val + 1) * w.val ≤ m * m * w.val := Nat.mul_le_mul_right _ (by omega)
    have c2 : (c.val + 1) * each.val ≤ m * each.val := Nat.mul_le_mul_right _ hc
    have c3 : (c.val + 1) * each.val = c.val * each.val + each.val := by rw [Nat.add_mul, one_mul]
    rw [Nat.add_mul _ 1, one_mul] at c1
    simp only [bundle.lay_loop0_loop0.body, n, bind_tc_ok]
    step with part_at part 0#usize hp (by simp) as ⟨i0, e0⟩
    have e0 : i0.val = b := e0
    have : i0.val * mm.val = b * m := by rw [e0, hm]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e2 : i2.val = b * m + c.val := by omega
    have : i2.val * w.val = (b * m + c.val) * w.val := by rw [e2]
    step as ⟨i3, e3⟩
    have e3 : i3.val = (b * m + c.val) * w.val := by omega
    step as ⟨s, back, s1, s2, s3⟩
    have s2 : s.val.length = v.val.length - i3.val := s2
    have : w.val ≤ s.length := by show _ ≤ s.val.length; omega
    step as ⟨into, back1, t1, t2, t3⟩
    have t2 : into.val.length = w.val := t2
    step with part_at part 1#usize hp (by simp) as ⟨i4, e4⟩
    have e4 : i4.val = t := e4
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    have : i6.val * each.val = (c.val + 1) * each.val := by rw [e6]
    step as ⟨i7, e7⟩
    step as ⟨u, u1, u2⟩
    have u2 : u.val.length = i7.val - i5.val := u2
    step with part_at part 2#usize hp (by simp) as ⟨i8, e8⟩
    have e8 : i8.val = f := e8
    step with part_at part 3#usize hp (by simp) as ⟨i9, e9⟩
    have e9 : i9.val = len := e9
    have old : ∀ i < 64 * w.val, bit into.val i = bit blocks.val (64 * ((b * m + c.val) * w.val) + i) := fun i hi => by
      rw [t1, bit_slice _ (by simpa using hi), s1, mul_zero, zero_add, bit_drop, e3, g2 _ i hi, if_neg (by omega)]
    step with copy_bits_spec W into u i4 i8 i9 (by omega) (by omega) (by omega) (by omega)
      (fun i hi => by rw [old _ (by omega), e4]; exact hz _ hc i (e9 ▸ hi)) as ⟨y, y1, y2⟩
    have hs : (back (back1 y)).val = v.val.setSlice! ((b * m + c.val) * w.val) ((v.val.drop ((b * m + c.val) * w.val)).setSlice! 0 y.val) := by
      rw [s3, t3, s1, e3]
    refine ⟨_, rfl, by rw [hs, List.length_setSlice!, g1], fun e i hi => ?_⟩
    rw [hs, bit_set_plane _ _ (by omega) (by omega) hi]
    split
    · subst e
      rw [y2, e4, e8, e9, old i hi]
      by_cases d : t ≤ i ∧ i < t + len
      · rw [if_pos d, if_pos (by omega), u1, bit_slice _ (by omega), e5, Nat.add_sub_cancel_left]
      · rw [if_neg d, if_neg (by omega)]
    · rw [g2 e i hi]
      exact if_congr (by omega) rfl rfl
  · rintro it it' v n h
    simp only [bundle.lay_loop0_loop0.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hm ▸ h⟩

/-- The blocks hold the points l as lanes of a slot: block b holds the lanes from b n on, and zeros past its n points. -/
def Laid (m n : ℕ) (blocks : List U64) (l : List K) : Prop :=
  blocks.length = m * m * ((n + 63) / 64) ∧ ∀ b < m, ∀ i < 64 * ((n + 63) / 64),
    lane m ((n + 63) / 64) (blocks.drop (b * m * ((n + 63) / 64))) i = if i < n then l.getD (b * n + i) 0 else 0
theorem lane_drop (w b i : ℕ) (l : List U64) : lane m w (l.drop (b * m * w)) i =
    ∑ c ∈ Finset.range m, ((bit l (64 * ((b * m + c) * w) + i)).toNat : K) * zeta m ^ c :=
  Finset.sum_congr rfl fun c _ => by
    rw [bit_drop, show 64 * (b * m * w) + (64 * (c * w) + i) = 64 * ((b * m + c) * w) + i by ring]
theorem laid_zero {n : ℕ} {blocks : List U64} (hl : blocks.length = m * m * ((n + 63) / 64)) (h : ∀ x ∈ blocks, x = 0#u64) :
    Laid m n blocks [] := ⟨hl, fun b _ i _ => by
  rw [lane_drop, Finset.sum_eq_zero fun c _ => by rw [bit_all_zero h, Bool.toNat_false, Nat.cast_zero, zero_mul], List.getD_nil, ite_self]⟩
theorem getD_take {l v : List K} {d j : ℕ} (hd : d ≤ v.length) : (l ++ v.take d).getD j 0 =
    if j < l.length then l.getD j 0 else if j < l.length + d then v.getD (j - l.length) 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left ‹_›]
  · rw [List.getElem?_append_right (by omega), List.getElem?_take]
    split
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega)]; rfl
theorem lay_spec (W : Words64) (blocks x : Slice U64) (mm a count points : Usize) {l v : List K} (hd : Degree m) (hm : mm.val = m)
    (hb : Laid m points.val blocks.val l) (ha : l.length = a.val) (hv : v.length = count.val)
    (hx : x.val.length = m * ((count.val + 63) / 64))
    (hxv : ∀ i < count.val, lane m ((count.val + 63) / 64) x.val i = v.getD i 0)
    (room : a.val + count.val ≤ m * points.val) (hp : points.val < 2 ^ 40) :
    bundle.lay blocks x mm a count points ⦃ r => Laid m points.val r.val (l ++ v) ⦄ := by
  have M := Take.usize_max W
  have h8 := hd.bounds.2.1
  have big : m * points.val ≤ 8 * points.val := Nat.mul_le_mul_right _ h8
  unfold bundle.lay
  step with runs_spec a count points (by omega) (by omega) as ⟨parts, hr⟩
  obtain ⟨d, d0, d1, hr⟩ := hr
  step as ⟨w, hw⟩
  step as ⟨each, he⟩
  have hw : w.val = (points.val + 63) / 64 := hw
  have he : each.val = (count.val + 63) / 64 := he
  unfold bundle.lay_loop0
  refine index_loop _ (fun k (r : Slice U64) => Laid m points.val r.val (l ++ v.take (d k))) _ _ _ _ (by simp) (by simpa [d0] using hb) ?_ ?_
  · rintro k it it' s hk n ⟨g1, g2⟩
    have hk : k.val < parts.val.length := by simpa using hk
    obtain ⟨r1, r2, r3, r4⟩ := hr k.val hk
    have pos : 0 < points.val := by omega
    have dm := Nat.div_add_mod' (a.val + d k.val) points.val
    have lt := Nat.mod_lt (a.val + d k.val) pos
    have hb : (a.val + d k.val) / points.val < m := (Nat.div_lt_iff_lt_mul pos).2 (by omega)
    generalize (a.val + d k.val) / points.val = b at *
    generalize (a.val + d k.val) % points.val = t at *
    rw [← hw] at g1 g2
    rw [← he] at hx hxv
    simp only [bundle.lay_loop0.body, n, bind_tc_ok]
    step as ⟨part, hpart⟩
    step with lay_part W s x mm w each part hm h8 (hpart ▸ r4) hb g1 hx (by omega) (by omega) (by omega) (by omega) (fun c hc i hi => by
      have := g2 b hb (t + i) (by omega)
      rw [if_pos (by omega), getD_take (by omega), if_neg (by omega), if_neg (by omega), lane_drop] at this
      exact Rings.bits_of_sum hd (g := fun _ => false) (this.trans (by simp)) c hc) as ⟨y, y1, y2⟩
    refine ⟨_, rfl, ?_⟩
    rw [Laid, ← hw]
    refine ⟨y1, fun e he' i hi => ?_⟩
    have old := g2 e he' i hi
    rw [lane_drop] at old ⊢
    by_cases c : e = b ∧ t ≤ i ∧ i < t + (d (k.val + 1) - d k.val)
    · obtain ⟨rfl, c⟩ := c
      rw [if_pos (by omega), getD_take (by omega), if_neg (by omega), if_pos (by omega),
        show e * points.val + i - l.length = d k.val + (i - t) by omega, ← hxv _ (by omega)]
      exact Finset.sum_congr rfl fun c' hc' => by
        rw [y2 _ i hi, if_pos (by have := Finset.mem_range.1 hc'; omega), Nat.add_sub_cancel_left]
    · have same : ∀ c' ∈ Finset.range m, ((bit y.val (64 * ((e * m + c') * w.val) + i)).toNat : K) * zeta m ^ c' =
          ((bit s.val (64 * ((e * m + c') * w.val) + i)).toNat : K) * zeta m ^ c' := fun c' hc' => by
        have hc' := Finset.mem_range.1 hc'
        rw [y2 _ i hi, if_neg fun h => c ⟨by
          by_contra ne
          exact plane_ne (w := m) (i := c') (j := e * m + c' - b * m) ne hc' (by omega) (by omega), by omega⟩]
      rw [Finset.sum_congr rfl same, old]
      refine if_ctx_congr Iff.rfl (fun hi' => ?_) fun _ => rfl
      rw [getD_take (by omega), getD_take (by omega)]
      refine if_ctx_congr Iff.rfl (fun _ => rfl) fun _ => if_congr ⟨by omega, fun h => ?_⟩ rfl rfl
      by_contra ne
      have eb : e = b := by
        by_contra ne'
        exact plane_ne (w := points.val) (i := i) (j := e * points.val + i - b * points.val) ne' hi' (by omega) (by omega)
      subst eb
      exact c ⟨rfl, by omega⟩
  · rintro it it' s n h
    simp only [bundle.lay_loop0.body, n, bind_tc_ok]
    rw [vec_len_val, d1, ← hv, List.take_length] at h
    exact (spec_ok _).2 ⟨s, rfl, h⟩

end Refine.SeedEngine.Batch.Proof
