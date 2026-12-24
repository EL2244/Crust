import Refine.SeedEngine.Proof.Powers.Tables.New
/-! # The tables of powers are read -/
noncomputable section
namespace Refine.SeedEngine.Proof.PowerTables
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

/-- The part of n in window w of B bits. -/
def window (B w n : ℕ) : ℕ := n / 2 ^ (w * B) % 2 ^ B * 2 ^ (w * B)
theorem window_add (B w n : ℕ) : n % 2 ^ (w * B) + window B w n = n % 2 ^ ((w + 1) * B) := by
  rw [window, add_mul, one_mul, pow_add, Nat.mod_mul, mul_comm (2 ^ (w * B))]
theorem window_le (B w n : ℕ) : window B w n ≤ n :=
  (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)

/-- The table of one base and one window. -/
def IsTable (table : Slice k.K) (g : K) (B w bits : ℕ) : Prop := table.val.length = 2 ^ B ∧
  ∀ v < 2 ^ B, v * 2 ^ (w * B) < 2 ^ bits → elK table.val[v]! = g ^ (v * 2 ^ (w * B))

theorem fetch_spec {g bits} (here width mask w : Usize) (row : Array k.K 64#usize) (table : Slice k.K) (rest : Slice U32)
    (ht : IsTable table g width.val w.val bits) (hm : mask.val = 2 ^ width.val - 1) (hw : w.val * width.val < 32) (hh : here.val ≤ 64)
    (hr : here.val ≤ rest.val.length) (he : ∀ x ∈ rest.val, x.val < 2 ^ bits) :
    link.powers.Tables.apply_loop0_loop0_loop0 ⟨0#usize, here⟩ width mask row w table rest ⦃ r =>
      ∀ a < here.val, elK r.val[a]! = g ^ window width.val w.val (rest.val[a]!).val ⦄ := by
  unfold link.powers.Tables.apply_loop0_loop0_loop0
  refine spec_mono (fill_loop _ (fun a v => elK v = g ^ window width.val w.val (rest.val[a]!).val) _ _ row (by simp) hh ?_ ?_) ?_
  · intro a it it' x _ ha n _ _
    have hP := Nat.two_pow_pos width.val
    have hl := ht.1
    have := usize_big
    simp only [link.powers.Tables.apply_loop0_loop0_loop0.body, n, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    have e4 : i4.val = i3.val := by rw [h4]; scalar_tac
    have e5 : i5.val = i1.val / 2 ^ (w.val * width.val) % 2 ^ width.val := by
      rw [h5, UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod, e4, h3, h2, Nat.shiftRight_eq_div_pow]
    have l5 : i5.val < 2 ^ width.val := by rw [e5]; exact Nat.mod_lt _ hP
    step as ⟨k1, h6⟩
    step as ⟨a1, h7⟩
    refine ⟨k1, ?_, by rw [h7]⟩
    have e1 : rest.val[a.val]! = i1 := by rw [h1, getElem!_pos]
    have := lt_of_le_of_lt (window_le width.val w.val i1.val) (he i1 (h1 ▸ List.getElem_mem _))
    rw [h6, ← getElem!_pos table.val i5.val (by omega), ht.2 _ l5 (by rw [e5]; exact this), e1, e5, window]
  · intro it it' x n
    simp [link.powers.Tables.apply_loop0_loop0_loop0.body, n]
  · intro r h a ha
    exact h.1 a (by simp) ha

theorem set_cell (l : List (Array k.K 64#usize)) (i j a : ℕ) (x : Array k.K 64#usize) (h : i < l.length) :
    SeedEngine.cell (l.set i x) j a = if j = i then elK x.val[a]! else SeedEngine.cell l j a := by
  rw [SeedEngine.cell, get_set _ _ _ _ h]; split <;> rfl

theorem row_eq {g : K} {B w x here : ℕ} {e rest : List U32} {row row' f : List k.K} (l : row.length = 64)
    (hh : here = min 64 rest.length) (hr : rest.length = e.length - 64 * x) (er : rest = e.drop (64 * x))
    (h : ∀ a < here, elK row[a]! = g ^ window B w (rest[a]!).val) (e' : row' = row.setSlice! here f)
    (ef : f = List.replicate (64 - here) k.K.ONE) : ∀ a < 64, elK row'[a]! = g ^ window B w ((nats e).getD (64 * x + a) 0) := by
  intro a ha
  rw [e']
  by_cases c : a < here
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ c, h a c, er]
    congr 2
    have : 64 * x + a < e.length := by omega
    simp [nats, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, this]
  · have : e.length ≤ 64 * x + a := by omega
    rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [ef]; simp; omega, by omega⟩, ef,
      getElem!_pos (List.replicate (64 - here) k.K.ONE) _ (by simp; omega), List.getElem_replicate, elK_one,
      List.getD_eq_default _ _ (by simpa using this)]
    simp [window]
theorem times_rows {x y z : List k.K} (hx : x.length = 64) (hy : y.length = 64)
    (h : elsK z = List.zipWith (· * ·) (elsK x) (elsK y)) : z.length = 64 ∧ ∀ a < 64, elK z[a]! = elK x[a]! * elK y[a]! := by
  have lz : z.length = 64 := by simpa [hx, hy] using congrArg List.length h
  refine ⟨lz, fun a ha => ?_⟩
  rw [← elsK_get (by omega), h, ← elsK_get (by omega), ← elsK_get (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, hx, hy, ha]

theorem words_spec {g bits} (n width t mask w : Usize) (e : Slice U32) (out : Slice (Array k.K 64#usize)) (row : Array k.K 64#usize)
    (table : Slice k.K) (ht : IsTable table g width.val w.val bits) (hm : mask.val = 2 ^ width.val - 1) (hw : w.val * width.val < 32)
    (he : ∀ x ∈ e.val, x.val < 2 ^ bits) (hn : n.val = out.val.length) (hl : 64 * (out.val.length - 1) ≤ e.val.length)
    (htw : t.val + w.val ≤ Usize.max) :
    link.powers.Tables.apply_loop0_loop0 ⟨0#usize, n⟩ width t e out mask row w table ⦃ r _ => r.val.length = out.val.length ∧
      ∀ i < out.val.length, ∀ a < 64, SeedEngine.cell r.val i a = (if t.val + w.val = 0 then 1 else SeedEngine.cell out.val i a) *
        g ^ window width.val w.val ((nats e.val).getD (64 * i + a) 0) ⦄ := by
  unfold link.powers.Tables.apply_loop0_loop0
  refine index_loop _ (fun x (s : Slice (Array k.K 64#usize) × Array k.K 64#usize) => s.1.val.length = out.val.length ∧
      (∀ i < x, ∀ a < 64, SeedEngine.cell s.1.val i a = (if t.val + w.val = 0 then 1 else SeedEngine.cell out.val i a) *
        g ^ window width.val w.val ((nats e.val).getD (64 * i + a) 0)) ∧ ∀ i, x ≤ i → ∀ a, SeedEngine.cell s.1.val i a = SeedEngine.cell out.val i a)
    _ _ _ (out, row) (by simp) ⟨rfl, fun i hi => by simp at hi, fun _ _ _ => rfl⟩ ?_ ?_
  · rintro x it it' ⟨o, r⟩ hx nx ⟨hlen, hin, hout⟩
    dsimp only at hlen hin hout
    have hL : link.powers.LANES.val = 64 := by simp [link.powers.LANES]
    have := e.property
    have : link.powers.LANES.val * x.val ≤ Usize.max := by rw [hL]; omega
    simp only [link.powers.Tables.apply_loop0_loop0.body, nx, bind_tc_ok]
    step as ⟨i1, h1⟩
    rw [hL] at h1
    have : i1.val ≤ e.val.length := by omega
    step as ⟨rest, hrest, hrl⟩
    have hrl : rest.val.length = e.val.length - 64 * x.val := by rw [hrest, List.length_drop, h1]
    have hh : (if rest.len < link.powers.LANES then ok rest.len else ok link.powers.LANES : Result Usize) ⦃ here =>
        here.val = min 64 rest.val.length ⦄ := by
      split <;> simp only [spec_ok] <;> scalar_tac
    refine spec_bind hh fun here hhere => ?_
    refine spec_bind (fetch_spec here width mask w r table rest ht hm hw (by omega) (by omega)
      fun y hy => he y (List.mem_of_mem_drop (hrest ▸ hy))) fun row1 hrow1 => ?_
    step as ⟨s, back, s1, s2, s3⟩
    refine spec_bind (core.slice.Slice.fill.spec _ _ _ (by simp [cloneK])) fun f ⟨f1, f2⟩ => ?_
    have hrow := row_eq (e := e.val) (x := x.val) (row1.property) hhere hrl (by rw [hrest, h1]) hrow1 (s3 f)
      (by rw [f2, show s.length = 64 - here.val by simpa using s2])
    have hxo : x.val < o.val.length := by omega
    clear hh hrow1 s1 s2 s3 f1 f2 hrl hrest hhere
    step as ⟨i3, h3⟩
    split
    · rename_i c
      have c : t.val + w.val = 0 := by rw [← h3, c]; rfl
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, by simp [ho', hlen], fun i hi a ha => ?_, fun i hi a => ?_⟩
      · rw [ho', Slice.set_val_eq, set_cell _ _ _ _ _ hxo]
        by_cases d : i = x.val
        · rw [if_pos d, hrow a ha, if_pos c, one_mul, d]
        · rw [if_neg d]; exact hin i (by omega) a ha
      · rw [ho', Slice.set_val_eq, set_cell _ _ _ _ _ hxo, if_neg (by omega), hout i (by omega)]
    · rename_i c
      have c : ¬ t.val + w.val = 0 := fun d => c (UScalar.eq_of_val_eq (by rw [h3, d]; rfl))
      step as ⟨y, back1, hy, hb1⟩
      step as ⟨u, back2, hu, hb2⟩
      step as ⟨v, hv⟩
      have ly : y.val.length = 64 := y.property
      have lb : (back f).val.length = 64 := (back f).property
      have hu' : u.val = y.val := by simp [hu]
      have hv' : v.val = (back f).val := by simp [hv]
      refine spec_bind (times_each_spec u v (by rw [hu', hv', ly, lb])) fun z hz => ?_
      rw [hu', hv'] at hz
      obtain ⟨lz, hz⟩ := times_rows ly lb hz
      have hb : (back2 z).val = z.val := by rw [hb2]; exact Array.from_slice_val _ _ lz
      refine ⟨_, rfl, by simp [hb1, hlen], fun i hi a ha => ?_, fun i hi a => ?_⟩
      · rw [hb1, Slice.set_val_eq, set_cell _ _ _ _ _ hxo]
        by_cases d : i = x.val
        · rw [if_pos d, if_neg c, d, hb, hz a ha, hrow a ha, ← hout _ le_rfl, SeedEngine.cell, getElem!_pos o.val x.val hxo, ← hy]
        · rw [if_neg d]; exact hin i (by omega) a ha
      · rw [hb1, Slice.set_val_eq, set_cell _ _ _ _ _ hxo, if_neg (by omega), hout i (by omega)]
  · rintro it it' ⟨o, r⟩ nx ⟨hlen, hin, hout⟩
    simp only [link.powers.Tables.apply_loop0_loop0.body, nx, bind_tc_ok]
    exact ⟨_, rfl, hlen, hn ▸ hin⟩

theorem apply_spec (W : Words64) {s bases bits} (t : Usize) (e : Slice U32) (out : Slice (Array k.K 64#usize)) (h : Tabled s bases bits)
    (ht : t.val < bases.length) (he : ∀ x ∈ e.val, x.val < 2 ^ bits) (hl : 64 * (out.val.length - 1) ≤ e.val.length) :
    link.powers.Tables.apply s t e out ⦃ r => r.val.length = out.val.length ∧ ∀ i < r.val.length, ∀ a < 64,
      SeedEngine.cell r.val i a = (if t.val = 0 then 1 else SeedEngine.cell out.val i a) * bases[t.val]! ^ (nats e.val).getD (64 * i + a) 0 ⦄ := by
  have facts : s.width.val ≤ 12 ∧ bits ≤ s.windows.val * s.width.val ∧ 0 < s.windows.val ∧ s.windows.val * s.width.val ≤ 24 := by
    have shape := h.shape
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at shape
    rcases shape with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c]
  obtain ⟨f2, f3, f4, f5⟩ := facts
  have hP := Nat.two_pow_pos s.width.val
  have hP' : 2 ^ s.width.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) f2
  have hm := max64 W
  have hent := s.entries.property
  unfold link.powers.Tables.apply
  refine spec_bind (shl_spec W 1#usize s.width (by omega) (by simp; omega)) fun i hi => ?_
  have hi : i.val = 2 ^ s.width.val := by simpa using hi
  step as ⟨mask, hmask⟩
  have hmask : mask.val = 2 ^ s.width.val - 1 := by omega
  unfold link.powers.Tables.apply_loop0
  refine index_loop _ (fun w (x : Slice (Array k.K 64#usize) × Array k.K 64#usize) => x.1.val.length = out.val.length ∧
      (t.val + w ≠ 0 → ∀ i < out.val.length, ∀ a < 64, SeedEngine.cell x.1.val i a = (if t.val = 0 then 1 else SeedEngine.cell out.val i a) *
        bases[t.val]! ^ ((nats e.val).getD (64 * i + a) 0 % 2 ^ (w * s.width.val))))
    _ _ _ (out, _) (by simp) ⟨rfl, fun c i _ a _ => by rw [if_neg (by simpa using c)]; simp [Nat.mod_one]⟩ ?_ ?_
  · rintro w it it' ⟨o, r⟩ hw nw ⟨hlen, hin⟩
    dsimp only at hlen hin
    have g1 : t.val * s.windows.val + w.val + 1 ≤ bases.length * s.windows.val := by
      have := Nat.mul_le_mul_right s.windows.val (Nat.succ_le_of_lt ht)
      rw [Nat.succ_mul] at this; omega
    have g2 := Nat.mul_le_mul_right (2 ^ s.width.val) g1
    have g3 : bases.length * s.windows.val ≤ bases.length * s.windows.val * 2 ^ s.width.val := Nat.le_mul_of_pos_right _ hP
    have g4 : t.val ≤ t.val * s.windows.val := Nat.le_mul_of_pos_right _ f4
    have g5 : w.val * s.width.val ≤ s.windows.val * s.width.val := Nat.mul_le_mul_right _ hw.le
    rw [add_mul _ 1, one_mul, ← h.length] at g2
    rw [← h.length] at g3
    simp only [link.powers.Tables.apply_loop0.body, nw, bind_tc_ok]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    rw [h2] at h3
    refine spec_bind (shl_spec W i3 s.width (by omega) (by rw [h3]; omega)) fun i4 h4 => ?_
    rw [h3] at h4
    step as ⟨u, hu, hu'⟩
    have hu' : u.val.length = s.entries.val.length - i4.val := by rw [hu]; simp
    step as ⟨i5, h5⟩
    have : i5.val ≤ u.val.length := by omega
    step as ⟨table, htab, htab'⟩
    have hT : IsTable table bases[t.val]! s.width.val w.val bits := by
      have l : table.val.length = 2 ^ s.width.val := by rw [show table.val.length = i5.val from htab']; omega
      refine ⟨l, fun v hv hlt => ?_⟩
      rw [← h.holds t.val ht w.val hw v hv hlt, ← h4, htab, hu]
      congr 1
      have : v < i5.val := by omega
      simp [List.slice, List.getElem!_eq_getElem?_getD, this]
    refine spec_bind (words_spec o.len s.width t mask w e o r table hT hmask (by omega) he (by simp) (by omega) (by omega)) ?_
    rintro ⟨o', r'⟩ ⟨hl', hin'⟩
    refine ⟨_, rfl, hl'.trans hlen, fun _ i hi a ha => ?_⟩
    rw [hin' i (by omega) a ha, ← window_add, pow_add]
    split
    · rename_i c
      have c1 : t.val = 0 := by omega
      have c2 : w.val = 0 := by omega
      simp [c1, c2, Nat.mod_one]
    · rename_i c
      rw [hin c i hi a ha, mul_assoc]
  · rintro it it' ⟨o, r⟩ nw ⟨hlen, hin⟩
    simp only [link.powers.Tables.apply_loop0.body, nw, bind_tc_ok]
    refine ⟨_, rfl, hlen, fun i hi a ha => ?_⟩
    rw [hin (by omega) i (hlen ▸ hi) a ha, Nat.mod_eq_of_lt]
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by norm_num) f3)
    by_cases c : 64 * i + a < e.val.length
    · rw [List.getD_eq_getElem _ _ (by simpa using c)]
      simpa [nats] using he _ (List.getElem_mem c)
    · rw [List.getD_eq_default _ _ (by simpa using c)]
      exact Nat.two_pow_pos _

end Refine.SeedEngine.Proof.PowerTables
