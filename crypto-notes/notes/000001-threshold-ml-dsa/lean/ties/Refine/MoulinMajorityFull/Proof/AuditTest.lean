import Refine.MoulinMajorityFull.Proof.AuditRows
import Refine.MoulinMajorityFull.Proof.AuditTestNum
import Refine.MoulinMajorityFull.Proof.AuditTestSums
open Common _root_.Rust Moulin MoulinMajority
open moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Audit
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext]

variable {d : audit.Drawn} {T K A rows}
theorem bound_spec (hd : DrawnOf d T K A rows) (seeds nonce : Slice U8) (seat : U16) (hashes : Slice U8) (hs : seeds.val.length = 64 * K)
    (hh : hashes.val.length = 192 * (T + K)) : d.bound seeds nonce seat hashes ⦃ b => (b = true ↔ ∀ k < K,
      let c := (A.sort (· ≤ ·)).getD k 0
      (X.gOf "seed" [seedAt (bytes seeds.val) k, bytes nonce.val, MoulinMajority.le 2 seat.val, MoulinMajority.le 2 c]).read 0 192 =
        ((bytes hashes.val).drop (192 * c)).take 192) ⦄ := by
  unfold audit.Drawn.bound audit.Drawn.bound_loop
  have l : (alloc.vec.Vec.len d.audited).val = K := by simpa using Test.audited_len hd
  have most := hd.most
  have tries := hd.attempts
  refine spec_mono (Test.all_loop _ (fun k => (X.gOf "seed" [seedAt (bytes seeds.val) k, bytes nonce.val, MoulinMajority.le 2 seat.val,
    MoulinMajority.le 2 ((A.sort (· ≤ ·)).getD k 0)]).read 0 192 = ((bytes hashes.val).drop (192 * (A.sort (· ≤ ·)).getD k 0)).take 192) _ _ (by simp) ?_ ?_)
    fun b hb => hb.trans ⟨fun h k hk => h k (by simp) (l ▸ hk), fun h k _ hk => h k (l ▸ hk)⟩
  · intro k it it' _ hk e
    rw [l] at hk
    simp only [audit.Drawn.bound_loop.body, e, bind_tc_ok]
    step with Test.audited_at hd k hk as ⟨c, c1, c2⟩
    step with Test.seed_spec seeds k hs hk as ⟨s, es⟩
    step with seed_hash_spec s nonce seat c (by omega) as ⟨a, ea⟩
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok, link.TOLD]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨u, eu, _⟩
    rw [Code.slice_ne, bind_tc_ok, Code.to_slice_val]
    have q : ((bytes hashes.val).drop (192 * c.val)).take 192 = bytes u.val := by
      rw [eu, List.slice, bytes_take, bytes_drop, h2, h1, hi, show 192 * (c.val + 1) - 192 * c.val = 192 by omega]
    rw [← c1, ← es, ← ea, q]
    by_cases c : bytes a.val = bytes u.val <;> simp [c]
  · intro it it' e
    simp only [audit.Drawn.bound_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
def xiOf (X : Tables) (k : Row) (rid nu : Bytes) (A : Finset ℕ) (R : ℕ) (no : ℕ → ℕ) (seeds : ℕ → Bytes) (n : ℕ) : ℤ :=
  ∑ i ∈ range R, flat (dithersOf X k rid nu (seedAt (seeds i) (n / 2816)) (no i) ((A.sort (· ≤ ·)).getD (n / 2816) 0)) (n % 2816)
def Audited (s : Slice (alloc.vec.Vec U8)) (R K : ℕ) (seeds : ℕ → Bytes) : Prop :=
  ∀ i < R, ∃ h : i < s.val.length, bytes s.val[i].val = seeds i ∧ (seeds i).length = 64 * K
theorem sums_spec (hd : DrawnOf d T K A rows) {c R no} (hr : Rounders c R no) (on : audit.Rounding) {f}
    (hk : Thins on f) (s : Slice (alloc.vec.Vec U8)) {seeds} (hs : Audited s R K seeds) :
    d.dithers c on s ⦃ r => let xi := xiOf X.toTables (Draw.thin f) (bytes on.rid.val) (bytes on.first_salt.val) A R no seeds
      Tab IsP r.1.val (2816 * K) (fun n => (xi n : Fp)) ∧ Tab IsQ r.2.val (2816 * K) fun n => (xi n : Fq) ⦄ := by
  unfold audit.Drawn.dithers
  have l : (alloc.vec.Vec.len d.audited).val = K := by simpa using Test.audited_len hd
  have most := hd.most
  have tries := hd.attempts
  simp only [COORDINATES]
  step as ⟨count, hc⟩
  rw [l] at hc
  step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO count rfl as ⟨p, ep, _⟩
  step with alloc.vec.from_elem_spec field.Fq.Insts.CoreCloneClone field.Fq.ZERO count rfl as ⟨p', ep', _⟩
  have pl := hr.places
  step with pl as ⟨r, ha, hb⟩
  obtain ⟨a, b⟩ := r
  dsimp only at ha hb
  unfold audit.Drawn.dithers_loop0
  let term (i n : ℕ) : ℤ := flat (dithersOf X.toTables (Draw.thin f) (bytes on.rid.val) (bytes on.first_salt.val) (seedAt (seeds i) (n / 2816)) (no i)
    ((A.sort (· ≤ ·)).getD (n / 2816) 0)) (n % 2816)
  let J (f : ℕ → ℤ) (r : alloc.vec.Vec field.Fp × alloc.vec.Vec field.Fq) : Prop :=
    Tab IsP r.1.val (2816 * K) (fun n => (f n : Fp)) ∧ Tab IsQ r.2.val (2816 * K) fun n => (f n : Fq)
  have congr {f g r} (h : J f r) (e : ∀ n < 2816 * K, f n = g n) : J g r :=
    ⟨h.1.congr fun n hn => by rw [e n hn], h.2.congr fun n hn => by rw [e n hn]⟩
  refine Scan.span_loop _ (fun i r => J (fun n => ∑ j ∈ range i, term j n) r) _ _ _ _ (by omega) ⟨?_, ?_⟩ ?_ ?_
  · rw [ep, hc, ha]; exact Tab.replicate fun _ _ => by unfold field.Fp.ZERO; exact ⟨by show _ < _; decide, by simp [fpOf]⟩
  · rw [ep', hc, ha]; exact Tab.replicate fun _ _ => by unfold field.Fq.ZERO; exact ⟨by show _ < _; decide, by simp [fqOf]⟩
  · rintro i it it' ⟨x, y⟩ _ hi e I
    rw [hb] at hi
    obtain ⟨hi', s1, s2⟩ := hs i.val hi
    simp only [audit.Drawn.dithers_loop0.body, e, bind_tc_ok]
    have inner : audit.Drawn.dithers_loop0_loop0 ⟨0#usize, alloc.vec.Vec.len d.audited⟩ d.audited c on s x y i
        ⦃ J fun n => ∑ j ∈ range (i.val + 1), term j n ⦄ := by
      unfold audit.Drawn.dithers_loop0_loop0
      refine Scan.span_loop _ (fun m r => J (fun n => ∑ j ∈ range i.val, term j n + if n / 2816 < m then term i.val n else 0) r)
        _ _ _ _ (by simp) (congr I fun n _ => by simp) ?_ ?_
      · rintro m it it' ⟨x, y⟩ _ hm e I
        rw [l] at hm
        simp only [audit.Drawn.dithers_loop0_loop0.body, e, bind_tc_ok, COORDINATES, secret.Secret.Insts.CoreOpsDerefDeref.deref]
        step as ⟨v, ev⟩
        have ev : bytes (alloc.vec.Vec.deref v).val = seeds i.val := by rw [deref_val, ev, s1]
        step with Test.seed_spec (alloc.vec.Vec.deref v) m (by rw [← bytes_length, ev, s2]) hm as ⟨u, eu⟩
        step with hr.number i hi as ⟨seat, es⟩
        step with Test.audited_at hd m hm as ⟨n, n1, n2⟩
        step with dithers_spec on hk u seat n (by omega) as ⟨z, ez⟩
        rw [eu, ev, es, n1] at ez
        have e1 (j) (hj : j < 2816) : (∑ j' ∈ range i.val, term j' (2816 * m.val + j) + if (2816 * m.val + j) / 2816 < m.val + 1 then
            term i.val (2816 * m.val + j) else 0) = (∑ j' ∈ range i.val, term j' (2816 * m.val + j) + if (2816 * m.val + j) / 2816 < m.val
            then term i.val (2816 * m.val + j) else 0) + flat (dithersOf X.toTables (Draw.thin f) (bytes on.rid.val) (bytes on.first_salt.val)
              (seedAt (seeds i.val) m.val) (no i.val) ((A.sort (· ≤ ·)).getD m.val 0)) j := by
          rw [if_pos (by omega), if_neg (by omega), add_zero]
          simp only [term, show (2816 * m.val + j) / 2816 = m.val by omega, show (2816 * m.val + j) % 2816 = j by omega]
        have e2 (j) (hj : j < 2816 * m.val ∨ 2816 * m.val + 2816 ≤ j) : (j / 2816 < m.val) = (j / 2816 < m.val + 1) :=
          propext (by omega)
        step as ⟨i3, h3⟩
        step as ⟨i4, h4⟩
        step as ⟨i5, h5⟩
        refine spec_bind (Test.add_at fpLaws x i3 i5 _ (k := m.val) (g := fun n => ((∑ j ∈ range i.val, term j n +
          if n / 2816 < m.val + 1 then term i.val n else 0 : ℤ) : Fp)) I.1 ez.deref h3 (by omega) (by omega)
          (fun j hj => by rw [e1 j hj, Int.cast_add]) fun j _ hj => by simp only [e2 j hj]) ?_
        rintro ⟨t, back⟩ ht
        refine spec_bind ht fun t' ht' => ?_
        step as ⟨i6, h6⟩
        step as ⟨i7, h7⟩
        step as ⟨i8, h8⟩
        refine spec_bind (Test.add_at fqLaws y i6 i8 _ (k := m.val) (g := fun n => ((∑ j ∈ range i.val, term j n +
          if n / 2816 < m.val + 1 then term i.val n else 0 : ℤ) : Fq)) I.2 ez.deref h6 (by omega) (by omega)
          (fun j hj => by rw [e1 j hj, Int.cast_add]) fun j _ hj => by simp only [e2 j hj]) ?_
        rintro ⟨w, back'⟩ hw
        refine spec_bind hw fun w' hw' => ?_
        exact (spec_ok _).2 ⟨_, rfl, ht', hw'⟩
      · rintro it it' ⟨x, y⟩ e I
        simp only [audit.Drawn.dithers_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, congr I fun n hn => by rw [if_pos (by omega), sum_range_succ]⟩
    step with inner as ⟨x', y', h, h'⟩
    exact ⟨_, rfl, h, h'⟩
  · rintro it it' ⟨x, y⟩ e I
    simp only [audit.Drawn.dithers_loop0.body, e, bind_tc_ok]
    rw [hb] at I
    exact (spec_ok _).2 ⟨_, rfl, I⟩
omit X in
theorem joined_spec (x : field.Fp) (y : field.Fq) (z : ℤ) (hx : IsP x z) (hy : IsQ y z) :
    audit.joined x y ⦃ r => r.val = (z : ZMod (Moulin.P * q)).valMinAbs ⦄ := by
  exact Test.joined x y z hx hy
omit X in
theorem small_spec (left : I128) (count : Usize) (hl : |left.val| ≤ Moulin.P * q) (hc : count.val ≤ 2816 * 32 * 128) :
    audit.small left count ⦃ b => (b = true ↔ 500 * left.val ^ 2 ≤ 8027 * count.val * Moulin.P ^ 2) ⦄ := by
  exact Test.small left count hl hc
def Small (K : ℕ) (A : Finset ℕ) (rows : ℕ → ℕ → Bool) (R : ℕ) (dy : ℕ → Fq) (xi : ℕ → ℤ) (a : ℕ → Fp) (b : ℕ → Fq) : Prop := ∀ g < 40,
  let left := (((Moulin.P : ℤ) * (onRow K rows g (fun n => ((dy (placeOf A n)).val : ℤ)) + (b g).val) - q * (a g).val - onRow K rows g xi : ℤ) :
    ZMod (Moulin.P * q)).valMinAbs
  500 * left ^ 2 ≤ 8027 * (2816 * K * R) * Moulin.P ^ 2
theorem rows_small_spec (hd : DrawnOf d T K A rows) {c R no} (hr : Rounders c R no) (on : audit.Rounding) {f}
    (hk : Thins on f) (dy : Slice field.Fq) {y} (hy : Tab IsQ dy.val (2816 * (T + K)) y)
    (s : Slice (alloc.vec.Vec U8)) {seeds} (hs : Audited s R K seeds) (a : Slice field.Fp) (b : Slice field.Fq) {fa fb}
    (ha : Tab IsP a.val 40 fa) (hb : Tab IsQ b.val 40 fb) : d.rows_small c on dy s a b ⦃ r =>
      (r = true ↔ Small K A rows R y (xiOf X.toTables (Draw.thin f) (bytes on.rid.val) (bytes on.first_salt.val) A R no seeds) fa fb) ⦄ := by
  unfold audit.Drawn.rows_small
  have l : (alloc.vec.Vec.len d.audited).val = K := by simpa using Test.audited_len hd
  have most := hd.most
  have tries := hd.attempts
  have most' := hr.most
  step with sums_spec hd hr on hk s hs as ⟨x, x', hx, hx'⟩
  generalize xiOf X.toTables (Draw.thin f) (bytes on.rid.val) (bytes on.first_salt.val) A R no seeds = xi at *
  step with on_rows_spec fpLaws (by decide) hd _ hx.deref as ⟨u, hu⟩
  step with on_rows_spec fqLaws (by decide) hd _ hx'.deref as ⟨u', hu'⟩
  step with of_spec field.Fq.Insts.Moulin_majority_fullFieldScalar (fun _ => rfl) hd dy hy le_rfl as ⟨v, hv⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, COORDINATES]
  step with on_rows_spec fqLaws (by decide) hd _ hv.deref as ⟨w, hw⟩
  step as ⟨i1, h1⟩
  have pl := hr.places
  step with pl as ⟨r, _, hR⟩
  have top : 2816 * K * R ≤ 2816 * 32 * 128 := by gcongr
  rw [l] at h1
  have : i1.val * r.end.val ≤ Usize.max := by rw [h1, hR]; have := Code.usize_big; omega
  step as ⟨count, hc⟩
  rw [h1, hR] at hc
  unfold audit.Drawn.rows_small_loop audit.ROWS
  refine spec_mono (Test.all_loop _ (fun g => 500 * (((Moulin.P : ℤ) * (onRow K rows g (fun n => ((y (placeOf A n)).val : ℤ)) + (fb g).val) -
    q * (fa g).val - onRow K rows g xi : ℤ) : ZMod (Moulin.P * q)).valMinAbs ^ 2 ≤ 8027 * (2816 * K * R) * Moulin.P ^ 2) _ _ (by simp) ?_ ?_)
    fun b hb => hb.trans ⟨fun h k hk => h k (by simp) hk, fun h k _ hk => h k hk⟩
  · intro g it it' _ hg e
    have hg : g.val < 40 := hg
    simp only [audit.Drawn.rows_small_loop.body, e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref, field.Q]
    step as ⟨i, hi⟩
    have hi : i.val = 8380417 := by rw [hi]; rfl
    step with fpLaws.small i as ⟨f, f1, f2⟩
    step with tab_slice a g ha hg as ⟨p, hp⟩
    step with fpLaws.mul f p f1 hp.1 as ⟨f2', g1, g2⟩
    step with fpLaws.neg f2' g1 as ⟨f3, g3, g4⟩
    step with Test.tab_at u g hu hg as ⟨f4, h4⟩
    step with fpLaws.sub f3 f4 g3 h4.1 as ⟨f5, g5, g6⟩
    step with Test.tab_at w g hw hg as ⟨f6, h6⟩
    step with tab_slice b g hb hg as ⟨f7, h7⟩
    step with fqLaws.add f6 f7 h6.1 h7.1 as ⟨f8, g7, g8⟩
    step with Test.tab_at u' g hu' hg as ⟨f9, h9⟩
    step with fqLaws.sub f8 f9 g7 h9.1 as ⟨f10, g9, g10⟩
    generalize ez : (Moulin.P : ℤ) * (onRow K rows g.val (fun n => ((y (placeOf A n)).val : ℤ)) + (fb g.val).val) -
      q * (fa g.val).val - onRow K rows g.val xi = z
    have zp : IsP f5 z := by
      refine ⟨g5, ?_⟩
      rw [g6, g4, g2, f2, hp.2, h4.2, hi, ← ez]
      simp [onRow, q]
    have zq : IsQ f10 z := by
      refine ⟨g9, ?_⟩
      rw [g10, g8, h6.2, h7.2, h9.2, ← ez]
      simp [onRow]
    step with joined_spec f5 f10 z zp zq as ⟨j, hj⟩
    have bound : |j.val| ≤ Moulin.P * q := by
      have := ZMod.natAbs_valMinAbs_le (n := Moulin.P * q) (z : ZMod (Moulin.P * q))
      rw [← hj] at this
      rw [Int.abs_eq_natAbs]
      exact_mod_cast this.trans (Nat.div_le_self ..)
    step with small_spec j count bound (by omega) as ⟨t, ht⟩
    rw [hj, hc] at ht
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at ht
    cases t
    · exact (spec_ok _).2 (.inr ⟨fun h => absurd (ht.2 h) (by decide), rfl⟩)
    · exact (spec_ok _).2 (.inl ⟨ht.1 rfl, rfl⟩)
  · intro it it' e
    simp only [audit.Drawn.rows_small_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
end Refine.MoulinMajorityFull.Audit
