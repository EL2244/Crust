import Refine.GlazeLasting.Proof.Trees.Level
/-! # The sums over all leaves of a level -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar glaze_lasting Finset
open Common (Bytes)
open Mldsa (read)
open Glaze (Flow)

/-- The number that place p of a stream gives. -/
def kept (f : Flow) (p : ℕ) : ℕ := if word f (p + 1) < Q then word f (p + 1) else word f 0
theorem word_lt (f : Flow) (j) : word f j < 2 ^ 132 := by
  have := number_lt (read f (136 * (j / 8) + 16 * (j % 8)) 16)
  rw [read_length] at this
  unfold word; omega
theorem kept_lt (f : Flow) (p) : kept f p < 2 ^ 132 := by unfold kept; split <;> exact word_lt ..
theorem pieces_sum {y : ℕ} (h : y < 2 ^ 132) : ∑ k ∈ range 5, 2 ^ (32 * k) * piece y k = y := by
  simp only [sum_range_succ, range_zero, sum_empty, piece, Nat.reduceMul, pow_zero, Nat.div_one]
  omega
theorem piece_lt (y k) : piece y k < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
theorem piece_top {y : ℕ} (h : y < 2 ^ 132) : piece y 4 < 16 := by simp only [piece, Nat.reduceMul]; omega
theorem cell_slice (s : List W4) {a b k : ℕ} (l) (hb : b ≤ s.length) (hk : a + k < b) : cell (s.slice a b) k l = cell s (a + k) l := by
  unfold cell; rw [List.getElem!_slice _ _ _ _ ⟨hb, hk⟩]
theorem clone4 (a : W4) : (core.clone.CloneArray 4#usize core.clone.CloneU64).clone a = ok a := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a (fun _ _ => rfl))
  exact e.trans (by rw [hy])

variable [Sponges.Laws]
theorem value_word (four : lanes.Sponges 4#usize) (j : Usize) (hj : j.val < 8) : trees.value four.state j ⦃ r =>
    (∀ l < 4, cell r.val 2 l < 16) ∧ ∀ l < 4, ∀ f k, AtBlock four l f k → three r.val l = word f (8 * k + j.val) ⦄ := by
  refine spec_mono (value_spec four.state j hj) fun r h => ⟨fun l hl => by rw [(h l hl).2.2]; omega, fun l hl f k hf => ?_⟩
  obtain ⟨a, b, c⟩ := h l hl
  rw [three, a, b, c, word, show (8 * k + j.val) / 8 = k by omega, show (8 * k + j.val) % 8 = j.val by omega, show (16 : ℕ) = 8 + 8 from rfl, read_add,
    number_append, read_length]
  unfold cell
  rw [Sponges.Laws.words hf (by omega), Sponges.Laws.words hf (by omega), Sponges.Laws.words hf (by omega)]
  rw [show 136 * k + 8 * (2 * j.val) = 136 * k + 16 * j.val by omega, show 136 * k + 8 * (2 * j.val + 1) = 136 * k + 16 * j.val + 8 by omega]
  rfl

/-- One group of four leaves adds to all places. -/
theorem places_loop (four : lanes.Sponges 4#usize) (f : ℕ → Flow) (hf : ∀ l < 4, AtBlock four l (f l) 0) (sums : Slice W4) (n e : Usize)
    (hn : n.val ≤ 2 ^ 20) (he : e.val = n.val + 1) (hs : sums.val.length = 10 * n.val) (zero : U64) (hz : zero.val = 0) (x : W4)
    (spare : Std.Array W4 3#usize) (h16 : ∀ l < 4, cell spare.val 2 l < 16) (hsp : ∀ l < 4, three spare.val l = word (f l) 0) :
    trees.add_leaves_loop0_loop0 ⟨1#usize, e⟩ four.state four.between sums zero x spare ⦃ r => r.2.2.val.length = 10 * n.val ∧ ∀ i < n.val, ∀ l < 4, ∀ k < 5,
      cell r.2.2.val (10 * i + k) l = (cell sums.val (10 * i + k) l + piece (kept (f l) i) k) % 2 ^ 64 ∧
      cell r.2.2.val (10 * i + 5 + k) l = (cell sums.val (10 * i + 5 + k) l + piece (kept (f l) i) k * (x.val[l]!.val % 2 ^ 16)) % 2 ^ 64 ⦄ := by
  unfold trees.add_leaves_loop0_loop0
  refine index_loop _ (fun j (r : Std.Array W4 25#usize × Std.Array W4 25#usize × Slice W4) => 1 ≤ j ∧
    (∀ l < 4, AtBlock ⟨r.1, r.2.1⟩ l (f l) ((j - 1) / 8)) ∧ r.2.2.val.length = 10 * n.val ∧ ∀ i < n.val, ∀ l < 4, ∀ k < 5,
      (i + 1 < j → cell r.2.2.val (10 * i + k) l = (cell sums.val (10 * i + k) l + piece (kept (f l) i) k) % 2 ^ 64 ∧
        cell r.2.2.val (10 * i + 5 + k) l = (cell sums.val (10 * i + 5 + k) l + piece (kept (f l) i) k * (x.val[l]!.val % 2 ^ 16)) % 2 ^ 64) ∧
      (j ≤ i + 1 → cell r.2.2.val (10 * i + k) l = cell sums.val (10 * i + k) l ∧ cell r.2.2.val (10 * i + 5 + k) l = cell sums.val (10 * i + 5 + k) l))
    _ _ _ _ (by show 1 ≤ _; omega) ⟨le_rfl, hf, hs, fun i _ l _ k _ => ⟨fun h => absurd h (by show ¬ _ < 1; omega), fun _ => ⟨rfl, rfl⟩⟩⟩ ?_ ?_
  · rintro i it it' ⟨a, a1, s⟩ hi nx ⟨h0, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have := big
    simp only [trees.add_leaves_loop0_loop0.body, nx, uncurry_apply_pair, bind_tc_ok]
    step as ⟨m, hm⟩
    refine spec_bind (Pₘ := fun (g : lanes.Sponges 4#usize) => ∀ l < 4, AtBlock g l (f l) (i.val / 8)) ?_ fun g hg => ?_
    · split
      · next c =>
        have c : i.val % 8 = 0 := by rw [← hm, c]; rfl
        exact spec_mono (Sponges.Laws.next _) fun r hr l hl => by
          rw [show i.val / 8 = (i.val - 1) / 8 + 1 by omega]; exact hr l hl _ _ (h1 l hl)
      · next c =>
        have c : i.val % 8 ≠ 0 := fun k => c (by scalar_tac)
        exact (spec_ok _).2 fun l hl => by rw [show i.val / 8 = (i.val - 1) / 8 by omega]; exact h1 l hl
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨s1, back, u1, u2, hb⟩
    step as ⟨i5, e5⟩
    step with value_word g i5 (by omega) as ⟨v, v16, hv⟩
    have u2 : s1.val.length = 10 := by have : s1.val.length = i4.val - i3.val := u2; omega
    step with add_spec s1 v spare x zero hz u2 v16 h16 as ⟨r, r1, r2⟩
    have lb : (back r).val = s.val.setSlice! i3.val r.val := by rw [hb]; simp [Slice.setSlice!]
    refine ⟨_, rfl, by omega, by simpa using hg, by rw [lb]; simpa using h2, fun i' hi' l hl k hk => ?_⟩
    dsimp only
    rw [lb]
    unfold cell
    rcases lt_trichotomy (i' + 1) i.val with c | c | c
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
      exact ⟨fun _ => (h3 i' hi' l hl k hk).1 c, fun _ => by omega⟩
    · refine ⟨fun _ => ?_, fun _ => by omega⟩
      rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
        show 10 * i' + k - i3.val = k by omega, show 10 * i' + 5 + k - i3.val = 5 + k by omega]
      obtain ⟨o1, o2⟩ := (h3 i' hi' l hl k hk).2 c.ge
      obtain ⟨p1, p2⟩ := r2 l hl k hk
      have ch : chosen v.val spare.val l = kept (f l) i' := by
        rw [chosen, hv l hl _ _ (hg l hl), hsp l hl, kept, show 8 * (i.val / 8) + i5.val = i' + 1 by omega]
      rw [u1, cell_slice _ _ (by omega) (by omega), ch] at p1 p2
      rw [show i3.val + k = 10 * i' + k by omega, o1] at p1
      rw [show i3.val + (5 + k) = 10 * i' + 5 + k by omega, o2] at p2
      exact ⟨p1, p2⟩
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
      exact ⟨fun _ => by omega, fun _ => (h3 i' hi' l hl k hk).2 (by omega)⟩
  · rintro it it' ⟨a, a1, s⟩ nx ⟨h0, h1, h2, h3⟩
    simp only [trees.add_leaves_loop0_loop0.body, nx, uncurry_apply_pair, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2, fun i hi l hl k hk => (h3 i hi l hl k hk).1 (by omega)⟩

omit [Sponges.Laws] in
theorem sum_small {t B : ℕ} {g : ℕ → ℕ} (h : ∀ s < t, g s ≤ B) : ∑ s ∈ range t, g s ≤ t * B := by
  simpa using sum_le_card_nsmul (range t) g B fun s hs => h s (mem_range.1 hs)

variable [Arith.Laws] {lv : trees.Level} {sz c b : ℕ} {I : ℕ → ℕ} {X : ℕ → Bytes}
theorem add_leaves_spec (h64 : Glaze.Words64) (h : LevelAt lv sz c b I X) (hc : c < 256) (hb : 2 ≤ b) (hs : 2 ^ b ≤ sz) (hI : ∀ p < 2 ^ b, I p < 2 ^ 11)
    (four : lanes.Sponges 4#usize) {x pre} (hx : IsPrefix x pre) (sums : Slice W4) (plain weighted : Slice zq.Zq) (n : ℕ) (hn : n ≤ 2 ^ 20)
    (l1 : sums.val.length = 10 * n) (l2 : plain.val.length = n) (l3 : weighted.val.length = n) :
    trees.add_leaves lv four x sums plain weighted ⦃ r => r.2.1.val.length = 10 * n ∧ r.2.2.1.val.length = n ∧ r.2.2.2.val.length = n ∧ ∀ i < n,
      IsZ r.2.2.1.val[i]! (∑ q ∈ range (2 ^ b), residue pre b c (I q) (X q) i) ∧
      IsZ r.2.2.2.val[i]! (∑ q ∈ range (2 ^ b), (I q : ZQ) * residue pre b c (I q) (X q) i) ⦄ := by
  unfold trees.add_leaves
  have hh := h.high; have := big
  have b11 : b ≤ 11 := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hs.trans hh)
  have e1 := h.level
  obtain ⟨T, hT⟩ : ∃ T, 2 ^ b = 4 * T := ⟨2 ^ (b - 2), by rw [show b = b - 2 + 2 by omega, pow_add]; simp; ring⟩
  have T0 : 0 < T := by have : 0 < 2 ^ b := by positivity
                        omega
  step with one_shl h64 lv.level (by omega) as ⟨m, hm⟩
  rw [e1] at hm
  step as ⟨zero, hz⟩
  have hz : zero.val = 0 := by rw [hz]; rfl
  step with core.slice.Slice.fill.spec _ sums (Array.repeat 4#usize 0#u64) (by rw [clone4]; exact (spec_ok _).2 rfl) as ⟨s0, z1, z2⟩
  have cn : (Slice.len plain).val = n := by simpa using l2
  generalize Slice.len plain = cnt at cn
  let F (q : ℕ) : Flow := turbo pre (title c b (I q)) (X q)
  refine spec_bind (Pₘ := fun (r : lanes.Sponges 4#usize × Slice W4) => r.2.val.length = 10 * n ∧ ∀ i < n, ∀ l < 4, ∀ k < 5,
      cell r.2.val (10 * i + k) l = ∑ s ∈ range T, piece (kept (F (4 * s + l)) i) k ∧
      cell r.2.val (10 * i + 5 + k) l = ∑ s ∈ range T, piece (kept (F (4 * s + l)) i) k * I (4 * s + l)) ?_ ?_
  · unfold trees.add_leaves_loop0
    refine loop.spec_decr_nat (fun x => 2 ^ b - x.2.2.val) (fun (x : lanes.Sponges 4#usize × Slice W4 × Usize) =>
      x.2.1.val.length = 10 * n ∧ ∃ t, x.2.2.val = 4 * t ∧ t ≤ T ∧ ∀ i < n, ∀ l < 4, ∀ k < 5,
        cell x.2.1.val (10 * i + k) l = ∑ s ∈ range t, piece (kept (F (4 * s + l)) i) k ∧
        cell x.2.1.val (10 * i + 5 + k) l = ∑ s ∈ range t, piece (kept (F (4 * s + l)) i) k * I (4 * s + l)) _ _ _ ?_
      ⟨z1.trans l1, 0, rfl, by omega, fun i hi l hl k hk => ?_⟩
    · rintro ⟨f, s, p⟩ ⟨h1, t, h2, h3, h4⟩
      dsimp only at h1 h2 h4
      simp only [trees.add_leaves_loop0.body]
      split
      · next lt =>
        have lt : p.val < 2 ^ b := hm ▸ lt
        refine spec_bind (start_spec (lv := lv) h.toRoom f hx p (by omega) (by rw [h.tree]; exact hc) (by omega)) ?_
        rintro ⟨ind, f1⟩ st
        dsimp only at st
        rw [h.tree, e1] at st
        have st (l) (hl : l < 4) : ind.val[l]!.val = I (4 * t + l) ∧ AtBlock f1 l (F (4 * t + l)) 0 := by
          obtain ⟨a1, a2⟩ := h.holds (p.val + l) (by omega)
          obtain ⟨s1, s2⟩ := st l hl
          have := hI (p.val + l) (by omega)
          rw [a1] at s1 s2; rw [a2] at s2
          exact h2 ▸ ⟨s1, s2 (by omega)⟩
        simp only [uncurry_apply_pair]
        step with value_word f1 0#usize (by decide) as ⟨sp, s16, hsp⟩
        step as ⟨e, he⟩
        refine spec_bind (places_loop f1 (fun l => F (4 * t + l)) (fun l hl => (st l hl).2) s cnt e (by omega) he (by omega) zero hz ind sp s16
          fun l hl => hsp l hl _ 0 (st l hl).2) ?_
        rintro ⟨a, a1, s'⟩ ⟨r1, r2⟩
        dsimp only at r1 r2
        simp only [uncurry_apply_pair]
        step as ⟨p1, hp1⟩
        have hp1 : p1.val = p.val + 4 := hp1
        refine ⟨by omega, ⟨t + 1, by omega, by omega, fun i hi l hl k hk => ?_⟩, by omega⟩
        obtain ⟨o1, o2⟩ := h4 i hi l hl k hk
        obtain ⟨u1, u2⟩ := r2 i (by omega) l hl k hk
        have iq (s) (hs : s < t + 1) : I (4 * s + l) < 2 ^ 11 := hI _ (by omega)
        have b1 := sum_small (t := t + 1) (B := 2 ^ 32) fun s _ => (piece_lt (kept (F (4 * s + l)) i) k).le
        have b2 := sum_small (t := t + 1) (B := 2 ^ 32 * 2 ^ 11) fun s hs => Nat.mul_le_mul (piece_lt (kept (F (4 * s + l)) i) k).le (iq s hs).le
        have := iq t (by omega)
        rw [u1, u2, o1, o2, (st l hl).1, Nat.mod_eq_of_lt (a := I _) (by omega), ← sum_range_succ,
          ← sum_range_succ fun s => piece (kept (F (4 * s + l)) i) k * I (4 * s + l)]
        exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
      · next ge =>
        have ge : ¬ p.val < 2 ^ b := hm ▸ ge
        obtain rfl : t = T := by omega
        exact (spec_ok _).2 ⟨h1, h4⟩
    · have z (j) (hj : j < 10 * n) : cell s0.val j l = 0 := by
        unfold cell
        have : j < sums.length := by show j < sums.val.length; omega
        rw [z2]; simp only [this, getElem!_pos, List.length_replicate, List.getElem_replicate]
        interval_cases l <;> rfl
      exact ⟨z _ (by omega), z _ (by omega)⟩
  rintro ⟨f, s⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun r => r = s) ?_ ?_
  · unfold trees.add_leaves_loop1
    refine index_loop _ (fun _ r => r = s) _ _ _ _ (by simp) rfl ?_ ?_
    · rintro k it it' s' hk nx e
      subst s'
      simp only [trees.add_leaves_loop1.body, nx, uncurry_apply_pair, bind_tc_ok]
      refine spec_bind (Pₘ := fun r => r = s) ?_ fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
      unfold trees.add_leaves_loop1_loop0
      refine span_loop stepsSize _ (fun _ r => r = s) _ _ _ _ rfl (fun i _ _ _ a b => absurd b (by show ¬ i.val < 4; omega)) ?_
      rintro it it' s' nx e
      subst s'
      simp only [trees.add_leaves_loop1_loop0.body, nx, uncurry_apply_pair, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    · rintro it it' s' nx e
      subst s'
      simp only [trees.add_leaves_loop1.body, nx, uncurry_apply_pair, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  rintro s' e
  subst s'
  refine spec_bind (Pₘ := fun (r : Slice zq.Zq × Slice zq.Zq) => r.1.val.length = n ∧ r.2.val.length = n ∧ ∀ i < n,
      IsZ r.1.val[i]! (∑ q ∈ range (2 ^ b), residue pre b c (I q) (X q) i) ∧ IsZ r.2.val[i]! (∑ q ∈ range (2 ^ b), (I q : ZQ) * residue pre b c (I q) (X q) i)) ?_
    fun r hr => (spec_ok _).2 ⟨h1, hr⟩
  unfold trees.add_leaves_loop2
  refine index_loop _ (fun j (r : Slice zq.Zq × Slice zq.Zq) => r.1.val.length = n ∧ r.2.val.length = n ∧ ∀ i < j,
      IsZ r.1.val[i]! (∑ q ∈ range (2 ^ b), residue pre b c (I q) (X q) i) ∧ IsZ r.2.val[i]! (∑ q ∈ range (2 ^ b), (I q : ZQ) * residue pre b c (I q) (X q) i))
    _ _ _ _ (by simp) ⟨l2, l3, by simp⟩ ?_ ?_
  · rintro i it it' ⟨u, v⟩ hi nx ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    have res (q) : residue pre b c (I q) (X q) i.val = (kept (F q) i.val : ℕ) := by simp only [residue, kept, F]; split <;> rfl
    have T9 : T ≤ 2 ^ 9 := by omega
    have iq (q) (hq : q < 4 * T) : I q ≤ 2 ^ 11 := (hI _ (by omega)).le
    simp only [trees.add_leaves_loop2.body, nx, uncurry_apply_pair, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨s1, u1, u2⟩
    have u2 : s1.val.length = 5 := by have : s1.val.length = i3.val - i1.val := u2; omega
    step with joined_spec s1 u2 (fun k => ∑ q ∈ range (4 * T), piece (kept (F q) i.val) k)
      (fun k hk => by
        rw [← sum_fours]
        exact sum_congr rfl fun l hl => by rw [u1, cell_slice _ _ (by omega) (by omega), e1]; exact (h2 _ (by omega) l (mem_range.1 hl) k hk).1)
      (fun k _ => by have := sum_small (t := 4 * T) (B := 2 ^ 32) fun q _ => (piece_lt (kept (F q) i.val) k).le; omega)
      (by have := sum_small (t := 4 * T) (B := 16) fun q _ => (piece_top (kept_lt (F q) i.val)).le; omega) as ⟨z, hz1⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨s2, w1, w2⟩
    have w2 : s2.val.length = 5 := by have : s2.val.length = i7.val - i5.val := w2; omega
    step with joined_spec s2 w2 (fun k => ∑ q ∈ range (4 * T), piece (kept (F q) i.val) k * I q)
      (fun k hk => by
        rw [← sum_fours]
        exact sum_congr rfl fun l hl => by rw [w1, cell_slice _ _ (by omega) (by omega), e5, e4]; exact (h2 _ (by omega) l (mem_range.1 hl) k hk).2)
      (fun k _ => by have := sum_small (t := 4 * T) (B := 2 ^ 32 * 2 ^ 11) fun q hq => Nat.mul_le_mul (piece_lt (kept (F q) i.val) k).le (iq q hq); omega)
      (by have := sum_small (t := 4 * T) (B := 16 * 2 ^ 11) fun q hq => Nat.mul_le_mul (piece_top (kept_lt (F q) i.val)).le (iq q hq); omega) as ⟨z', hz2⟩
    rw [sl_up _ _ _ (by omega), bind_tc_ok, sl_up _ _ _ (by omega), bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using a1, by simpa using a2, fun j hj => ?_⟩
    simp only [Slice.set_val_eq]
    rw [get_set _ _ _ _ (by omega), get_set _ _ _ _ (by omega)]
    split
    · subst j
      simp only [res, hT]
      refine ⟨hz1.congr ?_, hz2.congr ?_⟩
      · rw [← Nat.cast_sum]; congr 1
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun q _ => pieces_sum (kept_lt ..)
      · simp only [← Nat.cast_mul]; rw [← Nat.cast_sum]; congr 1
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun q _ => by simp only [← mul_assoc]; rw [← sum_mul, pieces_sum (kept_lt ..), mul_comm]
    · exact a3 j (by omega)
  · rintro it it' ⟨u, v⟩ nx ⟨a1, a2, a3⟩
    simp only [trees.add_leaves_loop2.body, nx, uncurry_apply_pair, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1, a2, cn ▸ a3⟩
end Refine.GlazeLasting.Trees
