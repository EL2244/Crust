import NistP.Small.Aeneas.Layout.Writes
/-! # From the words that table writes to entries -/
namespace NistP.Small.Aeneas.Layout
open _root_.Aeneas _root_.Aeneas.Std WP fastp Seam
open Isa (W)
variable {p : ℕ} (X : Format p) (D : Dump)

/-- What Lays.table promises. -/
def Post (split : Bool) (i k e : ℕ) (t s s' : List U64) (u v : ZMod p) : Prop := s'.length = s.length ∧ let t' := t.take (at' D i k) ++ s'
  X.rep 0 (entry D split i (wl t') (k, e, 0)) u ∧ X.rep 0 (entry D split i (wl t') (k, e, 1)) v ∧
  (∀ q ∈ places D i, (q.1, q.2.1) ≠ (k, e) → entry D split i (wl t') q = entry D split i (wl t) q) ∧ t'.drop (Seam.words D i) = t.drop (Seam.words D i)

/-- The halves below n of an entry are written, at the places pos. -/
def Done (L : ℕ) (pos : ℕ → ℕ → ℕ) (uv : ℕ → ZMod p) (s : List U64) (n : ℕ) (s' : List U64) : Prop := s'.length = s.length ∧
  (∀ h < n, X.rep 0 ((List.range L).map fun j => g s' (pos h j)) (uv h)) ∧ ∀ q, (∀ h < n, ∀ j < L, q ≠ pos h j) → s'[q]? = s[q]?

variable {X D}

theorem Done.step {L pos uv s n s1 s2 z} (h : Done X L pos uv s n s1) (w : Set s1 s2 (pos n) z L) (r : X.rep 0 ((List.range L).map z) (uv n))
    (new : ∀ h < n, ∀ j < L, ∀ j' < L, pos h j ≠ pos n j') : Done X L pos uv s (n + 1) s2 := by
  refine ⟨w.1.trans h.1, fun a ha => ?_, fun q hq => (w.2.2 q (hq n (by omega))).trans (h.2.2 q fun a ha => hq a (by omega))⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 ha with c | rfl
  · rw [List.map_congr_left fun j hj => g_congr (w.2.2 _ (new a c j (List.mem_range.1 hj)))]; exact h.2.1 a c
  · rwa [List.map_congr_left fun j hj => w.2.1 j (List.mem_range.1 hj)]

theorem Done.of_set {L uv s s'} {pos : ℕ → ℕ → ℕ} {z : ℕ → ℕ → W} (w : Set s s' (fun k => pos (k / L) (k % L)) (fun k => z (k / L) (k % L)) (2 * L))
    (r : ∀ h < 2, X.rep 0 ((List.range L).map (z h)) (uv h)) : Done X L pos uv s 2 s' := by
  refine ⟨w.1, fun h hh => ?_, fun q hq => w.2.2 q fun k hk => hq _ (Nat.div_lt_of_lt_mul (by omega)) _ (Nat.mod_lt _ (by omega))⟩
  rw [List.map_congr_left (g := z h) fun j hj => ?_]; exact r h hh
  have hj := List.mem_range.1 hj
  have := w.2.1 (j + h * L) (by interval_cases h <;> omega)
  simpa [Nat.add_mul_div_right _ _ (show 0 < L by omega), Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj] using this

section glue
variable {t s' : List U64} {a : ℕ} (ha : a ≤ t.length)
include ha
theorem get_new (q) : (t.take a ++ s')[a + q]? = s'[q]? := by rw [List.getElem?_append_right (by simp), List.length_take, min_eq_left ha, Nat.add_sub_cancel_left]
theorem get_old {q} (h : a ≤ q → s'[q - a]? = (t.drop a)[q - a]?) : (t.take a ++ s')[q]? = t[q]? := by
  rcases Nat.lt_or_ge q a with c | c
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt c]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c
    rw [get_new ha]; simpa using h c
end glue

variable (c : Sane D) {i k e : ℕ} (hi : i < 4) (hk : k < tabs D i) (he : e < size D i k) {t s' : List U64} (ht : Seam.words D i ≤ t.length)
include c hi hk he ht

/-- Words of other tables, and those behind the tables, are out of reach. -/
theorem far {q} (w : ∀ r, D.form.entry * size D i k ≤ r → s'[r]? = (t.drop (at' D i k))[r]?)
    (h : Seam.words D i ≤ q ∨ ∃ k' < tabs D i, k' ≠ k ∧ at' D i k' ≤ q ∧ q < at' D i k' + D.form.entry * size D i k') : (t.take (at' D i k) ++ s')[q]? = t[q]? := by
  obtain ⟨-, -, c1, c2⟩ := c.2.1 i hi k hk
  refine get_old (by omega) fun le => w _ ?_
  rcases h with h | ⟨k', hk', ne, h1, h2⟩
  · omega
  · rcases Nat.lt_or_gt_of_ne ne with d | d
    · have := (c.2.1 i hi k' hk').2.2.2 k hk d; omega
    · have := c2 k' hk' d; omega

theorem behind (w : ∀ r, D.form.entry * size D i k ≤ r → s'[r]? = (t.drop (at' D i k))[r]?) : (t.take (at' D i k) ++ s').drop (Seam.words D i) = t.drop (Seam.words D i) :=
  List.ext_getElem? fun r => by rw [List.getElem?_drop, List.getElem?_drop]; exact far c hi hk he ht w (.inl (by omega))

theorem Done.post {split} (s : split = false ∨ i = 0) {uv} (h : Done X D.form.limbs (loc D.form (i ≠ 0) (size D i k) e) uv (t.drop (at' D i k)) 2 s') :
    Post X D split i k e t (t.drop (at' D i k)) s' (uv 0) (uv 1) := by
  obtain ⟨c0, -, c1, -⟩ := c.2.1 i hi k hk
  have en (w : List U64) {k e h} (hk : k < tabs D i) (he : e < size D i k) : entry D split i (wl w) (k, e, h) =
      (List.range D.form.limbs).map fun j => g w (at' D i k + loc D.form (i ≠ 0) (size D i k) e h j) := by
    rw [entry, if_neg (by rcases s with s | s <;> simp [s]), cells_plain c s hi hk he, words_g]
  have w r (hr : D.form.entry * size D i k ≤ r) := h.2.2 r fun a ha j hj => by have := loc_lt c.1 (s := i ≠ 0) c0 he ha hj; omega
  refine ⟨h.1, ?_, ?_, fun ⟨k', e', h'⟩ hq ne => ?_, behind c hi hk he ht w⟩
  iterate 2 rw [en _ hk he]; simp only [g_congr (get_new (show at' D i k ≤ t.length by omega) _)]; exact h.2.1 _ (by decide)
  obtain ⟨q1, q2, q3⟩ := of_places c hi hq
  simp only at q1 q2 q3
  rw [en _ q1 q2, en _ q1 q2]
  refine List.map_congr_left fun j hj => g_congr ?_
  have hj := List.mem_range.1 hj
  by_cases d : k' = k
  · subst d
    refine get_old (by omega) fun _ => h.2.2 _ fun a ha j' hj' q => ne ?_
    rw [Nat.add_sub_cancel_left] at q
    rw [← (loc_inj c.1 c0 q2 q3 hj he ha hj' q).1]
  · have := loc_lt c.1 (s := i ≠ 0) (c.2.1 i hi k' q1).1 q2 q3 hj
    exact far c hi hk he ht w (.inr ⟨k', q1, d, by omega, by omega⟩)

omit c hi hk he ht

/-- Half b of a word -/
def hw (w : W) (b : ℕ) : ℕ := w.toNat / 2 ^ (32 * b) % 2 ^ 32

/-- l' is l with the numbers val j in the halves b of the words pos j, j < n. -/
def Half (b : ℕ) (l l' : List U64) (pos : ℕ → ℕ) (val : ℕ → ℕ) (n : ℕ) : Prop := l'.length = l.length ∧ (∀ j < n, hw (g l' (pos j)) b = val j) ∧
  (∀ q, hw (g l' q) (1 - b) = hw (g l q) (1 - b)) ∧ ∀ q, (∀ j < n, q ≠ pos j) → l'[q]? = l[q]?

theorem Half.step {b l l' pos val n} (h : Half b l l' pos val n) {q} {x : U64} (e : q = pos n) (lt : pos n < l.length) (new : ∀ j < n, pos j ≠ pos n)
    (v : hw x.bv b = val n) (o : hw x.bv (1 - b) = hw (g l' (pos n)) (1 - b)) : Half b l (l'.set q x) pos val (n + 1) := by
  subst e
  have self : g (l'.set (pos n) x) (pos n) = x.bv := by rw [g_eq, List.getElem?_set_self (h.1 ▸ lt)]; rfl
  refine ⟨by simp [h.1], fun j hj => ?_, fun q => ?_, fun q hq => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · rw [← h.2.1 j c, g_congr (List.getElem?_set_ne (new j c).symm)]
    · rw [self, v]
  · rw [← h.2.2.1 q]
    by_cases c : pos n = q
    · rw [← c, self, o]
    · rw [g_congr (List.getElem?_set_ne c)]
  · rw [List.getElem?_set_ne (hq n (by omega)).symm]; exact h.2.2.2 q fun j hj => hq j (by omega)

theorem merged (x w : W) {b h : ℕ} (hb : b < 2) : let y := (x &&& ~~~(4294967295#64 <<< (b * 32))) ||| (((w >>> (32 * h)) &&& 4294967295#64) <<< (b * 32))
    hw y b = hw w h ∧ hw y (1 - b) = hw x (1 - b) := by
  have m (w : W) : (w &&& 4294967295#64).toNat = w.toNat % 2 ^ 32 := by rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have := x.isLt
  interval_cases b
  · have : x &&& ~~~(4294967295#64 <<< (0 * 32)) = (x >>> 32) <<< 32 := by
      ext j hj; simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]; interval_cases j <;> simp
    rw [this, Nat.zero_mul, BitVec.shiftLeft_zero, BitVec.or_comm]
    simp only [hw, join_nat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  · simp only [hw, show ~~~(4294967295#64 <<< (1 * 32)) = 4294967295#64 from rfl, Nat.one_mul, join_nat, m, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

/-- The upper or lower half may be kept by a mask that is shifted the other way. -/
theorem other_half {b : ℕ} (hb : b < 2) : 4294967295#64 <<< (32 - b * 32) = ~~~(4294967295#64 <<< (b * 32)) := by interval_cases b <;> rfl

/-- Place q of an entry of L words: half of the entry, word, half of the word. -/
theorem thirds {L} (pos : 0 < L) {q} (hq : q < 2 * (2 * L)) : q / (2 * L) < 2 ∧ q / 2 % L < L ∧ q % 2 < 2 := ⟨Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ pos, Nat.mod_lt _ two_pos⟩
theorem thirds_of {L b j r} (hb : b < 2) (hj : j < L) (hr : r < 2) : (2 * (b * L + j) + r) / (2 * L) = b ∧ (2 * (b * L + j) + r) / 2 % L = j ∧ (2 * (b * L + j) + r) % 2 = r ∧ 2 * (b * L + j) + r < 2 * (2 * L) := by
  have : (2 * (b * L + j) + r) / 2 = b * L + j := by omega
  refine ⟨?_, by rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj], by omega, by interval_cases b <;> omega⟩
  rw [← Nat.div_div_eq_div_mul, this, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
theorem thirds_eq {L q} : q = 2 * (q / (2 * L) * L + q / 2 % L) + q % 2 := by
  rw [← Nat.div_div_eq_div_mul, Nat.div_add_mod', Nat.div_add_mod]

/-- The places of the halves of entry e, and the halves of the words val. -/
abbrev spots (F : Form) (z e q : ℕ) : ℕ := loc2 F z e (q / (2 * F.limbs)) (q / 2 % F.limbs) (q % 2)
abbrev parts (L : ℕ) (val : ℕ → ℕ → W) (q : ℕ) : ℕ := hw (val (q / (2 * L)) (q / 2 % L)) (q % 2)

theorem spots_new {F} (f : shape F ∈ forms) {z e n} (hz : z % F.least = 0) (he : e < z) (hn : n < 2 * (2 * F.limbs)) : spots F z e n < F.entry * z ∧ ∀ j < n, spots F z e j ≠ spots F z e n := by
  have pos : 0 < F.limbs := by omega
  obtain ⟨a, b, c⟩ := thirds pos hn
  refine ⟨loc2_lt f hz he a b c, fun j hj q => ?_⟩
  obtain ⟨a', b', c'⟩ := thirds pos (hj.trans hn)
  obtain ⟨-, x, y, u⟩ := loc2_inj f hz he a' b' c' he a b c q
  exact hj.ne (by rw [thirds_eq (L := F.limbs) (q := j), x, y, u, ← thirds_eq])

include c hi hk he ht in
theorem Half.post (z : i ≠ 0) {val : ℕ → ℕ → W} {u v}
    (h : Half (e % 2) (t.drop (at' D i k)) s' (spots D.form (size D i k) e) (parts D.form.limbs val) (2 * (2 * D.form.limbs)))
    (hu : X.rep 0 ((List.range D.form.limbs).map (val 0)) u) (hv : X.rep 0 ((List.range D.form.limbs).map (val 1)) v) : Post X D true i k e t (t.drop (at' D i k)) s' u v := by
  obtain ⟨c0, -, c1, -⟩ := c.2.1 i hi k hk
  replace c0 := c0 (by simpa)
  have en (w : List U64) {k e h} (hk : k < tabs D i) (he : e < size D i k) : entry D true i (wl w) (k, e, h) = (List.range D.form.limbs).map fun j =>
      .ofNat 64 (hw (g w (at' D i k + loc2 D.form (size D i k) e h j 0)) (e % 2) + 2 ^ 32 * hw (g w (at' D i k + loc2 D.form (size D i k) e h j 1)) (e % 2)) := by
    rw [entry, if_pos ⟨rfl, z⟩, cells_split c z hi hk he, joined]
    exact List.map_congr_left fun j hj => by simp [words, g, hw, List.mem_range.1 hj, List.getElem?_append_left, List.getElem?_append_right]
  have w r (hr : D.form.entry * size D i k ≤ r) := h.2.2.2 r fun q hq => by have := (spots_new c.1 c0 he hq).1; omega
  have le : at' D i k ≤ t.length := by omega
  have mine (b) (hb : b < 2) : entry D true i (wl (t.take (at' D i k) ++ s')) (k, e, b) = (List.range D.form.limbs).map (val b) := by
    rw [en _ hk he]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    have p0 := h.2.1 _ (thirds_of hb hj two_pos).2.2.2
    have p1 := h.2.1 _ (thirds_of hb hj one_lt_two).2.2.2
    simp only [spots, parts, thirds_of hb hj two_pos, thirds_of hb hj one_lt_two] at p0 p1
    rw [g_congr (get_new le _), g_congr (get_new le _), p0, p1]
    exact BitVec.eq_of_toNat_eq (by have := (val b j).isLt; simp only [hw, BitVec.toNat_ofNat]; omega)
  refine ⟨h.1, mine 0 (by decide) ▸ hu, mine 1 (by decide) ▸ hv, fun ⟨k', e', h'⟩ hq ne => ?_, behind c hi hk he ht w⟩
  obtain ⟨q1, q2, q3⟩ := of_places c hi hq
  simp only at q1 q2 q3
  rw [en _ q1 q2, en _ q1 q2]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  have same (b) (hb : b < 2) : hw (g (t.take (at' D i k) ++ s') (at' D i k' + loc2 D.form (size D i k') e' h' j b)) (e' % 2) = hw (g t (at' D i k' + loc2 D.form (size D i k') e' h' j b)) (e' % 2) := by
    by_cases d : k' = k
    · subst d
      have ne : e' ≠ e := fun q => ne (by rw [q])
      rw [g_congr (get_new le _), g_congr (l := t) (List.getElem?_drop ..).symm]
      by_cases q : e' % 2 = e % 2
      · rw [g_congr (h.2.2.2 _ fun r hr y => by
          obtain ⟨a, b, d⟩ := thirds (by omega) hr
          have := (loc2_inj c.1 c0 q2 q3 hj hb he a b d y).1; omega)]
      · rw [show e' % 2 = 1 - e % 2 by omega, h.2.2.1]
    · have := loc2_lt c.1 ((c.2.1 i hi k' q1).1 (by simpa)) q2 q3 hj hb
      rw [g_congr (far c hi hk he ht w (.inr ⟨k', q1, d, by omega, by omega⟩))]
  rw [same 0 (by decide), same 1 (by decide)]

end NistP.Small.Aeneas.Layout
