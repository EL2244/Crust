import Refine.RimeEarned.Proof.Pieces.Check.Lanes
import Refine.RimeEarned.Proof.Pieces.Check.Refused
import Refine.RimeEarned.Proof.Pieces.Shares.Grid
/-! # A rest goes into its lane -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {X : ℕ → ℤ}
omit [rime_earned.Ext] in section
theorem corr_congr {f g : ℕ → ℤ} (h : ∀ i < 256, f i = g i) {j : ℕ} (hj : j < 256) : corr f j = corr g j :=
  sum_congr rfl fun a ha => by
    have := mem_range.1 ha
    rw [h a this]; unfold rot; split_ifs <;> rw [h _ (by omega)]
theorem gram_succ (X : ℕ → ℤ) (a n j : ℕ) : gram X a (n + 1) j = gram X a n j + corr (fun i => X (256 * (a + n) + i)) j :=
  sum_range_succ _ _
/-- The sums w are those of g, with f added in lane l from place a on and below a + 128. -/
def Added (w g : List (Array I64 8#usize)) (a l : ℕ) (f : ℕ → ℤ) : Prop := w.length = g.length ∧ ∀ J, ∀ k < 8,
  cell w J k ≡ cell g J k + (if a ≤ J ∧ J < a + 128 ∧ k = l then f (J - a) else 0) [ZMOD 2 ^ 64]
theorem Added.zero (g : List (Array I64 8#usize)) (a l a' : ℕ) : Added g g a l (gram X a' 0) := ⟨rfl, fun J k _ => by simp [gram]⟩
theorem Added.step {w g t : List (Array I64 8#usize)} {a l a' n : ℕ} (h : Added w g a l (gram X a' n)) (ha : a + 128 ≤ g.length)
    {p : SignedPoly} (hp : ∀ i < 256, coef p i = X (256 * (a' + n) + i)) (ht : t.length = 128 ∧ ∀ j < 128, ∀ k < 8,
      cell t j k ≡ cell (List.slice a (a + 128) w) j k + (if k = l then corr (coef p) j else 0) [ZMOD 2 ^ 64]) :
    Added (w.setSlice! a t) g a l (gram X a' (n + 1)) := by
  refine ⟨by rw [← h.1]; simp, fun J k hk => ?_⟩
  have := h.2 J k hk
  unfold cell at this ⊢
  rw [get_setSlice _ _ _ _ (by rw [ht.1, h.1]; exact ha), ht.1]
  by_cases c : a ≤ J ∧ J < a + 128
  · have e := ht.2 (J - a) (by omega) k hk
    unfold cell at e
    rw [get_slice _ _ _ (by omega), show a + (J - a) = J by omega, corr_congr hp (by omega)] at e
    rw [if_pos c]
    refine e.trans ((this.add_right _).trans ?_)
    by_cases d : k = l
    · rw [if_pos ⟨c.1, c.2, d⟩, if_pos d, if_pos ⟨c.1, c.2, d⟩, gram_succ, add_assoc]
    · rw [if_neg (by tauto), if_neg d, if_neg (by tauto), add_zero]
  · rw [if_neg c, if_neg (by tauto)]; rwa [if_neg (by tauto)] at this
/-- The table w is t, with the first n scored rows written twice in lane l from place a on. -/
def Doubled (X : ℕ → ℤ) (w t : List check.Entry) (a l n : ℕ) : Prop := w.length = t.length ∧ ∀ J, ∀ k < 8, cell w J k ≡
  (if a ≤ J ∧ J < a + 512 * n ∧ k = l then (if (J - a) % 512 < 256 then -X (1536 + 256 * ((J - a) / 512) + (J - a) % 512)
    else X (1536 + 256 * ((J - a) / 512) + ((J - a) % 512 - 256))) else cell t J k) [ZMOD 2 ^ 32]
theorem Doubled.step {w t u : List check.Entry} {a l n : ℕ} (h : Doubled X w t a l n) (ha : a + 512 * n + 512 ≤ t.length)
    {p : SignedPoly} (hp : ∀ i < 256, coef p i = X (256 * (6 + n) + i)) (hu : u.length = 512 ∧ ∀ j < 512, ∀ k < 8, cell u j k ≡
      (if k = l then (if j < 256 then -coef p j else coef p (j - 256))
        else cell (List.slice (a + 512 * n) (a + 512 * n + 512) w) j k) [ZMOD 2 ^ 32]) :
    Doubled X (w.setSlice! (a + 512 * n) u) t a l (n + 1) := by
  refine ⟨by rw [← h.1]; simp, fun J k hk => ?_⟩
  have := h.2 J k hk
  unfold cell at this ⊢
  rw [get_setSlice _ _ _ _ (by rw [hu.1, h.1]; exact ha), hu.1]
  by_cases c : a + 512 * n ≤ J ∧ J < a + 512 * n + 512
  · have e := hu.2 (J - (a + 512 * n)) (by omega) k hk
    unfold cell at e
    rw [get_slice _ _ _ (by omega), show a + 512 * n + (J - (a + 512 * n)) = J by omega] at e
    rw [if_pos c]
    refine e.trans ?_
    by_cases d : k = l
    · rw [if_pos d, if_pos (c := a ≤ J ∧ _) ⟨by omega, by omega, d⟩, show (J - a) % 512 = J - (a + 512 * n) by omega, show (J - a) / 512 = n by omega]
      split_ifs with q
      all_goals rw [hp _ (by omega), show 256 * (6 + n) = 1536 + 256 * n by ring]
    · rw [if_neg d, if_neg (by tauto)]; rwa [if_neg (by tauto)] at this
  · rw [if_neg c]
    exact this.trans (by rw [if_congr (show _ ↔ a ≤ J ∧ J < a + 512 * (n + 1) ∧ k = l by omega) rfl rfl])
end
theorem first_spec (v : alloc.vec.Vec SignedPoly) (hv : Holds 11 v.val X) (g : alloc.vec.Vec (Array I64 8#usize)) (l a : Usize)
    (hl : l.val < 8) (ha : a.val + 128 ≤ g.val.length) :
    check.Sampled.put_loop0 ⟨0#usize, 5#usize⟩ g v l a ⦃ r => Added r.val g.val a.val l.val (gram X 0 5) ⦄ := by
  have := g.property
  unfold check.Sampled.put_loop0
  refine index_loop _ (fun n (r : alloc.vec.Vec (Array I64 8#usize)) => Added r.val g.val a.val l.val (gram X 0 n)) _ _ _ g (by simp)
    (.zero _ _ _ _) ?_ ?_
  · intro i it it' y hi e h
    have hi : i.val < 5 := hi
    have ly := h.1
    unfold check.Sampled.put_loop0.body
    simp only [e, bind_tc_ok, roots]
    refine spec_bind (vget v i (by rw [hv.1]; omega)) fun p hp => ?_
    step as ⟨b, hb⟩
    step as ⟨s, back, e1, e2, e3⟩
    refine spec_bind (add_gram_spec p s (by simp only [Slice.length] at e2; omega) l hl) fun t ht => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [e3, Basics.vec_setSlice_val]
    rw [e1, hb] at ht
    exact h.step ha (fun j hj => by rw [coef, hp, Holds.at hv (by omega) hj, zero_add]) ht
  · intro it it' y e h
    unfold check.Sampled.put_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem second_spec (v : alloc.vec.Vec SignedPoly) (hv : Holds 11 v.val X) (g : alloc.vec.Vec (Array I64 8#usize))
    (t : alloc.vec.Vec check.Entry) (b l a : Usize) (hl : l.val < 8) (ha : a.val + 384 ≤ g.val.length) (hb : 2560 * b.val + 2560 ≤ t.val.length) :
    check.Sampled.put_loop1 ⟨0#usize, 5#usize⟩ g t v b l a 5#usize 5#usize ⦃ r u => Added r.val g.val (a.val + 256) l.val (gram X 6 5) ∧
      Doubled X u.val t.val (2560 * b.val) l.val 5 ⦄ := by
  have := g.property
  have := t.property
  unfold check.Sampled.put_loop1
  refine index_loop _ (fun n (r : alloc.vec.Vec (Array I64 8#usize) × alloc.vec.Vec check.Entry) =>
    Added r.1.val g.val (a.val + 256) l.val (gram X 6 n) ∧ Doubled X r.2.val t.val (2560 * b.val) l.val n) _ _ _ (g, t) (by simp)
    ⟨.zero _ _ _ _, rfl, fun J k _ => by rw [if_neg (by simp; omega)]⟩ ?_ ?_
  · rintro i it it' ⟨y, w⟩ hi e ⟨h1, h2⟩
    have hi : i.val < 5 := hi
    dsimp only at h1 h2
    have ly := h1.1
    have lw := h2.1
    unfold check.Sampled.put_loop1.body
    simp only [e, bind_tc_ok, roots]
    step as ⟨i0, f0⟩
    step as ⟨i1, f1⟩
    step as ⟨fr, f2⟩
    step as ⟨j2, g3⟩
    step as ⟨i2, f3⟩
    replace f3 : i2.val = 6 + i.val := by omega
    refine spec_bind (vget v i2 (by rw [hv.1]; omega)) fun p hp => ?_
    have cp : ∀ j < 256, coef p j = X (256 * (6 + i.val) + j) := fun j hj => by rw [coef, hp, Holds.at hv (by omega) hj, f3]
    step as ⟨j3, g4⟩
    step as ⟨i3, f4⟩
    replace f4 : i3.val = a.val + 256 := by omega
    step as ⟨i4, f5⟩
    step as ⟨i5, f6⟩
    step as ⟨s, back, e1, e2, e3⟩
    refine spec_bind (add_gram_spec p s (by simp only [Slice.length] at e2; omega) l hl) fun s1 hs1 => ?_
    step as ⟨j6, g7⟩
    step as ⟨i6, f7⟩
    replace f7 : i6.val = 6 + i.val := by omega
    refine spec_bind (vget v i6 (by rw [hv.1]; omega)) fun p' hp' => ?_
    obtain rfl : p' = p := by rw [hp', hp, f7, f3]
    step as ⟨i7, f8⟩
    step as ⟨s2, back1, e4, e5, e6⟩
    refine spec_bind (put_twice_spec p' s2 (by simp only [Slice.length] at e5; omega) l hl) fun s3 hs3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only
    have ef : fr.val = 2560 * b.val + 512 * i.val := by omega
    rw [e3, e6, Basics.vec_setSlice_val, Basics.vec_setSlice_val, f4, ef]
    rw [e1, show i5.val = a.val + 256 + 128 by omega, f4] at hs1
    rw [e4, f8, ef] at hs3
    exact ⟨h1.step (by omega) cp hs1, h2.step (by omega) cp hs3⟩
  · rintro it it' ⟨y, w⟩ e h
    unfold check.Sampled.put_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem put_spec {s xs} (a : Usize) (h : Laid s ρ xs a.val) (ha : a.val < xs.length) (v : Slice Long) (hv : Holds 11 v.val xs[a.val]!)
    (hX : Within 2816 (2 ^ 29 * ρ.den) xs[a.val]!) :
    check.Sampled.put s a v ⦃ r => Laid r ρ xs (a.val + 1) ∧ r.key = s.key ∧ r.label = s.label ⦄ := by
  have := h.rests.2
  have lg := h.gram.1
  have lt := h.two.1
  unfold check.Sampled.put
  refine spec_bind (rounded_spec h.row.base v hv hX) fun w ⟨w1, w2⟩ => ?_
  simp only [lanes, roots]
  step as ⟨b, hb⟩
  step as ⟨l, hl⟩
  refine spec_bind (refused_spec h.row v _ hv (fun p hp => (hX p hp).trans (by have := h.row.base.sizes.den; omega)) (by rw [deref_val]; exact w1) w2) fun i hi => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i3, h3⟩
  step as ⟨p, hp⟩
  replace hp : p.val = 384 * b.val := by rw [hp, h3]
  rw [l1_eq h.row, bind_tc_ok, scored_eq h.row, bind_tc_ok]
  refine spec_bind (first_spec w w1 s.gram l p (by omega) (by omega)) fun g1 ⟨a1, a2⟩ => ?_
  refine spec_bind (vget w 5#usize (by rw [w1.1]; simp)) fun r0 hr0 => ?_
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨s1, back, e1, e2, e3⟩
  refine spec_bind (add_gram_spec r0 s1 (by simp only [Slice.length] at e2; omega) l (by omega)) fun s2 hs2 => ?_
  rw [e1, show i6.val = p.val + 128 + 128 by omega, h4] at hs2
  obtain ⟨z1, z2⟩ := (Added.zero (X := ρ.rounded xs[a.val]!) g1.val (p.val + 128) l.val 5).step (by omega)
    (fun j hj => by rw [coef, hr0, Holds.at w1 (by simp) hj]; rfl) hs2
  rw [← h4, ← Basics.vec_setSlice_val, ← e3] at z1
  rw [← h4, ← Basics.vec_setSlice_val, ← e3, h4] at z2
  refine spec_bind (second_spec w w1 (back s2) s.two b l p (by omega) (by omega) (by omega)) fun ⟨g2, t2⟩ ⟨⟨b1, b2⟩, c1, c2⟩ => ?_
  refine (spec_ok _).2 ⟨⟨h.row, h.rests, ?_, ⟨by dsimp only at *; omega, fun a' ha' j hj => ?_⟩,
    by dsimp only at *; omega, fun a' ha' r hr j hj => ?_⟩, rfl, rfl⟩
  · dsimp only; rw [or_zero, h.bad, hi, Nat.forall_lt_succ_right]
  · have k8 : a' % 8 < 8 := by omega
    obtain ⟨o1, o2, o3⟩ := h.gram.2 a' ha' j hj
    have U (J) {v} (o : cell s.gram.val J (a' % 8) ≡ v [ZMOD 2 ^ 64]) :=
      (b2 J _ k8).trans (((z2 _ _ k8).trans (((a2 _ _ k8).trans (o.add_right _)).add_right _)).add_right _)
    have u1 := U _ o1; have u2 := U _ o2; have u3 := U _ o3
    dsimp only at u1 u2 u3 ⊢
    by_cases q : a' = a.val
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), show 384 * (a' / 8) + j - p.val = j by omega] at u1
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
        show 384 * (a' / 8) + 128 + j - (p.val + 128) = j by omega] at u2
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show 384 * (a' / 8) + 256 + j - (p.val + 256) = j by omega] at u3
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), q]
      exact ⟨by simpa [q] using u1, by simpa [q] using u2, by simpa [q] using u3⟩
    · rw [if_neg (c := p.val ≤ _ ∧ _) (by omega), if_neg (c := p.val + 128 ≤ _ ∧ _) (by omega), if_neg (c := p.val + 256 ≤ _ ∧ _) (by omega),
        add_zero, add_zero, add_zero] at u1 u2 u3
      simp only [show a' < a.val + 1 ↔ a' < a.val by omega]
      exact ⟨u1, u2, u3⟩
  · have u := c2 (512 * (5 * (a' / 8) + r) + j) (a' % 8) (by omega)
    dsimp only at u ⊢
    by_cases q : a' = a.val
    · rwa [if_pos (by omega), show (512 * (5 * (a' / 8) + r) + j - 2560 * b.val) % 512 = j by omega,
        show (512 * (5 * (a' / 8) + r) + j - 2560 * b.val) / 512 = r by omega, ← q] at u
    · rw [if_neg (by omega)] at u
      exact u.trans (h.two.2 a' (by omega) r hr j hj)
end Refine.RimeEarned.Pieces.Check
