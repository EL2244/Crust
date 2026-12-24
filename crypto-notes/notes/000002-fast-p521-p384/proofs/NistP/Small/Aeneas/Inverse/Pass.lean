import NistP.Small.Aeneas.Inverse.Limbs
import NistP.Small.Words.Inverse
/-! # The batches of divsteps (passes) -/
namespace NistP.Small.Aeneas.Inverse
open _root_.Aeneas _root_.Aeneas.Std WP fastp NistP.Inversion

theorem groups (s : State) (f g t : U64) (ho : s.f % 2 = 1) (hy : |s.y| ≤ 2 ^ 40) (hf : (2 : ℤ) ^ 30 ∣ f.bv.toNat - -s.f) (hg : (2 : ℤ) ^ 30 ∣ g.bv.toNat - s.g) (ht : t.bv = word (-(s.y + 1))) :
    let A := halvedGroup 30 (f.bv &&& word (2 ^ 30 - 1)) (g.bv &&& word (2 ^ 30 - 1)) t.bv 0 0
    [A.2.u, A.2.v, A.2.q, A.2.r] = Inv.Mat.words (mat halfDelta s 30).conj ∧ A.1 = word (-((run halfDelta s 30).y + 1)) := by
  rw [Inv.and_low hf, Inv.and_low hg, ht]
  obtain ⟨a, u, v, q, r, -⟩ := halvedGroup_holds (N := 30) (k := 30) (by omega) (by omega) (by omega) (by omega) s ho (by omega)
    (fh := word (-s.f / 2 ^ 30)) (gh := word (s.g / 2 ^ 30)) (dvd_word (by omega) (by simp)) (dvd_word (by omega) (by simp))
  simp only [Inv.Mat.words, ← a, ← u, ← v, ← q, ← r, halvedGroup, halvedFinish, and_self]

/-- What the passes ask of the modulus m in n + 1 limbs, with its slots s. -/
structure Fit (m : ℤ) (n : ℕ) (s : Slice U64) : Prop where
  odd : m % 2 = 1
  pos : 0 < m
  two : 0 < n
  small : 32 * m < 2 ^ (60 * n) * 2 ^ 60
  limbs : Has (n + 1) (sv 0#u64 (s.val.drop 10)) m
  inv : (2 : ℤ) ^ 64 ∣ s.val[9]!.val * m + 1

abbrev Regs5 := Bool × Nine × Nine × Nine × Nine × U64

/-- f and d after i passes on X, from e = c. -/
def Left (veil : U64) (m X c : ℤ) (n i : ℕ) (f d : Nine) : Prop :=
  ∃ D, Has (n + 1) (sv veil f.val) (-(run halfDelta (start m X) (60 * i)).f) ∧ Has (n + 1) (sv veil d.val) D ∧
    Tracks m X c (-(run halfDelta (start m X) (60 * i)).f) D ∧ |D| ≤ (i + 1) * m ∧ (X = 0 → m ∣ D) ∧ ∀ l < 9, n < l → sv veil d.val l = 0
/-- g, e and the counter. -/
def Right (veil : U64) (m X c : ℤ) (n i : ℕ) (g e : Nine) (t : U64) : Prop :=
  ∃ E, Has (n + 1) (sv veil g.val) (run halfDelta (start m X) (60 * i)).g ∧ Has (n + 1) (sv veil e.val) E ∧
    Tracks m X c (run halfDelta (start m X) (60 * i)).g E ∧ |E| ≤ (i + 1) * m ∧ t.bv = word (-((run halfDelta (start m X) (60 * i)).y + 1))

theorem Next.exact {n l u v x y m z} (h : Next false n l u v x y m) (e : 2 ^ 60 * z = u * x + v * y) : Has n l z := by
  obtain ⟨z', ρ, j, a, b, -, rfl, d⟩ := h
  rwa [show z = z' by omega]

theorem low_word {n veil a z} {w : U64} (h : Has (n + 1) (sv veil a) z) (e : w.bv = a[0]!.bv ^^^ veil.bv) : (2 : ℤ) ^ 60 ∣ w.bv.toNat - z := by
  have := h.low
  rw [sv, ← e, BitVec.toInt_eq_toNat_cond] at this
  split at this <;> omega

theorem passes_spec (s : Slice U64) (count N : Usize) (pub : Bool) (veil : U64) (f g d e : Nine) (t : U64) (hs : 19 ≤ s.length) (h0 : 0 < count.val) (h9 : count.val ≤ 9) :
    modulus.inverse_loop0 ⟨0#usize, N⟩ s count pub veil f g d e t ⦃ y => ∀ m X c n, count.val = n + 1 → N.val ≤ 30 → Fit m n s → 0 ≤ X → X ≤ m →
      Left veil m X c n 0 f d → Right veil m X c n 0 g e t → ∃ i ≤ N.val, Left veil m X c n i y.1 y.2 ∧ (i = N.val ∨ (run halfDelta (start m X) (60 * i)).g = 0) ⦄ := by
  refine range_spec _ (fun i (y : Regs5) => ∀ m X c n, count.val = n + 1 → N.val ≤ 30 → Fit m n s → 0 ≤ X → X ≤ m → Left veil m X c n 0 f d → Right veil m X c n 0 g e t →
    Left veil m X c n i y.2.1 y.2.2.2.1 ∧ Right veil m X c n i y.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2) _ N.val
    (fun it (pub, f, g, d, e, t) en le h => ?_) _ (pub, f, g, d, e, t) rfl rfl fun _ _ _ _ _ _ _ _ _ a b => ⟨a, b⟩
  unfold modulus.inverse_loop0.body
  by_cases c : it.start.val < it.end.val
  swap
  · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho⟩
    subst ho
    exact (spec_ok _).2 fun m X c n a1 a2 a3 a4 a5 a6 a7 => ⟨_, le, (h m X c n a1 a2 a3 a4 a5 a6 a7).1, .inl (by omega)⟩
  step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, h1, h2⟩
  subst ho
  step*
  step with divsteps_spec as ⟨a, t1, ha, ht1⟩
  step*
  step with divsteps_spec as ⟨b, t2, hb, ht2⟩
  refine spec_bind (array_spec _ _ _ _ _ (fun i r => r.bv = b.val[i &&& 2]!.bv * a.val[i &&& 1]!.bv + b.val[i ||| 1]!.bv * a.val[i &&& 1 ||| 2]!.bv) (by simp [core.default.DefaultU64]) fun n hi => ?_) fun w hw => ?_
  · show modulus.inverse.closure_1.Insts.CoreOpsFunctionFnTupleUsizeU64.call (b, a) n ⦃ _ ⦄
    unfold modulus.inverse.closure_1.Insts.CoreOpsFunctionFnTupleUsizeU64.call
    have : n.val &&& 2 < 4 ∧ n.val &&& 1 < 4 ∧ n.val ||| 1 < 4 ∧ n.val &&& 1 ||| 2 < 4 := by
      have : n.val < 4 := hi
      generalize n.val = k at *; interval_cases k <;> decide
    step*
    simp_lists; simp [*]
  step with update_spec as ⟨f1, g1, _, ux⟩
  step with update_spec as ⟨d1, e1, keep, um⟩
  suffices k : ∀ m X c n, count.val = n + 1 → N.val ≤ 30 → Fit m n s → 0 ≤ X → X ≤ m → Left veil m X c n it.start.val f d ∧ Right veil m X c n it.start.val g e t →
      Left veil m X c n (it.start.val + 1) f1 d1 ∧ Right veil m X c n (it.start.val + 1) g1 e1 t2 by
    have go := fun m X c n a1 a2 a3 a4 a5 a6 a7 => k m X c n a1 a2 a3 a4 a5 (h m X c n a1 a2 a3 a4 a5 a6 a7)
    cases pub
    · exact (spec_ok _).2 ⟨by omega, h1, h2, go⟩
    · simp only [if_true]
      step*
      · intro m X c n a1 a2 a3 a4 a5 a6 a7
        obtain ⟨l, E, r, -⟩ := go m X c n a1 a2 a3 a4 a5 a6 a7
        refine ⟨_, by omega, l, .inr (r.2.symm.trans ?_)⟩
        have z := i10_post.1 (by scalar_tac)
        rw [Cert.Inv.num_congr (v' := fun _ => 0) (s' := 0) fun l hl => ?_]
        · generalize n + 1 = k; induction k <;> simp_all [Cert.Inv.num]
        · rw [sv, z (g1.val[0 + l]!) (by rw [s_post]; simp_lists; exact List.mem_iff_getElem.2 ⟨l, by simp; omega, by simp⟩)]; simp
  rintro m X c n hn hN F x0 xm ⟨⟨D0, lf, ld, td, sd, z, top⟩, E0, lg, le', te, se, ht⟩
  have hM := F.odd; have := F.pos; have sm := F.small
  generalize it.start.val = i at *
  have ho := run_odd halfDelta (start m X) hM (60 * i)
  have hy := run_y_abs_le halfDelta (start m X) (60 * i)
  have hb' := run_abs_le halfDelta (start m X) hM (B := m) (by simp only [start]; rw [abs_le]; omega) (by simp only [start]; rw [abs_le]; omega) (60 * i)
  have hz : X = 0 → (run halfDelta (start m X) (60 * i)).g = 0 := fun h => (run_of_g_zero halfDelta (start m X) (Nat.zero_le _) h).1
  have es : run halfDelta (start m X) (60 * (i + 1)) = run halfDelta (run halfDelta (start m X) (60 * i)) (30 + 30) := by
    rw [show 60 * (i + 1) = 60 * i + (30 + 30) by ring, run_add, halfDelta_drop]
  simp only [start, abs_zero, zero_add] at hy
  unfold Left Right
  rw [es]
  change |(run halfDelta (start m X) (60 * i)).y| ≤ _ at hy
  generalize run halfDelta (start m X) (60 * i) = S at *
  have f0' := low_word (w := f0) lf (by simp_lists; simp [*]); have g0' := low_word (w := g0) lg (by simp_lists; simp [*])
  have cut : (2 : ℤ) ^ 30 ∣ 2 ^ 60 := by norm_num
  obtain ⟨a1, a2⟩ := mat_spec halfDelta S ho 30
  have hy2 := run_y_abs_le halfDelta S 30
  obtain ⟨p1, p2⟩ := groups S f0 g0 t ho (by omega) (cut.trans f0') (cut.trans g0') ht
  have ea := ha.trans p1
  have get {c : Std.Array U64 4#usize} {l} (h : wl c.val = l) (i : ℕ) (hi : i < 4) : c.val[i]!.bv = l.getD i 0 := by
    simp [← h, wl, List.getElem?_eq_getElem (show i < c.val.length by simpa using hi)]
  have u := get ea 0 (by omega); have v := get ea 1 (by omega); have q := get ea 2 (by omega); have r := get ea 3 (by omega)
  obtain ⟨p3, p4⟩ := groups (run halfDelta S 30) i5 i9 t1 (run_odd _ _ ho 30) (by omega)
    (by simp only [i5_post1, i4_post, show i2.bv = _ from (by simp_lists; simp [*] : i2.bv = a.val[0]!.bv).trans u, show i3.bv = _ from (by simp_lists; simp [*] : i3.bv = a.val[1]!.bv).trans v]
        exact Inv.next_low f0' g0' (by simp only [Mat.conj]; linear_combination -a1))
    (by simp only [i9_post1, i8_post, show i6.bv = _ from (by simp_lists; simp [*] : i6.bv = a.val[2]!.bv).trans q, show i7.bv = _ from (by simp_lists; simp [*] : i7.bv = a.val[3]!.bv).trans r]
        exact Inv.next_low f0' g0' (by simp only [Mat.conj]; linear_combination a2)) (ht1.trans p2)
  have eb := hb.trans p3
  have er : run halfDelta (run halfDelta S 30) 30 = run halfDelta S (30 + 30) := by rw [run_add, halfDelta_drop]
  have em : (mat halfDelta (run halfDelta S 30) 30).conj.mul (mat halfDelta S 30).conj = (mat halfDelta S (30 + 30)).conj := by
    rw [mat_add, Mat.conj_mul, halfDelta_drop]
  have ew : wl w.val = Inv.Mat.words (mat halfDelta S (30 + 30)).conj := by
    rw [← em]
    refine List.ext_getElem (by simp [wl, Inv.Mat.words]) fun j h1 h2 => ?_
    have j4 : j < 4 := by simpa [Inv.Mat.words] using h2
    have := hw j j4
    rw [show (wl w.val)[j] = w.val[j]!.bv by simp [wl, List.getElem?_eq_getElem (show j < w.val.length by simpa using j4)], this]
    interval_cases j <;> rw [get ea _ (by decide), get ea _ (by decide), get eb _ (by decide), get eb _ (by decide)] <;> simp [Inv.Mat.words, Mat.mul, word_mul, word_add]
  have rows : (mat halfDelta S (30 + 30)).conj.RowsLe (2 ^ 60) := (mat_rowsLe _ _ _).conj
  obtain ⟨m1, m2⟩ := mat_spec halfDelta S ho (30 + 30)
  have e1' : 2 ^ 60 * -(run halfDelta S (30 + 30)).f = (mat halfDelta S (30 + 30)).conj.u * -S.f + (mat halfDelta S (30 + 30)).conj.v * S.g := by
    simp only [Mat.conj]; linear_combination -m1
  have e2' : 2 ^ 60 * (run halfDelta S (30 + 30)).g = (mat halfDelta S (30 + 30)).conj.q * -S.f + (mat halfDelta S (30 + 30)).conj.r * S.g := by
    simp only [Mat.conj]; linear_combination m2
  have hi' : ((i : ℤ) + 1) * m ≤ 32 * m := mul_le_mul_of_nonneg_right (by omega) (by omega)
  simp only [hn, Nat.add_sub_cancel] at ux um keep
  obtain ⟨nf, ng⟩ := ux _ _ _ 0 ew rows lf lg (by rw [abs_neg]; omega) (by omega) nofun
  obtain ⟨⟨D1, _, j, ld', -, hj, rfl, r1⟩, E1, _, k, le'', -, hk, rfl, r2⟩ := um _ _ _ m ew rows ld le' (by omega) (by omega) F.limbs (by omega) (by omega) F.inv
  rw [add_zero] at r1 r2
  refine ⟨⟨D1, nf.exact e1', ld', ?_, ?_, fun h => ?_, fun l l9 hl => by rw [← top l l9 hl, sv, sv, keep l hl]⟩, E1, ng.exact e2', le'', ?_, ?_, by rw [ht2, p4, er]⟩
  · exact td.update (a := 1) (N := 60) (k := 60) hM te e1' (by rw [r1]; simp) (by simp)
  · have := update_size (j := 0) (N := 60) (by omega) rows.1 sd se (by rw [abs_le]; omega) r1
    push_cast; linarith
  · refine odd_dvd_of_dvd_pow_mul hM 60 ?_
    rw [r1, mat_of_g_zero _ _ (hz h)]
    simp only [Mat.conj, neg_zero, zero_mul, add_zero]
    exact ((z h).mul_left _).add (Dvd.intro_left _ rfl)
  · exact td.update (a := 1) (N := 60) (k := 60) hM te e2' (by rw [r2]; simp) (by simp)
  · have := update_size (j := 0) (N := 60) (by omega) rows.2 sd se (by rw [abs_le]; omega) r2
    push_cast; linarith

end NistP.Small.Aeneas.Inverse
