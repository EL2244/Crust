import Refine.Frazil.Proof.Draw.Words
import Refine.Frazil.Proof.Draw.Reads
/-! # All pieces of one attempt from one set -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Gr (nats_at)
variable [X : Ext] {aes : Cipher} {σ : Source} {p : Profile}

/-- The ranks under g hold set a as well. -/
def upTo (a g i : ℕ) : ℕ := if i < g then a + 1 else a
omit X in
theorem upTo_update (a g i : ℕ) : upTo a (g + 1) i = Function.update (upTo a g) g (a + 1) i := by
  by_cases h : i = g
  · subst h; simp [upTo]
  · rw [Function.update_of_ne h]; unfold upTo; split <;> split <;> omega
omit X in
theorem IsWeights.small {slot a count : ℕ} {w : draw.Weights} (h : IsWeights σ p slot a count w) (two : ¬ Three p) :
    w.m.val < M₀ p ∧ (w.m.val : ZMod (M₀ p)) = weightOf σ σ.signed (pointM (M₀ p)) 0 a := by
  have := h.m
  rwa [show m₀ p = M₀ p from if_neg two] at this
omit X in
theorem owners_facts (G : Good σ p) (τ y : ℕ) : (owners p τ y).length ≤ late p + 1 ∧ (∀ g < (owners p τ y).length, ¬ Three p ∧
    (owners p τ y)[g]! < 32 ∧ ∀ g' < (owners p τ y).length, (owners p τ y)[g']! = (owners p τ y)[g]! → g' = g) := by
  obtain ⟨-, -, n25, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hg⟩ := G.sizes
  obtain ⟨h1, h2, h3⟩ := hg τ y
  unfold owners
  split
  · simp
  · refine ⟨h1.le, fun g h => ⟨‹_›, ?_, fun g' h' e => ?_⟩⟩
    · rw [getElem!_pos (rising (gar p τ y)) g h]; exact (h3 _ (List.getElem_mem h)).trans_le (by omega)
    · rw [getElem!_pos (rising (gar p τ y)) g h, getElem!_pos (rising (gar p τ y)) g' h'] at e; exact (List.Nodup.getElem_inj_iff h2).1 e
omit X in
theorem label_len : items.LABEL.val = 52 := by simp [items.LABEL]
omit X in
theorem form_eq (p : Profile) : profile.Form.Insts.CoreCmpPartialEqForm.eq p.form .Two ⦃ b => (b = true ↔ ¬ Three p) ⦄ := by
  unfold Three; cases p.form <;> simp [profile.Form.Insts.CoreCmpPartialEqForm.eq, read_discriminant, profile.Form.read_discriminant]

omit X in
theorem span_spec (W : Words64) : draw.SPAN ⦃ r => r.val = 2 ^ 14 ⦄ := by
  unfold draw.SPAN draw.MOST
  have W' : System.Platform.numBits = 64 := W
  step as ⟨r, hr⟩
  rw [hr]; simp [Usize.size, Usize.numBits, W']

theorem add_labels_spec (R : Real X aes) (ha : σ.aes = aes) (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) (a : Usize)
    (h : a.val < σ.keys.sets.val.length) (U : U32) (hU : U.val = σ.set a.val) {τ y : ℕ} (hy : y < 2 ^ 20) (words : Slice U64) («from» : Usize)
    (w : U64) (s : draw.Sums) (hw : ¬ Three p → w.val < M₀ p ∧ (w.val : ZMod (M₀ p)) = weightOf σ σ.signed (pointM (M₀ p)) 0 a.val) (hn : Named p τ y s)
    (hl : Labelled σ p (labelAt y) ((owners p τ y)[·]!) (owners p τ y).length (fun _ => a.val) s.labels) {rest : List (ℕ × ℕ)}
    (hx : Ahead (σ.tape a.val) words.val «from».val (labelRuns (labelAt y) ((owners p τ y)[·]!) U.val 0 (owners p τ y).length ++ rest)) :
    draw.Task.add_labels t (a, U) words «from» w s ⦃ next x s' => s' = { s with labels := s'.labels } ∧
      Labelled σ p (labelAt y) ((owners p τ y)[·]!) (owners p τ y).length (fun _ => a.val + 1) s'.labels ∧
      x.val.length = words.val.length ∧ Ahead (σ.tape a.val) x.val next.val rest ⦄ := by
  obtain ⟨o1, o2⟩ := owners_facts G τ y
  have f8 := G.sizes.2.2.2.2.1
  have lg : s.garblers.val.length = (owners p τ y).length := by rw [← hn.garblers, nats_length]
  have hL := label_len
  unfold draw.Task.add_labels draw.Task.add_labels_loop
  refine spec_bind (index_loop _ (fun g (x : Slice U64 × Usize × draw.Labels) => x.1.val.length = words.val.length ∧
      Ahead (σ.tape a.val) x.1.val x.2.1.val (labelRuns (labelAt y) ((owners p τ y)[·]!) U.val g ((owners p τ y).length - g) ++ rest) ∧
      Labelled σ p (labelAt y) ((owners p τ y)[·]!) (owners p τ y).length (upTo a.val g) x.2.2)
    (fun (x : Slice U64 × Usize × draw.Labels) => x.1.val.length = words.val.length ∧ Ahead (σ.tape a.val) x.1.val x.2.1.val rest ∧
      Labelled σ p (labelAt y) ((owners p τ y)[·]!) (owners p τ y).length (fun _ => a.val + 1) x.2.2) _ _ _ (by simp)
    ⟨rfl, hx, hl.congr fun g _ => by simp [upTo]⟩ ?_ ?_) fun ⟨x, n, l⟩ ⟨h1, h2, h3⟩ => (spec_ok _).2 ⟨rfl, h3, h1, h2⟩
  · rintro g it it' ⟨x, n, l⟩ hg nx ⟨h1, h2, h3⟩
    have hg : g.val < (owners p τ y).length := by rw [← lg]; simpa using hg
    obtain ⟨two, o32, once⟩ := o2 _ hg
    simp only [draw.Task.add_labels_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair] at *
    step as ⟨j, hj⟩
    have ej : j.val = (owners p τ y)[g.val]! := by rw [← hn.garblers, nats_at, hj, getElem!_pos]
    refine spec_bind (lacks_spec U j (by omega)) fun b hb => ?_
    rw [show (owners p τ y).length - g.val = (owners p τ y).length - (g.val + 1) + 1 by omega, labelRuns_succ] at h2
    rw [hb, ej]
    cases c : U.val.testBit (owners p τ y)[g.val]!
    · simp only [c, Bool.false_eq_true, if_false, List.singleton_append, List.cons_append, List.nil_append] at h2
      have w1 := h2.1.1
      have big := x.property
      simp only [Bool.not_false, if_true]
      refine spec_bind (label_spec G.words _ g y hy hn.first (by omega)) fun b hb => ?_
      step as ⟨j', hj'⟩
      step as ⟨e, he⟩
      refine spec_bind (slice_range x n e (by omega) (by simp only at w1; omega)) fun ⟨u, back⟩ ⟨hu, hback⟩ => ?_
      have hold := h2.1.holds 0 26 le_rfl (x := n.val) (y := e.val) (by omega) (by omega)
      refine spec_bind (add_label_spec R ha G two t ht a h b j' g u w l ⟨hg, by omega⟩ ⟨hb, by rw [hb]; unfold labelAt attemptAt; omega⟩
        (by rw [hj', ← hj, ej]) once (hU ▸ c) (hw two) h3 (by simp [upTo]) (by rw [hb]; exact (show u.val = _ from hu) ▸ hold))
        fun ⟨u', l'⟩ ⟨lu, hl'⟩ => ?_
      step as ⟨n', hn'⟩
      refine ⟨_, rfl, by rw [hback, List.length_setSlice!, h1], ?_, hl'.congr fun i _ => upTo_update ..⟩
      rw [hback, show n'.val = n.val + 2 * 26 by omega]
      exact h2.2.keeps (Keeps.put _ _ _) (by have : u'.val.length = 52 := lu; omega)
    · simp only [c, if_true, List.nil_append] at h2
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, (h3.skip G h (hU ▸ c) (by simp [upTo])).congr fun i _ => upTo_update ..⟩
  · rintro it it' ⟨x, n, l⟩ nx ⟨h1, h2, h3⟩
    simp only [draw.Task.add_labels_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have e : (alloc.vec.Vec.len s.garblers).val = (owners p τ y).length := by simpa using lg
    rw [e] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, by simpa [labelRuns] using h2, h3.congr fun g hg => by simp [upTo, hg]⟩

theorem add_attempt_spec (R : Real X aes) (ha : σ.aes = aes) (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) (a : Usize)
    (h : a.val < σ.keys.sets.val.length) (U : U32) (hU : U.val = σ.set a.val) {τ y : ℕ} (hy : y < 2 ^ 20) (words : Slice U64) («from» : Usize)
    (w : draw.Weights) (s : draw.Sums) (hw : IsWeights σ p (y % p.slots.val) a.val (lanes p + 1) w)
    (hs : Summed σ p τ y a.val (a.val % 2 ^ 14) s) {rest : List (ℕ × ℕ)}
    (hx : Ahead (σ.tape a.val) words.val «from».val (attemptRuns p τ y U.val ++ rest)) :
    draw.Task.add_attempt t (a, U) words «from» w s ⦃ next t' x s' => Ready σ p t' ∧ Summed σ p τ y (a.val + 1) ((a.val + 1) % 2 ^ 14) s' ∧
      x.val.length = words.val.length ∧ Ahead (σ.tape a.val) x.val next.val rest ⦄ := by
  have big := words.property
  have hb := ht.fixed.2.2.2.2
  obtain ⟨at0, more⟩ : WordsAt _ _ _ (attemptAt y) (blocksOf p) ∧ Ahead _ _ («from».val + 2 * blocksOf p) _ := hx
  have w1 := at0.1
  have b384 : 384 ≤ blocksOf p := by unfold blocksOf; split <;> omega
  have hc : a.val % 2 ^ 14 < 2 ^ 14 := Nat.mod_lt _ (by norm_num)
  have eR : sources.R.val = 320 := by simp [sources.R]
  have eG : sources.GAMMA.val = 448 := by simp [sources.GAMMA]
  have s20 := G.sizes.2.2.2.2.2.2.2.2.1
  unfold draw.Task.add_attempt
  dsimp only
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  step as ⟨i1, hi1⟩
  step as ⟨e, he⟩
  step as ⟨u, hu, _⟩
  refine spec_bind (add_mu_spec R ha G t ht a h hy hc u w s hw hs.named hs.mu
    (hu ▸ at0.holds 0 320 (by omega) (by omega) (by omega))) fun ⟨t1, s1⟩ ⟨ht1, e1, mu⟩ => ?_
  try simp only [Std.uncurry_apply_pair] at ht1 e1 mu ⊢
  rw [ht1.fixed.1]
  refine spec_bind (form_eq p) fun b hb2 => ?_
  have r1 : SumR σ p y a.val (a.val % 2 ^ 14) s1.ring.val s1.low.val s1.high.val := by rw [e1]; exact hs.r
  refine spec_bind (Pₘ := fun (x : draw.Task × Slice U64 × draw.Sums) => Ready σ p x.1 ∧ Keeps e.val x.2.1.val words.val ∧
      Named p τ y x.2.2 ∧ SumMu σ p y (a.val + 1) (a.val % 2 ^ 14 + 1) x.2.2.mask.val x.2.2.packed.val ∧
      SumR σ p y (a.val + 1) (a.val % 2 ^ 14 + 1) x.2.2.ring.val x.2.2.low.val x.2.2.high.val ∧
      SumGamma σ p y (a.val + 1) x.2.2.gamma.val x.2.2.scaled.val ∧ x.2.2.labels = s.labels) ?_ fun ⟨t2, x, s2⟩ ⟨ht2, k, nm, mu, sr, sg, el⟩ => ?_
  · split
    · have two := hb2.1 ‹_›
      have b576 : blocksOf p = 576 := if_neg two
      step as ⟨i2, hi2⟩
      step as ⟨g, hg⟩
      step as ⟨u1, hu1, _⟩
      refine spec_bind (add_r_spec G t1 ht1 hc u1 w s1 hw r1
        (by rw [if_neg two, hu1]; exact at0.holds 320 128 (by omega) (by omega) (by omega))) fun ⟨t3, s3⟩ ⟨ht3, e3, sr⟩ => ?_
      try simp only [Std.uncurry_apply_pair] at ht3 e3 sr ⊢
      refine spec_bind (slice_range words g e (by omega) (by omega)) fun ⟨u2, back⟩ ⟨hu2, hback⟩ => ?_
      have nm : Named p τ y s3 := by rw [e3, e1]; exact ⟨hs.named.first, hs.named.garblers⟩
      refine spec_bind (add_gamma_spec R ha G two t3 ht3 a h hy u2 w s3 hw nm (by rw [e3, e1]; exact hs.gamma)
        ((show u2.val = _ from hu2) ▸ at0.holds 448 128 (by omega) (by omega) (by omega))) fun ⟨u3, s4⟩ ⟨l3, e4, sg⟩ => ?_
      try simp only [Std.uncurry_apply_pair] at l3 e4 sg ⊢
      refine (spec_ok _).2 ⟨ht3, ?_, by rw [e4]; exact ⟨nm.first, nm.garblers⟩, by rw [e4, e3]; exact mu, by rw [e4]; exact sr, sg,
        by rw [e4, e3, e1]⟩
      rw [hback, show e.val = g.val + u3.val.length by omega]
      exact Keeps.put _ _ _
    · have three : Three p := by by_contra c; exact ‹¬ b = true› (hb2.2 c)
      have b384 : blocksOf p = 384 := if_pos three
      step as ⟨u1, hu1, _⟩
      refine spec_bind (add_r_spec G t1 ht1 hc u1 w s1 hw r1
        (by rw [if_pos three, hu1]; exact at0.holds 320 64 (by omega) (by omega) (by omega))) fun ⟨t3, s3⟩ ⟨ht3, e3, sr⟩ => ?_
      try simp only [Std.uncurry_apply_pair] at ht3 e3 sr ⊢
      exact (spec_ok _).2 ⟨ht3, ⟨rfl, fun _ _ => rfl⟩, by rw [e3, e1]; exact ⟨hs.named.first, hs.named.garblers⟩, by rw [e3]; exact mu, sr,
        by rw [e3, e1]; exact hs.gamma.three three, by rw [e3, e1]⟩
  try simp only [Std.uncurry_apply_pair] at ht2 k nm mu sr sg el ⊢
  refine spec_bind (add_labels_spec R ha G t2 ht2 a h U hU hy x e w.m s2 hw.small nm (el ▸ hs.labels)
    ((show e.val = «from».val + 2 * blocksOf p by omega) ▸ more.keeps k (by omega))) fun ⟨next, x', s3⟩ ⟨e3, hl, lx, ah⟩ => ?_
  try simp only [Std.uncurry_apply_pair] at e3 hl lx ah ⊢
  have sum : Summed σ p τ y (a.val + 1) (a.val % 2 ^ 14 + 1) s3 :=
    ⟨by rw [e3]; exact ⟨nm.first, nm.garblers⟩, by rw [e3]; exact mu, by rw [e3]; exact sr, by rw [e3]; exact sg, hl⟩
  have mx := Refine.SeedEngine.Proof.usize_max G.words
  step as ⟨i2, hi2⟩
  refine spec_bind (span_spec G.words) fun i3 hi3 => ?_
  step as ⟨b1, hb1⟩
  split
  · have z : (a.val + 1) % 2 ^ 14 = 0 := by rw [← hi2, ← hi3, ← hb1]; assumption
    refine spec_bind (fold_spec G t2 ht2 (by omega) s3 sum) fun s4 h4 => (spec_ok _).2 ⟨ht2, z ▸ h4.1, lx.trans k.1, ah⟩
  · have z : (a.val + 1) % 2 ^ 14 ≠ 0 := by rw [← hi2, ← hi3, Ne, ← hb1]; assumption
    exact (spec_ok _).2 ⟨ht2, (show (a.val + 1) % 2 ^ 14 = a.val % 2 ^ 14 + 1 by omega) ▸ sum, lx.trans k.1, ah⟩

end Refine.Frazil.Draw
