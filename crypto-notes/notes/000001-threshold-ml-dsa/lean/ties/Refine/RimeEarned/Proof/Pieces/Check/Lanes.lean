import Refine.RimeEarned.Proof.Pieces.Check.Words
/-! # Sums in eight lanes -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable [rime_earned.Ext]
/-- A loop that adds f i k to value k at the turn i, mod M. -/
theorem mod_loop {σ : Type} (val : σ → ℕ → ℤ) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (f : ℕ → ℕ → ℤ) (M : ℤ) (K : ℕ)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val)
    (hs : ∀ (i : Usize) it it' x, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ ∀ k < K, val x' k ≡ val x k + f i.val k [ZMOD M] ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => ∀ k < K, val r k ≡ val s k + ∑ i ∈ Ico a.val b.val, f i k [ZMOD M] ⦄ := by
  refine index_loop body (fun n x => a.val ≤ n ∧ ∀ k < K, val x k ≡ val s k + ∑ i ∈ Ico a.val n, f i k [ZMOD M]) _ a b s hab
    ⟨le_rfl, fun k _ => by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' x h1 hi e) ?_
    rintro _ ⟨x', rfl, e'⟩
    exact ⟨_, rfl, by omega, fun k hk => by rw [sum_Ico_succ_top h1, ← add_assoc]; exact (e' k hk).trans ((h2 k hk).add_right _)⟩
  · rintro it it' x e ⟨-, h2⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h2⟩
/-- A loop that writes each lane once. -/
theorem lane_loop {ty : IScalarTy} (body : Span × Array (IScalar ty) 8#usize → Result (ControlFlow (Span × Array (IScalar ty) 8#usize)
      (Array (IScalar ty) 8#usize))) (s : Array (IScalar ty) 8#usize) (f : ℕ → ℤ) (M : ℤ)
    (hs : ∀ (i : Usize) it it' x, i.val < 8 → nextOf it = ok (some i, it') → x.val[i.val]! = s.val[i.val]! →
      body (it, x) ⦃ r => ∃ v, v.val ≡ f i.val [ZMOD M] ∧ r = .cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, check.LANES⟩, s) ⦃ r => ∀ k < 8, lane r k ≡ f k [ZMOD M] ⦄ := by
  rw [lanes]
  exact spec_mono (fill_loop body (fun k v => v.val ≡ f k [ZMOD M]) _ _ s (by simp) (by simp)
    (fun i it it' x _ hi e _ h => hs i it it' x hi e (h _ (.inr le_rfl))) hd) fun r hr k hk => hr.1 k (by simp) hk
theorem lag_spec (p : SignedPoly) (j : Usize) (hj : j.val < 256) : check.lag p j ⦃ r => r.val ≡ corr (coef p) j.val [ZMOD 2 ^ 64] ⦄ := by
  unfold check.lag check.lag_loop0 check.lag_loop1
  refine spec_bind (mod_loop (fun x _ => x.val) _ (fun a _ => coef p a * coef p (a - j.val)) (2 ^ 64) 1 j 256#usize 0#i64 hj.le ?_ ?_)
    fun s hs => spec_mono (mod_loop (fun x _ => x.val) _ (fun a _ => -(coef p a * coef p (256 + a - j.val))) (2 ^ 64) 1 0#usize j s
      (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' x h1 h2 e
    have h2 : i.val < 256 := h2
    unfold check.lag_loop0.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (aget p i h2) fun u hu => ?_
    step as ⟨k, hk⟩
    refine spec_bind (aget p k (by simp; omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, fun _ _ => (wadd64 _ _).trans (.add_left _ ?_)⟩
    refine (wmul64 _ _).trans ?_
    simp only [core.convert.num.FromI64I32.from_val_eq, hu, hv, hk, coef]; rfl
  · intro it it' x e; simp [check.lag_loop0.body, e]
  · intro i it it' x h1 h2 e
    unfold check.lag_loop1.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (aget p i (by simp; omega)) fun u hu => ?_
    step as ⟨k', hk'⟩
    step as ⟨k, hk⟩
    refine spec_bind (aget p k (by simp; omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, fun _ _ => (wsub64 _ _).trans ?_⟩
    rw [sub_eq_add_neg]
    refine .add_left _ (.neg ((wmul64 _ _).trans ?_))
    simp only [core.convert.num.FromI64I32.from_val_eq, hu, hv, hk, hk', coef]; rfl
  · intro it it' x e; simp [check.lag_loop1.body, e]
  · rw [corr_split _ hj.le]
    refine (hr 0 one_pos).trans (.add_right _ ?_)
    simpa using hs 0 one_pos
omit [rime_earned.Ext] in
theorem cell_set {ty : IScalarTy} (v : List (Array (IScalar ty) 8#usize)) {i : ℕ} (hi : i < v.length) (l : Usize) (hl : l.val < 8)
    (u : IScalar ty) (j k : ℕ) : cell (v.set i (v[i]!.set l u)) j k = if j = i ∧ k = l.val then u.val else cell v j k := by
  unfold cell lane
  rw [lset _ _ _ _ hi]
  by_cases c : j = i
  · rw [if_pos c, Array.set_val_eq, lset _ _ _ _ (by simpa using hl)]
    by_cases d : k = l.val <;> simp [c, d]
  · simp [c]
theorem add_gram_spec (p : SignedPoly) (g : Slice (Array I64 8#usize)) (hg : g.val.length = 128) (l : Usize) (hl : l.val < 8) :
    check.add_gram p g l ⦃ r => r.val.length = 128 ∧ ∀ j < 128, ∀ k < 8,
      cell r.val j k ≡ cell g.val j k + (if k = l.val then corr (coef p) j else 0) [ZMOD 2 ^ 64] ⦄ := by
  unfold check.add_gram check.add_gram_loop
  rw [roots]
  refine index_loop _ (fun n (x : Slice (Array I64 8#usize)) => x.val.length = 128 ∧ ∀ j < 128, ∀ k < 8,
    cell x.val j k ≡ cell g.val j k + (if j < n ∧ k = l.val then corr (coef p) j else 0) [ZMOD 2 ^ 64]) _ _ _ g (by simp)
    ⟨hg, fun j _ k _ => by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < 128 := hi
    unfold check.add_gram_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (sget x i (by omega)) fun a ha => spec_bind (aget a l hl) fun u hu => spec_bind (lag_spec p i (by omega)) fun w hw => ?_
    step as ⟨a1, back, e1, e2⟩
    step as ⟨a2, e3⟩
    refine ⟨_, rfl, by simp [e2, h1], fun j hj k hk => ?_⟩
    rw [e2, Slice.set_val_eq, e3, e1, ← getElem!_pos x.val i.val (by omega), cell_set _ (by omega) l hl]
    by_cases c : j = i.val ∧ k = l.val
    · have := h2 j hj k hk
      rw [if_neg (by omega), add_zero, c.1, c.2] at this
      rw [if_pos c, if_pos ⟨by omega, c.2⟩, c.1, c.2]
      exact (wadd64 _ _).trans (.add (by rw [hu, ha]; exact this) hw)
    · rw [if_neg c, if_congr (show (j < i.val + 1 ∧ k = l.val) ↔ j < i.val ∧ k = l.val by omega) rfl rfl]; exact h2 j hj k hk
  · rintro it it' x e ⟨h1, h2⟩
    unfold check.add_gram_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun j hj k hk => by simpa [hj] using h2 j hj k hk⟩
theorem put_twice_spec (p : SignedPoly) (t : Slice check.Entry) (ht : t.val.length = 512) (l : Usize) (hl : l.val < 8) :
    check.put_twice p t l ⦃ r => r.val.length = 512 ∧ ∀ j < 512, ∀ k < 8, cell r.val j k ≡
      (if k = l.val then (if j < 256 then -coef p j else coef p (j - 256)) else cell t.val j k) [ZMOD 2 ^ 32] ⦄ := by
  unfold check.put_twice check.put_twice_loop
  refine index_loop _ (fun n (x : Slice check.Entry) => x.val.length = 512 ∧ ∀ j < 512, ∀ k < 8, cell x.val j k ≡
    (if k = l.val ∧ j % 256 < n then (if j < 256 then -coef p j else coef p (j - 256)) else cell t.val j k) [ZMOD 2 ^ 32]) _ _ _ t (by simp)
    ⟨ht, fun j _ k _ => by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < 256 := hi
    unfold check.put_twice_loop.body
    simp only [e, bind_tc_ok, core.num.I32.wrapping_neg]
    refine spec_bind (aget p i hi) fun u hu => ?_
    step as ⟨a1, back, e1, e2⟩
    step as ⟨a2, e3⟩
    refine spec_bind (aget p i hi) fun u' hu' => ?_
    step as ⟨i3, h3⟩
    have l1 : (back a2).val.length = 512 := by simp [e2, h1]
    step as ⟨b1, back', f1, f2⟩
    step as ⟨b2, f3⟩
    refine ⟨_, rfl, by simp [f2, l1], fun j hj k hk => ?_⟩
    rw [f2, Slice.set_val_eq, f3, f1, ← getElem!_pos (back a2).val i3.val (by omega), cell_set _ (by omega) l hl, e2, Slice.set_val_eq, e3,
      e1, ← getElem!_pos x.val i.val (by omega), cell_set _ (by omega) l hl]
    by_cases c : j = i3.val ∧ k = l.val
    · rw [if_pos c, if_pos ⟨c.2, by omega⟩, if_neg (by omega), hu', show j - 256 = i.val by omega]; rfl
    by_cases d : j = i.val ∧ k = l.val
    · rw [if_neg c, if_pos d, if_pos ⟨d.2, by omega⟩, if_pos (by omega), d.1, coef, ← hu]
      show (-u.bv).toInt ≡ -u.bv.toInt [ZMOD 2 ^ 32]
      rw [BitVec.toInt_neg]; exact Int.bmod_emod
    · rw [if_neg c, if_neg d, if_congr (show (k = l.val ∧ j % 256 < i.val + 1) ↔ k = l.val ∧ j % 256 < i.val by omega) rfl rfl]
      exact h2 j hj k hk
  · rintro it it' x e ⟨h1, h2⟩
    unfold check.put_twice_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun j hj k hk => by simpa [Nat.mod_lt j (show 0 < 256 by norm_num)] using h2 j hj k hk⟩
theorem norms_spec (a : Array I32 128#usize) (g : Slice (Array I64 8#usize)) (hg : g.val.length = 128) :
    check.norms a g ⦃ r => ∀ k < 8, lane r k ≡ (∑ j ∈ Ico 1 128, (a.val[j]!).val * cell g.val j k) * 2 +
      (a.val[0]!).val * cell g.val 0 k [ZMOD 2 ^ 64] ⦄ := by
  unfold check.norms check.norms_loop0
  rw [roots]
  step as ⟨g1, e1, l1⟩
  have eg : g1.val = g.val := by rw [e1, List.slice, List.drop_zero, List.take_of_length_le (by simp [hg])]
  refine spec_mono (mod_loop lane _ (fun j k => (if j = 0 then 1 else 2) * (a.val[j]!).val * cell g.val j k) (2 ^ 64) 8 0#usize 128#usize _
    (by simp) ?_ ?_) fun r hr k hk => (hr k hk).trans ?_
  · intro j it it' x _ hj e
    have hj : j.val < 128 := hj
    unfold check.norms_loop0.body check.norms_loop0_loop0
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (aget a j hj) fun u hu => ?_
    refine spec_bind (Pₘ := fun w : I64 => w.val ≡ (if j.val = 0 then 1 else 2) * u.val [ZMOD 2 ^ 64]) ?_ fun w hw => ?_
    · by_cases c : j.val = 0
      · have : ¬ j > 0#usize := by simp; omega
        simp only [this, decide_false, core.convert.num.FromUsizeBool.from, Bool.false_eq_true, if_false]
        step as ⟨w, hw⟩
        rw [hw, if_pos c]; simp [Int.ModEq, I64.size, I64.numBits]; exact Int.bmod_emod (m := 2 ^ 64)
      · have : j > 0#usize := by simp; omega
        simp only [this, decide_true, core.convert.num.FromUsizeBool.from, if_true]
        step as ⟨w, hw⟩
        rw [hw, if_neg c]; simp [Int.ModEq, I64.size, I64.numBits, Int.shiftLeft_eq, mul_comm]; exact Int.bmod_emod (m := 2 ^ 64)
    refine spec_bind (lane_loop _ x (fun k => lane x k + w.val * cell g.val j.val k) (2 ^ 64) ?_ ?_) fun y hy =>
      (spec_ok _).2 ⟨_, rfl, fun k hk => (hy k hk).trans (.add_left _ (.mul_right _ (hu ▸ hw)))⟩
    · intro i it it' y hi e hy
      unfold check.norms_loop0_loop0.body
      simp only [e, bind_tc_ok, lift]
      refine spec_bind (aget y i hi) fun v hv => spec_bind (sget g1 j (by rw [eg]; omega)) fun b hb => spec_bind (aget b i hi) fun c hc => ?_
      step as ⟨z, hz⟩
      refine ⟨_, ?_, by rw [hz]⟩
      refine (wadd64 _ _).trans (.add (by rw [hv, hy]; rfl) ((wmul64 _ _).trans ?_))
      rw [hc, hb, eg]; rfl
    · intro it it' y e; simp [check.norms_loop0_loop0.body, e]
  · intro it it' x e; simp [check.norms_loop0.body, e]
  · have : lane (Array.repeat 8#usize 0#i64) k = 0 := by
      rw [lane, Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (by simpa using hk)]; rfl
    rw [this, zero_add, show (0#usize).val = 0 from rfl, show (128#usize).val = 128 from rfl,
      ← sum_Ico_consecutive _ (show 0 ≤ 1 by norm_num) (show 1 ≤ 128 by norm_num), sum_mul, add_comm]
    refine congrArg (· % _) (congrArg₂ _ (sum_congr rfl fun j hj => ?_) (by simp))
    rw [if_neg (by have := mem_Ico.1 hj; omega)]; ring
end Refine.RimeEarned.Pieces.Check
