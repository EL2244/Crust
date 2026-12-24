import Refine.Frazil.Proof.Draw.Steps
/-! # A label added to its sums -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Add
variable [X : Ext] {aes : Cipher} {σ : Source} {p : Profile}

omit X in
theorem Labelled.congr {block owner reach reach' : ℕ → ℕ} {n : ℕ} {l : draw.Labels} (hl : Labelled σ p block owner n reach l)
    (e : ∀ g < n, reach' g = reach g) : Labelled σ p block owner n reach' l :=
  ⟨⟨hl.points.1, fun g hg c hc => e g hg ▸ hl.points.2 g hg c hc⟩, hl.own.1, fun g hg o c hc => e g hg ▸ hl.own.2 g hg o c hc⟩
omit X in
/-- A set that holds the owner gives no piece. -/
theorem Labelled.skip (G : Good σ p) {block owner reach : ℕ → ℕ} {n g a : ℕ} {l : draw.Labels} (h : a < σ.keys.sets.val.length)
    (has : (σ.set a).testBit (owner g) = true) (hl : Labelled σ p block owner n reach l) (hr : reach g = a) :
    Labelled σ p block owner n (Function.update reach g (a + 1)) l := by
  have no : ¬ σ.set a &&& 2 ^ owner g = 0 := by rw [and_pow, has]; simp
  refine ⟨⟨hl.points.1, fun g' hg c hc => ?_⟩, hl.own.1, fun g' hg o c hc => ?_⟩
  · have := hl.points.2 g' hg c hc
    by_cases e : g' = g
    · subst e
      rw [Function.update_self, formTo_succ, if_neg no, add_zero]
      rw [hr] at this
      exact ⟨this.1, this.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    · rwa [Function.update_of_ne e]
  · by_cases e : g' = g
    · subst e
      exact absurd (o ▸ (G.sizes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a h).2) no
    · rw [Function.update_of_ne e]; exact hl.own.2 g' hg o c hc

omit X in
theorem value_cast (σ : Source) (m a s : ℕ) : (σ.value m a s : ZMod m) = σ.eight m a s := ZMod.natCast_mod ..

theorem add_label_spec (R : Real X aes) (ha : σ.aes = aes) (G : Good σ p) (two : ¬ Three p) (t : draw.Task) (ht : Ready σ p t) (a : Usize)
    (h : a.val < σ.keys.sets.val.length) {block owner reach : ℕ → ℕ} {n : ℕ} (b j g : Usize) (words : Slice U64) (w : U64) (l : draw.Labels)
    (hg : g.val < n ∧ n ≤ 32) (hb : b.val = block g.val ∧ b.val < 2 ^ 50) (hj : j.val = owner g.val) (once : ∀ g' < n, owner g' = owner g.val → g' = g.val)
    (lacks : (σ.set a.val).testBit (owner g.val) = false) (hw : w.val < M₀ p ∧ (w.val : ZMod (M₀ p)) = weightOf σ σ.signed (pointM (M₀ p)) 0 a.val)
    (hl : Labelled σ p block owner n reach l) (hr : reach g.val = a.val) (hx : Holds σ a.val words.val b.val 26) :
    draw.Task.add_label t a (b, j, g) words w l ⦃ x l' => x.val.length = 52 ∧
      Labelled σ p block owner n (Function.update reach g.val (a.val + 1)) l' ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, few, -, -, -, -, -, m1, m2, sets, -⟩ := G.sizes
  have hm : IsModulus t.m (M₀ p) := two_m two ▸ ht.m
  have xl : words.val.length = 52 := hx.1
  have ol : l.own.val.length = 52 := hl.own.1.trans (if_neg two)
  have pl := hl.points.1
  have label : items.LABEL.val = 52 := by simp [items.LABEL]
  have yes := (and_pow _ _).2 lacks
  unfold draw.Task.add_label
  refine spec_bind (mend_spec R σ ha G.fit _ ht.pieces a b h words _ (M₀ p) hm.range hm.bound ⟨by omega, by omega⟩
    fun i hi => hx.2 i (by omega)) fun x ⟨x1, x2⟩ => ?_
  rw [xl] at x1 x2
  have := usize_big
  step as ⟨i, hi⟩
  rw [label] at hi
  refine spec_bind (from_mut _ i (by omega)) fun ⟨s, back⟩ ⟨s1, s2⟩ => ?_
  have sl : s.val.length = l.points.val.length - i.val := by rw [s1, List.length_drop]
  have small : ∀ c, c < 52 → nth x.val c < 2 ^ 64 := fun c _ => nth_lt x.val c
  have pts := fun c hc => hr ▸ hl.points.2 g.val hg.1 c hc
  refine spec_bind (add_strings_spec s x w (by omega) fun c hc => ?_) fun r ⟨r1, r2⟩ => ?_
  · rw [s1, nth_drop, hi]
    have h1 := (pts c (by omega)).2
    have h2 := Nat.mul_le_mul (small c (by omega)).le hw.1.le
    omega
  have points : (back r).val.length = 52 * n ∧ ∀ g' < n, ∀ c < 52, Near (nth (back r).val (52 * g' + c))
      (formTo σ σ.signed (pointM (M₀ p)) 0 (2 ^ owner g') (σ.value (M₀ p) · (4 * block g' + 2 * c)) (Function.update reach g.val (a.val + 1) g'))
      (Function.update reach g.val (a.val + 1) g' * 2 ^ 92) := by
    refine ⟨by rw [s2, List.length_setSlice!, pl], fun g' hg' c hc => ?_⟩
    rw [s2, nth_back (by omega) (by omega)]
    by_cases e : g' = g.val
    · subst e
      obtain ⟨q1, q2⟩ := pts c hc
      have h2 := Nat.mul_le_mul (small c hc).le hw.1.le
      rw [Function.update_self, if_neg (by omega), r2, show 52 * g.val + c - i.val = c by omega, if_pos (by omega), s1, nth_drop, hi,
        formTo_succ, if_pos yes]
      refine ⟨?_, by omega⟩
      rw [Nat.cast_add, q1, Nat.cast_mul, hw.2, x2 c hc, value_cast, hb.1]
    · rw [Function.update_of_ne e]
      have := hl.points.2 g' hg' c hc
      split
      · exact this
      · rw [r2, if_neg (by omega), s1, nth_drop, show i.val + (52 * g' + c - i.val) = 52 * g' + c by omega]
        exact this
  split
  · rename_i e
    have o : owner g.val = σ.me := by rw [← hj, e, ht.fixed.2.1]; rfl
    have own := fun c hc => hr ▸ hl.own.2 g.val hg.1 o c hc
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine spec_bind (add_strings_spec l.own.slice x 1#u64 (by show _ ≤ l.own.val.length; omega) fun c hc => ?_) fun u ⟨u1, u2⟩ => ?_
    · have h1 := (own c (by omega)).2
      have h2 := small c (by omega)
      show nth l.own.val c + nth x.val c * 1 < _
      omega
    refine (spec_ok _).2 ⟨x1, points, u1.trans hl.own.1, fun g' hg' o' c hc => ?_⟩
    obtain rfl := once g' hg' (o'.trans o.symm)
    obtain ⟨q1, q2⟩ := own c hc
    have h2 := small c hc
    have u3 : nth u.val c = nth l.own.val c + nth x.val c * 1 := (u2 c).trans (by rw [if_pos (by omega)]; rfl)
    rw [Function.update_self, totalTo_succ, if_pos (sets _ h).2]
    refine ⟨?_, show nth u.val c ≤ _ by omega⟩
    show ((nth u.val c : ℕ) : ZMod (M₀ p)) = _
    rw [u3, mul_one, Nat.cast_add, q1, x2 c hc, value_cast, hb.1]
  · rename_i e
    refine (spec_ok _).2 ⟨x1, points, hl.own.1, fun g' hg' o' c hc => ?_⟩
    have ne : g' ≠ g.val := by
      rintro rfl
      exact e (by rw [ht.fixed.2.1]; exact UScalar.eq_of_val_eq (hj.trans o'))
    rw [Function.update_of_ne ne]
    exact hl.own.2 g' hg' o' c hc

end Refine.Frazil.Draw
