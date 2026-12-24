import Refine.Pingo.Proof.Steering.Sort.Net
import Refine.Pingo.Proof.Draws.Coins
import Refine.Pingo.Proof.Squares.Words
/-! # sort sorts -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
namespace Bt
open Rust.Scalar Wd Dr latent.direction
open Fd (low lt64 c64 c128)
open Fx (Long)

abbrev Many := Std.Array Long 128#usize
def long (x : Long) : ℕ := low x.val 3
def vals (s : Many) : List ℕ := s.val.map long
theorem vals_length (s : Many) : (vals s).length = 128 := by simp [vals]

theorem minus_mask (a b : Long) : minus a b ⦃ _ m => Mask m (long a < long b) ⦄ := by
  unfold minus minus_loop
  refine spec_bind (Pₘ := fun r => r.2.val ≤ 1 ∧ low r.1.val 3 + low b.val 3 = low a.val 3 + 2 ^ (64 * 3) * r.2.val) ?_ ?_
  · refine index_loop _ (fun k (s : Long × U64) => s.2.val ≤ 1 ∧ low s.1.val k + low b.val k = low a.val k + 2 ^ (64 * k) * s.2.val) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨o, c⟩ hi e ⟨h1, h2⟩
      have hi : i.val < 3 := by simpa using hi
      have := Fd.max128
      simp only [minus_loop.body, e, lift, bind_tc_ok]
      dsimp only at h1 h2
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      have := lt64 u; have := lt64 v
      step as ⟨s, hs⟩
      step as ⟨t, ht⟩
      step as ⟨o', ho⟩
      have w := wsub128 (UScalar.cast .U128 u) s
      rw [c128, c128] at hs
      rw [c128] at w
      rw [Nat.shiftRight_eq_div_pow] at ht
      rw [Fx.bang] at hu hv
      refine ⟨_, rfl, by dsimp only; rw [c64]; omega, ?_⟩
      dsimp only
      rw [ho, Array.set_val_eq, Fd.low_set_succ _ _ (by simpa using hi), Fd.low_succ, Fd.low_succ, Fd.pow_next, ← hu, ← hv]
      exact Fd.borrow_step (by rw [c64, c64]; omega) h2
    · rintro it it' ⟨o, c⟩ e h
      simpa [minus_loop.body, e] using h
  · rintro ⟨o, c⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    step as ⟨k, hk⟩
    step with Fd.neg_mask k (hk ▸ h1) as ⟨m, hm⟩
    have := Fd.low_lt o.val 3; have := Fd.low_lt a.val 3; have := Fd.low_lt b.val 3
    have e : k.val = 1 ↔ long a < long b := by rw [hk, long, long]; omega
    simpa only [Mask, e] using hm

theorem swap_on {m : U64} {c : Prop} [Decidable c] (h : Mask m c) (a b : U64) :
    a ^^^ (m &&& (a ^^^ b)) = (if c then b else a) ∧ b ^^^ (m &&& (a ^^^ b)) = if c then a else b := by
  have e (x y : U64) (h : UScalar.bv x = UScalar.bv y) : x = y := congrArg UScalar.mk h
  unfold Mask at h
  split_ifs at h ⊢ <;> constructor <;> apply e <;> rw [UScalar.bv_xor, UScalar.bv_and, UScalar.bv_xor, h]
  · rw [BitVec.allOnes_and, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · rw [BitVec.allOnes_and, BitVec.xor_comm a.bv, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  all_goals simp
theorem order_spec (s : Many) (i j : Usize) (hi : i.val < 128) (hj : j.val < 128) :
    order s i j ⦃ r => vals r = act min max (vals s) (i.val, j.val) ⦄ := by
  unfold order order_loop
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step with minus_mask y x as ⟨_, m, hm⟩
  refine spec_bind (Pₘ := fun r => long r.1 = min (long x) (long y) ∧ long r.2 = max (long x) (long y)) ?_ ?_
  · refine index_loop _ (fun k (r : Long × Long) => ∀ w < 3, r.1.val[w]! = (if w < k ∧ long y < long x then y else x).val[w]! ∧
      r.2.val[w]! = (if w < k ∧ long y < long x then x else y).val[w]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro k it it' ⟨u, v⟩ hk e h
      have hk : k.val < 3 := by simpa using hk
      simp only [order_loop.body, e, lift, bind_tc_ok]
      step with Sq.get_spec u k hk as ⟨a, ha⟩
      step with Sq.get_spec v k hk as ⟨b, hb⟩
      step with Sq.get_spec u k hk as ⟨a', ha'⟩
      step as ⟨u', hu⟩
      step with Sq.get_spec v k hk as ⟨b', hb'⟩
      step as ⟨v', hv⟩
      refine ⟨_, rfl, fun w hw => ?_⟩
      obtain ⟨h1, h2⟩ := h k.val hk
      simp only [lt_irrefl, false_and, if_false] at h1 h2
      dsimp only at h ⊢
      rw [hu, hv, Sq.set_get _ _ _ _ hk, Sq.set_get _ _ _ _ hk, ha', hb', ← ha, ← hb]
      by_cases c : w = k.val
      · subst c
        simp only [if_true, Nat.lt_succ_self, true_and]
        rw [← ha] at h1; rw [← hb] at h2
        obtain ⟨g1, g2⟩ := swap_on hm a b
        rw [g1, g2, apply_ite (fun z : Long => z.val[k.val]!), apply_ite (fun z : Long => z.val[k.val]!), ← h1, ← h2]
        exact ⟨rfl, rfl⟩
      · simp only [c, if_false, show w < k.val + 1 ↔ w < k.val by omega]
        exact h w hw
    · rintro it it' ⟨u, v⟩ e h
      simp only [order_loop.body, e, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      have h1 : long u = long (if long y < long x then y else x) := Fd.low_congr fun w hw => by simpa [hw] using (h w hw).1
      have h2 : long v = long (if long y < long x then x else y) := Fd.low_congr fun w hw => by simpa [hw] using (h w hw).2
      dsimp only
      rw [h1, h2, apply_ite long, apply_ite long]
      generalize long x = A, long y = B
      split_ifs <;> omega
  · rintro ⟨u, v⟩ ⟨h1, h2⟩
    refine spec_bind (Array.update_spec s i u (by simpa using hi)) fun s1 e1 => ?_
    refine spec_mono (Array.update_spec s1 j v (by simpa using hj)) fun s2 e2 => ?_
    have g (n : ℕ) (h : n < s.val.length) : (vals s).getD n 0 = long s.val[n] := by
      rw [vals, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
    have l : s.val.length = 128 := by simp
    dsimp only at h1 h2
    rw [act]
    dsimp only
    rw [g i.val (by omega), g j.val (by omega), ← hx, ← hy, ← h1, ← h2, e2, e1, vals, vals, Array.set_val_eq, Array.set_val_eq,
      List.map_set, List.map_set]

theorem run_append (L a b) : run L (a ++ b) = run (run L a) b := List.foldl_append
theorem inner_spec (s : Many) (p k j e : Usize) (hp : 0 < p.val ∧ p.val ≤ 64) (he : e.val = j.val + k.val) (h : e.val + k.val ≤ 128) :
    sort_loop0_loop0_loop0_loop0 ⟨j, e⟩ s p k ⦃ r => vals r = run (vals s) (inner p.val k.val j.val k.val) ⦄ := by
  have := @usize_big
  unfold sort_loop0_loop0_loop0_loop0
  refine index_loop _ (fun i r => run (vals r) (inner p.val k.val i (e.val - i)) = run (vals s) (inner p.val k.val j.val k.val)) _ _ _ _
    (by omega) (by rw [he, Nat.add_sub_cancel_left]) ?_ ?_
  · intro i it it' r hi en hr
    simp only [sort_loop0_loop0_loop0_loop0.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    rw [show e.val - i.val = e.val - (i.val + 1) + 1 by omega, inner, List.range'_succ, List.filter_cons] at hr
    have q : b = f ↔ i.val / (2 * p.val) = (i.val + k.val) / (2 * p.val) := by
      rw [show b = f ↔ b.val = f.val from ⟨congrArg _, UScalar.eq_of_val_eq⟩, hb, hf, ha, hc, hd]
    split
    · rename_i c
      step as ⟨g, hg⟩
      step with order_spec r i g (by omega) (by omega) as ⟨r', hr'⟩
      refine ⟨_, rfl, ?_⟩
      rw [if_pos (decide_eq_true (q.1 c))] at hr
      rw [hr', hg]; exact hr
    · rename_i c
      rw [if_neg (by simpa using mt q.2 c)] at hr
      exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' r en hr
    simp only [sort_loop0_loop0_loop0_loop0.body, en, bind_tc_ok]
    exact ⟨_, rfl, by simpa [inner, run] using hr⟩

theorem level_end {p k j : ℕ} (h : 128 ≤ j + k) : ∀ n, level p k n j = []
  | 0 => rfl
  | _ + 1 => if_neg (by omega)
theorem level_spec (s : Many) (p k a b w : Usize) (e f : ℕ) (hf : f ≤ e) (he : e < 7) (hp : p.val = 2 ^ e) (hk : k.val = 2 ^ f)
    (ha : a.val = k.val % p.val) (hb : b.val = 128 - k.val) (hw : w.val = 2 * k.val) :
    sort_loop0_loop0_loop0 ⟨⟨a, b⟩, w⟩ s p k ⦃ r => vals r = run (vals s) (level p.val k.val 128 a.val) ⦄ := by
  have := @usize_big
  have k1 : 1 ≤ k.val ∧ k.val ≤ p.val ∧ p.val ≤ 64 := by
    rw [hp, hk]
    exact ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by norm_num) hf, (Nat.pow_le_pow_right (by norm_num) (by omega : e ≤ 6))⟩
  have dv : k.val ∣ 128 ∧ k.val ∣ a.val := by
    refine ⟨hk ▸ pow_dvd_pow 2 (by omega : f ≤ 7), ha ▸ (Nat.dvd_mod_iff ?_).2 dvd_rfl⟩
    rw [hp, hk]; exact pow_dvd_pow 2 hf
  have a1 : a.val ≤ k.val := ha ▸ Nat.mod_le _ _
  unfold sort_loop0_loop0_loop0
  refine Sq.step_loop _ (fun j r => k.val ∣ j ∧ ∃ n, 128 ≤ j + n ∧ run (vals r) (level p.val k.val n j) = run (vals s) (level p.val k.val 128 a.val))
    _ _ _ _ _ (by omega) (by omega) ⟨dv.2, 128, by omega, rfl⟩ ?_ ?_
  · rintro j it it' r hj en ⟨d, n, hn, hr⟩
    have room : j.val + k.val + k.val ≤ 128 := by
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.dvd_sub dv.1 dvd_rfl) d)
      omega
    simp only [sort_loop0_loop0_loop0.body, en, bind_tc_ok]
    step as ⟨i, hi⟩
    step with inner_spec r p k j i (by omega) hi (by omega) as ⟨r', hr'⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [level, if_pos (by omega), run_append, ← hr'] at hr
    refine ⟨_, rfl, ?_⟩
    rcases le_total (j.val + w.val) b.val with c | c
    · rw [min_eq_left c, hw]; exact ⟨d.add (Dvd.intro_left 2 rfl), n, by omega, hr⟩
    · rw [min_eq_right c]
      exact ⟨hb ▸ Nat.dvd_sub dv.1 dvd_rfl, 128, by omega, by rw [level_end (by omega)] at hr; rw [level_end (by omega)]; exact hr⟩
  · rintro it it' r en ⟨-, n, -, hr⟩
    simp only [sort_loop0_loop0_loop0.body, en, bind_tc_ok]
    rw [level_end (by omega)] at hr
    exact ⟨_, rfl, hr⟩

theorem levels_zero (p : ℕ) : ∀ n, levels p n 0 = []
  | 0 => rfl
  | _ + 1 => rfl
theorem levels_spec (s : Many) (n p : Usize) (e : ℕ) (he : e < 7) (hn : n.val = 128) (hp : p.val = 2 ^ e) :
    sort_loop0_loop0 s n p p ⦃ r => vals r = run (vals s) (levels p.val 8 p.val) ⦄ := by
  have := @usize_big
  have p1 : 0 < p.val ∧ p.val ≤ 64 := by rw [hp]; exact ⟨by positivity, Nat.pow_le_pow_right (by norm_num) (by omega : e ≤ 6)⟩
  unfold sort_loop0_loop0
  refine loop.spec_decr_nat (fun x => x.2.val) (fun x => (x.2.val = 0 ∨ ∃ f ≤ e, x.2.val = 2 ^ f) ∧ ∃ m, x.2.val < 2 ^ m ∧
    run (vals x.1) (levels p.val m x.2.val) = run (vals s) (levels p.val 8 p.val)) _ _ _ ?_ ⟨.inr ⟨e, le_rfl, hp⟩, 8, by dsimp only; omega, rfl⟩
  rintro ⟨r, k⟩ ⟨h1, m, hm, hr⟩
  dsimp only at h1 hm hr
  unfold sort_loop0_loop0.body
  dsimp only
  split
  · rename_i c
    have c : 1 ≤ k.val := by scalar_tac
    obtain ⟨f, hf, hk⟩ := h1.resolve_left (by omega)
    have kp : k.val ≤ p.val := by rw [hp, hk]; exact Nat.pow_le_pow_right (by norm_num) hf
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨w, hw⟩
    simp only [core.iter.traits.iterator.Iterator.step_by.trait_default, core.iter.traits.iterator.Iterator.step_by.default]
    rw [if_neg (by scalar_tac)]
    simp only [bind_tc_ok]
    step with level_spec r p k a b w e f hf he hp hk ha (by omega) hw as ⟨r', hr'⟩
    step as ⟨k', hk'⟩
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by rcases m with _ | m <;> simp at hm ⊢; omega⟩
    rw [levels, if_pos c, run_append, ← ha, ← hr', ← hk'] at hr
    refine ⟨?_, ⟨m, by rw [pow_succ] at hm; omega, hr⟩, by omega⟩
    rcases f with _ | f
    · left; omega
    · right; exact ⟨f, by omega, by rw [pow_succ] at hk; omega⟩
  · rename_i c
    have c : k.val = 0 := by scalar_tac
    rw [c, levels_zero] at hr
    exact (spec_ok _).2 hr

theorem sort_spec (s : Many) : sort s ⦃ r => Blocks 128 (vals r) ∧ (vals r).Perm (vals s) ⦄ := by
  have := @usize_big
  unfold sort sort_loop0
  simp only [lift, bind_tc_ok]
  generalize hn : Slice.len _ = n
  replace hn : n.val = 128 := by rw [← hn]; simp
  refine loop.spec_decr_nat (fun x => 128 - x.2.val) (fun x => ∃ e ≤ 7, x.2.val = 2 ^ e ∧ Blocks (2 ^ e) (vals x.1) ∧ (vals x.1).Perm (vals s))
    _ _ _ ?_ ⟨0, by omega, rfl, fun x _ h => by simp at h, .refl _⟩
  rintro ⟨r, p⟩ ⟨e, he, hp, h1, h2⟩
  dsimp only at hp h1 h2
  unfold sort_loop0.body
  dsimp only
  split
  · rename_i c
    have c : p.val < 128 := by scalar_tac
    have he : e < 7 := lt_of_le_of_ne he fun h => by subst h; omega
    step with levels_spec r n p e he hn hp as ⟨r', hr'⟩
    step as ⟨p', hp'⟩
    obtain ⟨g1, g2⟩ := stage e he _ (vals_length r) h1
    rw [hp] at hr'
    rw [← hr'] at g1 g2
    have : 0 < 2 ^ e := by positivity
    exact ⟨⟨e + 1, by omega, by rw [pow_succ]; omega, by rw [pow_succ']; exact g1, g2.trans h2⟩, by omega⟩
  · rename_i c
    have c : 128 ≤ p.val := by scalar_tac
    obtain rfl : e = 7 := by
      by_contra h
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show e ≤ 6 by omega)
      omega
    exact (spec_ok _).2 ⟨h1, h2⟩
theorem pairwise {L : List ℕ} (hL : L.length = 128) (h : Blocks 128 L) : L.Pairwise (· ≤ ·) := by
  rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
  intro i hi
  have := h i (by omega) (by omega)
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i < L.length by omega),
    Option.getD_some] using this
theorem long_eq : (fun x : Long => Nat.ofDigits (2 ^ 64) (nats x.val)) = long := funext fun x => by rw [Fd.digits_eq]; simp [long]
end Bt

theorem sorts : Sorts := fun s => by
  rw [Bt.long_eq]
  exact spec_mono (Bt.sort_spec s) fun r h => ⟨Bt.pairwise (Bt.vals_length r) h.1, h.2⟩

end Refine.Pingo
