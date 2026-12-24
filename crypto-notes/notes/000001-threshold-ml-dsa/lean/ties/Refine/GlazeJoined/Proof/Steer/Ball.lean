import Refine.GlazeJoined.Proof.Steer.Base
/-! # The challenge, laid out -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

open Fips204 (ballAfter ballStep)
open Mldsa.Sample (after_succ after_weight read_get repeat_get)
/-- The places of the nonzero coefficients below n. -/
def support (c : ℕ → ℤ) (n : ℕ) : List ℕ := (List.range n).filter fun p => c p ≠ 0
/-- The power e with X^e = c_p X^p. -/
def power (c : ℕ → ℤ) (p : ℕ) : ℕ := if c p < 0 then p + 256 else p
structure BallIs (b : steer.Ball) (c : ℕ → ℤ) : Prop where
  small : ∀ p, |c p| ≤ 1
  laid : ∀ j < 768, (b.c.val[j]!).val = -lay c j
  count : b.count.val = (support c 256).length ∧ b.count.val ≤ 60
  powers : ∀ n < b.count.val, (b.powers.val[n]!).val = power c (support c 256)[n]!
theorem support_succ (c : ℕ → ℤ) (n : ℕ) : support c (n + 1) = support c n ++ if c n ≠ 0 then [n] else [] := by
  rw [support, List.range_succ, List.filter_append, support]; congr 1; by_cases h : c n = 0 <;> simp [h]
theorem support_length (c : ℕ → ℤ) (h : ∀ p, |c p| ≤ 1) (n : ℕ) : (support c n).length = ∑ k ∈ range n, (c k).natAbs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := abs_le.1 (h n)
    rw [support_succ, List.length_append, ih, sum_range_succ]
    split <;> simp <;> omega
theorem support_lt {c : ℕ → ℤ} {n p : ℕ} (h : p ∈ support c n) : p < n ∧ c p ≠ 0 := by simpa [support] using h
/-- A sum over the support, by its places. -/
theorem support_sum (c : ℕ → ℤ) (g : ℕ → ℤ) (n : ℕ) :
    ∑ m ∈ range (support c n).length, g (support c n)[m]! = ∑ p ∈ range n, if c p ≠ 0 then g p else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih, support_succ]
    split
    · rw [List.length_append, List.length_singleton, sum_range_succ, Glaze.Steer.Tab.snoc_get, if_pos rfl]
      exact congrArg (· + g n) (sum_congr rfl fun m hm => by rw [Glaze.Steer.Tab.snoc_get, if_neg (mem_range.1 hm).ne])
    · simp

theorem after_done (tau : ℕ) (f : ℕ → Fin 256) {t : ℕ} (h8 : 8 ≤ t) (h : (ballAfter tau f t).2 = 256) (m : ℕ) : ballAfter tau f (t + m) = ballAfter tau f t := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, after_succ _ _ (by omega), ih, ballStep, if_neg (by omega)]
theorem turns_spec (tau : Usize) (ht : tau.val ≤ 60) (f : ℕ → Fin 256) (s : mldsa.keccak.Stream) (hs : Gives s f 136) (bs : Std.Array U8 256#usize)
    (hb : ∀ k < 136, (bs.val[k]!).val = (f k).val) : steer.ball_loop0 tau s bs (Array.repeat 768#usize 0#i8) 0#usize 8#usize ⦃ a =>
      ∀ k < 256, (a.val[k]!).val = (ballAfter tau.val f 256).1 k ⦄ := by
  have hR : steer.RATE = 136#usize := by unfold steer.RATE; rfl
  unfold steer.ball_loop0
  refine loop.spec_decr_nat (fun x => 256 - x.2.2.2.2.val) (fun x => 8 ≤ x.2.2.2.2.val ∧ x.2.2.2.2.val ≤ 256 ∧
    (ballAfter tau.val f x.2.2.2.2.val).2 = 256 - tau.val + x.2.2.2.1.val ∧ x.2.2.2.1.val ≤ tau.val ∧
    (∀ k < 256, (x.2.2.1.val[k]!).val = (ballAfter tau.val f x.2.2.2.2.val).1 k) ∧
    (∀ k < 256, k < 136 ∨ 136 < x.2.2.2.2.val → (x.2.1.val[k]!).val = (f k).val) ∧ (x.2.2.2.2.val ≤ 136 → Gives x.1 f 136)) _ _ _ ?_
    ⟨le_rfl, show 8 ≤ 256 by decide, by simp [ballAfter], by simp, fun k hk => by rw [repeat_get (n := 768#usize) _ (by simp; omega)]; simp [ballAfter],
      fun k _ h => hb k (h.resolve_right (show ¬ 136 < 8 by decide)), fun _ => hs⟩
  rintro ⟨s, bs, a, n, t⟩ ⟨h8, h256, he, hn, hv, hb, hs⟩
  dsimp only at h8 h256 he hn hv hb hs ⊢
  simp only [steer.ball_loop0.body, hR, lift]
  split
  · rename_i c1
    have c1' : n.val < tau.val := by scalar_tac
    split
    · rename_i c2
      have c2' : t.val < 256 := by scalar_tac
      refine spec_bind (?_ : WP.spec _ fun y : mldsa.keccak.Stream × Std.Array U8 256#usize =>
        (∀ k < 256, k < 136 ∨ 136 < t.val + 1 → (y.2.val[k]!).val = (f k).val) ∧ (t.val + 1 ≤ 136 → Gives y.1 f 136)) fun ⟨s1, b1⟩ ⟨hb1, hs1⟩ => ?_
      · split
        · rename_i c
          have c : t.val = 136 := by rw [c]; rfl
          have lb : bs.val.length = 256 := bs.property
          step as ⟨x, back, ex, lx, eb⟩
          have lx : x.val.length = 120 := by simp at lx; omega
          step with Mldsa.squeeze_spec s x (hs c.le) as ⟨s2, y, ly, ey, _⟩
          refine ⟨fun k hk _ => ?_, by omega⟩
          rw [eb, lx] at *
          by_cases d : k < 136
          · rw [← hb k hk (.inl d), List.getElem!_setSlice!_prefix _ _ _ _ (by simpa using d)]
          · have := read_get ey (k := k - 136) (by omega)
            rw [show 136 + (k - 136) = k by omega] at this
            rw [← this, List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega)]
        · rename_i c
          have c : t.val ≠ 136 := fun d => c (by scalar_tac)
          exact (spec_ok _).2 ⟨fun k hk h => hb k hk (by omega), fun h => hs (by omega)⟩
      dsimp only at hb1 hs1
      step with read_spec b1 t c2' as ⟨y, hy⟩
      have hyf : y.val = (f t.val).val := by rw [hy, hb1 _ c2' (by omega)]
      have hjv : (UScalar.cast .Usize y).val = (f t.val).val := by rw [← hyf]; scalar_tac
      generalize UScalar.cast .Usize y = j at hjv
      have st := after_succ tau.val f h8
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      refine spec_bind (?_ : WP.spec _ fun y : Std.Array I8 768#usize × Usize => (ballAfter tau.val f (t.val + 1)).2 = 256 - tau.val + y.2.val ∧
        y.2.val ≤ tau.val ∧ ∀ k < 256, (y.1.val[k]!).val = (ballAfter tau.val f (t.val + 1)).1 k) fun ⟨a1, n1⟩ g => ?_
      · split
        · rename_i c3
          have c3' : j.val ≤ i2.val := by scalar_tac
          step with read_spec a j (by omega : j.val < 768) as ⟨i3, h3⟩
          step as ⟨i4, h4⟩
          step as ⟨i5, h5⟩
          step as ⟨a2, hc1⟩
          step as ⟨i6, h6⟩
          step with read_spec b1 i6 (by omega : i6.val < 256) as ⟨i7, h7⟩
          step as ⟨i8, h8'⟩
          step as ⟨i9, h9⟩
          have h7' : i7.val = (f (n.val / 8)).val := by rw [h7, hb1 _ (by omega) (by omega), h6]
          have e10 : (i9 &&& 1#u8).val = if (f (n.val / 8)).val.testBit (n.val % 8) then 1 else 0 := by
            rw [Scalar.and_low (k := 1) rfl, h9, h7', h8', Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
            split <;> simp_all <;> omega
          have e11 : (UScalar.hcast .I8 (i9 &&& 1#u8)).val = if (f (n.val / 8)).val.testBit (n.val % 8) then 1 else 0 := by
            rw [UScalar.hcast_val_eq, e10]; split <;> rfl
          generalize UScalar.hcast .I8 (i9 &&& 1#u8) = i11 at e11
          have : 0 ≤ i11.val ∧ i11.val ≤ 1 := by rw [e11]; split <;> omega
          step as ⟨i12, h12⟩
          step as ⟨i13, h13⟩
          step as ⟨a3, ha⟩
          step as ⟨n1, hn1⟩
          rw [st, ballStep, if_pos ⟨by omega, by omega⟩]
          refine ⟨by dsimp only; omega, by omega, fun k hk => ?_⟩
          rw [ha, set_get _ _ _ _ (by omega : j.val < 768), hc1, set_get _ _ _ _ (by omega : i5.val < 768)]
          dsimp only
          have e1 : (k = (f t.val).val) ↔ k = j.val := by omega
          have e2 : (k = 256 - tau.val + n.val) ↔ k = i5.val := by omega
          rw [he, Nat.add_sub_cancel_left]
          simp only [Function.update_apply, e1, e2]
          by_cases d1 : k = j.val
          · rw [if_pos d1, if_pos d1, h13, h12, e11]; split <;> rfl
          · rw [if_neg d1, if_neg d1]
            by_cases d2 : k = i5.val
            · rw [if_pos d2, if_pos d2, h3, hv _ (by omega), hjv]
            · rw [if_neg d2, if_neg d2]; exact hv k hk
        · rename_i c3
          have c3' : i2.val < j.val := by scalar_tac
          exact (spec_ok _).2 (by rw [st, ballStep, if_neg (by omega)]; exact ⟨he, hn, hv⟩)
      step as ⟨t1, e1⟩
      dsimp only at g
      rw [e1]
      exact ⟨by omega, by omega, g.1, g.2.1, g.2.2, hb1, hs1, by omega⟩
    · rename_i c2
      have c2' : t.val = 256 := by scalar_tac
      rw [c2'] at hv
      exact (spec_ok _).2 hv
  · rename_i c1
    have c1' : n.val = tau.val := by scalar_tac
    have := after_done tau.val f h8 (by omega) (256 - t.val)
    rw [show t.val + (256 - t.val) = 256 by omega] at this
    rw [← this] at hv
    exact (spec_ok _).2 hv

theorem unit_words (x : I8) (h : |x.val| ≤ 1) : (IScalar.hcast .U16 x &&& 256#u16).val = (if x.val < 0 then 256 else 0) ∧
    (IScalar.hcast .Usize (x &&& 1#i8)).val = if x.val ≠ 0 then 1 else 0 := by
  have e (y : I8) (g : x.val = y.val) : x = y := IScalar.eq_of_val_eq g
  have := abs_le.1 h
  have one : (IScalar.hcast .Usize (1#i8)).val = 1 := by
    rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> simp [*]
  have zero : (IScalar.hcast .Usize (0#i8)).val = 0 := by rw [IScalar.hcast_val_eq]; simp
  obtain g | g | g : x.val = -1 ∨ x.val = 0 ∨ x.val = 1 := by omega
  · obtain rfl := e (-1)#i8 (g.trans (by decide)); exact ⟨by decide, one⟩
  · obtain rfl := e 0#i8 g; exact ⟨by decide, zero⟩
  · obtain rfl := e 1#i8 g; exact ⟨by decide, one⟩

theorem ball_spec (ct : Slice U8) (tau : Usize) (ht : tau.val ≤ 60) :
    steer.ball ct tau ⦃ b => BallIs b fun p => (ballLoop real used tau.val (bytes ct.val)).1[p]! ⦄ := by
  have hR : steer.RATE = 136#usize := by unfold steer.RATE; rfl
  set c : ℕ → ℤ := fun p => (ballLoop real used tau.val (bytes ct.val)).1[p]! with hc
  have ec (k) (hk : k < 256) : c k = (ballAfter tau.val (real.H (bytes ct.val)) 256).1 k := by
    simp only [c]
    have := (Mldsa.ballLoop_after (X := real) (b := used) (rho := bytes ct.val) (by omega : tau.val ≤ 64)).2 ⟨k, hk⟩
    rw [Fin.getElem_fin, show used.ball = 256 from rfl] at this
    rw [getElem!_pos _ k hk, this]
  obtain ⟨w1, w2⟩ := after_weight tau.val (real.H (bytes ct.val)) 256
  have small (p) : |c p| ≤ 1 := by
    by_cases hp : p < 256
    · rw [ec p hp, Int.abs_eq_natAbs]; exact_mod_cast w1 p
    · simp only [c]; rw [getElem!_neg _ p hp]; decide
  have few : (support c 256).length ≤ 60 := by
    have le (m) : (ballAfter tau.val (real.H (bytes ct.val)) (8 + m)).2 ≤ 256 := by
      induction m with
      | zero => simp [ballAfter]
      | succ m ih => rw [← Nat.add_assoc, after_succ _ _ (by omega), ballStep]; split <;> omega
    have := le 248
    rw [support_length c small, sum_congr rfl fun k hk => by rw [ec k (mem_range.1 hk)]]
    change (ballAfter _ _ 256).2 ≤ _ at this
    omega
  unfold steer.ball
  simp only [hR]
  step as ⟨x, hx⟩
  step as ⟨x1, hx1⟩
  step as ⟨s, hs⟩
  rw [List.nil_append, Mldsa.shake256_eq] at hs
  step as ⟨s0, back, e0, l0, eb⟩
  have l0 : s0.val.length = 136 := by simpa using l0
  step as ⟨s1, y, ly, ey, hs1⟩
  rw [l0] at ly ey hs1
  step with turns_spec tau ht _ s1 hs1 (back y) (fun k hk => by
    rw [eb, List.getElem!_setSlice!_middle _ _ _ _ ⟨Nat.zero_le _, by omega, by rw [(Array.repeat 256#usize 0#u8).property]; show k < 256; omega⟩, Nat.sub_zero, read_get ey hk, Nat.zero_add]) as ⟨a, ha⟩
  have ha (k) (hk : k < 256) : (a.val[k]!).val = c k := (ha k hk).trans (ec k hk).symm
  unfold steer.ball_loop1
  refine spec_bind (index_loop _ (fun p (s : Std.Array U16 64#usize × Usize) => s.2.val = (support c p).length ∧
      ∀ n < s.2.val, (s.1.val[n]!).val = power c (support c p)[n]!)
    (fun s => s.2.val = (support c 256).length ∧ ∀ n < s.2.val, (s.1.val[n]!).val = power c (support c 256)[n]!) _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_)
    fun ⟨pw, cnt⟩ ⟨g1, g2⟩ => ?_
  · rintro p it it' ⟨pw, cnt⟩ hp e ⟨a1, a2⟩
    have hp : p.val < 256 := hp
    dsimp only at a1 a2
    have sub : (support c p.val).length ≤ 60 := (((List.range_sublist.2 hp.le).filter _).length_le).trans few
    simp only [steer.ball_loop1.body, e, bind_tc_ok, lift]
    step with read_spec a p (by omega : p.val < 768) as ⟨i2, e2⟩
    have g2 : i2.val = c p.val := by rw [e2, ha _ hp]
    obtain ⟨u1, u2⟩ := unit_words i2 (g2 ▸ small _)
    step as ⟨i5, e5⟩
    step as ⟨a3, e6⟩
    step with read_spec a p (by omega : p.val < 768) as ⟨i7, e7⟩
    rw [← e2] at e7
    subst e7
    have : (IScalar.hcast .Usize (i7 &&& 1#i8)).val ≤ 1 := by rw [u2]; split <;> omega
    have := usize_big
    step as ⟨i10, e10⟩
    refine ⟨_, rfl, by dsimp only; rw [e10, u2, a1, support_succ, List.length_append, g2]; split <;> rfl, fun n hn => ?_⟩
    dsimp only at hn ⊢
    rw [e6, set_get _ _ _ _ (by omega : i5.val < 64), support_succ]
    by_cases d : n = cnt.val
    · have nz : c p.val ≠ 0 := fun z => by rw [u2, g2, if_neg (not_not.2 z)] at e10; omega
      have cp : (UScalar.cast .U16 p).val = p.val := by rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
      rw [if_pos (by omega), if_pos nz, Glaze.Steer.Tab.snoc_get, if_pos (d.trans a1), power, ← g2,
        Scalar.or_high (k := 8) (v := if i7.val < 0 then 1 else 0) (cp ▸ hp) (by rw [u1]; split <;> rfl), cp]
      split <;> rfl
    · rw [if_neg (by omega), a2 n (by omega), getElem!_pos (_ ++ _) n (by simp; omega), List.getElem_append_left (by omega), getElem!_pos]
  · rintro it it' ⟨pw, cnt⟩ e a
    simp only [steer.ball_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a⟩
  unfold steer.ball_loop2
  refine spec_bind (index_loop _ (fun p (y : Std.Array I8 768#usize) => ∀ j < 768, j < 256 ∨ j % 256 < p → (y.val[j]!).val = -lay c j)
    (fun y => ∀ j < 768, (y.val[j]!).val = -lay c j) _ _ _ (by simp) (fun j _ h => ?_) ?_ ?_) fun y hy => (spec_ok _).2 ⟨small, hy, ⟨g1, g1 ▸ few⟩, g2⟩
  · have h : j < 256 := h.resolve_right (Nat.not_lt_zero _)
    rw [ha j h, lay, if_pos h, neg_neg]
  · intro p it it' y hp e h
    have hp : p.val < 256 := hp
    have low : (y.val[p.val]!).val = c p.val := by rw [h _ (by omega) (.inl hp), lay, if_pos hp, neg_neg]
    have sm := abs_le.1 (small p.val)
    simp only [steer.ball_loop2.body, e, bind_tc_ok, lift]
    step with read_spec y p (by omega : p.val < 768) as ⟨i, ei⟩
    step as ⟨i2, e2⟩
    step as ⟨a1, e1⟩
    step with read_spec a1 p (by omega : p.val < 768) as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨a2, e5⟩
    refine ⟨_, rfl, fun j hj hj' => ?_⟩
    rw [e1, set_get _ _ _ _ (by omega : i2.val < 768), if_neg (by omega)] at e3
    rw [e5, set_get _ _ _ _ (by omega : i4.val < 768), e1, set_get _ _ _ _ (by omega : i2.val < 768), lay_mod _ _ hj]
    by_cases d4 : j = i4.val
    · rw [if_pos d4, e3, low, if_neg (by omega), neg_neg, show j % 256 = p.val by omega]
    · rw [if_neg d4]
      by_cases d2 : j = i2.val
      · rw [if_pos d2, if_pos (by omega), core.num.I8.wrapping_sub_val_eq, ei, low, show j % 256 = p.val by omega, show (0#i8 : I8).val = 0 from rfl, zero_sub]
        exact Int.bmod_eq_of_le (by simp [IScalar.size, IScalarTy.numBits]; omega) (by simp [IScalar.size, IScalarTy.numBits]; omega)
      · rw [if_neg d2, h j hj (by omega), lay_mod _ _ hj]
  · intro it it' y e h
    simp only [steer.ball_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => h j hj (.inr (Nat.mod_lt _ (by decide)))⟩

end Refine.GlazeJoined.Steers
