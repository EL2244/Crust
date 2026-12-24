import Refine.SeedEngine.Proof.WideRoots.Math
import Refine.SeedEngine.Proof.Prime.Words
import Refine.SeedEngine.Proof.Roots.Digits
/-! # The calls bits and trits modulo P -/
noncomputable section
namespace Refine.SeedEngine.Proof.WideRoots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine
open Roots (vget sget vmut set_same set_other nats_get mem_nats upto_succ bne_val eq_val Picked Widens picks_spec branch_ok branch_err)

theorem odd_spec : roots.wide.ODD ⦃ r => r.val = 1382768805 ⦄ := by
  unfold roots.wide.ODD
  have := wideP_eq
  step with primeP_spec as ⟨p, hp⟩
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr, hi, hp, this]; rfl
theorem half_spec : roots.wide.HALF ⦃ r => IsP r (Ring.inverse 2) ⦄ := by
  unfold roots.wide.HALF
  have := wideP_eq
  step with primeP_spec as ⟨p, hp⟩
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [inverse_two]
  exact isP_of_val (n := 181242272808961) (by omega) (by omega)
theorem powP {x} (a e : U64) (ha : IsP a x) {n : ℕ} (he : e.val = n) (hn : n < 2 ^ 49) : prime.power a e ⦃ r => IsP r (x ^ n) ⦄ :=
  ha.2 ▸ he ▸ powerP_spec a e ha.1 (he ▸ hn)
theorem isP_ne {a b : U64} {x y : Fp} (ha : IsP a x) (hb : IsP b y) : (a != b) = true ↔ x ≠ y := by
  rw [bne_val, ha.val, hb.val, Ne, (ZMod.val_injective _).eq_iff]

theorem inverse_root_spec (x : U64) (hx : x.val < wideP) : roots.wide.inverse_root x ⦃ r => match r with
    | none => ¬ IsSquare (resP x)
    | some v => IsSquare (resP x) ∧ IsP v (Ring.inverse (rootP (resP x))) ⦄ := by
  have hp := wideP_eq
  have ix := isP_self hx
  generalize resP x = y at ix
  unfold roots.wide.inverse_root roots.wide.inverse_root_loop
  step with odd_spec as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  refine spec_bind (powP x i1 ix (n := 691384402) (by omega) (by norm_num)) fun w hw => spec_bind odd_spec fun i2 h2 => ?_
  have seven : IsP prime.TWIST 7 := isP_of_val (n := 7) (by simp [prime.TWIST]) (by omega)
  refine spec_bind (powP _ i2 seven h2 (by norm_num)) fun c hc => ?_
  refine spec_bind (signed_loop _ 17 (fun k (s : U64 × U64) => ∃ u v, IsP s.1 u ∧ IsP s.2 v ∧ v ^ 2 ^ (17 - k) = -1 ∧ (y = 0 → u = 0) ∧
      (y ≠ 0 → IsSquare y → (y * (u * u)) ^ 2 ^ (17 - k) = 1))
    (fun s => ∃ u, IsP s u ∧ (y = 0 → u = 0) ∧ (y ≠ 0 → IsSquare y → y * (u * u) = 1)) _ _ _ rfl rfl
    ⟨_, _, hw, hc, twist_half, fun z => by rw [z, zero_pow (by norm_num)], square_start⟩ ?_ ?_) ?_
  · rintro k j it it' ⟨w, c⟩ hj hk nx ⟨u, v, p1, p2, p3, p4, p5⟩
    simp only [roots.wide.inverse_root_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (mulP w w p1 p1) fun a1 q1 => spec_bind (mulP x a1 ix q1) fun a2 q2 => ?_
    step as ⟨s, hs⟩
    step as ⟨t, ht⟩
    have lt : 2 ^ (16 - k) ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos (by omega)
    have ht : t.val = 2 ^ (16 - k) := by
      rw [ht, show s.val.toNat = 16 - k by omega, Nat.shiftLeft_eq, one_mul,
        Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)]
    refine spec_bind (powP a2 t q2 ht (by omega)) fun a3 q3 => ?_
    rw [show 17 - k = 16 - k + 1 by omega] at p3 p5
    refine spec_bind (Pₘ := fun r => ∃ u', IsP r u' ∧ (y = 0 → u' = 0) ∧ (y ≠ 0 → IsSquare y → (y * (u' * u')) ^ 2 ^ (16 - k) = 1)) ?_ ?_
    · split
      · rename_i g
        rw [isP_ne q3 isP_one] at g
        exact spec_mono (mulP w c p1 p2) fun r hr => ⟨_, hr, fun z => by rw [p4 z, zero_mul], fun a b => square_step (p5 a b) p3 g⟩
      · rename_i g
        rw [isP_ne q3 isP_one, not_not] at g
        exact (spec_ok _).2 ⟨_, p1, p4, fun _ _ => g⟩
    · rintro w' ⟨u', r1, r2, r3⟩
      refine spec_bind (mulP c c p2 p2) fun c' hc' => (spec_ok _).2 ⟨_, rfl, u', _, r1, hc', ?_, r2, by rwa [show 17 - (k + 1) = 16 - k by omega]⟩
      rw [show 17 - (k + 1) = 16 - k by omega, ← sq, ← pow_mul, ← pow_succ', p3]
  · rintro it it' ⟨w, c⟩ nx ⟨u, v, p1, -, -, p4, p5⟩
    simp only [roots.wide.inverse_root_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, u, p1, p4, by simpa using p5⟩
  rintro w ⟨u, p1, p4, p5⟩
  refine spec_bind (mulP x w ix p1) fun root q1 => spec_bind (mulP root root q1 q1) fun a q2 => ?_
  split
  · rename_i g
    rw [isP_ne q2 ix] at g
    refine (spec_ok _).2 fun s => g ?_
    by_cases z : y = 0
    · rw [z, zero_mul, zero_mul]
    · linear_combination y * p5 z s
  rename_i g
  rw [isP_ne q2 ix, not_not] at g
  have key := inverse_root g p4
  step with primeP_spec as ⟨p, ep⟩
  step as ⟨h, eh⟩
  split
  · rename_i big
    have big : h.val < root.val := big
    rw [if_pos (by rw [← q1.val]; omega)] at key
    have := p1.1
    step with primeP_spec as ⟨p', ep'⟩
    step as ⟨v, ev⟩
    have u0 : w.val ≠ 0 := fun z => by
      have : u = 0 := by rw [← p1.2, resP, z, Nat.cast_zero]
      rw [q1.val, this, mul_zero, ZMod.val_zero] at big; omega
    refine ⟨⟨_, g.symm⟩, by omega, ?_⟩
    rw [key, resP, ev, ep', Nat.cast_sub this.le, ZMod.natCast_self, zero_sub, ← p1.2, resP]
  · rename_i big
    have big : ¬ h.val < root.val := big
    rw [if_neg (by rw [← q1.val]; omega)] at key
    exact (spec_ok _).2 ⟨⟨_, g.symm⟩, key ▸ p1⟩

/-- A loop that sets a flag where the test p holds, and writes place i of a vector at turn i where it may. -/
theorem flag_loop (body : Span × alloc.vec.Vec U64 × Bool → Result (ControlFlow (Span × alloc.vec.Vec U64 × Bool) (alloc.vec.Vec U64 × Bool)))
    (P : ℕ → U64 → Prop) (bad : ℕ → Prop) (b : Usize) (s : alloc.vec.Vec U64) (f : Bool) (hb : s.val.length = b.val)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec U64) g, i.val < b.val → nextOf it = ok (some i, it') → x.val.length = b.val →
      body (it, x, g) ⦃ r => ∃ v g', (¬ bad i.val → P i.val v) ∧ (g' = f ↔ g = f ∧ ¬ bad i.val) ∧
        (r = cont (it', x.set i v, g') ∨ bad i.val ∧ r = cont (it', x, g')) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, s, f) ⦃ r => r.1.val.length = b.val ∧ (r.2 = f ↔ ¬ ∃ j < b.val, bad j) ∧ ∀ j < b.val, ¬ bad j → P j r.1.val[j]! ⦄ := by
  refine index_loop body (fun k x => x.1.val.length = b.val ∧ (x.2 = f ↔ ¬ ∃ j < k, bad j) ∧ ∀ j < k, ¬ bad j → P j x.1.val[j]!) _ _ b _
    (by simp) ⟨hb, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, g⟩ hi e ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2
    refine spec_mono (hs i it it' x g hi e h0) ?_
    rintro _ ⟨v, g', hv, hg, rfl | ⟨c, rfl⟩⟩
    · refine ⟨_, rfl, by simpa using h0, by rw [hg, h1, upto_succ, not_or], fun j hj n => ?_⟩
      rw [alloc.vec.Vec.set_val_eq]
      by_cases c : i.val = j
      · subst c; rw [set_same (by omega)]; exact hv n
      · rw [set_other _ c]; exact h2 j (by omega) n
    · refine ⟨_, rfl, h0, by rw [hg, h1, upto_succ, not_or], fun j hj n => h2 j ?_ n⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | rfl
      exacts [l, absurd c n]
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ r => ⟨x, r, h⟩

/-- A loop that appends the point of the place that serves digit i, at turn i. -/
theorem points_loop (body : Span × zeroize.Zeroizing (alloc.vec.Vec U64) →
      Result (ControlFlow (Span × zeroize.Zeroizing (alloc.vec.Vec U64)) (zeroize.Zeroizing (alloc.vec.Vec U64))))
    (point : ℕ → Fp) (p : List Usize) (n : Usize) (s : zeroize.Zeroizing (alloc.vec.Vec U64)) (hn : p.length = n.val) (h0 : s.val.val = [])
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → x.val.val.length = i.val →
      body (it, x) ⦃ r => ∃ x' v, IsP v (point (p[i.val]!).val) ∧ x'.val.val = x.val.val ++ [v] ∧ r = cont (it', x') ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => HoldP r ((nats p).map point) ⦄ := by
  refine index_loop body (fun k x => HoldP x ((nats (p.take k)).map point)) _ _ _ _ (by simp) (by simp [HoldP, h0, nats]) ?_ ?_
  · intro i it it' x hi e h
    have len : x.val.val.length = i.val := by
      have := congrArg List.length h
      simp only [nats_length, List.length_map, List.length_take] at this
      omega
    refine spec_mono (hs i it it' x hi e len) ?_
    rintro _ ⟨x', v, hv, ex, rfl⟩
    have hi' : i.val < p.length := by omega
    refine ⟨_, rfl, ?_⟩
    rw [getElem!_pos p _ hi'] at hv
    rw [HoldP] at h ⊢
    rw [ex, List.take_succ_eq_append_getElem hi', nats_append, nats_append, h, List.map_append, List.map_append]
    simp [nats, hv.val]
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ r => ⟨x, r, by rwa [← hn, List.take_length] at h⟩

theorem widens : Widens (core.convert.IntoFrom (core.convert.FromSame U64)) id := fun _ => ⟨rfl, rfl⟩
theorem red_of {l : List U64} (h : ¬ ∃ y ∈ nats l, wideP ≤ y) : RedP l := fun _ hx => not_le.1 fun c => h ⟨_, List.mem_map_of_mem hx, c⟩

section
variable {good : Fp → Prop} {point : ℕ → Fp} {l : List ℕ} {n : ℕ}
open Classical in
theorem refused {e : Abort} (h : if ∃ y ∈ l, wideP ≤ y then e = .Malformed else e = .Test ∧ (List.range n).mapM (pick l n) = none) :
    Matches HoldP (.Err e) (digitPointsP good point l n) := by
  unfold digitPointsP
  split at h
  · rw [if_pos ‹_›]; exact h
  · rw [if_neg ‹_›, h.2]
    split
    exacts [h.1, h.1]
theorem failed (h : ¬ ∃ y ∈ l, wideP ≤ y) (h' : ∃ y ∈ l, ¬ good (y : ℕ)) : Matches HoldP (.Err .Test) (digitPointsP good point l n) := by
  rw [digitPointsP, if_neg h, if_pos h']; rfl
theorem passed {p : List Usize} {r} (h : ¬ ∃ y ∈ l, wideP ≤ y) (h' : ¬ ∃ y ∈ l, ¬ good (y : ℕ)) (hp : Picked l n n p false)
    (hr : HoldP r ((nats p).map point)) : Matches HoldP (.Ok r) (digitPointsP good point l n) := by
  rw [digitPointsP, if_neg h, if_neg h', hp.2.1]; exact hr
end

theorem bits_spec (a o : Slice U64) (n : Usize) (hl : o.val.length < 2 ^ 30) (hn : n.val ≤ o.val.length)
    (ha : a.val.length = o.val.length) (ra : RedP a.val) :
    roots.wide.bits a o n ⦃ r => Matches HoldP r (bitsP (nats a.val) (nats o.val) n.val) ⦄ := by
  have := @usize_big
  unfold roots.wide.bits bitsP
  have m1 : a.len = o.len := (eq_val ..).2 (by simpa using ha)
  have m2 : n ≤ o.len := by scalar_tac
  simp only [massert, m1, m2, if_true, bind_tc_ok]
  refine spec_bind primeP_spec fun p ep => spec_bind (picks_spec widens _ o n _ hl hn) fun r hr => ?_
  rw [ep] at hr
  cases r with
  | Err e => simp only [branch_err, Roots.residual, bind_tc_ok, spec_ok]; exact refused hr
  | Ok p =>
    obtain ⟨h, hp⟩ := hr
    have ro := red_of h
    simp only [branch_ok, bind_tc_ok]
    step as ⟨z, hz⟩
    unfold roots.wide.bits_loop0
    refine spec_bind (flag_loop _ (fun j v => IsP v (Ring.inverse (rootP (resP o.val[j]!)))) (fun j => ¬ IsSquare (resP o.val[j]!)) _ _ _
      (by simp [hz]) ?_ ?_) ?_
    · intro i it it' x g hi e hx
      have hi' : i.val < o.val.length := by simpa using hi
      simp only [roots.wide.bits_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, sget o i hi']
      refine spec_bind (inverse_root_spec _ (redP_get ro _)) fun r hr => ?_
      cases r with
      | none => exact (spec_ok _).2 ⟨0#u64, false, fun c => absurd hr c, by simp only [Bool.false_eq_true, false_iff]; exact fun c => c.2 hr, .inr ⟨hr, rfl⟩⟩
      | some v =>
        simp only [vmut x i (by omega), bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
        exact ⟨v, g, fun _ => hr.2, ⟨fun c => ⟨c, not_not.2 hr.1⟩, And.left⟩, .inl rfl⟩
    · rintro it it' ⟨x, g⟩ e
      simp only [roots.wide.bits_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    rintro ⟨v, good⟩ ⟨l1, hg, hv⟩
    simp only [Slice.len_val, Slice.length] at l1 hg hv
    have hg : good = true ↔ ¬ ∃ y ∈ nats o.val, ¬ IsSquare ((y : ℕ) : Fp) := by rw [mem_nats]; exact hg
    simp only [Std.uncurry_apply_pair]
    split
    · have good := hg.1 ‹_›
      simp only [zeroize.Zeroizing.new, bind_tc_ok]
      refine spec_bind (points_loop _ (fun p => bitPointP (nats a.val)[p]! (nats o.val)[p]!) p.val n _ hp.1 rfl ?_ ?_)
        fun r hr => (spec_ok ..).2 (passed h good hp hr)
      · intro i it it' x hi e hx
        have l : (p.val[i.val]!).val < o.val.length := by simpa using hp.get hi
        have la : (p.val[i.val]!).val < a.val.length := by omega
        simp only [roots.wide.bits_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, vget p i (hp.1 ▸ hi), sget a _ la, vget v _ (l1 ▸ l),
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
        have t := hv _ l fun c => good ((mem_nats _ _).2 ⟨_, l, c⟩)
        refine spec_bind (mulP _ _ (isP_self (redP_get ra _)) t) fun s hs => spec_bind (addP _ _ hs isP_one) fun t ht => ?_
        refine spec_bind half_spec fun c hc => spec_bind (mulP _ _ ht hc) fun u hu => spec_bind (alloc.vec.Vec.push_spec _ u (by omega)) fun w hw => ?_
        refine (spec_ok ..).2 ⟨⟨w⟩, u, ?_, hw, rfl⟩
        rw [nats_get l, nats_get la]; exact hu
      · intro it it' x e
        simp only [roots.wide.bits_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    · exact (spec_ok ..).2 (failed h (not_not.1 (mt hg.2 ‹_›)))

theorem trits_spec (a b o : Slice U64) (n : Usize) (hl : o.val.length < 2 ^ 30) (hn : n.val ≤ o.val.length)
    (ha : a.val.length = o.val.length) (ra : RedP a.val) (hb : b.val.length = o.val.length) (rb : RedP b.val) :
    roots.wide.trits a b o n ⦃ r => Matches HoldP r (tritsP (nats a.val) (nats b.val) (nats o.val) n.val) ⦄ := by
  have := @usize_big
  have hq := wideP_eq
  have third : roots.wide.THIRD.val = 80552121248427 := by simp [roots.wide.THIRD]
  unfold roots.wide.trits tritsP
  have m1 : a.len = o.len := (eq_val ..).2 (by simpa using ha)
  have m2 : b.len = o.len := (eq_val ..).2 (by simpa using hb)
  have m3 : n ≤ o.len := by scalar_tac
  simp only [massert, m1, m2, m3, if_true, bind_tc_ok]
  refine spec_bind primeP_spec fun p ep => spec_bind (picks_spec widens _ o n _ hl hn) fun r hr => ?_
  rw [ep] at hr
  cases r with
  | Err e => simp only [branch_err, Roots.residual, bind_tc_ok, spec_ok]; exact refused hr
  | Ok p =>
    obtain ⟨h, hp⟩ := hr
    have ro := red_of h
    simp only [branch_ok, bind_tc_ok]
    step as ⟨z, hz⟩
    unfold roots.wide.trits_loop0
    refine spec_bind (flag_loop _ (fun j v => IsP v (resP o.val[j]! ^ 281932424369493)) (fun j => ¬ ∃ c, resP o.val[j]! = c ^ 3) _ _ _
      (by simp [hz]) ?_ ?_) ?_
    · intro i it it' x g hi e hx
      have hi' : i.val < o.val.length := by simpa using hi
      have iy := isP_self (redP_get ro i.val)
      simp only [roots.wide.trits_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, sget o i hi', vmut x i (by omega)]
      step with primeP_spec as ⟨p1, e1⟩
      step as ⟨p2, e2⟩
      step as ⟨p3, e3⟩
      refine spec_bind (powP _ p3 iy (n := 281932424369493) (by omega) (by norm_num)) fun t ht => ?_
      have zero : IsP 0#u64 0 := isP_of_val (n := 0) rfl wideP_pos
      split
      · rename_i c
        rw [isP_ne iy zero] at c
        have back : (x.set i t).val[i.val]! = t := by rw [alloc.vec.Vec.set_val_eq, set_same (by omega)]
        simp only [Roots.vget' (x.set i t) i (by simp; omega), back, bind_tc_ok, bind_assoc_eq]
        refine spec_bind (powP t 3#u64 ht (n := 3) rfl (by norm_num)) fun u hu => spec_bind (mulP _ _ hu iy) fun w hw => ?_
        simp only [Std.uncurry_apply_pair, spec_ok]
        refine ⟨t, _, fun _ => ht, ?_, .inl rfl⟩
        rw [Bool.or_eq_false_iff, ← Bool.not_eq_true (w != 1#u64), isP_ne hw isP_one, not_not, not_not, cube_test c]
      · rename_i c
        rw [isP_ne iy zero, not_not] at c
        simp only [bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
        exact ⟨t, _, fun _ => ht, by rw [Bool.or_false]; exact ⟨fun d => ⟨d, not_not.2 ⟨0, by rw [c]; norm_num⟩⟩, And.left⟩, .inl rfl⟩
    · rintro it it' ⟨x, g⟩ e
      simp only [roots.wide.trits_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    rintro ⟨v, wrong⟩ ⟨l1, hg, hv⟩
    simp only [Slice.len_val, Slice.length] at l1 hg hv
    have hg : wrong = false ↔ ¬ ∃ y ∈ nats o.val, ¬ ∃ c, ((y : ℕ) : Fp) = c ^ 3 := by rw [mem_nats]; exact hg
    simp only [Std.uncurry_apply_pair]
    split
    · rename_i c
      exact (spec_ok ..).2 (failed h (not_not.1 fun d => by rw [hg.2 d] at c; cases c))
    · have good := hg.1 (Bool.eq_false_iff.2 ‹_›)
      simp only [zeroize.Zeroizing.new, bind_tc_ok]
      have gap : roots.wide.GAP.val = 16231567131392 := by simp [roots.wide.GAP]
      refine spec_bind (inverseP_spec _ (by omega)) fun s hs => ?_
      have hs : IsP s (Ring.inverse 16231567131392) := by rwa [resP, gap] at hs
      refine spec_bind (points_loop _ (fun p => tritPointP (nats a.val)[p]! (nats b.val)[p]! (nats o.val)[p]!) p.val n _ hp.1 rfl ?_ ?_)
        fun r hr => (spec_ok ..).2 (passed h good hp hr)
      · intro i it it' x hi e hx
        have l : (p.val[i.val]!).val < o.val.length := by simpa using hp.get hi
        have la : (p.val[i.val]!).val < a.val.length := by omega
        have lb : (p.val[i.val]!).val < b.val.length := by omega
        simp only [roots.wide.trits_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, vget p i (hp.1 ▸ hi), sget a _ la, sget b _ lb,
          vget v _ (l1 ▸ l), zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
        have t := hv _ l fun c => good ((mem_nats _ _).2 ⟨_, l, c⟩)
        refine spec_bind (mulP _ _ (isP_self (redP_get rb _)) t) fun c hc => spec_bind (subP _ _ (isP_self (redP_get ra _)) hc) fun g hg => ?_
        refine spec_bind (mulP _ _ t hs) fun d hd => spec_bind (mulP _ _ hg hd) fun u hu => ?_
        refine spec_bind (alloc.vec.Vec.push_spec _ u (by omega)) fun w hw => (spec_ok ..).2 ⟨⟨w⟩, u, ?_, hw, rfl⟩
        rw [nats_get l, nats_get la, nats_get lb, trit_eq]; exact hu
      · intro it it' x e
        simp only [roots.wide.trits_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

end WideRoots
theorem wideRoots_holds : WideRoots := fun a b o n hl hn ha ra => ⟨WideRoots.bits_spec a o n hl hn ha ra, WideRoots.trits_spec a b o n hl hn ha ra⟩
theorem bitsAndTritsP_holds : BitsAndTritsP := fun _ h => ⟨WideRoots.bit_value h, WideRoots.trit_value h, WideRoots.trit_once h⟩

end Refine.SeedEngine.Proof
