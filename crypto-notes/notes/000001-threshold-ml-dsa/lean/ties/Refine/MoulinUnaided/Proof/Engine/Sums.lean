import Refine.MoulinUnaided.Proof.Engine.Chains
/-! # The loops of sums, and the small Gaussian -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii word)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.sample hiding weights
open _root_.Moulin.Sampler (weights)
open moulin_core.gauss.scan

/-- Sum l of lane j. -/
def laneSum {L : Usize} (s : Array (Array U64 4#usize) L) (l j : ℕ) : ℕ := ((s.val[l]!).val[j]!).val
theorem laneSum_zero {L : Usize} {l j : ℕ} (hl : l < L.val) (hj : j < 4) : laneSum (Array.repeat L (Array.repeat 4#usize 0#u64)) l j = 0 := by
  rw [laneSum, getElem!_pos (Array.repeat L _).val l (by simpa)]
  simp only [Array.repeat_val, List.getElem_replicate]
  interval_cases j <;> rfl
section Loops
variable {L : Usize} {pieces : alloc.vec.Vec (Array U64 L)} {k : Usize} {drawn : Array U64 4#usize} {D pc : ℕ → ℕ} {old : ℕ → ℕ → ℕ}
  (hk : k.val < pieces.val.length) (hD : ∀ j < 4, (drawn.val[j]!).val % 512 = D j)
  (hp : ∀ l < L.val, ((pieces.val[k.val]!).val[l]!).val = pc l ∧ pc l < 2 ^ 32) (small : ∀ l < L.val, ∀ j < 4, old l j < 2 ^ 63)
include hk hD hp small
theorem lane_loop {l : Usize} (hl : l.val < L.val) {s : Array (Array U64 4#usize) L}
    (hs : ∀ l' < L.val, ∀ j < 4, laneSum s l' j = old l' j + if l' < l.val then D j * pc l' else 0) :
    sums_loop0_loop0_loop0_loop0 ⟨0#usize, 4#usize⟩ pieces s k drawn l ⦃ s =>
      ∀ l' < L.val, ∀ j < 4, laneSum s l' j = old l' j + if l' < l.val + 1 then D j * pc l' else 0 ⦄ := by
  unfold sums_loop0_loop0_loop0_loop0
  refine index_loop _ (fun i (s : Array (Array U64 4#usize) L) => ∀ l' < L.val, ∀ j < 4,
    laneSum s l' j = old l' j + if l' < l.val ∨ l' = l.val ∧ j < i then D j * pc l' else 0) _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
  · rintro j it it' s hj e hs
    have hj : j.val < 4 := hj
    simp only [sums_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.index_slice_index]
    refine spec_bind (array_get s hl) ?_; rintro _ rfl
    refine spec_bind (array_get _ hj) ?_; rintro _ rfl
    refine spec_bind (array_get _ hj) ?_; rintro _ rfl
    refine spec_bind (get_usize _ hk) ?_; rintro _ rfl
    refine spec_bind (array_get _ hl) ?_; rintro _ rfl
    step as ⟨a, back, ha, hb⟩
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, fun l' h1 j' h2 => ?_⟩
    have now := hs l hl j hj
    rw [if_neg (by omega), Nat.add_zero] at now
    have d : D j < 512 := hD j hj ▸ Nat.mod_lt _ (by decide)
    have m : D j * pc l ≤ 512 * 2 ^ 32 := Nat.mul_le_mul d.le (hp l hl).2.le
    have := small l hl j hj
    have ls : s.val.length = L.val := s.property
    have la : a.val.length = 4 := a.property
    rw [← getElem!_pos s.val l.val (by omega)] at ha
    have new : laneSum (back a') l' j' = if l' = l.val ∧ j' = j.val then old l j + D j * pc l else laneSum s l' j' := by
      simp only [laneSum, hb, Array.set_val_eq, ha']
      by_cases c : l' = l.val
      · subst c
        rw [getElem!_pos (s.val.set _ _) _ (by simp; omega), List.getElem_set_self, Array.set_val_eq,
          getElem!_pos (a.val.set _ _) _ (by simp; omega), List.getElem_set]
        by_cases c : j.val = j'
        · subst c
          rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
            Scalar.and_low (k := 9) rfl, Scalar.and_low (k := 32) rfl, (hp l hl).1, Nat.mod_eq_of_lt (hp l hl).2, show (drawn.val[j.val]!).val % 2 ^ 9 = _ from hD j hj,
            show ((s.val[l.val]!).val[j.val]!).val = _ from now, UScalar.size_UScalarTyU64, U64.size_eq]
          omega
        · rw [if_neg c, if_neg (fun e => c e.2.symm), ← getElem!_pos a.val j' (by omega), ha]
      · rw [if_neg (fun e => c e.1), getElem!_pos (s.val.set _ _) _ (by simp; omega), List.getElem_set_ne (Ne.symm c),
          getElem!_pos s.val l' (by omega)]
    rw [new]
    split_ifs with c1 c2 c2
    · rw [c1.1, c1.2]
    · omega
    · rw [hs l' h1 j' h2, if_pos (by omega)]
    · rw [hs l' h1 j' h2, if_neg (by omega)]
  · rintro it it' s e hs
    simp only [sums_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, fun l' h1 j h2 => (hs l' h1 j h2).trans (congrArg _ (if_congr (by simp; omega) rfl rfl))⟩
theorem piece_loop {s : Array (Array U64 4#usize) L} (hs : ∀ l < L.val, ∀ j < 4, laneSum s l j = old l j) :
    sums_loop0_loop0_loop0 ⟨0#usize, L⟩ pieces s k drawn ⦃ s => ∀ l < L.val, ∀ j < 4, laneSum s l j = old l j + D j * pc l ⦄ := by
  unfold sums_loop0_loop0_loop0
  refine index_loop _ (fun i (s : Array (Array U64 4#usize) L) => ∀ l' < L.val, ∀ j < 4,
    laneSum s l' j = old l' j + if l' < i then D j * pc l' else 0) _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
  · rintro l it it' s hl e hs
    simp only [sums_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact spec_bind (lane_loop hk hD hp small hl hs) fun s' hs' => spec.ret ⟨_, rfl, hs'⟩
  · rintro it it' s e hs
    simp only [sums_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, fun l h1 j h2 => by rw [hs l h1 j h2, if_pos h1]⟩
end Loops
/-- The sums of four values go to their places. -/
theorem write_loop {L first : Usize} (hL : L.val ≤ 5) {s : Array (Array U64 4#usize) L} {G : ℕ → ℕ → ℕ} {m : ℕ} (hm : m < 2 ^ 19)
    (hf : first.val < m) (hs : ∀ l < L.val, ∀ j < 4, laneSum s l j = G l (4 * first.val + j)) {out : alloc.vec.Vec U64}
    (ho : Written (fun x (w : U64) => w.val = G (x % L.val) (x / L.val)) (fun _ => True) (L.val * (m * 4)) (L.val * (4 * first.val)) out.val) :
    sums_loop0_loop1 ⟨0#usize, 4#usize⟩ out first s ⦃ out =>
      Written (fun x (w : U64) => w.val = G (x % L.val) (x / L.val)) (fun _ => True) (L.val * (m * 4)) (L.val * (4 * (first.val + 1))) out.val ⦄ := by
  unfold sums_loop0_loop1
  refine index_loop _ (fun j (out : alloc.vec.Vec U64) => Written (fun x (w : U64) => w.val = G (x % L.val) (x / L.val)) (fun _ => True)
    (L.val * (m * 4)) (L.val * (4 * first.val + j)) out.val) _ _ _ _ (by simp) ho ?_ ?_
  · rintro j it it' out hj e ho
    have hj : j.val < 4 := hj
    simp only [sums_loop0_loop1.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun (out : alloc.vec.Vec U64) => Written (fun x (w : U64) => w.val = G (x % L.val) (x / L.val)) (fun _ => True)
      (L.val * (m * 4)) (L.val * (4 * first.val + j.val) + L.val) out.val) ?_ fun out' ho' => spec.ret ⟨_, rfl, ho'⟩
    unfold sums_loop0_loop1_loop0
    have room : L.val * (4 * first.val + j.val) + L.val ≤ L.val * (m * 4) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have most : L.val * (m * 4) ≤ 5 * (m * 4) := Nat.mul_le_mul_right _ hL
    refine index_loop _ (fun l (out : alloc.vec.Vec U64) => Written (fun x (w : U64) => w.val = G (x % L.val) (x / L.val)) (fun _ => True)
      (L.val * (m * 4)) (L.val * (4 * first.val + j.val) + l) out.val) _ _ _ _ (by simp) ho ?_ ?_
    · rintro l it it' out hl e ho
      simp only [sums_loop0_loop1_loop0.body, e, bind_tc_ok, deref_mut_eq, Std.uncurry_apply_pair]
      refine spec_bind (array_get s hl) ?_; rintro _ rfl
      refine spec_bind (array_get _ hj) ?_; rintro _ rfl
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      have : L.val * i2.val < 2 ^ 31 := by rw [h2, h1]; omega
      step as ⟨i3, h3⟩
      rw [h2, h1] at h3
      step as ⟨i4, h4⟩
      refine spec_bind (put_usize out (by rw [ho.1]; omega)) ?_
      rintro ⟨_, back⟩ hb
      refine spec.ret ⟨_, rfl, ?_⟩
      rw [hb, h4, h3]
      refine ho.set ?_
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl]
      exact hs l hl j hj
    · rintro it it' out e ho
      simp only [sums_loop0_loop1_loop0.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, ho⟩
  · rintro it it' out e ho
    simp only [sums_loop0_loop1.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, ho⟩

theorem tableDraw_eq : tableDraw = gauss := rfl
section Scans
variable [X : Ext]
/-- The two scans of moulin-core give, lane by lane, the draws of the tables plus 256. -/
theorem scan_wide : ∃ At : Scan → (ℕ → Stream) → ℕ → Prop, (∀ f, Scan.new f ⦃ s => At s f.lanes 0 ⦄) ∧
    ∀ s f t, At s f t → Scan.next s ⦃ r => At r.2 f (t + 1) ∧
      ∀ j < 4, ((r.1.val[j]!).val % 512 : ℤ) = gauss 13.2 155 (f j) t + 256 ⦄ := tableDraw_eq ▸ core_scan_wide
theorem scan_small : ∃ At : SmallScan → (ℕ → Stream) → ℕ → Prop, (∀ f, SmallScan.new f ⦃ s => At s f.lanes 0 ⦄) ∧
    ∀ s f t, At s f t → SmallScan.next s ⦃ r => At r.2 f (t + 1) ∧
      ∀ j < 4, ((r.1.val[j]!).val : ℤ) = gauss 4.2 48 (f j) t + 256 ⦄ := tableDraw_eq ▸ core_scan_small
end Scans
theorem unbias {x : U64} {g : ℤ} (h : (x.val : ℤ) = g + 256) (le : |g| ≤ (48 : ℕ)) :
    (UScalar.hcast .I64 (core.num.U64.wrapping_sub x BIAS)).val = g := by
  rw [signed_hcast, signed_def, core.num.U64.wrapping_sub_val_eq, show BIAS.val = 256 by unfold BIAS; rfl,
    UScalar.size_UScalarTyU64, U64.size_eq]
  have := abs_le.1 le
  split_ifs <;> omega

variable [X : Ext] {H : Calls} (hH : Serves H) {d : Draws} {v : Str} {s : String} (hv : bytes v.val = ascii s)
  (k n : Usize) (hk : k.val < 2 ^ 14) (hn : n.val < 2 ^ 20)
include hv hk hn
theorem sums_spec (hH : H = Wire.calls) {c w last} (hc : ChainIs c w last) {L : Usize} (hL : 0 < L.val ∧ L.val ≤ 5)
    (fit : ∀ t < (weights w last).length, weight w last t < 2 ^ (32 * L.val)) :
    sums L d v k c n ⦃ r => ∃ A : ℕ → ℕ → ℕ, L.val * n.val ≤ r.val.length ∧ (∀ l i, A l i < 2 ^ 47) ∧
      (∀ i < n.val, ∀ l < L.val, (r.val[L.val * i + l]!).val = A l i) ∧ ∀ i,
      chain H (bytes d.val) w last s k i = ∑ l ∈ range L.val, 2 ^ (32 * l) * (A l i : ℤ) - 256 * (weights w last).sum ⦄ := by
  obtain ⟨At, new, next⟩ := scan_wide
  unfold sums
  refine spec_bind (four_lanes hH hv hk) fun four hf => spec_bind (new four) fun scan hs => ?_
  refine spec_bind (pieces_spec hc hL.2 fit) fun pieces ⟨lp, hp⟩ => ?_
  generalize four.lanes = f at *
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  step as ⟨i2, h2⟩
  have most : L.val * i2.val ≤ 5 * i2.val := Nat.mul_le_mul_right _ hL.2
  step as ⟨i3, h3⟩
  step as ⟨out, ho⟩
  simp only [secret_new, bind_tc_ok]
  step as ⟨i', hi'⟩
  step as ⟨e, he⟩
  have he : e.val = m.val := by omega
  have len := weights_length w last
  have few : (weights w last).length ≤ 52 := by have := hc.2.2.2.1; split_ifs at len <;> omega
  rw [h3, h2] at ho
  unfold sums_loop0
  refine index_loop _ (fun first (x : Scan × alloc.vec.Vec U64) => At x.1 f ((weights w last).length * first) ∧
    Written (fun x (u : U64) => u.val = acc w last f (x % L.val) (x / L.val)) (fun _ => True) (L.val * (m.val * 4)) (L.val * (4 * first)) x.2.val)
    _ _ _ _ (by simp) ⟨hs, Written.start ho trivial⟩ ?_ ?_
  · rintro first it it' ⟨scan, out⟩ hf e ⟨hs, ho⟩
    simp only [sums_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun x => At x.1 f ((weights w last).length * (first.val + 1)) ∧
      ∀ l < L.val, ∀ j < 4, laneSum x.2 l j = partial' w last f first j l (weights w last).length) ?_ ?_
    · unfold sums_loop0_loop0
      refine index_loop _ (fun t (x : Scan × Array (Array U64 4#usize) L) => At x.1 f ((weights w last).length * first.val + t) ∧
        ∀ l < L.val, ∀ j < 4, laneSum x.2 l j = partial' w last f first j l t) _ _ _ _ (by simp)
        ⟨hs, fun l hl j hj => laneSum_zero hl hj⟩ ?_ ?_
      · rintro t it it' ⟨scan, a⟩ ht e ⟨hs, ha⟩
        have ht : t.val < pieces.val.length := by simpa using ht
        simp only [sums_loop0_loop0.body, e, bind_tc_ok]
        refine spec_bind (next _ _ _ hs) ?_
        rintro ⟨drawn, scan'⟩ ⟨hs', hd⟩
        refine spec_bind (piece_loop (D := fun j => biased f j ((weights w last).length * first.val + t.val))
          (pc := piece32 (weight w last t)) ht (fun j hj => ?_) (fun l hl => ⟨hp t (lp ▸ ht) l hl, Nat.mod_lt _ (by decide)⟩)
          (fun l _ j _ => by have := partial_le w last f first j l t; omega) ha) fun a' ha' =>
          spec.ret ⟨_, rfl, hs', fun l hl j hj => by rw [ha' l hl j hj, partial', partial', sum_range_succ]⟩
        exact Int.natCast_inj.1 ((Int.natCast_mod _ 512).trans ((hd j hj).trans (biased_eq ..).1.symm))
      · rintro it it' ⟨scan, a⟩ e h
        simp only [sums_loop0_loop0.body, e, bind_tc_ok]
        exact spec.ret ⟨_, rfl, by simpa [lp, Nat.mul_succ] using h⟩
    rintro ⟨scan', a⟩ ⟨hs', ha⟩
    refine spec_bind (write_loop hL.2 (G := acc w last f) (by omega) (he ▸ hf) (fun l hl j hj => ?_) ho) fun out' ho' =>
      spec.ret ⟨_, rfl, hs', ho'⟩
    rw [ha l hl j hj, acc, show (4 * first.val + j) / 4 = first.val by omega, show (4 * first.val + j) % 4 = j by omega]
  · rintro it it' ⟨scan, out⟩ e ⟨-, ho⟩
    simp only [sums_loop0.body, e, bind_tc_ok]
    rw [he, Nat.mul_comm 4] at ho
    have up {i} (hi : i ≤ n.val) : L.val * i ≤ L.val * (m.val * 4) := Nat.mul_le_mul_left _ (by omega)
    refine spec.ret ⟨_, rfl, acc w last f, ho.1 ▸ up le_rfl, acc_lt hc.2.2.2.1 f, fun i hi l hl => ?_, chain_eq fit hf⟩
    have := up (i := i + 1) hi
    rw [ho.all _ (by rw [Nat.mul_succ] at this; omega), Nat.mul_add_mod, Nat.mod_eq_of_lt hl, Nat.mul_add_div hL.1, Nat.div_eq_of_lt hl]
    rfl
include hH in
theorem small_spec (h4 : 4 ∣ n.val) : engine.sample.small d v k n ⦃ r => Ints r.val n (Engine.small H (bytes d.val) s k) ⦄ := by
  obtain ⟨At, new, next⟩ := scan_small
  unfold engine.sample.small small_loop0
  refine spec_bind (Usize.div_spec _ (by simp)) fun a ha => spec_bind (Usize.mul_spec (by scalar_tac)) fun b hb => ?_
  rw [massert, if_pos (show b = n by scalar_tac), bind_tc_ok]
  refine spec_bind (four_lanes (show H = Wire.calls from hH) hv hk) fun four hf => spec_bind (new four) fun scan hs => ?_
  generalize four.lanes = f at *
  step as ⟨out, ho⟩
  simp only [secret_new, bind_tc_ok]
  step as ⟨e, he⟩
  let P (x : ℕ) (u : I64) := u.val = Engine.small H (bytes d.val) s k x
  refine index_loop _ (fun first (x : SmallScan × alloc.vec.Vec I64) => At x.1 f first ∧ Written P (fun _ => True) n.val (4 * first) x.2.val)
    _ _ _ _ (by simp) ⟨hs, Written.start ho trivial⟩ ?_ ?_
  · rintro first it it' ⟨scan, out⟩ hf' e ⟨hs, ho⟩
    simp only [small_loop0.body, e, bind_tc_ok]
    refine spec_bind (next _ _ _ hs) ?_
    rintro ⟨drawn, scan'⟩ ⟨hs', hd⟩
    refine spec_bind (Pₘ := fun (out : alloc.vec.Vec I64) => Written P (fun _ => True) n.val (4 * first.val + 4) out.val) ?_
      fun out' ho' => spec.ret ⟨_, rfl, hs', ho'⟩
    unfold small_loop0_loop0
    refine index_loop _ (fun j (out : alloc.vec.Vec I64) => Written P (fun _ => True) n.val (4 * first.val + j) out.val) _ _ _ _
      (by simp) ho ?_ ?_
    · rintro j it it' out hj e ho
      have hj : j.val < 4 := hj
      simp only [small_loop0_loop0.body, e, bind_tc_ok, deref_mut_eq, Std.uncurry_apply_pair, Std.lift]
      refine spec_bind (array_get _ hj) ?_; rintro _ rfl
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      refine spec_bind (put_usize out (by rw [ho.1]; omega)) ?_
      rintro ⟨_, back⟩ hb
      refine spec.ret ⟨_, rfl, ?_⟩
      rw [hb, h3, h2]
      refine ho.set ?_
      refine (unbias (hd j hj) (gauss_le ..)).trans ?_
      rw [Engine.small, show (4 * first.val + j.val) / 4 = first.val by omega, show (4 * first.val + j.val) % 4 = j.val by omega,
        hf j hj]
    · rintro it it' out e ho
      simp only [small_loop0_loop0.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, ho⟩
  · rintro it it' ⟨scan, out⟩ e ⟨-, ho⟩
    simp only [small_loop0.body, e, bind_tc_ok]
    rw [he, Nat.mul_div_cancel' h4] at ho
    exact spec.ret ⟨_, rfl, ho.1, ho.all⟩
end Refine.MoulinUnaided.Engine
