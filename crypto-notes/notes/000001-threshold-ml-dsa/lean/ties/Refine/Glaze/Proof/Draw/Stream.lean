import Refine.Glaze.Proof.Base
/-! # Streams under a label, and the draws from them -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Fips204.Keccak (encodeString)
open Mldsa (cshakeHead)

/-- The sponge has taken the label l and the parts. -/
def Fed (x : mldsa.keccak.Xof) (l : String) (ps : List Bytes) : Prop :=
  Took x 136 24 0x04 (cshakeHead [] (label l) ++ strings ps) ∧ label l ≠ []
theorem fed_labelled (l : String) (S : Slice U8) (h : bytes S.val = label l) (h0 : label l ≠ []) (h1 : (label l).length < 2 ^ 10) :
    mldsa.keccak.Xof.labelled S ⦃ x => Fed x l [] ⦄ := by
  have hl : S.val.length = (label l).length := by rw [← h, bytes_length]
  refine spec_mono (Mldsa.labelled_spec S (fun e => h0 (by rw [← h, e]; rfl)) (by omega)) fun x hx => ⟨?_, h0⟩
  simpa [strings, h] using hx
theorem fed_string {x l ps} (h : Fed x l ps) (s : Slice U8) (hs : s.val.length < 2 ^ 61) :
    mldsa.keccak.Xof.absorb_string x s ⦃ y => Fed y l (ps ++ [bytes s.val]) ⦄ := by
  refine spec_mono (Mldsa.absorb_string_spec x s h.1 hs) fun y hy => ⟨?_, h.2⟩
  simpa [strings] using hy
theorem fed_array {x l ps} (h : Fed x l ps) {N : Usize} (a : Std.Array U8 N) (hN : N.val ≤ 64) :
    mldsa.keccak.Xof.absorb_string x a.to_slice ⦃ y => Fed y l (ps ++ [bytes a.val]) ⦄ := by
  have := fed_string h a.to_slice (by simp; omega)
  simpa using this
theorem fed_finish {x l ps} (h : Fed x l ps) : mldsa.keccak.Xof.finish x ⦃ s => Gives s (stream cshake l ps) 0 ⦄ := by
  refine spec_mono (Mldsa.finish_spec x h.1) fun s hs => ?_
  rwa [Mldsa.labelled_eq _ _ h.2] at hs
theorem fed_digest {x l ps} (h : Fed x l ps) : mldsa.keccak.Xof.digest64 x ⦃ r => bytes r.val = digest cshake l ps ⦄ := by
  refine spec_mono (Mldsa.digest64_spec x h.1) fun s hs => ?_
  rwa [Mldsa.labelled_eq _ _ h.2] at hs

theorem named (l : String) (h : l ∈ ["glaze/pool-group", "glaze/toss-out", "glaze/link", "glaze/cell-pad", "glaze/mask", "glaze/pool",
    "glaze/toss-commit", "glaze/check-toss-commit", "glaze/check-salt", "glaze/check-commit", "glaze/pad-commit", "glaze/commit",
    "glaze/score", "glaze/check-coefficients", "glaze/check-pad", "glaze/pick-view", "glaze/basis", "glaze/rate", "glaze/rate-picks",
    "glaze/steer-name", "glaze/deal-list", "glaze/entry"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
    exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩

private theorem absorb_inputs_spec {l} (x : Slice (Slice U8)) (hx : ∀ b ∈ x.val, b.length < 2 ^ 61) (n : ℕ) :
    ∀ (y) (i : Usize) (ps), i.val + n = x.val.length → Fed y l ps →
      draw.absorb_inputs y x i ⦃ z => Fed z l (ps ++ (parts x.val).drop i.val) ⦄ := by
  induction n with
  | zero =>
    intro y i ps hi h
    rw [draw.absorb_inputs]
    rw [if_neg (by scalar_tac), List.drop_eq_nil_of_le (by simp [parts]; omega)]
    simpa using h
  | succ n ih =>
    intro y i ps hi h
    have hlt : i.val < x.val.length := by omega
    rw [draw.absorb_inputs]
    rw [if_pos (by scalar_tac)]
    step as ⟨s, hs⟩
    step
    step with fed_string h s (by rw [hs]; exact hx _ (List.getElem_mem hlt)) as ⟨y1, h1⟩
    step as ⟨j, hj⟩
    refine spec_mono (ih y1 j _ (by omega) h1) fun z hz => ?_
    rw [List.drop_eq_getElem_cons (by simpa [parts] using hlt)]
    simpa [parts, hs, hj] using hz
theorem labelled_fed {s l} (h : Named s l) (x : Slice (Slice U8)) (hx : ∀ b ∈ x.val, b.length < 2 ^ 61) :
    draw.labelled s x ⦃ z => Fed z l (parts x.val) ⦄ := by
  unfold draw.labelled
  have e : core.str.Str.as_bytes s ⦃ r => bytes r.val = label l ⦄ := (spec_ok _).2 h.1
  step with e as ⟨t, ht⟩
  step with fed_labelled l t ht h.2.1 h.2.2 as ⟨y, hy⟩
  simpa using absorb_inputs_spec x hx x.val.length y 0#usize [] (by simp) hy
theorem draw_new_spec {s l} (h : Named s l) (x : Slice (Slice U8)) (hx : ∀ b ∈ x.val, b.length < 2 ^ 61) :
    draw.Draw.new s x ⦃ d => Gives d (stream cshake l (parts x.val)) 0 ⦄ := by
  unfold draw.Draw.new
  step with labelled_fed h x hx as ⟨y, hy⟩
  step with fed_finish hy as ⟨d, hd⟩
  exact hd
theorem digest_spec {s l} (h : Named s l) (x : Slice (Slice U8)) (hx : ∀ b ∈ x.val, b.length < 2 ^ 61) :
    session.digest s x ⦃ r => bytes r.val = digest cshake l (parts x.val) ⦄ := by
  unfold session.digest
  step with labelled_fed h x hx as ⟨y, hy⟩
  exact fed_digest hy

@[step] theorem fill_spec {f i} (d) (out : Slice U8) (h : Gives d f i) : draw.Draw.fill d out ⦃ d' y =>
    y.length = out.length ∧ bytes y.val = read f i out.length ∧ Gives d' f (i + out.length) ⦄ := by
  unfold draw.Draw.fill
  step with Mldsa.squeeze_spec d out h as ⟨t, y, h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩
/-- An array that takes back a slice of its length. -/
theorem back_val {N : Usize} (a : Std.Array U8 N) (s : Slice U8) (h : s.val.length = N.val) : (a.from_slice s).val = s.val := by
  simp only [Array.from_slice]
  rw [dif_pos h]
  simp
@[step] theorem key_spec {f i} (d) (h : Gives d f i) :
    draw.Draw.key d ⦃ k d' => bytes k.val = read f i 32 ∧ Gives d' f (i + 32) ⦄ := by
  unfold draw.Draw.key
  step as ⟨s, back, hs, hb⟩
  have l3 : s.val.length = 32 := by rw [hs]; simp
  step with Mldsa.squeeze_spec d s h as ⟨t, y, h1, h2, h3⟩
  rw [l3] at h1 h2 h3
  refine ⟨?_, h3⟩
  rw [hb, back_val _ _ h1, h2]
@[step] theorem u64_spec {f i} (d) (h : Gives d f i) :
    draw.Draw.u64 d ⦃ x d' => x.val = number (read f i 8) ∧ Gives d' f (i + 8) ⦄ := by
  unfold draw.Draw.u64
  step as ⟨s, back, hs, hb⟩
  have l3 : s.val.length = 8 := by rw [hs]; simp
  step with Mldsa.squeeze_spec d s h as ⟨t, y, h1, h2, h3⟩
  rw [l3] at h1 h2 h3
  simp only [lift, bind_tc_ok, spec_ok]
  refine ⟨?_, h3⟩
  rw [u64_from_le, hb, back_val _ _ h1, h2]

/-- The estimate of the quotient is short by at most one. -/
private theorem below_math (x n m : ℕ) (hn : 0 < n) (hx : x < 2 ^ 64) (hm : m = 2 ^ 64 / n) :
    x * m / 2 ^ 64 * n ≤ x ∧ x < x * m / 2 ^ 64 * n + 2 * n := by
  have h1 : m * n ≤ 2 ^ 64 := hm ▸ Nat.div_mul_le_self _ _
  have h2 : 2 ^ 64 < m * n + n := by rw [hm, Nat.mul_comm]; have := Nat.div_add_mod (2 ^ 64) n; have := Nat.mod_lt (2 ^ 64) hn; omega
  have h3 : x * m / 2 ^ 64 * 2 ^ 64 ≤ x * m := Nat.div_mul_le_self _ _
  have h4 : x * m < x * m / 2 ^ 64 * 2 ^ 64 + 2 ^ 64 := by
    have := Nat.div_add_mod (x * m) (2 ^ 64); have := Nat.mod_lt (x * m) (show 0 < 2 ^ 64 by norm_num); omega
  generalize x * m / 2 ^ 64 = t at *
  generalize 2 ^ 64 = B at *
  have hB : 0 < B := by omega
  constructor
  · refine Nat.le_of_mul_le_mul_right ?_ hB
    calc t * n * B = t * B * n := by ring
      _ ≤ x * m * n := Nat.mul_le_mul_right _ h3
      _ = x * (m * n) := by ring
      _ ≤ x * B := Nat.mul_le_mul_left _ h1
  · refine Nat.lt_of_mul_lt_mul_right (a := B) ?_
    calc x * B ≤ x * (m * n + n) := Nat.mul_le_mul_left _ h2.le
      _ = x * m * n + x * n := by ring
      _ < (t * B + B) * n + B * n := Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right h4 hn) (Nat.mul_lt_mul_of_pos_right hx hn)
      _ = (t * n + 2 * n) * B := by ring

private theorem firstKept_map {α β : Type} (w : ℕ) (keep : Bytes → Option α) (g : α → β) (f : Flow) (i : ℕ) :
    firstKept w (fun b => (keep b).map g) f i = (firstKept w keep f i).map fun p => (g p.1, p.2) := by
  unfold firstKept
  simp only [Option.isSome_map]
  split
  · simp
  · rfl

theorem below_runs {f i} (d) (n : U64) (h : Gives d f i) (h0 : 0 < n.val) (hn : n.val ≤ 2 ^ 63) :
    Runs (draw.Draw.below d n) (below n.val f i) fun r y => r.1.val = y.1 ∧ Gives r.2 f y.2 := by
  unfold draw.Draw.below
  refine Runs.step ?_; step as ⟨a, ha⟩
  refine Runs.step ?_; step as ⟨b, hb⟩
  have vb : b.val = n.val := by rw [hb]; simp
  have va : a.val = 2 ^ 64 := by rw [ha]; simp [Nat.shiftLeft_eq, U128.size, U128.numBits]
  refine Runs.step ?_; step as ⟨m, hm⟩
  rw [va, vb] at hm
  have lim : m.val * n.val = 2 ^ 64 - 2 ^ 64 % n.val := by
    have := Nat.div_add_mod (2 ^ 64) n.val; rw [hm, Nat.mul_comm]; omega
  have e : below n.val f i = (firstKept 8 (fun b => if number b < 2 ^ 64 - 2 ^ 64 % n.val then some (number b) else none) f i).map
      fun p => (p.1 % n.val, p.2) := by
    rw [← firstKept_map 8 _ (· % n.val)]; unfold below; congr 1; funext b; split <;> rfl
  rw [e]
  refine Runs.map (Q := fun r y => r.2.val = y.1 ∧ Gives r.1 f y.2) ?_ ?_
  · unfold draw.Draw.below_loop
    refine Runs.firstKept _ _ _ f (fun s j => Gives s f j) _ d i h fun s j hs => ?_
    unfold draw.Draw.below_loop.body
    step as ⟨x, s', hx, hs'⟩
    step as ⟨c, hc⟩
    step as ⟨c1, hc1⟩
    have vc : c.val = x.val := by rw [hc]; simp
    have vc1 : c1.val = n.val := by rw [hc1]; simp
    step as ⟨p, hp⟩
    step as ⟨t, ht⟩
    rw [vc1, lim] at hp
    rw [← hx]
    by_cases c2 : x.val < 2 ^ 64 - 2 ^ 64 % n.val
    · have : t = true := by rw [ht]; simp; omega
      rw [if_pos c2]; simp [this, hs']
    · have : t = false := by rw [ht]; simp; omega
      rw [if_neg c2]; simp [this, hs']
  · rintro ⟨s, x⟩ y - ⟨hx, hs⟩
    dsimp only at hx hs ⊢
    have bx : x.val < 2 ^ 64 := x.hBounds
    obtain ⟨m1, m2⟩ := below_math x.val n.val m.val h0 bx hm
    have bm : m.val ≤ 2 ^ 64 := hm ▸ Nat.div_le_self _ _
    step as ⟨c, hc⟩
    have vc : c.val = x.val := by rw [hc]; simp
    step as ⟨p, hp⟩
    have vp : p.val = x.val * m.val := by
      rw [hp, core.num.U128.wrapping_mul_val_eq, Scalar.size_eq, vc]
      exact Nat.mod_eq_of_lt (by show _ < 2 ^ 128; nlinarith)
    step as ⟨t, ht⟩
    rw [vp, Nat.shiftRight_eq_div_pow] at ht
    rw [← ht] at m1 m2
    have bt : t.val < 2 ^ 64 := by nlinarith
    step as ⟨t', ht'⟩
    have vt : t'.val = t.val := by rw [ht', UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt bt
    step as ⟨u, hu⟩
    have vu : u.val = t.val * n.val := by
      rw [hu, core.num.U64.wrapping_mul_val_eq, Scalar.size_eq, vt]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
    step as ⟨r, hr⟩
    have vr : r.val = x.val - t.val * n.val := by
      rw [hr, core.num.U64.wrapping_sub_val_eq, Scalar.size_eq, vu]; show (_ + (2 ^ 64 - _)) % 2 ^ 64 = _; omega
    have md : x.val % n.val = if r.val < n.val then r.val else r.val - n.val := by
      have : x.val = r.val + t.val * n.val := by omega
      rw [this, Nat.add_mul_mod_self_right]
      split
      · exact Nat.mod_eq_of_lt ‹_›
      · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨o1, o2⟩ := over_sub r n
    generalize core.num.U64.overflowing_sub r n = o at o1 o2
    obtain ⟨less, borrow⟩ := o
    dsimp only at o1 o2
    refine spec_bind (show lift (less, borrow) ⦃ z => z = (less, borrow) ⦄ by simp [lift]) ?_
    rintro _ rfl
    step as ⟨k, hk⟩
    step as ⟨k1, hk1⟩
    step as ⟨k2, hk2⟩
    step as ⟨k3, hk3⟩
    step as ⟨k4, hk4⟩
    refine ⟨?_, hs⟩
    have mk : Scalar.Mask k2 (borrow = true) := by
      refine Scalar.Mask.of_val ?_
      rw [hk2, hk1, hk]; cases borrow <;> rfl
    have v3 : k3.val = if borrow = true then n.val else 0 := by rw [hk3]; exact mk.and_right _
    rw [← hx, md, hk4, core.num.U64.wrapping_add_val_eq, Scalar.size_eq, v3, o1, o2]
    show (_ + _) % 2 ^ 64 = _
    by_cases c : r.val < n.val <;> simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> omega

end Refine.Glaze
