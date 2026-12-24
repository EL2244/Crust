import Refine.RimeWider.Proof.Test.Entry
import Refine.RimeWider.Proof.Test.Matched
import Refine.RimeWider.Proof.Test.Own
import Refine.RimeWider.Proof.Test.Short
import Common.Ladder.Proof.Ring
/-! # The key check and the local test -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

namespace Check
theorem small_of_size {B : ℕ} {x : Pair} (h1 : size x.1 ≤ B) (h2 : size x.2 ≤ B) : Small B x := fun p => by
  unfold coef
  split_ifs
  · rw [Int.abs_eq_natAbs]; exact_mod_cast size_le_iff.1 h1 _
  · rw [Int.abs_eq_natAbs]; exact_mod_cast size_le_iff.1 h2 _
  · simp
theorem Small.mono {A B : ℤ} {x : Pair} (h : Small A x) (e : A ≤ B) : Small B x := fun p => (h p).trans e
theorem Small.parts {B : ℤ} {x : Pair} (h : Small B x) : (∀ j, |x.1 j| ≤ B) ∧ ∀ j, |x.2 j| ≤ B := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have := h j.val; rwa [coef, dif_pos j.isLt] at this
  · have := h (1280 + j.val)
    have e : 1280 + j.val - 1280 < 6 * 256 := by have := j.isLt; omega
    rwa [coef, dif_neg (by omega), dif_pos e, show (⟨1280 + j.val - 1280, e⟩ : Fin (6 * 256)) = j from Fin.ext (by simp)] at this
/-- The two forms of a row's test, in the code and in the specification. -/
theorem test_cases {x : params.Row} {ρ : Row} (h : IsRow x ρ) :
    (∃ b d m tab, x.test = .Matched b d m tab ∧ ρ.test = .matched b.val d.val m.val (nats tab.val)) ∨
    ∃ z nom tilt off nb, ∃ l : ℕ, x.test = .Own z nom tilt off nb ∧ tilt.val = l ∧ ρ.test = .own z.val nom.val l off.val nb.val := by
  have k := h.test
  cases e : x.test <;> cases e' : ρ.test <;> simp only [e, e'] at k
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := k; exact .inl ⟨_, _, _, _, rfl, rfl⟩
  · obtain ⟨rfl, rfl, k, rfl, rfl⟩ := k; exact .inr ⟨_, _, _, _, _, _, rfl, k, rfl⟩
theorem room_pos {b d D V : ℕ} {s : ℤ} (hb : 1 ≤ b) (hD : 1 ≤ D) (h : d ^ 2 * s ≤ 32 * b ^ 2 * (V - AllLive.V₀) * D ^ 2) :
    d ^ 2 * s < b ^ 2 * D ^ 2 * (32 * V) := by
  have : (0 : ℤ) < 32 * b ^ 2 * AllLive.V₀ * D ^ 2 := by unfold AllLive.V₀; positivity
  linarith
end Check
open Check

theorem short : Short := Proof.short
theorem passes_spec [rime_wider.Ext] {x : params.Row} {ρ : Row} (h : IsRow x ρ) (r : alloc.vec.Vec Long) {y : Pair} (hr : IsVec r.val y)
    (hy : Small (2 ^ 60) y) : keycheck.passes x r ⦃ b => b = true ↔ KeyCheck ρ y ⦄ := by
  unfold keycheck.passes
  rcases test_cases h with ⟨b, d, m, tab, e, e'⟩ | ⟨z, nom, tilt, off, nb, l, e, hl, e'⟩ <;> simp only [e]
  · exact key_matched_spec h e' b d rfl rfl r hr hy
  · obtain ⟨h1, h2, -, h4, h5, h6, -⟩ := own_row h.listed e'
    exact spec_mono (own_key_check_spec nb nom tilt off l hl h1 h2 h4 h5 h6 r hr) fun o ho => by simp only [KeyCheck, e', ho]
theorem pad_spec (g : Slice I32) (hl : g.val.length = 4) (h : ∀ d < 4, |(g.val[d]!).val| < 2 ^ 20) : accept.pad g ⦃ v =>
    v.val = (g.val[0]!).val + 2 ^ 14 * (g.val[1]!).val + 2 ^ 28 * (g.val[2]!).val + 2 ^ 42 * (g.val[3]!).val ⦄ :=
  spec_mono (pad_sum g hl h) fun v hv => by rw [hv]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
theorem test_spec [rime_wider.Ext] {φ : Fns} (x : party.Signer) {g : Group} (hg : IsGroup φ x.g g) (y : alloc.vec.Vec SignedPoly)
    (c : Poly) (rest : alloc.vec.Vec Long) (pad : I64) (coin : Slice U8) {n r : Pair} {o : Out} (hy : IsVec y.val n)
    (hn : Small (reach g.ρ.nonce) n) (hc : Red c) (ho : chal c = sampleInBall o) (hf : Filter (chal c)) (hr : IsVec rest.val r)
    (hk : KeyCheck g.ρ r) (hl : coin.val.length = g.ρ.coins) : party.Signer.test x y c rest pad coin
      ⦃ b => b.val = if Accepts g.ρ n (chal c) r pad.val (bytes coin.val) then 1 else 0 ⦄ := by
  have h := hg.row
  have hn20 : Small (2 ^ 20) n := Small.mono hn (tame h.listed).reach.2.2.1.le
  unfold party.Signer.test
  rcases test_cases h with ⟨b, d, m, tab, e, e'⟩ | ⟨z, nom, tilt, off, nb, l, e, hl', e'⟩ <;> simp only [e]
  · obtain ⟨b1, -, -, -, -, -, D1, -⟩ := matched_row h.listed e'
    have room := short g.ρ _ _ _ _ r o e' hk (ho ▸ hf)
    simp only [KeyCheck, e'] at hk
    have sv : Small (2 ^ 36) (shift (chal c) r) := by
      refine Small.mono (small_of_size (B := 49 * 2 ^ 30) ?_ ?_) (by norm_num) <;> rw [ho]
      · exact (Common.Ladder.size_scale_int o r.1).trans (Nat.mul_le_mul_left _ hk.1)
      · exact (Common.Ladder.size_scale_int o r.2).trans (Nat.mul_le_mul_left _ hk.2.1)
    have c1 (k) : |chal c k| ≤ 1 := by rw [ho, Int.abs_eq_natAbs]; exact_mod_cast Common.Ladder.natAbs_sampleInBall_le o k
    refine spec_bind (shift_spec c rest hc c1 hr (by exact_mod_cast small_of_size hk.1 hk.2.1)) fun v hv => ?_
    refine spec_bind (weighed_spec y v hy hv (Small.mono hn20 (by norm_num)) sv) fun p hp => ?_
    refine spec_bind (weighed_self_spec v hv sv) fun s hs => ?_
    dsimp only at room
    rw [← ho, ← hs] at room
    have pb : |p.val| ≤ 2 ^ 80 := hp ▸ (AllLive.Tie.wt_le (Small.parts hn20) (Small.parts sv)).trans (by norm_num)
    unfold accept.entry
    simp only [e]
    refine spec_bind (matched_spec h e' b d m rfl rfl rfl _ (by rw [deref_val]) p s pad pb (hs ▸ AllLive.Tie.wt_self_nonneg _)
      (room_pos b1 D1 room)) fun t ht => ?_
    have hl8 : coin.val.length = 8 := by rw [hl, Row.coins, e']
    refine spec_bind (cut_spec _ coin _ (by simp [hl8])) fun w hw => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (accept_spec t _) fun a ha => spec_mono (ct.open_spec _ a) fun a' ea => ?_
    rw [ea, ha, u64_from_le, hw, ht]
    refine if_congr ?_ rfl rfl
    simp only [Accepts, e', num, Fips204.part, ← hp, ← hs, bytes_take, bytes_drop]
    refine iff_of_eq (congrArg (fun k : ℕ => _ < (nats tab.val)[k]!) (congrArg Finset.card (Finset.filter_congr fun j _ => ?_)))
    rw [Reaches, show -10 * (m.val : ℤ) * (b.val * g.ρ.D * (32 * g.ρ.V)) - m.val * d.val * p.val + j * (b.val * g.ρ.D * (32 * g.ρ.V)) =
      (j - 10 * m.val) * b.val * g.ρ.D * (32 * g.ρ.V) - m.val * d.val * p.val by ring]
  · obtain ⟨h1, -, -, -, -, -, h7, -, D2⟩ := own_row h.listed e'
    refine spec_bind (scale_spec h) fun sc hsc => ?_
    simp only [lift, bind_tc_ok]
    have ed : (IScalar.hcast .U64 sc).val = g.ρ.D := by rw [AllLive.Tie.hcast64, hsc]; omega
    simp only [KeyCheck, e'] at hk
    have small := Rime.Tie.keyCheck_small hk
    have up : 2 ^ nb.val ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) h1
    refine spec_mono (own_accept_spec _ z _ (hg.trials _ _ _ _ _ e') (by omega) h7 y hy hn20 c hc ho rest hr
      ⟨fun i => (small.1 i).trans up, fun i => (small.2 i).trans up⟩ coin (by rw [hl, Row.coins, e'])) fun a ha => ?_
    rw [ha, ed]
    simp only [Accepts, e']
end Refine.RimeWider
