import Refine.MoulinMajority.Proof.Engine.At
import Refine.MoulinMajority.Proof.Key.LateBase
import Refine.MoulinMajority.Proof.Key.Stages
open MoulinMajority
/-! # The public tests of rounds 4 to 16, and the kept points that the opened values give -/
noncomputable section
namespace Refine.Moulin.Key
open Rust hiding le span_loop
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Circ Refine.Moulin.Pts
variable {G : Setup} {role : Role} {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {s : keygen.KeyGen} {y : ℕ → Moulin.Fp} {n : ℕ}

theorem try_back (T : Type) (a : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
    T (core.convert.FromSame Abort) (.Err a) = ok (.Err a) := residual_eq T a
theorem tie_round : key.TIE_ROUND.val = 6 := by unfold key.TIE_ROUND; rfl
theorem read_idle (rd : Usize) (h : rd.val ∉ [6, 7, 11, 12]) (shown : Slice U64) : keygen.KeyGen.read s rd shown ⦃ r => r = (.Ok (), s) ⦄ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  have := tie_round
  unfold keygen.KeyGen.read
  rw [if_neg (by scalar_tac)]
  step as ⟨j, hj⟩
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac)]
  exact (spec_ok _).2 rfl
theorem read_six (shown : Slice U64) (h : Fps shown.val n y) (hn : 5632 ≤ n) :
    keygen.KeyGen.read s 6#usize shown ⦃ r => r = (if ∀ j < 5632, y j ≠ 0 then .Ok () else .Err .NoSquare, s) ⦄ := by
  have := tie_round
  unfold keygen.KeyGen.read keygen.KeyGen.read_loop
  rw [if_pos (by scalar_tac)]
  refine spec_bind trits_spec fun m hm => spec_bind (span_loop _ (fun k (b : Bool) => b = true ↔ ∀ j < k, y j ≠ 0)
    (fun b : Bool => b = true ↔ ∀ j < 5632, y j ≠ 0) _ _ _ (by simp) (by simp) (fun k it it' b _ hk e I => ?_) fun it it' b e I => ?_) fun b hb => ?_
  · unfold keygen.KeyGen.read_loop.body
    simp only [e, bind_tc_ok]
    split
    · have old := I.1 ‹_›
      refine spec_bind (fps_slice h k (by omega)) fun x hx => ?_
      obtain ⟨c, ec, hc⟩ := spec_imp_exists (eq_p x _ hx zero_fp)
      rw [ne_of_eq field.Fp.Insts.CoreCmpPartialEqFp ec, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [Nat.forall_lt_succ_right]
      cases c <;> simp_all
    · exact (spec_ok _).2 ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff]; exact fun q => ‹¬ _› (I.2 fun j hj => q j (by omega))⟩
  · unfold keygen.KeyGen.read_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨b, rfl, hm ▸ I⟩
  · rw [require_eq, bind_tc_ok]
    by_cases c : ∀ j < 5632, y j ≠ 0
    · rw [if_pos (hb.2 c), if_pos c, try_ok, bind_tc_ok]; exact (spec_ok _).2 rfl
    · rw [if_neg fun q => c (hb.1 q), if_neg c, try_err]; simp only [bind_tc_ok, try_back]; exact (spec_ok _).2 rfl
theorem read_seven (hd : Dealt role s.engine t i o) (hk : 10145 ≤ (t.plan.count t true).1) (shown : Slice U64) (h : Fps shown.val 4540 y)
    {x half : ℕ → Affine} (hx : ∀ k < 4352, x k (ptsOf t i o) = ptsOf t i o true (5665 + k) + y k)
    (hh : ∀ k < 128, half k (ptsOf t i o) = ptsOf t i o true (10017 + k) + y (4352 + k)) :
    keygen.KeyGen.read s 7#usize shown ⦃ r => ∃ td gm, r = (.Ok (), { s with tied := td, gram := gm }) ∧
      TiedIs role (fun x : Affine => x (ptsOf t i o)) td gm x (gramOf half) ⦄ := by
  have := tie_round
  unfold keygen.KeyGen.read
  rw [if_neg (by scalar_tac)]
  step as ⟨j, hj⟩
  rw [if_pos (by scalar_tac)]
  refine spec_bind tied_spec fun i1 h1 => spec_bind (slice_to shown i1 (by rw [h.1]; omega)) fun u hu => spec_bind first_spec fun i2 h2 =>
    spec_bind (hd.unmasked i2 u (n := 4352) (y := y) (by rw [hu, h1]; exact h.take (by omega)) (by omega)) fun td htd =>
    spec_bind first_spec fun i3 h3 => spec_bind tied_spec fun i4 h4 => ?_
  step as ⟨i5, h5⟩
  refine spec_bind tied_spec fun i6 h6 => spec_bind gram_len fun i7 h7 => ?_
  step as ⟨i8, h8⟩
  refine spec_bind tied_spec fun i9 h9 => spec_bind (fps_slice_range h i9 i8 128 (by omega) (by omega)) fun v hv =>
    spec_bind (hd.unmasked i5 v hv (by omega)) fun w hw => ?_
  simp only [secret_deref, bind_tc_ok]
  by_cases r : role = .follower
  · rw [if_pos r] at htd hw
    exact spec_bind (gram_nil _ (by simpa using hw)) fun gm hg => (spec_ok _).2 ⟨td, gm, rfl, by rw [TiedIs, if_pos r]; exact ⟨htd, hg⟩⟩
  · rw [if_neg r] at htd hw
    refine spec_bind (gram_spec _ (f := fun k => half k (ptsOf t i o)) (by
      rw [deref_val]; exact hw.congr fun k hk => by rw [hh k hk, h9, show i5.val = 10017 by omega])) fun gm hg => (spec_ok _).2 ⟨td, gm, rfl, ?_⟩
    rw [TiedIs, if_neg r]
    exact ⟨htd.congr fun k hk => by rw [hx k hk, h2], hg.congr fun k _ => (gramOf_ev (evals_at _) half k).symm⟩
theorem read_eleven (shown : Slice U64) (h : Fps shown.val 6 y) : keygen.KeyGen.read s 11#usize shown ⦃ r => ∃ op, r.2 = { s with opened := op } ∧
    if (∀ c < 6, y c = 0 ∨ y c = 1) ∧ 2 ≤ (found y).length then r.1 = .Ok () ∧ GoodIs op fun i => (found y).getD i 0
    else r.1 = .Err (if ∀ c < 6, y c = 0 ∨ y c = 1 then .Retry else .NoBit) ⦄ := by
  have := tie_round; have cv := cands_val
  unfold keygen.KeyGen.read
  rw [if_neg (by scalar_tac)]
  step as ⟨j, hj⟩
  rw [if_neg (by scalar_tac), if_pos trivial]
  refine spec_bind (are_bits_spec shown h) fun b hb => ?_
  rw [require_eq, bind_tc_ok]
  by_cases c : ∀ c < 6, y c = 0 ∨ y c = 1
  swap
  · rw [if_neg fun q => c (hb.1 q), try_err]; simp only [bind_tc_ok, try_back]
    exact (spec_ok _).2 ⟨s.opened, rfl, by rw [if_neg fun q => c q.1, if_neg c]⟩
  rw [if_pos (hb.2 c), try_ok, bind_tc_ok]
  refine spec_bind (first_one_spec shown 0#usize _ h (by simp) (by omega)) fun u ⟨_, u1, u2, u3⟩ => ?_
  rw [cv] at u1 u3
  rw [require_eq, bind_tc_ok]
  by_cases cu : u.val < 6
  swap
  · rw [if_neg (by scalar_tac), try_err]; simp only [bind_tc_ok, try_back]
    exact (spec_ok _).2 ⟨s.opened, rfl, by rw [if_neg fun q => found_none (fun k a b => u2 k a (by omega)) q.2, if_pos c]⟩
  rw [if_pos (by scalar_tac), try_ok, bind_tc_ok]
  step as ⟨u', hu'⟩
  refine spec_bind (first_one_spec shown u' _ h (by omega) (by omega)) fun v ⟨v0, v1, v2, v3⟩ => ?_
  rw [cv] at v1 v3; rw [hu'] at v0 v2
  have f := found_eq u2 u3 v0 v2 v3 v1
  step as ⟨w, hw⟩
  have hw : w = v := hw
  subst hw
  rw [require_eq, bind_tc_ok]
  by_cases cw : w.val < 6
  · rw [if_pos cw] at f
    rw [if_pos (by scalar_tac), try_ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos ⟨c, f.1⟩]; exact ⟨rfl, by simp only [f.2.1, f.2.2]; rfl, f.2.1.trans_lt cu, f.2.2.trans_lt cw⟩⟩
  · rw [if_neg cw] at f
    rw [if_neg (by scalar_tac), try_err]; simp only [bind_tc_ok, try_back]
    exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun q => f q.2, if_pos c]⟩
theorem read_twelve (shown : Slice U64) : keygen.KeyGen.read s 12#usize shown ⦃ r => ∃ v : alloc.vec.Vec U64,
    r = (.Ok (), { s with opened := { s.opened with masked := v } }) ∧ v.val = shown.val ⦄ := by
  have := tie_round
  unfold keygen.KeyGen.read
  rw [if_neg (by scalar_tac)]
  step as ⟨j, hj⟩
  rw [if_neg (by scalar_tac), if_neg (by decide), if_pos trivial]
  exact spec_bind (fp_to_vec shown) fun v hv => (spec_ok _).2 ⟨v, rfl, hv⟩

/-- The engine as the program's writer. -/
theorem writer (hd : Deals role t i) (seen : List OpenedRelation) (a : Bool → ℕ) : Writer (fun x : Affine => x (ptsOf t i o))
    (fun e l cur => EngineAt role e t i o seen a l 0 cur false) ((t.plan.count t false).1 - a false) ((t.plan.count t true).1 - a true) where
  product _ _ _ _ _ _ _ h hl hc hx hy := h.product hd (by omega) hc hx hy
  close _ _ _ _ _ h hl hv := h.close hd (by omega) (by simpa using hv) zero_fp
  masked _ l _ _ _ h hl hn hv := h.masked hd (by omega) rfl (by have : Moulin.masksIn false l = masksIn false l := rfl; omega) hv
  tie _ l _ _ _ h hl hn hv := h.tie hd (by omega) rfl (by have : Moulin.masksIn true l = masksIn true l := rfl; omega) hv
end Refine.Moulin.Key
