import Refine.Nunatak.Proof.Signer.ProvingParts
/-! # The swap and a coin -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open nunatak.engine Prove
open Aeneas.Std.WP

variable [nunatak.Ext] (W : Words64) (T : Proofs) (R : Serves S I) (h : Core S I P st x)
include W T R h
theorem read_swap_spec (y : Slice U8) (a : Usize) (ha : a.val ≤ y.val.length) (hy : y.val.length < 2 ^ 40) :
    Signer.read_swap x y a ⦃ r x' a' => x'.failed = x.failed ∧
      Follows (readFirst S I P st) y a.val r a'.val fun _ _ => x' = { x with swapped := true } ⦄ := by
  unfold Signer.read_swap
  refine spec_bind (take_spec W y a 32#usize ha hy (by simp)) fun ⟨r, a₁⟩ h₁ => ?_
  rcases cases h₁ with ⟨e, e₁, rfl⟩ | ⟨v, s, e₁, rfl, l₁, m₁, hs, -⟩
  · simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨rfl, of_error (by simp only [readFirst, run_bind, element_err e₁])⟩
  simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  have lv : v.length = 32 := cut_length e₁
  replace e₁ := element_of e₁
  refine spec_bind (get_spec W y a₁ m₁ hy) fun ⟨r, a₂⟩ h₂ => ?_
  rcases cases h₂ with ⟨e, e₂, rfl⟩ | ⟨v₂, z₂, e₂, rfl, l₂, m₂, rfl⟩
  · simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨rfl, of_error (by simp only [readFirst, run_bind, e₁, e₂])⟩
  simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  refine spec_bind (get_spec W y a₂ m₂ hy) fun ⟨r, a₃⟩ h₃ => ?_
  rcases cases h₃ with ⟨e, e₃, rfl⟩ | ⟨v₃, z₃, e₃, rfl, l₃, m₃, rfl⟩
  · simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨rfl, of_error (by simp only [readFirst, run_bind, e₁, e₂, e₃])⟩
  simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  obtain ⟨last, pair⟩ := h.fixed.swap
  rw [firstPart_eq S.ans _ st] at last pair
  have run (c : Prop) (hc : c ↔ fieldAt v 0 ≠ (val S.ans (I.firstPart P st)).1 ∨ ¬ if I.me = 0 then
      Check.test (val S.ans (I.firstPart P st)).2 (gf z₂, gf z₃) else Check.test (gf z₂, gf z₃) (val S.ans (I.firstPart P st)).2) :
      readFirst S I P st ((bytes y.val).drop a.val) =
        if c then .error .Proof else .ok ((fieldAt v 0, gf z₂, gf z₃), (bytes y.val).drop a₃.val) := by
    simp only [readFirst, run_bind, e₁, e₂, e₃, run_refuse, run_pure]
    by_cases k : c
    · rw [if_pos k]; erw [if_pos (hc.1 k)]
    · rw [if_neg k]; erw [if_neg fun z => k (hc.2 z)]
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (equal_spec _ _) fun b hb => ?_
  simp only [ct.open, bind_tc_ok]
  have same : b = true ↔ fieldAt v 0 = (val S.ans (I.firstPart P st)).1 := by
    rw [hb, show x.last.to_slice.val = x.last.val by simp]
    refine ⟨fun e => ?_, fun e => bytes_injective ?_⟩
    · rw [← hs, e, last]; exact fieldAt_self _
    · rw [hs, last, ← e, fieldBytes_fieldAt lv]
  split
  swap
  · rename_i n
    simp only [spec_ok]
    exact ⟨rfl, of_error ((run True (iff_of_true trivial (.inl fun z => n (same.2 z)))).trans (if_pos trivial))⟩
  rename_i yes
  have fin (t : Prop) (ht : t ↔ if I.me = 0 then Check.test (val S.ans (I.firstPart P st)).2 (gf z₂, gf z₃)
      else Check.test (gf z₂, gf z₃) (val S.ans (I.firstPart P st)).2) (r : core.result.Result Unit Abort)
      (hr : (r = .Ok () ↔ t) ∧ (r ≠ .Ok () → r = .Err .Proof)) :
      (r = .Ok () ∧ Follows (readFirst S I P st) y a.val (.Ok ()) a₃.val fun _ _ => True) ∨
      (r = .Err .Proof ∧ readFirst S I P st ((bytes y.val).drop a.val) = .error .Proof) := by
    by_cases k : t
    · exact .inl ⟨hr.1.2 k, of_ok ((run False (iff_of_false id fun z => z.elim (· (same.1 yes)) (· (ht.1 k)))).trans
        (if_neg id)) (by omega) m₃ trivial⟩
    · exact .inr ⟨hr.2 fun e => k (hr.1.1 e), (run True (iff_of_true trivial (.inr fun z => k (ht.2 z)))).trans (if_pos trivial)⟩
  have me := h.fixed.me
  have done (k : Follows (readFirst S I P st) y a.val (.Ok ()) a₃.val fun _ _ => True) :
      Follows (readFirst S I P st) y a.val (.Ok ()) a₃.val fun _ _ => { x with swapped := true } = { x with swapped := true } := by
    simpa using k
  split
  · rename_i f
    have : I.me = 0 := by simpa [f] using me
    refine spec_bind (T.proves.accept x.swap.1 z₂ x.swap.2 z₃ trivial trivial trivial trivial) fun r hr => ?_
    rcases fin _ (by rw [if_pos this, ← pair]; rfl) r hr with ⟨rfl, k⟩ | ⟨rfl, k⟩ <;> simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exacts [⟨rfl, done k⟩, ⟨rfl, of_error k⟩]
  · rename_i f
    have : I.me ≠ 0 := by simpa [f] using me
    refine spec_bind (T.proves.accept z₂ x.swap.1 z₃ x.swap.2 trivial trivial trivial trivial) fun r hr => ?_
    rcases fin _ (by rw [if_neg this, ← pair]; rfl) r hr with ⟨rfl, k⟩ | ⟨rfl, k⟩ <;> simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exacts [⟨rfl, done k⟩, ⟨rfl, of_error k⟩]
theorem read_coin_spec (y : Slice U8) (a : Usize) (ha : a.val ≤ y.val.length) (hy : y.val.length < 2 ^ 40) :
    Signer.read_coin x y a ⦃ r x' a' => x'.failed = x.failed ∧ Follows (readCoin I st (mineN st)) y a.val r a'.val fun c _ =>
      Kept x x' ∧ x'.prover = x.prover ∧ CoreAt S I P { view st with coins := (view st).coins ++ [c] } x' ⦄ := by
  have len := coins_length h.proving
  obtain ⟨ls, -, -, -, a₅, -⟩ := h.proving.counts
  obtain ⟨-, sent, -, -, top⟩ := h.adding.counts
  have order (c : 5 ≤ (coinsIn st).length ∨ mineN st < I.total ∨ levelsOut st < (coinsIn st).length) :
      readCoin I st (mineN st) ((bytes y.val).drop a.val) = .error .Order := by
    simp only [readCoin, run_bind, run_refuse, if_pos c]
  unfold Signer.read_coin
  dsimp only
  split
  · rename_i e
    simp only [spec_ok]
    exact ⟨rfl, of_error (order (.inl (by have := (eq_levels _).1 e; simp at this; omega)))⟩
  rename_i e₀
  have k₅ : (coinsIn st).length < 5 := by have := mt (eq_levels _).2 e₀; simp at this; omega
  refine spec_bind (total_spec h.fixed) fun n hn => ?_
  split
  · rename_i e
    simp only [spec_ok]
    exact ⟨rfl, of_error (order (.inr (.inl (by scalar_tac))))⟩
  rename_i f₁
  split
  · rename_i e
    simp only [spec_ok]
    exact ⟨rfl, of_error (order (.inr (.inr (by scalar_tac))))⟩
  rename_i f₂
  have pass : ¬ (5 ≤ (coinsIn st).length ∨ mineN st < I.total ∨ levelsOut st < (coinsIn st).length) := by scalar_tac
  refine spec_bind (take_spec W y a 32#usize ha hy (by simp)) fun ⟨r, a₁⟩ h₁ => ?_
  rcases cases h₁ with ⟨e, e₁, rfl⟩ | ⟨v, s, e₁, rfl, l₁, m₁, hs, -⟩
  · simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨rfl, of_error (by simp only [readCoin, run_bind, run_refuse, if_neg pass, element_err e₁])⟩
  simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  have lv : s.val.length = 32 := (List.length_map _).symm.trans (hs ▸ cut_length e₁)
  replace e₁ := element_of e₁
  refine spec_bind (get_spec W y a₁ m₁ hy) fun ⟨r, a₂⟩ h₂ => ?_
  rcases cases h₂ with ⟨e, e₂, rfl⟩ | ⟨v₂, z₂, e₂, rfl, l₂, m₂, rfl⟩
  · simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨rfl, of_error (by simp only [readCoin, run_bind, run_refuse, if_neg pass, e₁, e₂])⟩
  simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  refine spec_bind (T.laws.1.from_bytes s lv) fun o ⟨ho, _⟩ => ?_
  obtain ⟨z, rfl, hz⟩ : ∃ z, o = some z ∧ gf z = fieldAt v 0 := hs ▸ Option.map_eq_some_iff.1 ho
  obtain ⟨k₁, k₂⟩ := h.fixed.keys
  rcases hk : x.own_keys with ⟨delta, betas⟩
  rw [hk] at k₁ k₂
  obtain ⟨lb, at'⟩ := map_gf_at k₂
  simp only [core.option.Option.ok_or, res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  step as ⟨beta, hb⟩
  refine spec_bind (T.laws.1.mul delta z trivial trivial) fun g ⟨_, hg⟩ => ?_
  refine spec_bind (T.laws.1.add g beta trivial trivial) fun g₁ ⟨_, hg₁⟩ => ?_
  refine spec_bind (T.laws.1.sub g₁ z₂ trivial trivial) fun g₂ ⟨_, hg₂⟩ => ?_
  refine spec_bind (T.laws.1.is_zero g₂ trivial) fun b hb' => ?_
  simp only [ct.open, bind_tc_ok]
  have tag : b = true ↔ @Eq gfField.E (gf z₂) (((I.seedD I.sid).coinKeys I.me).1 * (show gfField.E from fieldAt v 0) +
      ((I.seedD I.sid).coinKeys I.me).2 (.ofNat 5 (coinsIn st).length)) := by
    have eb : gf beta = ((I.seedD I.sid).coinKeys I.me).2 (.ofNat 5 (coinsIn st).length) := by
      rw [hb, ofNat_five k₅, ← at' _ k₅ (by omega)]; simp [len]
    have : gf g₂ = gf delta * gf z + gf beta - gf z₂ := by
      rw [show gf g₂ = gf g₁ - gf z₂ from hg₂, show gf g₁ = gf g + gf beta from hg₁, show gf g = gf delta * gf z from hg]
    rw [hb', show Check.gfReading.val g₂ = gf g₂ from rfl, this, hz, eb, show gf delta = _ from k₁]
    exact sub_eq_zero.trans eq_comm
  split
  swap
  · rename_i n
    simp only [spec_ok]
    refine ⟨rfl, of_error ?_⟩
    simp only [readCoin, run_bind, run_refuse, if_neg pass, e₁, e₂, run_pure]
    erw [if_pos fun z => n (tag.2 z)]
  rename_i yes
  refine spec_bind (coin_of_spec _ s z lv) fun c hc => ?_
  step as ⟨v₁, hv₁⟩
  refine of_ok (v := (fieldAt v 0, gf z₂)) ?_ (by omega) m₂ ⟨kept_refl x, fun st' e => ?_⟩
  · simp only [readCoin, run_bind, run_refuse, if_neg pass, e₁, e₂, run_pure]
    erw [if_neg fun z => z (tag.1 yes)]
    rfl
  · rw [← hk]
    refine ⟨{ h.fixed with }, { adding_same (halves_of (seen e).1 (seen e).2.1) h.adding with },
      proving_coin h.proving e k₅ (by omega) (by omega) hv₁ ?_⟩
    split at hc
    · rename_i u
      obtain ⟨w, rfl, hw⟩ := hc
      exact ⟨by simpa [len] using u, by rw [hw, hs, fieldBytes_fieldAt (hs ▸ (List.length_map _).trans lv)]⟩
    · rename_i u
      subst hc
      exact ⟨by simpa [len] using u, hz⟩

end Refine.Nunatak.Engine.Exchange
