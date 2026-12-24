import Refine.Nunatak.Proof.Signer.ProvingParts
/-! # A level of the other's proof -/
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
theorem read_level_spec (y : Slice U8) (a : Usize) (ha : a.val ≤ y.val.length) (hy : y.val.length < 2 ^ 40) :
    Signer.read_level x y a ⦃ r x' a' => x'.failed = x.failed ∧ Follows (readLevel S I P st) y a.val r a'.val fun v _ =>
      Kept x x' ∧ x'.prover = x.prover ∧ CoreAt S I P { view st with levels := (view st).levels ++ [v] } x' ⦄ := by
  obtain ⟨-, pl, sh, -, -, a₆, a₇, -, -, a₀⟩ := h.proving.counts
  have ok' := h.fixed.plan.2
  have order (c : 5 ≤ (levelsIn st).length ∨ coinsOut st ≤ (levelsIn st).length) :
      readLevel S I P st ((bytes y.val).drop a.val) = .error .Order := by
    simp only [readLevel, run_bind, run_refuse, if_pos c]
  unfold Signer.read_level
  split
  · rename_i e
    simp only [spec_ok]
    exact ⟨rfl, of_error (order (.inl (by have := (eq_levels _).1 e; omega)))⟩
  rename_i e₀
  have j₅ : (levelsIn st).length < 5 := by have := mt (eq_levels _).2 e₀; omega
  split
  · rename_i e
    simp only [spec_ok]
    exact ⟨rfl, of_error (order (.inr (by scalar_tac)))⟩
  rename_i f₁
  have lt : (levelsIn st).length < coinsOut st := by scalar_tac
  have pass : ¬ (5 ≤ (levelsIn st).length ∨ coinsOut st ≤ (levelsIn st).length) := by omega
  have sizes := h.fixed.sizes
  have ls : x.level_sizes.val.length = 5 := by simpa [nats] using congrArg List.length sizes
  have cnt : levelCount I.rq.plan (levelsIn st).length ≤ 64 := count_le (slots_le ok') j₅
  step as ⟨n, hn⟩
  replace hn : n.val = 32 * levelCount I.rq.plan (levelsIn st).length := by
    have := congrArg (·[(levelsIn st).length]?) sizes
    simp only [nats, List.getElem?_map, List.getElem?_range j₅, List.getElem?_eq_getElem (ls ▸ j₅), Option.map_some,
      Option.some.injEq] at this
    rw [hn, ← this]; simp [pl]
  refine spec_bind (take_spec W y a n ha hy (by omega)) fun ⟨r, a₁⟩ h₁ => ?_
  rw [hn] at h₁
  rcases cases h₁ with ⟨e, e₁, rfl⟩ | ⟨v, s, e₁, rfl, l₁, m₁, hs, -⟩
  · simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨rfl, of_error (by simp only [readLevel, run_bind, run_map, run_refuse, if_neg pass, e₁])⟩
  simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  have lv := cut_length e₁
  have run (c : Prop) (hc : c ↔ (levelsIn st).length = 4 ∧ ¬ val S.ans (I.otherPasses P st
      (levelsIn st ++ [levelAt (levelCount I.rq.plan (levelsIn st).length) v]))) :
      readLevel S I P st ((bytes y.val).drop a.val) = if c then .error .Proof else
        .ok (levelAt (levelCount I.rq.plan (levelsIn st).length) v, (bytes y.val).drop a₁.val) := by
    simp only [readLevel, run_bind, run_map, run_refuse, if_neg pass, e₁, run_pure]
    by_cases k : c
    · rw [if_pos k]; erw [if_pos (hc.1 k)]
    · rw [if_neg k]; erw [if_neg fun z => k (hc.2 z)]
  step as ⟨i₁, hi₁⟩
  refine spec_bind (coins_at_spec (peer_coins h.fixed) i₁ (by omega) (by omega)) fun c hc => ?_
  have pr : x.prover.isSome := by
    have := h.proving.prover
    cases o : x.prover <;> rw [o] at this
    · omega
    · rfl
  have ve := h.proving.verifier pr
  cases hV : x.verifier <;> rw [hV] at ve
  · omega
  rename_i V
  obtain ⟨-, t, l, ht, hl, side⟩ := ve
  obtain ⟨f, df, gf'⟩ := h.proving.streams.2.2
  have long := (lane_le (proof := .First) ok').2
  have ⟨ag, nw⟩ : Check.Agrees gfR nunatak.field.Gf256.Insts.NunatakFieldFieldU8 (peerCoins S I)
      (I.secondTables st I.other).1.length (levelsIn st).length c ∧ ¬ Check.WrongCoin gfR (levelsIn st).length c := by
    split at hc
    · subst hc
      exact ⟨weights_agree T.laws R.oracles _ _ (by rwa [second_shape]) (by rw [(peer_coins h.fixed).1]; rfl) _,
        fun z => z (by omega)⟩
    · obtain ⟨z, rfl, hz⟩ := hc
      refine ⟨fun _ _ => ⟨trivial, hz.trans (congrArg _ (Fin.ext (by simp; omega)))⟩, fun w => w.elim (by omega) fun w => ?_⟩
      have : Check.IsNode gfOf (gf z) := w
      rw [hz] at this
      exact point_not_node _ this
  have v₀ : (peerCoins S I).v0 = Check.drawn gfR f 0 0 := (df 0).trans (drawn_gf f 0).symm
  simp only [core.option.Option.take, core.option.Option.ok_or, res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  refine spec_bind (T.proves.second_level V _ t l _ _ _ c s x.with_p f 0 side ag (plenty_gf f) (gives_pad.2 gf') v₀)
    fun ⟨r, V', s'⟩ hr => ?_
  have readable : Check.Readable (R := gfR) (I.secondTables st I.other).1.sum (levelsIn st).length (bytes s.val) :=
    ⟨by rw [hs, lv, second_sum]; rfl, fun _ _ => nofun⟩
  cases r with
  | Err e => exact (hr.2.2.elim (by omega) fun z => z.elim (fun z => z.2.1 readable) fun z => nw z.2.2.1).elim
  | Ok u =>
  obtain ⟨_, -, -, side', g'⟩ := hr
  rw [hs] at side'
  erw [msgs_update j₅ lv (by omega)] at side'
  replace g' := gives_pad.1 g'
  simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  step as ⟨i₂, hi₂⟩
  have core {o b} (hb : b = decide ((levelsIn st).length + 1 = 5)) (ho) : CoreAt S I P { view st with levels :=
      (view st).levels ++ [levelAt (levelCount I.rq.plan (levelsIn st).length) v] }
      { x with verifier := o, peer_levels := i₂, with_p := s', peer_ok := b } := fun st' e =>
    ⟨{ h.fixed with }, { adding_same (halves_of (seen e).1 (seen e).2.1) h.adding with },
      proving_level h.proving e (by omega) lt pr hb ho ⟨f, df, g'⟩⟩
  split
  swap
  · rename_i k
    have k : (levelsIn st).length + 1 ≠ 5 := by have := mt (eq_levels _).2 k; omega
    simp only [spec_ok]
    exact ⟨rfl, of_ok ((run False (iff_of_false id fun z => by omega)).trans (if_neg id)) l₁ m₁ ⟨kept_refl x, rfl,
      core (b := x.peer_ok) (by rw [a₀]; simp; omega) ⟨by omega, t, l, ht, hl, side'⟩⟩⟩
  rename_i k
  have k : (levelsIn st).length + 1 = 5 := by have := (eq_levels _).1 k; omega
  refine spec_bind (coins_last_spec (peer_coins h.fixed)) fun ρ hρ => ?_
  refine spec_bind (T.proves.second_finish V' _ t l _ _ _ ρ side' trivial hρ) fun r hr => ?_
  cases r with
  | Err e =>
    refine (hr.elim (fun z => z.1 k) fun z => ?_).elim
    have : Check.IsNode gfOf (gf ρ) := z.2.2
    rw [hρ] at this
    exact point_not_node _ this
  | Ok q =>
  obtain ⟨-, -, -, -, pair⟩ := hr
  rw [ht, hl] at pair
  replace pair := pair.trans (pair₂_gf (by rw [second_sum]; exact slots_le ok') _ _ _ (M := fun i =>
    (levelsIn st ++ [levelAt (levelCount I.rq.plan (levelsIn st).length) v]).getD i 0) _ _ fun _ p => (vals_at _ p).symm)
  have fin := h.fixed.peer.1
  rcases hf : x.peer_final with ⟨g₁, g₂⟩
  rcases q with ⟨g₃, g₄⟩
  rw [hf] at fin
  simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  refine spec_bind (T.proves.accept g₁ g₃ g₂ g₄ trivial trivial trivial trivial) fun r hr => ?_
  have verdict : r = .Ok () ↔ val S.ans (I.otherPasses P st
      (levelsIn st ++ [levelAt (levelCount I.rq.plan (levelsIn st).length) v])) := by
    rw [hr.1, pair, show (Check.gfReading.val g₁, Check.gfReading.val g₂) = _ from fin]; rfl
  by_cases w : r = .Ok ()
  · subst w
    simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨rfl, of_ok ((run False (iff_of_false id fun z => z.2 (verdict.1 rfl))).trans (if_neg id)) l₁ m₁
      ⟨kept_refl x, rfl, ?_⟩⟩
    rw [← hf]; exact core (o := none) (by simp [k]) k
  · rw [hr.2 w]
    simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨rfl, of_error ((run True (iff_of_true trivial ⟨by omega, fun z => w (verdict.2 z)⟩)).trans (if_pos trivial))⟩

end Refine.Nunatak.Engine.Exchange
