import Refine.Nunatak.Proof.Signer.ProvingParts
/-! # A coin and a level sent -/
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
theorem write_coin_spec (begun : theirsN st = I.total → x.prover.isSome) (z : alloc.vec.Vec U8) (hz : z.val.length < 2 ^ 40) :
    Signer.write_coin x z ⦃ r x' z' => r = .Ok () ∧ bytes z'.val = bytes z.val ++ coinBytes (nextCoin I P st) ∧ Kept x x' ∧
      x'.prover = x.prover ∧
      CoreAt S I P { view st with shown := (view st).shown + (nextCoin I P st).toList.length } x' ⦄ := by
  obtain ⟨-, pl, sh, -, -, a₆, a₇, a₈, -⟩ := h.proving.counts
  obtain ⟨done, -, le₁, -, top⟩ := h.adding.counts
  have room := room64 W
  have five := levels_eq
  unfold Signer.write_coin
  refine spec_bind (show _ ⦃ (b : Bool) => (b = true ↔ theirsN st = I.total ∧ mineN st = I.total ∧ coinsOut st < 5 ∧
    (coinsOut st = 0 ∨ coinsOut st ≤ (levelsIn st).length)) ⦄ from ?_) fun b hb => ?_
  · split
    · split
      · refine spec_bind (total_spec h.fixed) fun n hn => ?_
        simp only [spec_ok, decide_eq_true_eq]
        scalar_tac
      · simp only [spec_ok, decide_eq_true_eq]
        scalar_tac
    · simp only [spec_ok]
      scalar_tac
  simp only [Std.lift, bind_tc_ok]
  step as ⟨z₁, h₁⟩
  have b₁ : bytes z₁.val = bytes z.val ++ flag b := by rw [h₁, ← flag_byte]; simp [bytes]
  split
  swap
  · rename_i n
    have e : nextCoin I P st = none := if_neg fun c => n (hb.2 c)
    simp only [spec_ok]
    rw [e]
    exact ⟨rfl, by rw [b₁, Bool.eq_false_iff.2 n]; rfl, kept_refl x, rfl, h.at⟩
  rename_i yes
  obtain ⟨d, -, k, -⟩ := hb.1 yes
  have e : nextCoin I P st = some (Engine.shown ((I.seedD I.sid).coins I.other) ⟨coinsOut st, k⟩,
      (otherFromPart P).2 ⟨coinsOut st, k⟩) := by rw [← ofNat_five k]; exact if_pos (hb.1 yes)
  step as ⟨i₁, hi₁⟩
  refine spec_bind (coins_at_spec (peer_coins h.fixed) i₁ (by omega) (by omega)) fun c hc => ?_
  have cb : coin_bytes c ⦃ r => ∃ a, r = .Ok a ∧
      bytes a.val = fieldBytes (Engine.shown ((I.seedD I.sid).coins I.other) ⟨coinsOut st, k⟩) ⦄ := by
    split at hc
    · subst hc
      simp only [coin_bytes, spec_ok]
      exact ⟨_, rfl, by rw [h.fixed.coins.1, Engine.shown, if_pos (Fin.ext (by simp; omega))]⟩
    · obtain ⟨y, rfl, hy⟩ := hc
      refine spec_mono (coin_bytes_point T y) fun r ⟨a, b, d⟩ => ⟨a, b, ?_⟩
      rw [d, hy, Engine.shown, if_neg fun z => by have := congrArg Fin.val z; simp at this; omega]
      refine congrArg fieldBytes ?_
      unfold points
      exact congrArg (fun j => (((I.seedD I.sid).coins I.other).2 j).1) (Fin.ext (by simp; omega))
  refine spec_bind cb fun r ⟨v, hr, hv⟩ => ?_
  subst hr
  obtain ⟨lt, at'⟩ := map_gf_at h.fixed.peer.2
  have l₁ : z₁.val.length = z.val.length + 1 := by simp [h₁]
  simp only [Std.lift, res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  step as ⟨z₂, h₂⟩
  step as ⟨g, hg⟩
  refine spec_bind (put_spec z₂ g (by simp [h₂]; omega)) fun z₃ h₃ => ?_
  step as ⟨i₂, hi₂⟩
  rw [e]
  refine ⟨?_, kept_refl x, fun st' e' => ⟨{ h.fixed with },
    { adding_same (halves_of (seen e').1 (seen e').2.1) h.adding with }, proving_shown h.proving e' (by omega) k d (begun d)⟩⟩
  have eg : gf g = (otherFromPart P).2 ⟨coinsOut st, k⟩ := by rw [hg, ← at' _ k (by omega)]; simp [sh]
  rw [h₃, h₂, eg, show bytes (z₁.val ++ v.to_slice.val) = bytes z₁.val ++ bytes v.val by simp [bytes], b₁, hv, yes]
  simp [coinBytes]
theorem write_level_spec (z : alloc.vec.Vec U8) (hz : z.val.length < 2 ^ 40) : Signer.write_level x z ⦃ r x' z' =>
    x'.failed = x.failed ∧
    if x.prover = none then r = .Ok () ∧ x' = x ∧ bytes z'.val = bytes z.val ++ [0]
    else if 0 < levelsOut st ∧ ∃ c ∈ (coinsIn st)[levelsOut st]?, ∃ i, c.1 = gfNode i then r = .Err .Malformed
    else r = .Ok () ∧ bytes z'.val = bytes z.val ++ levelBytes (levelCount I.rq.plan (levelsOut st)) (nextLevel S I P st) ∧
      Kept x x' ∧ x'.prover.isSome ∧
      CoreAt S I P { view st with sent := (view st).sent + (nextLevel S I P st).toList.length } x' ⦄ := by
  obtain ⟨ls, -, -, a₄, a₅, -, -, -, a₉, -⟩ := h.proving.counts
  obtain ⟨-, sent, -⟩ := h.adding.counts
  have len := coins_length h.proving
  have ok' := h.fixed.plan.2
  have room := room64 W
  have five := levels_eq
  have pr := h.proving.prover
  unfold Signer.write_level
  cases hp : x.prover with
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false, if_true, Std.lift, bind_tc_ok]
    step as ⟨z₁, h₁⟩
    rw [h₁]; simp [bytes]; rfl
  | some y =>
  rw [hp] at pr
  obtain ⟨d, u, v, hu, hv, hy⟩ := pr
  simp only [core.option.Option.is_some, Option.isSome_some, if_true, reduceCtorEq, if_false]
  refine spec_bind (show _ ⦃ (b : Bool) => (b = true ↔ levelsOut st < 5 ∧ levelsOut st + 1 ≤ (coinsIn st).length) ⦄ from ?_)
    fun b hb => ?_
  · have m (e : levelsOut st + 1 ≤ (coinsIn st).length) : mineN st = I.total := a₉ (List.length_pos_iff.1 (by omega))
    refine spec_bind (total_spec h.fixed) fun n hn => ?_
    split
    · split
      · simp only [spec_ok, decide_eq_true_eq]; scalar_tac
      · simp only [spec_ok]; scalar_tac
    · rename_i e
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      exact fun c => e (by have := m c.2; scalar_tac)
  simp only [Std.lift, bind_tc_ok]
  step as ⟨z₁, h₁⟩
  have b₁ : bytes z₁.val = bytes z.val ++ flag b := by rw [h₁, ← flag_byte]; simp [bytes]
  split
  swap
  · rename_i n
    have e : nextLevel S I P st = none := if_neg fun c => n (hb.2 c)
    simp only [spec_ok]
    rw [e]
    exact ⟨rfl, (if_neg fun ⟨_, c, hc, _⟩ => n (hb.2 (by have := (List.getElem?_eq_some_iff.1 hc).1; omega))).mpr
      ⟨rfl, by rw [b₁, Bool.eq_false_iff.2 n]; rfl, kept_refl x, by rw [hp]; rfl, h.at⟩⟩
  rename_i yes
  obtain ⟨k₅, k⟩ := hb.1 yes
  have e : nextLevel S I P st = some (val S.ans (I.myLevel P st ⟨levelsOut st, k₅⟩)) := by
    rw [← ofNat_five k₅]; exact if_pos (hb.1 yes)
  step as ⟨c, hc⟩
  have gd : (coinsIn st)[levelsOut st]? = some ((coinsIn st).getD (levelsOut st) 0) := by
    rw [List.getD_eq_getElem _ _ k, List.getElem?_eq_getElem k]
  have rel : match c with
      | .Weights seed => levelsOut st = 0 ∧ bytes seed.val = fieldBytes ((coinsIn st).getD (levelsOut st) 0).1
      | .Point z => levelsOut st ≠ 0 ∧ gf z = ((coinsIn st).getD (levelsOut st) 0).1
      | .Oracle .. => False := by
    have := (List.forall₂_iff_get.1 h.proving.coins).2 (levelsOut st) (by omega) (lt_of_lt_of_eq k List.length_zipIdx.symm)
    rw [show x.own_coins.val.get ⟨levelsOut st, by omega⟩ = c by rw [hc]; simp [ls]] at this
    erw [List.get_eq_getElem, List.getElem_zipIdx, Nat.zero_add] at this
    rw [List.getD_eq_getElem _ _ k]
    cases c <;> exact this
  have ⟨ag, wrong, kind⟩ : Check.Agrees gfR nunatak.field.Gf256.Insts.NunatakFieldFieldU8 (ownCoins S I st)
      (I.firstTables P st).1.length (levelsOut st) c ∧ (Check.WrongCoin gfR (levelsOut st) c ↔
        0 < levelsOut st ∧ ∃ c ∈ (coinsIn st)[levelsOut st]?, ∃ i, c.1 = gfNode i) ∧
      (Check.WrongCoin gfR (levelsOut st) c → Check.wrongAbort (levelsOut st) c = .Malformed) := by
    cases c with
    | Weights seed =>
      have z := rel.1
      refine ⟨weights_agree T.laws R.oracles _ _ (by rw [first_shape]; exact (lane_le ok').2) ?_ _,
        iff_of_false (fun w => w z) (by omega), fun w => absurd z w⟩
      rw [rel.2]; erw [fieldAt_self]; rw [z]; rfl
    | Oracle => exact rel.elim
    | Point q =>
      have z := rel.1
      refine ⟨fun _ _ => ⟨trivial, rel.2.trans ?_⟩, ?_, fun _ => if_neg z⟩
      · show _ = ((coinsIn st).getD (levelsOut st - 1 + 1) 0).1
        rw [show levelsOut st - 1 + 1 = levelsOut st by omega]
      · show levelsOut st = 0 ∨ Check.IsNode gfOf (gf q) ↔ _
        rw [isNode_iff, rel.2, gd]
        exact ⟨fun w => ⟨by omega, _, rfl, w.resolve_left z⟩, fun ⟨_, _, a, b⟩ => .inr (Option.some.inj a ▸ b)⟩
  obtain ⟨⟨f₁, d₁, g₁⟩, ⟨f₂, d₂, g₂⟩, -⟩ := h.proving.streams
  have small := slots_le ok'
  have off := offset_le small (k := 4) (by omega)
  have lev := T.proves.prover_level y _ u v _ _ c x.with_v1 x.with_v2 f₁ f₂ 0 0 hy ag (plenty_gf _) (plenty_gf _)
    (by rw [place_gf, first_sum]; exact g₁) (gives_pad.2 g₂)
    (by rw [drawn_gf, first_sum]; exact (dif_pos (by omega)).trans (d₁ _)) ((d₂ 0).trans (drawn_gf f₂ 0).symm)
  have cnt := count_le small k₅
  have l₁ : z₁.val.length = z.val.length + 1 := by simp [h₁]
  cases c
  case Oracle => exact rel.elim
  all_goals
    simp only [core.option.Option.take, core.option.Option.ok_or, res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine spec_bind lev fun ⟨r, y', s₁, s₂⟩ hr => ?_
    cases r with
    | Err e =>
      obtain ⟨-, w, rfl, -⟩ := hr.resolve_left (by omega)
      simp only [res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨rfl, (if_pos (wrong.1 w)).mpr (by rw [kind w])⟩
    | Ok m =>
      obtain ⟨_, nw, hy', hm, g₁', g₂'⟩ := hr
      have same : bytes m.val = (List.range (levelCount I.rq.plan (levelsOut st))).flatMap fun i =>
          gfEnc (Check.Field.vals gfField (val S.ans (I.myLevel P st ⟨levelsOut st, k₅⟩)) i) := by
        rw [hm, Check.message, first_sum]
        refine List.flatMap_congr fun p hp => congrArg fieldBytes ?_
        have p₆ : p < 128 := by have := List.mem_range.1 hp; omega
        unfold Check.levelVals
        rw [hu, hv]
        exact (level_gf (first_sum ▸ small) _ _ _ _ 0 0 _ _ _ (fun j => (d₁ j).trans (drawn_gf f₁ j).symm) _ ⟨p, p₆⟩).trans
          (vals_at _ ⟨p, p₆⟩).symm
      have lm : m.val.length ≤ 32 * 64 := by
        have := (List.length_map _).symm.trans ((congrArg List.length same).trans (flat_length _ _))
        unfold levelCount at this; omega
      simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, res_branch_ok, res_branch_err, res_back, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      have := deref_val m
      step as ⟨z₂, h₂⟩
      step as ⟨i₁, hi₁⟩
      rw [e]
      refine (if_neg fun w => nw (wrong.2 w)).mpr ⟨?_, kept_refl x, rfl, fun st' e' => ⟨{ h.fixed with },
        { adding_same (halves_of (seen e').1 (seen e').2.1) h.adding with },
        proving_sent h.proving e' (by omega) k (by rw [hp]; rfl) d hu hv hy' ⟨f₁, d₁, by rwa [place_gf, first_sum] at g₁'⟩
          ⟨f₂, d₂, gives_pad.1 g₂'⟩⟩⟩
      rw [h₂, deref_val, show bytes (z₁.val ++ m.val) = bytes z₁.val ++ bytes m.val by simp [bytes], b₁, same, yes]
      simp [levelBytes]

end Refine.Nunatak.Engine.Exchange
