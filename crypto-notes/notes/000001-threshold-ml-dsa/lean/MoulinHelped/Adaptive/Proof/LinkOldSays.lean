import MoulinHelped.Adaptive.Proof.LinkOldRetry
/-! # Lemmas of the static proof, for the relation with real tags -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
namespace MoulinHelped.Adaptive.Link
open Moulin Moulin.Proof.Box MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Shared.Gauss (Chal)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List KeyState}
  {C : Crowd G} {i j : Party G} {d d' : Transcript G} {t : Task G} {o o' : OutputShares} {key : KeyInfo} {σ : OutputShares} {τ : ℕ} {k : Pair} {T : Attempt}
variable (hG : G.Ok) (Y : s.Tidy g (w.crowds ds)) (hC : (w.crowds ds)[C.no]? = some C) {S K} (ht : C.t = .batch S key K)
  (re : s.Reached C i d) (h4 : 4 ≤ C.at d) (hτ : τ ∈ C.ts d)
include hG Y hC ht re h4 hτ
omit hG Y hC ht re h4 hτ
omit [Side] in
theorem says_of (tags : SaysTags) : Says := by
  intro _ G g w s ds p γ l C i d hG W J hC re en _ tk tm f k o ho hf
  by_cases hb : C.t matches .batch ..
  swap
  · exact tags G g w s ds p γ l C i d hG W J hC re en hb tk tm f k o ho hf
  have Y := W.tidy
  have h := Crowd.does_fly hf
  generalize (C.flow g i d).asks g = a at h
  cases h with
  | key0 ht | key1 ht | key2 ht | key3 ht | hand0 ht => rw [ht] at hb; cases hb
  | tag h | store h => exact absurd hb h
  | wave3 => rfl
  | load0 ht =>
    obtain ⟨σ, π, e, H⟩ := J.batch hC ht
    rw [e]
    exact spreadSent_congr ((Lin.cut _ ((Lin.name .key).sub (.name .keyMask))).less_gap H.load
      (fun v => by simp only [pad_at v (x := .key) nofun, pad_at v (x := .keyMask) nofun]) _ _ o)
  | load1 | wave5 => exact restSent_congr rfl
  | wave4 ht h4 =>
    obtain ⟨σ, π, e, H⟩ := J.batch hC ht
    rw [e]
    refine spreadSent_congr (congrArg _ ((lin_signW _ _).less_gap (ofQ_zero (byTry_zero _ fun τ hτ n => ?_))
      (fun v => by simp only [signW, fun τ => pad_at v (x := .nonce τ) nofun]) _ _ o))
    obtain ⟨-, k, hk, T, hT, H⟩ := try_long hG W hC ht re h4.ge hτ H
    obtain ⟨h1, h3⟩ := (tk _ _ _ ht τ k hk T hT).1 h4 hτ
    exact nth_of_zero ((H.image h3).trans (if_neg (by omega))) n
  | wave6 ht h6 =>
    obtain ⟨σ, π, e, H⟩ := J.batch hC ht
    rw [e]
    refine upList_congr ((lin_gvPoints _ _ _ _).less_gap (ofP_zero (byTry_zero _ fun τ hτ _ => ?_))
      (fun v => by simp only [gvPoints, testShare, fun τ => pad_at v (x := .nonce τ) nofun, fun τ => pad_at v (x := .cross τ) nofun,
        fun τ => pad_at v (x := .noise τ) nofun, pad_at v (x := .key) nofun]) _ _ o)
    obtain ⟨ns, k, hk, T, hT, H⟩ := try_long hG W hC ht re (by omega) (live_ts hτ) H
    exact H.gv_zero hG Y hC ht re (by omega) (live_ts hτ) ns ((tk _ _ _ ht τ k hk T hT).2.1 h6 hτ)
  | wave7 ht h7 =>
    obtain ⟨σ, π, e, H⟩ := J.batch hC ht
    rw [e]
    refine upList_congr ((lin_accPoints _ _ _).less_gap (ofP_zero (byTry_zero _ fun τ hτ _ => ?_))
      (fun v => by simp only [accPoints, fun τ => pad_at v (x := .noise τ) nofun]) _ _ o)
    obtain ⟨ns, k, hk, T, hT, H⟩ := try_long hG W hC ht re (by omega) (live_ts hτ) H
    rw [Crowd.gv, gvOf_live hτ, Option.getD_some]
    exact (H.done_zero hG Y hC ht re (by omega) (live_ts hτ) ns ((tk _ _ _ ht τ k hk T hT).2.2 h7 hτ)).1
  | @wave8 S key K ht h8 =>
    obtain ⟨σ, π, e, H⟩ := J.batch hC ht
    rw [e]
    refine congrArg (fun v => ({ toCoordinator := v } : Message G)) ((lin_signZs _ _).less_gap (ofQ_zero (byTry_zero _ fun τ hτ n => ?_))
      (fun v => congrArg ofQ (congrArg (byAttempt _ _) (funext fun τ => by unfold signZ; rw [pad_at v (x := .nonce τ) nofun, pad_at v (x := .key) nofun]))) _ _ o)
    obtain ⟨hτ, ha⟩ := List.mem_filter.1 hτ
    obtain ⟨ns, k, hk, T, hT, H⟩ := try_long hG W hC ht re (by omega) (live_ts hτ) H
    have tag := re.vouched 7 (by omega) i (by rw [Crowd.echo_batch hb (by decide) le_rfl]; exact old_of_reached re (by rw [ht]; rfl))
    have a7 : C.at (d.upto (C.len + 7)) = 7 := Crowd.at_upto (by omega)
    have e3 : C.rep (d.upto (C.len + 7)) 3 = C.rep d 3 := Crowd.rep_pre (d.pre_upto _) (by omega) (by decide)
    have h3 := (H.sent i _ tag (re.under.upto 7)).2.2 a7 (by rw [Crowd.live_congr g key e3]; exact hτ)
    have hz := (H.done_zero hG Y hC ht re (by omega) (live_ts hτ) ns h3).2
    rw [decide_eq_true_eq, Crowd.acc, acc_live hτ, Crowd.gv, gvOf_live hτ, Option.getD_some, sum_congr rfl fun j _ => H.hotTrue j,
      sum_hot] at ha
    exact nth_of_zero (hz (by by_contra hn; rw [if_neg hn] at ha; exact zero_ne_one ha)) n
end MoulinHelped.Adaptive.Link
