-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.LinkSays`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.Lin
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkRetry
open Moulin Moulin.Proof.Box MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Shared.Gauss (Chal)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List KeyState}
  {C : Crowd G} {i j : Party G} {d d' : Transcript G} {t : Task G} {o o' : OutputShares} {key : KeyInfo} {σ : OutputShares} {τ : ℕ} {k : Pair} {T : Attempt}

theorem upList_congr {a b : Finset (Party G)} {x : OutputShares → Vals} {st : Step} (h : x o' = x o) :
    (upList i a b x st).body o' = (upList i a b x st).body o := by simp only [upList, h]
theorem spreadSent_congr {n : ℕ × ℕ} {x : OutputShares → Vals} {st : Step} (h : cut n (x o') = cut n (x o)) :
    (spreadSent t n x st).body o' = (spreadSent t n x st).body o := by simp only [spreadSent, h]
theorem restSent_congr {n : ℕ × ℕ} {own : Vals} {more : OutputShares → Vals} (h : more o' = more o) :
    (restSent t i n own more).body o' = (restSent t i n own more).body o := upList_congr (by rw [h])

theorem ofP_zero {x : ℕ → Fp} (h : x = 0) : ofP x = 0 := by subst h; funext; simp [ofP]
theorem ofQ_zero {x : ℕ → Fq} (h : x = 0) : ofQ x = 0 := by subst h; funext; simp [ofQ]
theorem nth_of_zero {V : Type} [Zero V] {n : ℕ} {v : Fin n → V} (h : v = 0) (k : ℕ) : nth v k = 0 := by
  subst h; unfold nth; split_ifs <;> rfl

theorem gvOf_live {live : List ℕ} (h : τ ∈ live) (e : ℕ → Fp) (c : ℕ → Option Chal) (o : OutputShares) :
    gvOf live (gvPoints t e c live o) τ = some (testShare t e ((c τ).getD 0) τ o) := by
  rw [gvOf, (idxOf?_get h).1, Option.map_some]
  have := byTry_at (fun τ _ => testShare t e ((c τ).getD 0) τ o) (idxOf?_get h).2 one_pos
  rw [one_mul, add_zero] at this
  exact congrArg some this
theorem acc_live {live : List ℕ} (h : τ ∈ live) (gv : ℕ → Option Fp) (o : OutputShares) : (accPoints t live gv o (live.idxOf τ)).1 =
    ∑ j ∈ range 120 with Admitted t.row ((gv τ).getD 0) j, (o (.noise τ) (1 + j)).1 := by
  have := byTry_at (fun τ _ => ∑ j ∈ range 120 with Admitted t.row ((gv τ).getD 0) j, (o (.noise τ) (1 + j)).1)
    (idxOf?_get h).2 one_pos
  rwa [one_mul, add_zero] at this
theorem live_ts (h : τ ∈ C.live g d key) : τ ∈ C.ts d := (List.mem_filter.1 h).1
variable (hG : G.Ok) (Y : s.Tidy g (w.crowds ds)) (hC : (w.crowds ds)[C.no]? = some C) {S K} (ht : C.t = .batch S key K)
  (re : s.Reached C i d) (h4 : 4 ≤ C.at d) (hτ : τ ∈ C.ts d)
include hG Y hC ht re h4 hτ
theorem came_same {n P} (hn : 4 ≤ n) (h : s.Came C τ n P) : ∃ d', C.rep d' 3 = C.rep d 3 ∧ P d' := by
  obtain ⟨j, d', re', e, hτ', hP⟩ := h
  exact ⟨d', Y.same_wave hG hC (by rw [ht]) re' re (e ▸ hn) h4 hτ' hτ, hP⟩
theorem HidesTry.gv_zero (H : HidesTry g s C key σ τ k T) (ns : ∀ n P, ¬ s.Shut C τ n P) (h2 : 2 ≤ level T.stage) :
    testShare C.t (C.pool g key).maskedKey ((C.c g d key τ).getD 0) τ σ = 0 := by
  rcases e : T.stage with _ | _ | ⟨mu, v, p, c, y⟩ | _ <;> rw [e] at h2
  · cases h2
  · exact absurd h2 (by simp [level])
  · obtain ⟨-, h0, hc⟩ := H.gated mu v p c y e
    obtain ⟨d', e', -, hc⟩ := came_same hG Y hC ht re h4 hτ (by decide) (hc.resolve_right (ns _ _))
    rw [← Crowd.c_congr g key e', hc]; exact h0
  · obtain ⟨d', e', c, hc, h0, -⟩ := came_same hG Y hC ht re h4 hτ (by decide) ((H.done e).resolve_right (ns _ _))
    rw [← Crowd.c_congr g key e', hc]; exact h0
theorem HidesTry.done_zero (H : HidesTry g s C key σ τ k T) (ns : ∀ n P, ¬ s.Shut C τ n P) (h3 : 3 ≤ level T.stage) :
    let y := testShare C.t (C.pool g key).maskedKey ((C.c g d key τ).getD 0) τ C.tot
    ∑ j ∈ range 120 with Admitted C.t.row y j, (σ (.noise τ) (1 + j)).1 = 0 ∧
      (Accepts C.t.row y T.gr → signZ (C.c g d key) σ τ = 0) := by
  have e : T.stage = .done := by rcases e : T.stage <;> rw [e] at h3 <;> first | rfl | exact absurd h3 (by simp [level])
  obtain ⟨d', e', c, hc, -, h1, h2⟩ := came_same hG Y hC ht re h4 hτ (by decide) ((H.done e).resolve_right (ns _ _))
  rw [Crowd.c_congr g key e'] at hc
  intro y
  have hy : y = (logRatio C.t.row T.x k c : ℤ) + T.gn + T.gr := by rw [← H.gvTrue]; simp only [y, hc, Option.getD_some]
  rw [hy]
  refine ⟨h1, fun a => ?_⟩
  have := h2 a
  unfold signZ at this ⊢; rwa [hc]
omit hG Y hC h4 in
theorem told_of_ts (h3 : 3 ≤ C.at d) : C.told τ ≠ none := (re.tries ⟨by rw [ht], h3⟩).2.2 τ hτ
omit hG Y hC ht re h4 hτ

theorem pad_at (v : Vals) {x : Output} (h : x ≠ .pad) : (Pi.single .pad v : OutputShares) x = (0 : OutputShares) x := Pi.single_eq_of_ne h _
theorem Lin.less_gap {L : OutputShares → Vals} (h : Lin L) (h0 : L σ = 0) (hp : ∀ v, L (Pi.single .pad v) = L 0) (z : Twin) (v : Vals) (o : OutputShares) :
    L (o - (z • σ + Pi.single .pad v)) = L o := by
  rw [h.map_sub, h.map_add, h.map_smul, h0, hp, h.map_zero, smul_zero, add_zero, sub_zero]
theorem try_long (hG : G.Ok) (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C) {S K} (ht : C.t = .batch S key K)
    (re : s.Reached C i d) (h4 : 4 ≤ C.at d) (hτ : τ ∈ C.ts d) {π x} (H : HidesBatch g s C key σ π x l) : (∀ n P, ¬ s.Shut C τ n P) ∧
    ∃ k ∈ l[key.keyNo]?, ∃ T ∈ k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ), HidesTry g s C key σ τ k.s T := by
  have ns := not_shut hG W hC ht re h4 hτ
  obtain ⟨k, hk, T, hT, H'⟩ := H.tries τ (told_of_ts ht re hτ (by omega))
  obtain ⟨h1, h2, h3, h4⟩ := H.long ns
  have e {y} (h : x y = 0) : σ y = (σ - x) y := by rw [Pi.sub_apply, h, sub_zero]
  exact ⟨ns, k, hk, T, hT, H'.congr (e h1) (e h2) (e h3) (e h4)⟩
theorem says_of (tags : SaysTags) : Says := by
  intro G g w s ds p γ l C i d hG W J hC re en _ tk tm f k o ho hf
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
end MoulinHelped.Adaptive
