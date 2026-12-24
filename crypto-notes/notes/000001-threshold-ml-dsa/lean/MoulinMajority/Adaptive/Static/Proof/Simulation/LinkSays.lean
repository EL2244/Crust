-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.LinkSays`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.Lin
import MoulinMajority.Adaptive.Static.Proof.Simulation.LinkBase
open Moulin Moulin.Proof.Box
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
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
theorem Lin.add {L L' : OutputShares → Vals} (h : Lin L) (h' : Lin L') : Lin fun o => L o + L' o :=
  ⟨fun a b => by rw [h.map_add, h'.map_add]; abel, fun z a => by rw [h.map_smul, h'.map_smul, smul_add]⟩
theorem Lin.smul {L : OutputShares → Vals} (c : Twin) (h : Lin L) : Lin fun o => c • L o :=
  ⟨fun a b => by rw [h.map_add, smul_add], fun z a => by rw [h.map_smul, smul_comm]⟩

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
theorem HidesTry.gv_zero (H : HidesTry g s C key σ τ k T) (h2 : 2 ≤ level T.stage) :
    testShare C.t (C.pool g key).maskedKey ((C.c g d key τ).getD 0) τ σ = 0 := by
  rcases e : T.stage with _ | _ | ⟨mu, v, p, c, y⟩ | _ <;> rw [e] at h2
  · cases h2
  · exact absurd h2 (by simp [level])
  · obtain ⟨-, h0, hc⟩ := H.gated mu v p c y e
    obtain ⟨d', e', -, hc⟩ := came_same hG Y hC ht re h4 hτ (by decide) hc
    rw [← Crowd.c_congr g key e', hc]; exact h0
  · obtain ⟨d', e', c, hc, h0, -⟩ := came_same hG Y hC ht re h4 hτ (by decide) (H.done e)
    rw [← Crowd.c_congr g key e', hc]; exact h0
theorem HidesTry.done_zero (H : HidesTry g s C key σ τ k T) (h3 : 3 ≤ level T.stage) :
    let y := testShare C.t (C.pool g key).maskedKey ((C.c g d key τ).getD 0) τ C.tot
    ∑ j ∈ range 120 with Admitted C.t.row y j, (σ (.noise τ) (1 + j)).1 = 0 ∧
      (Accepts C.t.row y T.gr → signZ (C.c g d key) σ τ = 0) := by
  have e : T.stage = .done := by rcases e : T.stage <;> rw [e] at h3 <;> first | rfl | exact absurd h3 (by simp [level])
  obtain ⟨d', e', c, hc, -, h1, h2⟩ := came_same hG Y hC ht re h4 hτ (by decide) (H.done e)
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

theorem says_of (enters : Enters) : Says := by
  intro G g w s ds p γ l C i d hG W J hC re en tk f k o hf
  have Y := W.tidy
  have h := Crowd.does_fly hf
  generalize (C.flow g i d).asks g = a at h
  cases h with
  | key0 ht =>
    have H := (J.make hC ht).sums i (old_of_reached re (by rw [ht]; rfl))
    exact congrArg (fun v => ({ sum := v } : Message G)) ((Lin.cut (1301, 1301) (.add (.smul _ (.sub (.smul _ lin_moved)
      (.name .wideMask))) (.name .pad))).less H o)
  | key1 ht => exact upList_congr ((Lin.name .seedCoin).less ((J.make hC ht).om i) o)
  | key2 ht => exact spreadSent_congr ((Lin.cut _ (lin_tzPoints _)).less ((J.make hC ht).tz i) o)
  | key3 ht => exact restSent_congr ((lin_keyMore _).less ((J.make hC ht).more i) o)
  | key4 | wave3 | hand3 => rfl
  | load0 ht =>
    obtain ⟨σ, e, H⟩ := J.batch hC ht
    rw [e]; exact spreadSent_congr ((Lin.cut _ ((Lin.name .key).sub (.name .keyMask))).less_smul H.load _ o)
  | load1 | wave5 => exact restSent_congr rfl
  | wave4 ht h4 =>
    obtain ⟨σ, e, H⟩ := J.batch hC ht
    rw [e]
    refine spreadSent_congr (congrArg _ ((lin_signW _ _).less_smul (ofQ_zero (byTry_zero _ fun τ hτ n => ?_)) _ o))
    obtain ⟨k, hk, T, hT, H⟩ := H.tries τ (told_of_ts ht re hτ (by omega))
    obtain ⟨h1, h3⟩ := (tk _ _ _ ht τ k hk T hT).1 h4 hτ
    exact nth_of_zero ((H.image h3).trans (if_neg (by omega))) n
  | wave6 ht h6 =>
    obtain ⟨σ, e, H⟩ := J.batch hC ht
    rw [e]
    refine upList_congr ((lin_gvPoints _ _ _ _).less_smul (ofP_zero (byTry_zero _ fun τ hτ _ => ?_)) _ o)
    obtain ⟨k, hk, T, hT, H⟩ := H.tries τ (told_of_ts ht re (live_ts hτ) (by omega))
    exact H.gv_zero hG Y hC ht re (by omega) (live_ts hτ) ((tk _ _ _ ht τ k hk T hT).2.1 h6 hτ)
  | wave7 ht h7 =>
    obtain ⟨σ, e, H⟩ := J.batch hC ht
    rw [e]
    refine upList_congr ((lin_accPoints _ _ _).less_smul (ofP_zero (byTry_zero _ fun τ hτ _ => ?_)) _ o)
    obtain ⟨k, hk, T, hT, H⟩ := H.tries τ (told_of_ts ht re (live_ts hτ) (by omega))
    rw [Crowd.gv, gvOf_live hτ, Option.getD_some]
    exact (H.done_zero hG Y hC ht re (by omega) (live_ts hτ) ((tk _ _ _ ht τ k hk T hT).2.2 h7 hτ)).1
  | @wave8 S key K ht h8 =>
    obtain ⟨σ, e, H⟩ := J.batch hC ht
    rw [e]
    refine congrArg (fun v => ({ toCoordinator := v } : Message G)) ((lin_signZs _ _).less_smul (ofQ_zero (byTry_zero _ fun τ hτ n => ?_)) _ o)
    obtain ⟨hτ, ha⟩ := List.mem_filter.1 hτ
    obtain ⟨k, hk, T, hT, H⟩ := H.tries τ (told_of_ts ht re (live_ts hτ) (by omega))
    have hb : C.t matches .batch .. := by rw [ht]
    have tag := re.vouched 7 (by omega) i (by rw [Crowd.echo_batch hb (by decide) le_rfl]; exact old_of_reached re (by rw [ht]; rfl))
    have a7 : C.at (d.upto (C.len + 7)) = 7 := Crowd.at_upto (by omega)
    have e3 : C.rep (d.upto (C.len + 7)) 3 = C.rep d 3 := Crowd.rep_pre (d.pre_upto _) (by omega) (by decide)
    have h3 := (H.sent i _ tag (re.under.upto 7)).2.2 a7 (by rw [Crowd.live_congr g key e3]; exact hτ)
    have hz := (H.done_zero hG Y hC ht re (by omega) (live_ts hτ) h3).2
    rw [decide_eq_true_eq, Crowd.acc, acc_live hτ, Crowd.gv, gvOf_live hτ, Option.getD_some, sum_congr rfl fun j _ => H.hotTrue j,
      sum_hot] at ha
    exact nth_of_zero (hz (by by_contra hn; rw [if_neg hn] at ha; exact zero_ne_one ha)) n
  | hand0 ht =>
    unfold handSent; dsimp only; split_ifs with hi
    · have hi' : i ∈ C.t.parties \ G.corrupt := mem_sdiff.2 ⟨hi, (mem_sdiff.1 re.seat).2⟩
      have H : cut (2960, 1312) (weightIn C.t.parties i • handHeld C.t i (γ C.no i) + γ C.no i .pad) = 0 := by
        rcases (J.hand hC ht).rest with ⟨i₀, -, hb, H⟩ | ⟨H, -⟩
        · exact H i hi' fun e => unbarred enters hG W hi (en (new_of_hand (W.tidy.ok hC) ht)) (e ▸ hb)
        · exact H i hi'
      exact congrArg (fun v => ({ sum := v } : Message G))
        ((Lin.cut (2960, 1312) (.add (.smul _ (lin_handHeld _ i)) (.name .pad))).less H o)
    · rfl
  | hand1 ht => exact upList_congr ((Lin.name .checkCoin).less ((J.hand hC ht).coin i) o)
  | hand2 ht h2 =>
    rcases (J.hand hC ht).rest with ⟨i₀, hi, hb, -⟩ | ⟨-, H, -⟩
    · have tag := re.vouched 1 (by omega) i₀ (by unfold Crowd.echo; rw [ht]; rwa [ht] at hi)
      exact absurd hb (unbarred enters hG W (mem_sdiff.1 hi).1 (W.entered_of_tag hC tag (re.under.upto 1)
        (new_of_hand (W.tidy.ok hC) ht)))
    · exact upList_congr ((Lin.fitSum _ _ (lin_handHeld _ i)).less (H i) o)

theorem stores_of (enters : Enters) : Stores := by
  intro G g w s ds p γ l C i d hG W J hC re _ key share o hs
  rcases Crowd.store_mem hs with ⟨ρ, ht, -, -, -, rfl, rfl⟩ | ⟨S, key', ρ, ht, h3, rfl, rfl⟩
  · rw [show (C.made g).committee = C.t.committee from rfl, show (C.made g).keyNo = C.of from rfl, ← (J.make hC ht).store i,
      keyStored, keyStored, ← cutL_apply, ← cutL_apply, ← cutL_apply, ← map_sub]
    refine congrArg _ (funext fun n => Prod.ext rfl ?_)
    show (o .tieMask n).2 - _ + _ + _ = (o .tieMask n).2 + _ + _ - _
    ring
  · rcases (J.hand hC ht).rest with ⟨i₀, hi, hb, -⟩ | ⟨-, -, H⟩
    · have tag := re.vouched 1 (by omega) i₀ (by unfold Crowd.echo; rw [ht]; rwa [ht] at hi)
      exact absurd hb (unbarred enters hG W (mem_sdiff.1 hi).1 (W.entered_of_tag hC tag (re.under.upto 1)
        (new_of_hand (W.tidy.ok hC) ht)))
    · rw [show (C.moved key' ρ).committee = ρ from rfl, show (C.moved key' ρ).keyNo = key'.keyNo from rfl,
        ← H i (re.rows _ _ _ ht h3.ge).1, handShare, handShare, ← cutL_apply, ← cutL_apply, ← cutL_apply, ← map_sub]
      exact congrArg _ (by rw [Pi.sub_apply]; abel)
end MoulinMajority.Adaptive
