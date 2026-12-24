import MoulinMajority.Witness.NonzeroKeyBeside.All
import MoulinMajority.Witness.Runs.CalmOf
/-! # The course of a batch and its load, with corrupt parties that follow the code -/
open Moulin.Engine MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Witness.Keyed.Beside
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof _root_.Common MoulinMajority.Witness.More
variable {G : Setup}

theorem load_all (hG : G.Ok) (g : Oracles) {t : Task G} (ht : t.Ok) (all : t.parties = univ) (i : Party G) (card : t.f + 1 ≤ #t.parties)
    (key : KeyInfo) (D₀ : Transcript G) (told : ℕ → Option (ℕ → Moulin.Fp)) {own : Party G → OutputShares} {K : ℕ → Vals}
    (line : ∀ j, own j .key - own j .keyMask = curve t.f K (G.point j)) : LCalm g t univ own (fun j => batchQ t key D₀ told j) 2 ∧
      ∀ j, lq g t univ own (fun j => batchQ t key D₀ told j) 2 j = .done (some (loaded g t key D₀ told (K 0))) := by
  set q := lq g t univ own fun j => batchQ t key D₀ told j
  have inj : Set.InjOn G.point (t.parties : Set (Party G)) := (point_injOn hG t.committee).mono (coe_subset.2 ht.1)
  have le : ∀ a ∈ t.parties, G.point a ≤ 128 := fun a _ => (point_le hG a).2
  have mem (j) : j ∈ t.parties := all ▸ mem_univ j
  choose F k hF sp bd hk using fun j => batchQ_shape t key D₀ told j
  have sh (j) : (F j).lists = true ∧ (F j).echo = t.parties := by
    obtain ⟨F', k', e, u⟩ : ∃ F' k', batchQ t key D₀ told j = .send F' k' ∧ F'.lists = true ∧ F'.echo = t.parties := ⟨_, _, rfl, rfl, rfl⟩
    cases e.symm.trans (hF j); exact u
  have h0 (j) : q 0 j = .send (F j) (k j) := lq_zero_of_fly g _ _ _ _ (hF j)
  have hi := mem_univ i
  have s0 : lateSpread univ (q 0) := ⟨i, hi, _, _, h0 i, sp i⟩
  have got (j l) : lateGot t univ own (q 0) j l = codeword t.f (cut (2816, 0) (curve t.f K (G.point l))) (G.point j) := by
    simp only [lateGot, if_pos s0, lateView, honest, formReply, decide_eq_true s0, if_true, h0 l, bd l, line l]
  choose c hc using fun j => fit_of_curve (s := t.parties) fun l _ => (got j l).trans (symbols_curve ..)
  choose k₂ e₂ hk₂ using fun j => spreadRest_fly t j (2816, 0) (c j) (loadTail t key (D₀.reply 4).word told)
  have h1 (j) : q 1 j = .send (listSent t j (2816, 0) (c j)) fun r l => some <$> k₂ j r l := by
    refine (lq_succ_of_fly g _ _ _ _ (h0 j)).trans ?_
    rw [hk j, fitted_some (hc j)]
    show (servedLog g (some <$> (spreadRest t j (2816, 0) 0 (c j) >>= loadTail t key (D₀.reply 4).word told))).2 = _
    rw [e₂]; rfl
  have ent (j) : ((listSent t j (2816, 0) (c j)).body (own j)).entry j = cat (ceilDiv 2816 (t.f + 1), ceilDiv 0 (t.f + 1))
      (codeword t.f (cut (2816, 0) (K 0)) (G.point j)) (curve t.f (fun _ => 0) (G.point j)) := by
    simp only [listSent, mem j, if_true, spread_own inj le (hc j) subset_rfl card _ K _ fun l _ => got j l, curve_zero_vals]
  have s1 : ¬ lateSpread univ (q 1) := by rintro ⟨j, -, f, k, e, s⟩; cases (h1 j).symm.trans e; cases s
  obtain ⟨c₁, hc₁⟩ := fit_of_curve (x := G.point) (s := t.parties) fun j _ => (ent j).trans (by rw [symbols_eq, cat_curve])
  have e₁ := (spread_list inj le hc₁ subset_rfl card (2816, 0) _ _ fun j _ => ent j).1
  have got₁ (j) : lateGot t univ own (q 1) j = fun l => ((listSent t l (2816, 0) (c l)).body (own l)).entry l := by
    funext l; simp only [lateGot, if_neg s1, lateView, honest, formReply, decide_eq_false s1, h1 l, mem l]; simp
  have h2 (j) : q 2 j = .done (some (loaded g t key D₀ told (K 0))) := by
    refine ((lq_succ_of_fly g _ _ _ _ (h1 j)).trans (by rw [hk₂, got₁, fitted_some hc₁]; rfl)).trans
      (congrArg (fun x : ℕ → Moulin.Fp => PartySteps.done (some { loaded g t key D₀ told (K 0) with maskedKey := x })) (funext fun n => ?_))
    refine (congrArg (fun v => (v n).1) e₁).trans ?_
    simp only [loaded, cut]; split_ifs <;> rfl
  have two {n} (u : n < 2) : n = 0 ∨ n = 1 := by omega
  refine ⟨⟨fun n u j _ => ?_, fun n u a _ b _ fa ka fb kb ea eb => ?_, fun n u a _ f' k' e b _ => ?_, fun n u j _ x k' e => ?_⟩, h2⟩
  · rcases two u with rfl | rfl
    exacts [⟨_, _, h0 j, subset_univ _, iff_of_true (sp j) s0⟩, ⟨_, _, h1 j, subset_univ _, iff_of_false Bool.false_ne_true s1⟩]
  · rcases two u with rfl | rfl
    · cases (h0 a).symm.trans ea; cases (h0 b).symm.trans eb; exact (sh a).2.trans (sh b).2.symm
    · cases (h1 a).symm.trans ea; cases (h1 b).symm.trans eb; rfl
  · rcases two u with rfl | rfl
    · cases (h0 a).symm.trans e; rw [bd, got, ← line]; exact if_pos (mem b)
    · cases (h1 a).symm.trans e; exact (congrFun (got₁ b) a).symm
  · rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · cases (h0 j).symm.trans e
    · cases (h1 j).symm.trans e
    · cases (h2 j).symm.trans e

theorem calm_all {t : Task G} {T δ r N κ} (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (hn : t.receivers = ∅) (hk : t.slots = 0) {i} (hi : i ∈ hon t)
    (calm : CalmC t T δ r N) (done : ∀ j, Witness.after t j (L t T δ r N) = .done κ) : Calm t T δ r N := by
  refine calm_of_done t T δ r hn (fun _ => κ) (fun j _ => done j) (fun n u j _ κ' e => ?_) (fun _ _ _ _ _ _ e => entry_earlyC t T δ r hT e hk) hk
  obtain ⟨m, k, e', -⟩ := calm.fly n u i hi
  have hs := congrArg shape e
  have hs' := congrArg shape e'
  simp only [Witness.after, shape_after, same_member t j i t.plan hk] at hs
  simp only [Witness.after, shape_after] at hs'
  cases hs.symm.trans hs'
theorem dith_mem (r : Row) : dith r ∈ (Moulin.Proof.dither r).support := by
  refine (PMF.mem_support_bind_iff ..).2 ⟨(dith r).1, Chain.mem_each fun i => ?_, (PMF.mem_support_bind_iff ..).2
    ⟨0, Chain.mem_each fun _ => Chain.zero_value _ Chain.zero_draw _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  simp only [dith]
  split_ifs with h
  · exact weight_value _ Chain.zero_draw one_draw h.2
  · exact Chain.zero_value _ Chain.zero_draw _
section
open Shared.Gauss
open Shared.Gauss.Live (fineOut fineBall)
def plainBall : Chal := fun k => if k.val = 0 ∨ 208 ≤ k.val then 1 else 0
theorem plain_ball : sampleInBall plainOut = plainBall := by
  have : ∀ k : Fin 256, sampleInBall plainOut k = plainBall k := by decide +kernel
  exact funext this
theorem plain_fails : ¬ Moulin.Proof.Filter plainBall := by
  have a : 1250 < times plainBall (Shared.Gauss.conj plainBall) 1 ^ 2 := by rw [times, Fin.sum_univ_def]; decide +kernel
  refine not_le.2 (a.trans_le ?_)
  exact single_le_sum (f := fun k => times plainBall (Shared.Gauss.conj plainBall) k ^ 2) (fun k _ => sq_nonneg _) (mem_filter.2 ⟨mem_univ _, by decide⟩)
/-- Each other input of μ and w₁ gives a challenge that fails the filter. -/
theorem filter_once (wt) (y : Bytes) (n : y.length = 832) (h : take 48 (table wt (.h y)) ≠ take 48 fineOut) :
    ¬ Moulin.Proof.Filter (sampleInBall (table wt (.h (take 48 (table wt (.h y)))))) := by
  have a : table wt (.h y) = plainOut := by
    rw [table_h, hashAt, if_neg (ne_of_len n len_msg)] at h ⊢
    split_ifs at h ⊢ with c
    exacts [absurd rfl h, rfl]
  rw [a, table_h, hashAt, if_neg (ne_of_len (len_take _) len_msg), if_neg (not_or.2 ⟨ne_of_len (len_take _) (len_point wt), take_ne (by decide) 47⟩), plain_ball]
  exact plain_fails
end
end MoulinMajority.Witness.Keyed.Beside
