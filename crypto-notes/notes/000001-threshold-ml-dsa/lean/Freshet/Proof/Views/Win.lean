import Freshet.Proof.Views.NotarizeObl
import Freshet.Proof.Views.RoH
/-! # Two locks: from the game to the core, key by key

The win of the game under the target key `κ`, on a state whose flag is down, is a win of the core with consent at the
answer (`win_transfer`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The game's last test for a finalization under key `κ`. -/
def finalMassK (few : State St → Bytes → Prop) (κ : ℕ) (a : Rho × Mat) (f : Forgery) (s : State St) (T : PTab St) :
    ℝ≥0∞ := if f.κ = κ then finalMass few a f s T else 0

theorem finalMass_le_sum (few : State St → Bytes → Prop) (a : Rho × Mat) (f : Forgery) (s : State St) (T : PTab St) :
    finalMass few a f s T ≤ ∑ κ ∈ range St.U, finalMassK few κ a f s T := by
  by_cases hk : f.κ < St.U
  · rw [Finset.sum_eq_single_of_mem f.κ (mem_range.2 hk) (fun κ _ hne => by simp [finalMassK, Ne.symm hne])]
    simp [finalMassK]
  · refine le_of_eq_of_le ?_ zero_le
    simp only [finalMass, valid]
    split
    · simp [lawWith_pure]
    · rw [mean_lawWith_seq]
      refine (mean_le _ fun r _ => ?_).antisymm zero_le
      simp [hk, lawWith_pure]

theorem accepts_via (a : Rho × Mat) (t : Vec 6 Fq) (m : Bytes) (sg : Sig) :
    (accepts (call : Bytes → Prg Out) 55 (PK.of a t) m sg).via (fun x => (call (Point.h x) : O St Out)) =
      accepts (hashH (St := St)) 55 (PK.of a t) m sg := by
  simp only [accepts, via_bind, via_verify, via_pure]; rfl

theorem bindingOf_msg {a : Rho × Mat} {s : State St} {T : PTab St} {w : ℕ} {m : Fin St.L} {bd : Core.Binding}
    (h : bindingOf a s T w = some (m, bd)) : ∃ M d q, fullOf s w = some (M, d, q) ∧ bd.msg = St.body M := by
  rw [bindingOf_eq] at h
  rcases hf : fullOf s w with _ | ⟨M, d, q⟩
  · rw [hf] at h; cases h
  · rw [hf] at h
    simp only [bindingVia] at h
    split at h
    · obtain ⟨salt, -, hs⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at hs
      exact ⟨M, d, q, rfl, by rw [← hs.2]⟩
    · cases h

/-- **The win under the target key is a win of the core.** -/
theorem win_transfer (a : Rho × Mat) (κ : ℕ) (b : Pair) (s : State St) (T : PTab St) (hG : Good a κ b s T) (bad : Prop)
    (f : Forgery) :
    finalMassK fewFinal κ a f s T ≤ coreMass Core.consentAnswer a f (absR St a κ b (s, T, bad)) := by
  simp only [finalMassK]
  split_ifs with hk
  · subst hk
    simp only [finalMass, valid, coreMass, absR, coreOf]
    rcases hks : s.keys f.κ with _ | k
    · simp [lawWith_pure]
    · simp only [Option.map_some]
      rw [mean_lawWith_seq, ← accepts_via, ro_h, mean_map]
      simp only [Core.wins, mean_lawWith_seq, mean_lawWith_pure]
      refine mean_mono _ fun r _ => ind_mono fun h => ⟨h.1.2.2, ?_⟩
      have hfew := h.2
      intro n e he hans bb hbb hmsg
      simp only [Option.mem_def] at he hbb
      split_ifs at he with hn
      · obtain ⟨nn, -, rfl⟩ := Option.map_eq_some_iff.1 he
        simp only [decide_eq_true_eq] at hans
        obtain ⟨p, hp, hop⟩ := hans
        simp only [hp, Option.map_some, Option.some.injEq] at hbb
        subst hbb
        -- the view of the binding is the view of its block
        have hv := slotView_view hp
        simp only [slotView] at hp
        split_ifs at hp with hx
        have hs := Classical.choose_spec hx
        rw [Option.some.inj hp] at hs
        obtain ⟨-, m, -, hbind⟩ := hs
        obtain ⟨M, d, q, hfq, hM⟩ := bindingOf_msg hbind
        obtain ⟨-, ⟨c, hqv⟩, -⟩ := fullOf_spec hfq
        have hview : St.view M = p.1 := hG.views _ _ _ _ _ hqv
        obtain rfl : M = f.M := by rw [← block_view hview, ← hM, hmsg, hv, ← h.1.2.1]; exact St.block_body _
        rw [hM, block_view hview] at hop
        simp only [fewFinal, Opened, finalizers] at hfew hop
        rw [hview] at hfew
        exact absurd hop (not_le.2 hfew)
  · exact zero_le

/-- **The win under the target key with few notarize votes is a win of the core with consent at binding.** -/
theorem win_transfer_notarize (a : Rho × Mat) (κ : ℕ) (b : Pair) (s : State St) (T : PTab St) (hG : Good a κ b s T)
    (bad : Prop) (f : Forgery) :
    finalMassK fewNotarize κ a f s T ≤ coreMass Core.consentBind a f (absR St a κ b (s, T, bad)) := by
  simp only [finalMassK]
  split_ifs with hk
  · subst hk
    simp only [finalMass, valid, coreMass, absR, coreOf]
    rcases hks : s.keys f.κ with _ | k
    · simp [lawWith_pure]
    · simp only [Option.map_some]
      rw [mean_lawWith_seq, ← accepts_via, ro_h, mean_map]
      simp only [Core.wins, mean_lawWith_seq, mean_lawWith_pure]
      refine mean_mono _ fun r _ => ind_mono fun h => ⟨h.1.2.2, ?_⟩
      have hfew := h.2
      intro n e he bb hbb hmsg
      simp only [Option.mem_def] at he hbb
      split_ifs at he with hn
      obtain ⟨nn, -, rfl⟩ := Option.map_eq_some_iff.1 he
      obtain ⟨p, hp, hpb⟩ := Option.map_eq_some_iff.1 hbb
      subst hpb
      simp only [slotView] at hp
      split_ifs at hp with hx
      have hs := Classical.choose_spec hx
      rw [Option.some.inj hp] at hs
      obtain ⟨hv, m, -, hbind⟩ := hs
      obtain ⟨M, d, q, hfq, hM⟩ := bindingOf_msg hbind
      obtain ⟨hq, ⟨c, hqv⟩, hD⟩ := fullOf_spec hfq
      have hview : St.view M = p.1 := hG.views _ _ _ _ _ hqv
      obtain rfl : M = f.M := by rw [← block_view hview, ← hM, hmsg, hv, ← h.1.2.1]; exact St.block_body _
      -- every honest notarize vote on the full digest is on the block
      have hsub : notarizers s p.1 d ⊆ univ.filter fun i => i ∉ St.C ∧ ∃ d c, s.v1 i (St.view f.M) = some (f.M, d, c) := by
        intro i hi
        obtain ⟨hic, Mi, ci, hiv⟩ := mem_notarizers.1 hi
        obtain ⟨e1, -⟩ := hG.consistent p.1 i q Mi f.M d ci c hic hq hiv hqv
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hic, d, ci, by rw [hview, hiv, e1]⟩
      simp only [fewNotarize] at hfew
      exact absurd (hD.trans (card_le_card hsub)) (not_le.2 hfew)
  · exact zero_le
end Freshet.Views
