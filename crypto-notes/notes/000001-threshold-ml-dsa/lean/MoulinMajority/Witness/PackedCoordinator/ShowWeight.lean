import MoulinMajority.Witness.PackedCoordinator.RunStart
import MoulinMajority.Witness.PackedCoordinator.ShowWseven
open Moulin.Engine MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {t : Task G} {key : KeyInfo} {L : ℕ} {T : Table G} {δ : Row → ℕ → Pair} {i : Party G}
  {Δ : Vals}

theorem HalfK.congr_c {Vw : ℕ → View G} {c c' : Party G → ℕ} {n : ℕ} {D' : Finset (Party G)} {w : World G}
    (hw : HalfK t T δ Vw c n D' w) (hc : ∀ j ∈ hon t, c' j = c j) : HalfK t T δ Vw c' n D' w :=
  ⟨fun j hj => by rw [hc j hj]; exact hw.runs j hj, hw.named, hw.table, hw.unseen, hw.tags⟩

variable (xs : List (Move G)) (A : ℕ → CorruptReply G)

theorem earlyW (hb : t.Batch) (ht : Ok t) (hold : t.parties = univ) (hiC : i ∈ G.corrupt) (ha : t.audits ≤ 64)
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (hR : ∀ j ∈ G.corrupt, j ∉ t.rounders)
    (hg : Goes t (γW t (Run.rF g t key L T δ) T δ i Δ) 16) (hnot : ¬ Test t (γW t (Run.rF g t key L T δ) T δ i Δ) 17)
    (hsq : (pastM t (γW t (Run.rF g t key L T δ) T δ i Δ) (oW t (Run.rF g t key L T δ) T δ i Δ) i 11 Δ).SquaresOk t
      (saidM t (γW t (Run.rF g t key L T δ) T δ i Δ) (oW t (Run.rF g t key L T δ) T δ i Δ) i 11 Δ 3))
    (hA : ActsW t (Run.rF g t key L T δ) T δ i Δ A) (hne : (hon t).Nonempty) (ik : Party G)
    (w₀ : World G) (hL : w₀.runs.length = L) (s : State G)
    (hs : ∀ j ∈ hon t, (later G g).takes t j (s, false) = true) (hnb : w₀.runs.length + G.n ≤ G.maxRuns)
    (hcap : w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ k ∉ G.corrupt, b.own.1.named k = none)
    (hun0 : w₀.tables.lookup (ridK t (hvW t (Run.rF g t key L T δ) T δ i Δ)) = none) (hsane : w₀.Sane Task.plan) (m : CoordRuns G)
    (d0 : Fin 64 → Pair) (hd0 : d0 ∈ (each 64 fun _ => dither t.roundingRow).support) :
    ∃ (c : Party G → ℕ) (h' : RoundLog G) (v' : View G) (m' : CoordRuns G) (w' : World G), (∀ j ∈ t.parties \ G.corrupt, c j = More.slot t L j) ∧
      StageW t (Run.rF g t key L T δ) T δ i Δ 17 h' v' ∧ h'.streams = 0 ∧ h'.dither = (fun _ => nth d0) ∧
      HalfK t T δ (hvW t (Run.rF g t key L T δ) T δ i Δ) c 16 ∅ w' ∧ w'.committed = w₀.committed ∧ w'.Sane Task.plan ∧
      ∀ (F : Finding G) (m₂ : CoordRuns G) (σ₂ : ℕ × GameState G),
        More.Goes g (More.listed xs A) (h'.discloseAndReplay t c) m' ((19 : ℕ), (w', s)) F m₂ σ₂ →
        More.Goes g (More.listed xs A) (coordBeforeCommit t key (t.plan.party t ik) {} {} 0) m ((1 + 1 : ℕ), (w₀, s))
          (.inl F) m₂ σ₂ := by
  have hh := Run.fieldsH_ok t L T δ (g (Ora.a key.rho))
  obtain ⟨k, hk⟩ := Witness.member_first t ik
  rw [hk]
  obtain ⟨hAm, hAk, hAs, hAC⟩ := hA (1 + 1) (by omega) (by omega)
  obtain ⟨w, at', m₁, w₁, hgo, hC, hH, hw₁, hpa₁, hsn₁⟩ := gather_startS g t T δ (hvW t (Run.rF g t key L T δ) T δ i Δ) xs A 1
    hAm hδ ht.setup ht.task w₀ s hs hnb hcap hnamed hun0 hsane {} (decide (0 = 0)) m
  rw [hL] at hH hw₁
  let c : Party G → ℕ := fun j => (at' j).1
  have hcW : ∀ j ∈ t.parties \ G.corrupt, c j = More.slot t L j := fun j hj => (hH j hj).2
  have hw₁' : HalfK t T δ (hvW t (Run.rF g t key L T δ) T δ i Δ) c 0 ∅ w₁ := Show.HalfK.congr_c hw₁ hcW
  have hci : Set.InjOn c (hon t) := fun a ha b hb e => by
    have := (hw₁'.runs a ha).symm.trans (e ▸ hw₁'.runs b hb)
    simpa [runK_seat] using congrArg (Option.map Run.party) this
  have hb1 : (fun j => (w j).body) = sW t (Run.rF g t key L T δ) T δ i Δ 1 := funext fun j => by
    by_cases hjC : j ∈ G.corrupt
    · rw [hC j hjC, hAC j hjC]; rfl
    · rw [(hH j (by simp [hon, hold, hjC])).1]
      simp only [sW, saidM, show (1 : ℕ) ≠ 11 by decide, false_and, if_false, said, sentAt_one (show 1 ≤ 1 by omega)]
      rfl
  let r := Run.fieldAt g t key c {} (sW t (Run.rF g t key L T δ) T δ i Δ (0 + 1)) 0
  let v' := Run.viewP t {} 0 (A (1 + 1)) (sW t (Run.rF g t key L T δ) T δ i Δ (0 + 1)) r
  have hvr : v'.broadcast = (hvW t (Run.rF g t key L T δ) T δ i Δ 0).broadcast :=
    formed_rW ht hold (by omega) (hg.mono (by omega)) (A (1 + 1)) r
      (fieldW_eq (v := ({} : View G)) ht ha hcW (by omega) (hg.mono (by omega)) (fun e => absurd e (by omega))
        (fun e => absurd e (by omega)))
  have hvp : v'.priv = (hvW t (Run.rF g t key L T δ) T δ i Δ 0).priv := viewP_pW _ hAk hAs r rfl
  have hs1 : StageW t (Run.rF g t key L T δ) T δ i Δ 1 { rounds := [(sW t (Run.rF g t key L T δ) T δ i Δ 1, v')] } v' :=
    StageW.snoc (h := {}) (n := 0) rfl (fun m hm => absurd hm (Nat.not_lt_zero m)) hvr hvp rfl
  have hnon : 1 = 1 → ∀ j ∈ hon t, (hvW t (Run.rF g t key L T δ) T δ i Δ 0).broadcast.nonces j = .inl (c j) ∧
      ∀ j' k', (hvW t (Run.rF g t key L T δ) T δ i Δ 0).broadcast.nonces j' = .inl k' → k' < w₁.runs.length := by
    intro _ j hj
    have hn : ∀ j', (hvW t (Run.rF g t key L T δ) T δ i Δ 0).broadcast.nonces j' =
        if j' ∈ t.parties \ G.corrupt then .inl (More.slot t L j') else .inr 0 := fun j' => by
      have e1 : (hvW t (Run.rF g t key L T δ) T δ i Δ 0).broadcast = γW t (Run.rF g t key L T δ) T δ i Δ (0 + 1) := rfl
      rw [e1, show γW t (Run.rF g t key L T δ) T δ i Δ (0 + 1) = Run.γH t (Run.rF g t key L T δ) T δ (0 + 1) from
        γM_low (show 0 + 1 ≤ 10 by omega), Run.γH_nonces (show 0 + 1 ≤ 17 by omega)]
      simp only [Run.rF, Run.fieldsH, Run.worded, Function.update_of_ne (show (0 + 1 : ℕ) ≠ 7 by decide), Run.fields0,
        show 0 + 1 ≤ 1 by omega, if_true]
    refine ⟨by rw [hn j, if_pos (show j ∈ t.parties \ G.corrupt from hj), hcW j hj], fun j' k' hk' => ?_⟩
    rw [hn j'] at hk'
    by_cases hj' : j' ∈ t.parties \ G.corrupt
    · rw [if_pos hj'] at hk'
      obtain rfl := Sum.inl.inj hk'
      rw [← hcW j' hj']
      exact (List.getElem?_eq_some_iff.1 (hw₁'.runs j' hj')).1
    · rw [if_neg hj'] at hk'; cases hk'
  obtain ⟨h', v'', m', w', hs', hk', hd', hw', hpa', -, hsn', hgo'⟩ := early_restW xs A hb ht hold hiC ha hδ hR hg hnot hsq hA hcW
    hci hne ik s d0 hd0 15 1 (by omega) le_rfl _ v' w₁ m₁ hs1 (fun h2 => absurd h2 (by omega)) hw₁' hsn₁ hnon
  refine ⟨c, h', v'', m', w', hcW, hs', hk', hd', hw', hpa'.trans hpa₁, hsn', fun F m₂ σ₂ hE => ?_⟩
  have e : (fun j => if 0 = 0 then move (.start j t) else move (.reply ((0 : Party G → ℕ) j) ({} : View G).broadcast (({} : View G).priv j)) :
      Party G → Coordinator G (Response G)) = fun j => move (.start j t) := funext fun j => if_pos rfl
  have hgo'' := hgo' F m₂ σ₂ hE
  rw [afterK_succ] at hgo''
  simp only [Witness.after, LK, List.range_zero, List.map_nil, PartySteps.after_nil, hk, PartySteps.after_fly_cons] at hgo''
  refine Run.early_flyP t key ht.packed (n := 0) rfl (by rw [e]; exact hgo) (fun j _ => ?_) (h₁ := {}) (by simp)
    c rfl _ hb1.symm (Run.fieldAt_ok ha (by unfold Task.candidates; omega) 0) (fun h3 => absurd h3 (by decide))
    (fun h2 => absurd h2 (by decide)) ?_
  · by_cases hjC : j ∈ G.corrupt
    · exact ⟨_, by rw [hC j hjC, hAC j hjC]⟩
    · exact ⟨_, (hH j (by simp [hon, hold, hjC])).1⟩
  · rw [← hvr] at hgo''
    exact hgo''
end MoulinMajority.Packed.CoordinatorWitness.Show
