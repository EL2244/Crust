import MoulinMajority.Witness.PackedCoordinator.RunLock2
import MoulinMajority.Witness.PackedCoordinator.ShowWfive
import MoulinMajority.Witness.PackedCoordinator.ShowWfour
open Moulin.Engine MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {t : Task G} {key : KeyInfo} {L : ℕ} {rH : ℕ → Broadcast G} {T : Table G}
  {δ : Row → ℕ → Pair} {i : Party G} {Δ : Vals}

theorem pastW_low (hk : t.slots ≠ 0) {n : ℕ} (hn : n ≤ 10) : pastW t rH T δ i Δ n = Run.pastAt t rH T δ n := by
  unfold pastW Run.pastAt
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have hm' := List.mem_range.1 hm
  have hγ : ∀ e ≤ 10, γW t rH T δ i Δ e = Run.γH t rH T δ e := fun e he => γM_low he
  have hs : sW t rH T δ i Δ (m + 1) = Run.sd t rH T δ (m + 1) := by
    funext j
    simp only [sW, saidM, show m + 1 ≠ 11 by omega, false_and, if_false, said, Run.oH]
    rw [sentAt_congr j fun e he => hγ e (by omega)]
    show _ = (sentAt t (Run.γH t rH T δ) j (m + 1)).body (oOf t rH T (dithOf t δ) j)
    rw [show oW t rH T δ i Δ = oOf t rH T (dithOf t δ) from oM_eq hk]
  rw [hs, hγ (m + 1) (by omega)]

theorem γW_word {n : ℕ} (hn : n + 1 ≤ 17) (h11 : n + 1 ≠ 11) : (γW t rH T δ i Δ (n + 1)).word = (rH (n + 1)).word := by
  show (γM t rH T (dithOf t δ) i Δ (n + 1)).word = _
  rw [γM_fin (by omega) hn]
  simp only [replyM, if_neg h11]

theorem fieldW_eq (ht : Ok t) (ha : t.audits ≤ 64) {c : Party G → ℕ} (hcW : ∀ j ∈ t.parties \ G.corrupt, c j = More.slot t L j)
    {n : ℕ} (hn : n + 1 ≤ 17)
    (hg : Goes t (γW t (Run.fieldsH t L T δ (g (Ora.a key.rho))) T δ i Δ) 10) {h : RoundLog G} {v : View G}
    (h6 : n = 6 → StageW t (Run.fieldsH t L T δ (g (Ora.a key.rho))) T δ i Δ 6 h v)
    (h10 : n = 10 → StageW t (Run.fieldsH t L T δ (g (Ora.a key.rho))) T δ i Δ 10 h v) :
    Run.fieldAt g t key c h (sW t (Run.fieldsH t L T δ (g (Ora.a key.rho))) T δ i Δ (n + 1)) n =
      { Run.fieldsH t L T δ (g (Ora.a key.rho)) (n + 1) with
        word := (γW t (Run.fieldsH t L T δ (g (Ora.a key.rho))) T δ i Δ (n + 1)).word } := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  · rw [γW_word (by omega) (by omega)]
    simp only [Run.fieldAt, Run.fieldsH, Run.worded, Run.fields0, update_apply, show (0 + 1 : ℕ) ≠ 7 by decide,
      if_false, show 0 + 1 ≤ 1 by omega, if_true]
    congr 1
    funext j
    by_cases hj : j ∈ t.parties \ G.corrupt
    · simp only [if_pos hj, hcW j hj]
    · simp only [if_neg hj]
  · rw [γW_word (by omega) (by omega)]; rfl
  · rw [γW_word (by omega) (by omega)]
    simp only [Run.fieldAt, Run.fieldsH, Run.worded, Run.fields0, update_apply, Run.firstAudits_image ha]
    rfl
  · rw [γW_word (by omega) (by omega)]; rfl
  · rw [γW_word (by omega) (by omega)]; rfl
  · rw [γW_word (by omega) (by omega)]; rfl
  · rw [γW_word (by omega) (by omega)]
    simp only [Run.fieldAt, wordW (h6 rfl), pastW_low ht.packed (show 6 ≤ 10 by omega),
      Run.pastAt_fieldsH t L T δ _ le_rfl]
    rfl
  · by_cases h10' : n + 7 = 10
    · obtain rfl : n = 3 := by omega
      simp only [Run.fieldAt, clearW ht hg (h10 rfl)]
      rfl
    · rw [γW_word (by omega) (by omega)]
      simp only [Run.fieldAt, if_neg h10']
      simp only [Run.fieldsH, Run.worded, Run.fields0, update_apply, show n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≠ 7 by omega,
        show ¬ (n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ 1) by omega, show n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≠ 3 by omega, if_false]
variable (xs : List (Move G)) (A : ℕ → CorruptReply G)

theorem early_stepW (hb : t.Batch) (ht : Ok t) (hold : t.parties = univ) (hiC : i ∈ G.corrupt) (ha : t.audits ≤ 64)
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (hR : ∀ j ∈ G.corrupt, j ∉ t.rounders)
    (hg : Goes t (γW t (Run.rF g t key L T δ) T δ i Δ) 16)
    (hsq : (pastM t (γW t (Run.rF g t key L T δ) T δ i Δ) (oW t (Run.rF g t key L T δ) T δ i Δ) i 11 Δ).SquaresOk t
      (saidM t (γW t (Run.rF g t key L T δ) T δ i Δ) (oW t (Run.rF g t key L T δ) T δ i Δ) i 11 Δ 3))
    {c : Party G → ℕ} (hcW : ∀ j ∈ t.parties \ G.corrupt, c j = More.slot t L j)
    (hci : Set.InjOn c (hon t)) (hne : (hon t).Nonempty) {ik : Party G}
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 16) (hAm : (A (n + 1 + 1)).mute = ∅)
    (hAC : ∀ j ∈ G.corrupt, (A (n + 1 + 1)).said j = .sent (sW t (Run.rF g t key L T δ) T δ i Δ (n + 1) j))
    (hAk : (A (n + 1 + 1)).streams = 0) (hAs : ∀ j, (A (n + 1 + 1)).spoil j = ∅)
    {h : RoundLog G} {v : View G} (hs : StageW t (Run.rF g t key L T δ) T δ i Δ n h v)
    {w₀ : World G} (hw : HalfK t T δ (hvW t (Run.rF g t key L T δ) T δ i Δ) (c) (n - 1) ∅ w₀) (hsane : w₀.Sane Task.plan)
    (hnon : n = 1 → ∀ j ∈ hon t, (hvW t (Run.rF g t key L T δ) T δ i Δ 0).broadcast.nonces j = .inl (c j) ∧
      ∀ j' k, (hvW t (Run.rF g t key L T δ) T δ i Δ 0).broadcast.nonces j' = .inl k → k < w₀.runs.length) (s : State G) (m : CoordRuns G)
    {sm : Outgoing G (PartyState G)} {kk : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (hp : Witness.after t ik (LK (hvW t (Run.rF g t key L T δ) T δ i Δ) n) = .send sm kk)
    (d0 : Fin 64 → Pair) (hd0 : d0 ∈ (each 64 fun _ => dither t.roundingRow).support) :
    ∃ h' v' w' m', StageW t (Run.rF g t key L T δ) T δ i Δ (n + 1) h' v' ∧
      (h'.streams = if n = 1 then 0 else h.streams) ∧ (h'.dither = if n = 1 then fun _ => nth d0 else h.dither) ∧
      HalfK t T δ (hvW t (Run.rF g t key L T δ) T δ i Δ) (c) n ∅ w' ∧ w'.committed = w₀.committed ∧
      w'.runs.length = w₀.runs.length ∧ w'.Sane Task.plan ∧
      ∀ (y : Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ)) (m₂ : CoordRuns G) (σ₂ : ℕ × GameState G),
      More.Goes g (More.listed xs A)
        (coordBeforeCommit t key (Witness.after t ik (LK (hvW t (Run.rF g t key L T δ) T δ i Δ) (n + 1))) h' v' (c)) m'
        ((n + 1 + 2 : ℕ), (w', s)) y m₂ σ₂ →
      More.Goes g (More.listed xs A) (coordBeforeCommit t key (.send sm kk) h v (c)) m
        ((n + 1 + 1 : ℕ), (w₀, s)) y m₂ σ₂ := by
  have hh := Run.fieldsH_ok t L T δ (g (Ora.a key.rho))
  have hs' : Sized t := sizes G t ht
  obtain ⟨w, at', m', w', hgo, hbb, hws, hw', hpa, hl, hsn⟩ := gather_stepW (g := g) xs A hb ht hold hiC hδ hh hg
    (c) hci hne hn1 hn hAm hAC hs hw hsane hnon s m
  have hd : (fun _ => d0 : Party G → Fin 64 → Pair) ∈ (each G.n fun _ => each 64 fun _ => dither t.roundingRow).support :=
    Chain.mem_each fun _ => hd0
  let h₁ : RoundLog G := if n = 1 then { h with streams := (A (n + 1 + 1)).streams, dither := fun _ => nth d0 } else h
  have hf₁ : h₁.rounds = h.rounds := by simp only [h₁]; split_ifs <;> rfl
  have hs₁ : StageW t (Run.rF g t key L T δ) T δ i Δ n h₁ v := hs.of_flights hf₁
  let r := Run.fieldAt g t key (c) h₁ (sW t (Run.rF g t key L T δ) T δ i Δ (n + 1)) n
  let v' := Run.viewP t h₁ n (A (n + 1 + 1)) (sW t (Run.rF g t key L T δ) T δ i Δ (n + 1)) r
  have hvr : v'.broadcast = (hvW t (Run.rF g t key L T δ) T δ i Δ n).broadcast :=
    formed_rW ht hold (by omega) (hg.mono (by omega)) (A (n + 1 + 1)) r (fieldW_eq ht ha hcW (by omega) (hg.mono (by omega))
      (fun e => e ▸ hs₁) (fun e => e ▸ hs₁))
  have hvp : v'.priv = (hvW t (Run.rF g t key L T δ) T δ i Δ n).priv := viewP_pW _ hAk hAs r (hs₁.alike hn1 _).2
  have hs2 : StageW t (Run.rF g t key L T δ) T δ i Δ (n + 1)
      { h₁ with rounds := h₁.rounds ++ [(sW t (Run.rF g t key L T δ) T δ i Δ (n + 1), v')] } v' :=
    StageW.snoc hs₁.len hs₁.get hvr hvp rfl
  refine ⟨_, v', w', m', hs2, ?_, ?_, hw', hpa, hl, hsn, fun y m₂ σ₂ hnext => ?_⟩
  · show h₁.streams = _
    by_cases e1 : n = 1
    · simp only [h₁, if_pos e1, hAk]
    · simp only [h₁, if_neg e1]
  · show h₁.dither = _
    by_cases e1 : n = 1
    · simp only [h₁, if_pos e1]
    · simp only [h₁, if_neg e1]
  rw [afterK_succ, hp] at hnext
  simp only [PartySteps.after_fly_cons, PartySteps.after_nil] at hnext
  have hrows : (γW t (Run.rF g t key L T δ) T δ i Δ 3).rows = fun _ _ => false := by
    rw [show γW t (Run.rF g t key L T δ) T δ i Δ 3 = Run.γH t (Run.rF g t key L T δ) T δ 3 from γM_low (by omega),
      Run.γH_rows (show 2 + 1 ≤ 17 by omega)]
    rfl
  refine Run.early_flyP t key ht.packed hs.len hgo hws (h₁ := h₁) ?_ (c) (by simp [show n ≠ 0 by omega])
    (sW t (Run.rF g t key L T δ) T δ i Δ (n + 1)) hbb.symm (Run.fieldAt_ok ha (by unfold Task.candidates; omega) n)
    (fun h3 => ?_) (fun h2 => ?_) ?_
  · by_cases e1 : n = 1
    · rw [if_pos e1]; exact ⟨fun _ => d0, hd, by simp only [h₁, if_pos e1]⟩
    · rw [if_neg e1]; simp only [h₁, if_neg e1]
  · subst h3
    rw [hs.view.1]
    exact auditW ht.setup ht hs' hR hrows h₁
  · subst h2
    exact squaredW hs₁ hsq
  · rw [← hvr] at hnext
    exact hnext
end MoulinMajority.Packed.CoordinatorWitness.Show
