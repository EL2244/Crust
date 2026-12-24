import MoulinMajority.Witness.PackedCoordinator.RunEarly
import MoulinMajority.Witness.PackedCoordinator.RunLock
open Moulin.Engine MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {t : Task G} {key : KeyInfo} {L : ℕ} {T : Table G} {δ : Row → ℕ → Pair}

abbrev rF (g : Oracles) (t : Task G) (key : KeyInfo) (L : ℕ) (T : Table G) (δ : Row → ℕ → Pair) : ℕ → Broadcast G :=
  fieldsH t L T δ (g (Ora.a key.rho))

theorem γH_rows {rH : ℕ → Broadcast G} {n : ℕ} (hn : n + 1 ≤ 17) : (γH t rH T δ (n + 1)).rows = (rH (n + 1)).rows := by
  rw [γH, γOf, build_fst_le t rH T _ le_rfl hn, build_fst_new]; rfl

theorem formed_r18 (a : CorruptReply G) : (formReply t false a (sd t (rF g t key L T δ) T δ 18) { word := 0 }).broadcast =
    (hv t (rF g t key L T δ) T δ 17).broadcast := by
  have hb : ∀ j, sd t (rF g t key L T δ) T δ 18 j = {} := fun j => by simp only [sd, said, sentAt_lock (show 18 ≤ 18 by omega)]
  show _ = γOf t (rF g t key L T δ) T (dithOf t δ) 18
  rw [γOf, build_other 17 18 (by omega)]
  simp only [formReply, hb]
  simp [rF, fieldsH, worded, fields0]
  rfl

variable (xs : List (Move G))

theorem early_step (ht : Ok t) (hold : t.parties = univ) (hC : G.corrupt = ∅) (ha : t.audits ≤ 64)
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hg : Goes t (γH t (rF g t key L T δ) T δ) 17) (hun : ¬ Unlucky t (values t (pointsOf t (oH t (rF g t key L T δ) T δ))))
    (hci : Set.InjOn (More.slot t L) (hon t)) (hne : (hon t).Nonempty) {i : Party G}
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 17) {h : RoundLog G} {v : View G} (hs : Stage t (rF g t key L T δ) T δ n h v)
    {w₀ : World G} (hw : HalfK t T δ (hv t (rF g t key L T δ) T δ) (More.slot t L) (n - 1) ∅ w₀)
    (hnon : n = 1 → ∀ j ∈ hon t, (hv t (rF g t key L T δ) T δ 0).broadcast.nonces j = .inl (More.slot t L j) ∧
      ∀ j' i, (hv t (rF g t key L T δ) T δ 0).broadcast.nonces j' = .inl i → i < w₀.runs.length) (s : State G) (m : CoordRuns G)
    {sm : Outgoing G (PartyState G)} {kk : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (hp : Witness.after t i (LK (hv t (rF g t key L T δ) T δ) n) = .send sm kk) :
    ∃ h' v' w' m', Stage t (rF g t key L T δ) T δ (n + 1) h' v' ∧
      HalfK t T δ (hv t (rF g t key L T δ) T δ) (More.slot t L) n ∅ w' ∧ w'.committed = w₀.committed ∧
      w'.runs.length = w₀.runs.length ∧ ∀ (y : Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ)) (m₂ : CoordRuns G) (σ₂ : ℕ × GameState G),
      More.Goes g (More.listed xs fun _ => quietAct key)
        (coordBeforeCommit t key (Witness.after t i (LK (hv t (rF g t key L T δ) T δ) (n + 1))) h' v' (More.slot t L)) m'
        ((n + 1 + 2 : ℕ), (w', s)) y m₂ σ₂ →
      More.Goes g (More.listed xs fun _ => quietAct key) (coordBeforeCommit t key (.send sm kk) h v (More.slot t L)) m
        ((n + 1 + 1 : ℕ), (w₀, s)) y m₂ σ₂ := by
  have hh := fieldsH_ok t L T δ (g (Ora.a key.rho))
  obtain ⟨w, at', m', w', hgo, hb, hws, hw', hpa, hl⟩ := gather_step (g := g) xs (fun _ => quietAct key) ht hold hC hδ hh hg
    (More.slot t L) hci hne hn1 hn rfl hs hw hnon s m
  obtain ⟨d0, hd0, -⟩ := (PMF.mem_support_map_iff _ _ _).1 (hδ t.roundingRow)
  have hd : (fun _ => d0 : Party G → Fin 64 → Pair) ∈ (each G.n fun _ => each 64 fun _ => dither t.roundingRow).support :=
    Chain.mem_each fun _ => hd0
  let h₁ : RoundLog G := if n = 1 then { h with streams := (quietAct key : CorruptReply G).streams, dither := fun _ => nth d0 } else h
  have hf₁ : h₁.rounds = h.rounds := by simp only [h₁]; split_ifs <;> rfl
  have hs₁ : Stage t (rF g t key L T δ) T δ n h₁ v := hs.of_flights hf₁
  let r := fieldAt g t key (More.slot t L) h₁ (sd t (rF g t key L T δ) T δ (n + 1)) n
  let v' := viewP t h₁ n (quietAct key) (sd t (rF g t key L T δ) T δ (n + 1)) r
  have hvr : v'.broadcast = (hv t (rF g t key L T δ) T δ n).broadcast := by
    rcases (show n + 1 ≤ 17 ∨ n = 17 by omega) with hn' | rfl
    · exact formed_r ht hn' hg hold (quietAct key) r (field_eq ht ha hn' hg (fun e => e ▸ hs₁) (fun e => e ▸ hs₁))
    · exact formed_r18 (g := g) (key := key) (L := L) (quietAct key)
  have hvp : v'.priv = (hv t (rF g t key L T δ) T δ n).priv := viewP_p hC _ r (hs₁.alike hn1 _).2
  have hs' : Stage t (rF g t key L T δ) T δ (n + 1) { h₁ with rounds := h₁.rounds ++ [(sd t (rF g t key L T δ) T δ (n + 1), v')] } v' :=
    Stage.snoc hs₁.len hs₁.get hvr hvp rfl
  refine ⟨_, v', w', m', hs', hw', hpa, hl, fun y m₂ σ₂ hnext => ?_⟩
  rw [afterK_succ, hp] at hnext
  simp only [PartySteps.after_fly_cons, PartySteps.after_nil] at hnext
  refine early_flyP t key ht.packed hs.len hgo hws (h₁ := h₁) ?_ (More.slot t L) (by simp [show n ≠ 0 by omega])
    (sd t (rF g t key L T δ) T δ (n + 1)) hb.symm (fieldAt_ok ha (by unfold Task.candidates; omega) n) (fun h3 => ?_) (fun h2 => ?_) ?_
  · by_cases e1 : n = 1
    · rw [if_pos e1]; exact ⟨fun _ => d0, hd, by simp only [h₁, if_pos e1]⟩
    · rw [if_neg e1]; simp only [h₁, if_neg e1]
  · subst h3
    exact audit_ok ht hC (by rw [γH_rows (by omega)]; rfl) h₁ v (hs.view.1.trans rfl)
  · subst h2
    exact squared_ok ht (fieldsH_three t L T δ _) hun hs₁
  · rw [← hvr] at hnext
    exact hnext
end MoulinMajority.Packed.CoordinatorWitness.Run
