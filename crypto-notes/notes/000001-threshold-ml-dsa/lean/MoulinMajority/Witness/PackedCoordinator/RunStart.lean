import MoulinMajority.Witness.PackedCoordinator.RunRest
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {t : Task G} {key : KeyInfo} {L : ℕ} {T : Table G} {δ : Row → ℕ → Pair}
variable (xs : List (Move G))

theorem γH_nonces {rH : ℕ → Broadcast G} {n : ℕ} (hn : n + 1 ≤ 17) : (γH t rH T δ (n + 1)).nonces = (rH (n + 1)).nonces := by
  rw [γH, γOf, build_fst_le t rH T _ le_rfl hn, build_fst_new]; rfl

theorem early_lock (ht : Ok t) (hold : t.parties = univ) (hC : G.corrupt = ∅) (ha : t.audits ≤ 64)
    (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    (hg : Goes t (γH t (rF g t key L T δ) T δ) 17) (hun : ¬ Unlucky t (values t (pointsOf t (oH t (rF g t key L T δ) T δ))))
    (hne : (Witness.hon t).Nonempty) {i : Party G} (hi : i ∈ t.signers) (w₀ : World G) (hL : w₀.runs.length = L) (s : State G)
    (hs : ∀ j ∈ Witness.hon t, (later G g).takes t j (s, false) = true) (hnb : w₀.runs.length + G.n ≤ G.maxRuns)
    (hcap : w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none)
    (hun0 : w₀.tables.lookup (ridK t (hv t (rF g t key L T δ) T δ)) = none) (m : CoordRuns G) :
    ∃ h' v' m' w', More.Goes g (More.listed xs fun _ => quietAct key) (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m
      ((1 + 1 : ℕ), (w₀, s)) (.inr (ended t (DK t (hv t (rF g t key L T δ) T δ) 18).reply, h', More.slot t L)) m'
      ((20 : ℕ), (w', s)) ∧ Stage t (rF g t key L T δ) T δ 18 h' v' ∧
      HalfK t T δ (hv t (rF g t key L T δ) T δ) (More.slot t L) 17 ∅ w' ∧ w'.committed = w₀.committed := by
  have hon : ∀ j, j ∈ Witness.hon t := fun j => by simp [Witness.hon, hold, hC]
  obtain ⟨k, hk⟩ := member_first t i
  rw [hk]
  obtain ⟨w, at', m₁, w₁, hgo, -, hH, hw₁, hpa₁⟩ := gather_startA g t T δ (hv t (rF g t key L T δ) T δ) xs
    (fun _ => quietAct key) 1 rfl hδ ht.task w₀ s hs hnb hcap hnamed hun0 {} (decide (0 = 0)) m
  rw [hL] at hH hw₁
  have hc₁ : (fun j => (at' j).1) = More.slot t L := funext fun j => (hH j (hon j)).2
  have hci : Set.InjOn (More.slot t L) (Witness.hon t) := fun a ha b hb e => by
    have := (hw₁.runs a ha).symm.trans (e ▸ hw₁.runs b hb)
    simpa [runK_seat] using congrArg (Option.map Run.party) this
  have hb : (fun j => (w j).body) = sd t (rF g t key L T δ) T δ 1 := funext fun j => by
    rw [(hH j (hon j)).1]
    simp only [sd, said, sentAt_one (show 1 ≤ 1 by omega)]
    rfl
  let r := fieldAt g t key (More.slot t L) {} (sd t (rF g t key L T δ) T δ (0 + 1)) 0
  let v' := viewP t {} 0 (quietAct key) (sd t (rF g t key L T δ) T δ (0 + 1)) r
  have hvr : v'.broadcast = (hv t (rF g t key L T δ) T δ 0).broadcast :=
    formed_r ht (by omega) hg hold (quietAct key) r (field_eq (v := ({} : View G)) ht ha (by omega) hg (fun e => absurd e (by omega)) (fun e => absurd e (by omega)))
  have hvp : v'.priv = (hv t (rF g t key L T δ) T δ 0).priv := viewP_p hC _ r rfl
  have hs1 : Stage t (rF g t key L T δ) T δ 1 { rounds := [(sd t (rF g t key L T δ) T δ 1, v')] } v' :=
    Stage.snoc (h := {}) (n := 0) rfl (fun m hm => absurd hm (Nat.not_lt_zero m)) hvr hvp rfl
  have hnon : 1 = 1 → ∀ j ∈ Witness.hon t, (hv t (rF g t key L T δ) T δ 0).broadcast.nonces j = .inl (More.slot t L j) ∧
      ∀ j' i, (hv t (rF g t key L T δ) T δ 0).broadcast.nonces j' = .inl i → i < w₁.runs.length := by
    intro _ j hj
    have hn : ∀ j', (hv t (rF g t key L T δ) T δ 0).broadcast.nonces j' = .inl (More.slot t L j') := fun j' => by
      show (γH t (rF g t key L T δ) T δ (0 + 1)).nonces j' = _
      rw [γH_nonces (by omega)]
      simp [rF, fieldsH, worded, fields0, hold, hC]
    refine ⟨hn j, fun j' i' hi' => ?_⟩
    rw [hn j'] at hi'
    obtain rfl := Sum.inl.inj hi'
    exact (List.getElem?_eq_some_iff.1 (hw₁.runs j' (hon j'))).1
  obtain ⟨h', v'', m', w', hgo', hs', hw', hpa', -⟩ := early_rest xs ht hold hC ha hδ hg hun hci hne hi s 16 1 (by omega) le_rfl
    _ v' w₁ m₁ hs1 hw₁ hnon
  rw [afterK_succ] at hgo'
  simp only [Witness.after, LK, List.range_zero, List.map_nil, PartySteps.after_nil, hk, PartySteps.after_fly_cons] at hgo'
  refine ⟨h', v'', m', w', ?_, hs', hw', hpa'.trans hpa₁⟩
  have e : (fun j => if 0 = 0 then move (.start j t) else move (.reply ((0 : Party G → ℕ) j) ({} : View G).broadcast (({} : View G).priv j)) : Party G → Coordinator G (Response G)) =
      fun j => move (.start j t) := funext fun j => if_pos rfl
  refine early_flyP t key ht.packed (n := 0) rfl (by rw [e]; exact hgo) (fun j _ => ⟨_, (hH j (hon j)).1⟩) (h₁ := {}) (by simp)
    (fun j => (at' j).1) rfl _ hb.symm (fieldAt_ok ha (by unfold Task.candidates; omega) 0) (fun h3 => absurd h3 (by decide))
    (fun h2 => absurd h2 (by decide)) ?_
  rw [hc₁]
  rw [← hvr] at hgo'
  exact hgo'
end MoulinMajority.Packed.CoordinatorWitness.Run
