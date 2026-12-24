import MoulinHelped.Witness.Fast.KeyStart
import MoulinHelped.Witness.Fast.ReadyDuoC
import MoulinHelped.Witness.Fast.VerBatch
import MoulinHelped.Witness.Fast.VerKeepers
import MoulinHelped.Witness.Fast.VerSide
import MoulinHelped.Witness.Runs.MoreSigAll
import MoulinHelped.Witness.Specs.WitMoreSpec
open Common.Hop MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Witness (hon PathN runAt)

attribute [local irreducible] pickOffset least in
theorem pick_at (r : Row) (A : Mat) (mu : Bytes) (wt : Digits) : fixed Chain.table (pickOffset r hash A mu wt) =
    PMF.pure (some ⟨least r A wt 0, take 48 Chain.full, 0⟩) := by
  rw [fixed_eval _ (noDraw_steer' r A mu wt)]
  exact congrArg PMF.pure (steer_const _ (fun _ => rfl) r A mu wt)

theorem verifies_at {G : Setup} {bad : Bool} (hD : Duo G) (room : 6 ≤ G.maxRuns ∧ 0 < G.maxKeys ∧ 0 < G.maxBatches ∧ 2 ≤ G.maxAttempts) (j₀ h₂ : Party G)
    (e₀ : j₀ ∉ G.corrupt ∧ G.point j₀ ∈ ({1, 2} : Finset ℕ)) (e₂ : h₂ ∉ G.corrupt ∧ G.point h₂ ∉ ({1, 2} : Finset ℕ))
    (hmk : (Task.keygen 0 : Task G).Ok) (hok' : ∀ key : KeyInfo, key.committee = 0 → (Task.batch (G.members 0) key sizeD : Task G).Ok)
    (hbad : ∀ key, if bad then #G.corrupt = 1 ∧ G.corrupt ⊆ (Task.batch (G.members 0) key sizeD : Task G).signers else G.corrupt = ∅) :
    ShortVerifies bad := by
  have hG := hD.1
  have on0 (j : Party G) : j ∈ G.members 0 := by rw [hD.2.2.1]; exact mem_univ j
  have hc3 : #(hon (Task.keygen 0 : Task G)) ≤ 3 := (card_le_univ _).trans (by rw [Fintype.card_fin, hD.2.1])
  have hneK : (hon (Task.keygen 0 : Task G)).Nonempty := ⟨j₀, mem_sdiff.2 ⟨on0 _, e₀.1⟩⟩
  set g := Chain.table
  have hH : ∀ y, g (Ora.h y) = Chain.full := fun _ => rfl
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := More.key_table hG (Task.keygen 0 : Task G) hmk rfl δ
  obtain ⟨n, key, w, s, ⟨xs, hp⟩, hk⟩ := key_reachedN hG (Task.keygen 0 : Task G) rfl hmk hneK (by omega) room.2.1 hδ hT
  obtain ⟨hst, ⟨u, hu⟩, hpass, hmet, hhome⟩ := start_of_keyed G g 0 _ T δ n key w s xs sizeD hG rfl room.2.2.1
    (by omega) hp hk
  have hneB : (hon (Task.batch (G.members 0) key sizeD : Task G)).Nonempty := hneK
  obtain ⟨ys, z₁, c, r, p, w', s', Dr, said, T', rr, N, x, hpN, hstep, hDt, hmet', hrecs, -, ⟨pool, hall⟩, ⟨hPl, hTC⟩, hN3, hruns, htab,
    hsuf, hx0, htold⟩ := batch_readyZ g hneB hG (hok' key hhome) rfl rfl hst (by rw [hhome]; exact hu) hpass
  set t : Task G := Task.batch (G.members 0) key sizeD with ht_def
  have hPall : PathN g Play.init (xs ++ ys ++ [.online (.next c r p)]) (w', (s', false)) :=
    PathN.append g (PathN.append g hp hpN)
      ⟨Path.single g hstep, fun x hx => by rw [List.mem_singleton.1 hx]; exact noWave_next _ _ _⟩
  have hinv0 : Approvals.Core.Inv ((Play.init : Play G).1, (Play.init : Play G).2.1) :=
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  have hside : s'.fast = {} := side_pathN hG hPall hinv0 rfl
  have hwv0 : s'.sessions = [] := More.waves_pathN hG hPall hinv0
  have hmet0 : s'.attemptsSpent = 0 := hmet'.trans hmet
  have hhon : ∀ j ∉ G.corrupt, j ∈ hon t := fun j hj => mem_sdiff.2 ⟨on0 j, hj⟩
  have : Nonempty (OnlineRun G) := ⟨(hall j₀ (hhon _ e₀.1)).choose_spec.choose⟩
  choose! ci ai hci hseat hdg hkept hkey hA hi0 hg hnx hpt using fun j (hj : j ∉ G.corrupt) => hall j (hhon j hj)
  replace hkey := hkey j₀; replace hA := hA j₀; replace hi0 := hi0 j₀
  have hkey := hkey e₀.1; have hA := hA e₀.1; have hi0 := hi0 e₀.1
  set l := (t.signers \ G.corrupt).sort (· ≤ ·) with hl
  set v3 : Party G → Vals := fun j => if j ∈ G.corrupt then 0 else v3Of g (ai j) pool [] with hv3
  set rx : Vals := ∑ j ∈ t.signers, v3 j with hrx
  have hlen : l.length ≤ 2 := by
    have := Task.Ok.keepers_card (S := G.members 0) (key := key) (K := sizeD) hG (hok' key hhome)
    rw [hl, length_sort]
    exact (card_le_card sdiff_subset).trans (this.trans_le (by rw [show G.threshold _ = G.threshold 0 by rw [← hhome], hD.2.2.2.1]))
  obtain ⟨zs, s'', hpw, htag, hrec, hrep, hwv, -, hother, -, hmarks, -, hruns'⟩ := keepers_waveV g hH key (g (Ora.a key.rho))
    Dr [] ci ai (fun _ => pool) w' false rx l s' (sort_nodup _ _) (fun j hj => by
      have hj' := (mem_sort _).1 hj
      have hc := (mem_sdiff.1 hj').2
      exact ⟨hci j hc, hseat j hc, hdg j hc, hkept j hc, hkey, hA, hi0, by rw [hDt]; exact (mem_sdiff.1 hj').1,
        hg j hc, hpt j hc, hnx j hc⟩)
    (by omega) (by rw [hside]; nofun)
  have hreach : Witness.Reached g (w', (s'', false)) := ⟨_, path_append g hPall.1 hpw⟩
  have hreach' : Witness.Reached g (w', (s', false)) := ⟨_, hPall.1⟩
  have hsane : w'.Sane Task.plan := More.sane_reached hG hreach'
  obtain ⟨c₀, -, hin, -⟩ := hk.line
  obtain ⟨v, hv⟩ : ∃ v, (j₀, key, v) ∈ s''.stored := ⟨_, by rw [hrec]; exact hrecs _ (hin j₀ (mem_sdiff.2 ⟨on0 _, e₀.1⟩))⟩
  obtain ⟨no, hno⟩ := List.getElem?_of_mem hv
  obtain ⟨mu, hmu⟩ : ∃ mu : Bytes, Hop.eval g (digest hash (key.pk (g (Ora.a key.rho))) ([] : Bytes)) = mu := ⟨_, rfl⟩
  rw [hmu] at hwv
  obtain ⟨hp0, hp0e⟩ : ∃ q : Pick, (⟨least t.row (g (Ora.a key.rho)) (enc' 14 fun k => ((0 : Vals) k).2 +
    pool.on [0] 0 k) 0, take 48 Chain.full, 0⟩ : Pick) = q := ⟨_, rfl⟩
  refine ⟨G, g, (w', (s'', false)), no, (j₀, key, v), 4, 0, firstDg Dr [], [], mu, pool, x, hp0, 0, j₀,
    fun k j => if k = 1 then v3 j else 0, 0, rx, 0, fun j => (ai j).own.2, ?_⟩
  dsimp only
  rw [tbD_eq hhome]
  have hub0 : hubOf (0 : Vals) = (0 : OutputShares) := funext fun n => by unfold hubOf; split_ifs <;> rfl
  have hdt : (firstDg Dr []).task = t := hDt
  have hhelp : h₂ ∉ t.signers := fun h => e₂.2 (mem_filter.1 h).2
  have hk0 : j₀ ∈ t.signers \ G.corrupt := mem_sdiff.2 ⟨mem_filter.2 ⟨on0 _, e₀.2⟩, e₀.1⟩
  have hentry : (key.keyNo, firstDg Dr [], ([] : Bytes), mu) ∈ s''.sessions := by
    rw [hwv, hwv0, List.append_nil]; exact List.mem_map.2 ⟨j₀, List.mem_reverse.2 ((mem_sort _).2 hk0), rfl⟩
  have hsigned : s''.Signed (firstDg Dr []) := fun j hj => .inr (hmarks j ((mem_sort _).2 (by rw [hdt] at hj; exact hj)))
  have hsum3 : ((∑ j ∈ t.signers, if 3 = 1 then v3 j else 0) +
      ((sentShut t j₀ (fun τ' => if τ' = 0 then some hp0.c else none) [0] rx 0).body (hubOf 0)).sum) = 0 := by
    rw [hub0, sentShut_zero t j₀ _ [0] rx 0 0 rfl rfl (fun _ _ => rfl) (fun τ hτ => by
      rw [List.mem_singleton.1 hτ, ← hp0e]; rfl)]
    simp
  have hdy : ∀ n, More.dy w' (firstDg Dr []) n = 0 := fun n => dy_zeroC hTC rfl hPl hsane hN3
    (fun j hj => hruns j (hhon j hj)) htab hdt (hsuf.trans (List.suffix_cons _ _)) n rfl
  have hok : Hop.eval g (verify hash (key.pk (g (Ora.a key.rho))) []
      ⟨hp0.ct, fun k => (((((∑ j ∈ t.signers, if 3 = 1 then v3 j else 0) +
        ((sentShut t j₀ (fun τ' => if τ' = 0 then some hp0.c else none) [0] rx 0).body (hubOf 0)).sum) k).1.val : ℕ) : Fq) +
        More.dy w' (firstDg Dr []) (2816 * candidateOf t ((firstDg Dr []).reply 3) 0 + k) + (rounded t x 0).1 k +
        Chain.shiftOf hp0.k k, fun _ => false⟩) := by
    have hct : hp0.ct = take 48 Chain.full := by rw [← hp0e]
    rw [hct]
    refine More.verify_short _ _ ?_
    have hz : (fun k : Fin (5 * 256) => (((((∑ j ∈ t.signers, if 3 = 1 then v3 j else 0) +
        ((sentShut t j₀ (fun τ' => if τ' = 0 then some hp0.c else none) [0] rx 0).body (hubOf 0)).sum) k).1.val : ℕ) : Fq) +
        More.dy w' (firstDg Dr []) (2816 * candidateOf t ((firstDg Dr []).reply 3) 0 + k) + (rounded t x 0).1 k +
        Chain.shiftOf hp0.k k) = 0 + Chain.shiftOf hp0.k := by
      funext k
      rw [hsum3, hdy, More.rounded_zero t hx0]
      simp
    rw [hz]; exact Chain.small_shift _
  have hpick : fixed g (pickOffset t.row hash pool.A mu (enc' 14 fun k => ((0 : Vals) k).2 + pool.on [0] 0 k)) =
      PMF.pure (some hp0) := by
    rw [pick_at, hA, hp0e]
  refine ⟨hD, hbad key, hreach, hno, hhome, hok' key hhome, hdt, ⟨_, rfl, rfl, rfl⟩, hentry, hsigned,
    ?_, fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, fun k => ?_, fun onMu => ⟨More.gives_forged g hno onMu [] _ ?_,
      More.gives_forged g (s := { s'' with sessions := s''.sessions.filter (· ≠ (key.keyNo, firstDg Dr [], [], mu)) })
        (by exact hno) onMu [] _ ?_⟩⟩
  ·
    have hne : ∀ j ∈ l, ci h₂ ≠ ci j := by
      intro j hj e
      obtain ⟨hjk, hjc⟩ := mem_sdiff.1 ((mem_sort _).1 hj)
      have h1 := hci h₂ e₂.1; rw [e, hci j hjc] at h1
      have ha := Option.some.inj h1
      have hsj : h₂ = j := by rw [← hseat h₂ e₂.1, ← ha, hseat j hjc]
      rw [← hsj] at hjk; exact hhelp hjk
    have hlt : ci h₂ < s'.runs.length := by rcases List.getElem?_eq_some_iff.1 (hci h₂ e₂.1) with ⟨h, -⟩; exact h
    have hr := hother (ci h₂) hlt hne
    rw [hci h₂ e₂.1] at hr
    exact ⟨ai h₂, List.mem_of_getElem? hr, pool, by rw [hseat _ e₂.1]; exact hhelp, by rw [hdg _ e₂.1, hDt],
      hkept h₂ e₂.1, rfl, rfl, hpt h₂ e₂.1, by rw [hseat _ e₂.1]⟩
  ·
    obtain ⟨e, he, hes, hed, hel, hem, hlog, hfl, hown⟩ := hruns' j ((mem_sort _).2 hj)
    refine ⟨e, he, {}, { sum := rx }, {}, hes, congrArg (·.2) hown, by rw [hed, hDt], rfl, rfl, rfl,
      by rw [hlog]; simp [hv3, (mem_sdiff.1 hj).2], ?_, hem⟩
    rw [hfl, hDt, ← hp0e]; rfl
  ·
    have hj := hhon j (mem_sdiff.1 hj).2
    obtain ⟨κ, hκ, hκx⟩ := htold j hj
    refine ⟨runAt t T' (fun _ => 0) rr N j, ?_, More.log_long hsane hN3 (hruns j hj), κ, hκ, hκx⟩
    have hm := More.mate_runAt hsane hN3 (hruns j hj) hdt (hsuf.trans (List.suffix_cons _ _))
    rw [hm]; exact Option.mem_some_iff.2 rfl
  ·
    exact hpick
  · rw [hub0, (lin_sentW (G := G) pool.A [0] (pool.on [0])).map_zero]; simp
  · rw [hub0, (lin_sentGv t pool.maskedKey (fun τ' => if τ' = 0 then some hp0.c else none) [0] [0] 0).map_zero]; simp [hrx]; rfl
  · rw [hub0, (lin_sentAcc t j₀ (fun τ' => if τ' = 0 then some hp0.c else none) [0] rx).map_zero]; simp
  · have z : secretOf t.parties t.f (fun j => (ai j).own.2) (.nonce 0) = 0 := by
      rw [secretOf, through, Finset.sum_apply]
      refine sum_eq_zero fun j hj => ?_
      have := (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hj)))).2
      rw [Pi.smul_apply, hnx j this, smul_zero]
    rw [hsum3, z, ← hp0e]
    simp [scale, ringMul]
  · refine ⟨fun h => ?_, nofun⟩
    have := h.2 _ hentry rfl hsigned
    cases onMu <;> simp [← hmu] at this
  · refine ⟨fun _ => rfl, fun _ => ⟨hok, fun y hy => ?_⟩⟩
    obtain ⟨hy, hne⟩ := List.mem_filter.1 hy
    rw [hwv, hwv0, List.append_nil] at hy
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
    exact absurd rfl (of_decide_eq_true hne)

theorem short_verifies (bad : Bool) : ShortVerifies bad := by
  cases bad
  · exact verifies_at duo0_duo (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) mk0D_ok duo0_tb_ok fun _ => rfl
  · refine verifies_at duoC_duo (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) mkC_ok duoC_tb_ok
      fun key => ⟨rfl, fun j hj => ?_⟩
    rw [mem_singleton.1 hj]
    exact mem_filter.2 ⟨by rw [duoC_on0]; exact mem_univ _, show (0 : ℕ) + 1 ∈ ({1, 2} : Finset ℕ) by decide⟩
end MoulinHelped.Fast.Witness
