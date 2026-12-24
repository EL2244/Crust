import Rime.Witness.Controls.TightWalk
/-! # Rime: T corrupt parties forge at 3 of 5, the theorem -/
open Common.Hop Rime.Model Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Witness.Controls.Tight
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Shared.Games.Roster.Core.Wit (path_bind_iff path_map_iff chance_one)
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n} {c : Ora (signer ρ W) ⊕ Move ρ W → Bool} {a b : ℕ}
attribute [local irreducible] Cost Bud in
theorem taken_calls (few : ρ.n ≤ 5) (h : Weighs c a b) (u D vk) : Bud c a b (taken u D vk) 11 3000 := by
  have wd : (Masked.setting ρ W).width ≤ 37 := Whole.width_lt few
  have vw (V k es) : Cost 38 (view (T := signer ρ W) V k es) := (cost_view V k es).mono (by omega)
  have pc (sid) : Cost 2405 (every (W := W) u sid) := by
    unfold every
    exact (Cost.bind (Cost.mapM (Nat.le_add_left ..) fun _ => cost_piece ..) fun _ => Cost.bind (cost_test _) fun _ => .pure0 _).mono (by omega)
  have sg (y j c m) : Cost 0 (signed (W := W) y j c m) := cost_need _
  have dl (pid) (j : Party (setting ρ W)) : Cost 37 ((above j).mapM fun k => H (T := signer ρ W) (.dealDigest pid j k (zeros (W := W) j k))) :=
    Cost.mono (Cost.mapM (G := Masked.setting ρ W) (n := 1) (len_above _) fun _ => cost_H _) (by omega)
  have tw (k ek vw₂ sid j) : Cost 6 (toward (W := W) k ek vw₂ sid j) := by
    unfold Cost
    exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩⟩⟩
  have im (vw₂ im j) : Cost 1 (images (W := W) vw₂ im j) := by unfold Cost; exact ⟨by simp, fun _ => trivial⟩
  unfold taken
  dsimp only
  iterate 2 split; swap; · exact bud_throw ..
  split
  · exact bud_throw ..
  refine bud_go h fun _ => bud_go h fun r => ?_
  split; swap; · exact bud_throw ..
  refine bud_go h fun r => ?_
  split; swap; · exact bud_throw ..
  refine bud_run h (cost_H _) fun pid => bud_run h (cost_five few fun j => Cost.bind (cost_H _) fun _ =>
    Cost.bind (dl ..) fun _ => .pure0 _) fun e₁ => bud_go h fun r => ?_
  split; swap; · exact bud_throw ..
  refine bud_go h fun r => ?_
  split; swap; · exact bud_throw ..
  refine bud_run h (vw ..) fun vw₁ => bud_run h (cost_five few fun j => Cost.bind (cost_H _) fun _ => Cost.bind (cost_H _) fun _ =>
    Cost.bind (sg ..) fun _ => .pure0 _) fun e₂ => bud_go h fun r => ?_
  split; swap; · exact bud_throw ..
  refine bud_go h fun r => ?_
  split; swap; · exact bud_throw ..
  refine bud_run h (vw ..) fun vw₂ => bud_run h (cost_H _) fun r => bud_run h (cost_expand _) fun A => bud_run h (pc _) fun E =>
    bud_run h (cost_five few fun j => tw ..) fun x => bud_run h (cost_five few fun j => tw ..) fun x' =>
    bud_run h (cost_five few fun j => im ..) fun o => bud_go h fun r => ?_
  iterate 3
    split; swap; · exact bud_throw ..
    refine bud_go h fun r => ?_
  split; swap; · exact bud_throw ..
  refine bud_run h (Cost.bind (cost_H _) fun _ => cost_H _) fun gid => bud_run h (cost_five few fun j => Cost.bind (cost_H _) fun _ =>
    Cost.bind (sg ..) fun _ => .pure0 _) fun seals => bud_run h (n := 3) ?_ fun ct => ?_
  · unfold Cost; exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩
  · unfold Bud; trivial
theorem winner_calls (few : ρ.n ≤ 5) (h : Weighs c a b) (u D d vk) : Law.Calls c (winner u D d vk) (11 * b + 3000 * a) :=
  calls_add (m := 0) (taken_calls few h u D vk) fun _ => trivial
theorem forge : Forge := by
  intro ρ hρ n W u w ps hu hh hC D uD hD d k least weak e hN hR hq
  obtain ⟨few, t⟩ := (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 5 ∧ 1 ≤ ρ.t) ρ hρ
  have calls (vk) : Law.Calls Sum.isLeft (winner u D d vk) (2 ^ 12) := Law.calls_mono (winner_calls few weighs_calls u D d vk) (by decide)
  refine ⟨by rw [hC, Fin.card_Iio, hu], fun vk => winner_calls few weighs_moves u D d vk, calls, ?_⟩
  rw [winOrEqual, host_plain]
  refine chance_one ?_
  rintro g ⟨y, ⟨⟨f, m⟩, s⟩, c₀, c₁, c₂⟩
  obtain ⟨seed, e₀, hv⟩ := path_opening c₀
  obtain ⟨c₁, le⟩ := tally c₁
  unfold winner at c₁
  erw [serve_map] at c₁
  obtain ⟨⟨v, s'⟩, c₃, q⟩ := path_map_iff.1 c₁
  cases q
  have := walk (w.fits g) t n hu hh hC D uD hD hN hR least weak e seed y.1 hv v _ (e₀ ▸ c₃)
  obtain ⟨z, c₄, q⟩ := path_map_iff.1 c₂
  cases v with
  | ok f => rw [this m (by have := le _ (calls _); omega) _ c₄] at q; cases q
  | error b => rw [decide_eq_true (show _ = _ from this.2.resolve_right (·.1 ps)), Bool.or_true] at q; cases q
theorem met : Met := by
  refine ⟨rows[16], allowed_of_listed (List.getElem_mem _), rfl, rfl, rfl, ?_⟩
  let F := toyF ((rows[16].vp1, 256), rows[16].vp2, 256) (fun _ => dvWidth) fun _ => 0
  let h : Fin rows[16].n := ⟨4, by decide⟩
  let u : Fin rows[16].n := ⟨3, by decide⟩
  have fit := rowToy_live rows[16] (allowed_of_listed (List.getElem_mem _)) (Iio u) h F (fun _ _ => use_piece ..) fun _ _ _ => use_id ..
  refine ⟨toyWorld _ (Iio u) h F, u, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl, fun _ => rfl, fun _ _ => rfl,
    spare_toy (by decide)⟩, ⟨fun _ _ => 0, fit.piece, fun E i S _ z => ?_⟩, rfl, rfl, rfl,
    ⟨⟨{u, h}, (by decide : #({3, 4} : Finset (Fin 5)) = 2)⟩, mem_insert_self .., mem_insert_of_mem (mem_singleton_self _)⟩,
    ⟨⟨rec0 (rowToy rows[16] (Iio u) h F), [], [], []⟩⟩, fun _ _ e => e⟩
  have : shareOf E i S = 0 := sum_eq_zero fun D _ => by
    by_cases m : i ∈ D.1
    · simp [m]
    · obtain ⟨_, _, e⟩ := z D m; rw [e, scaled_zero, smul_zero]
  rw [this]; exact fit.check i S.1
/-- The control and its premises. -/
theorem thresholdForges : Forge ∧ Met := ⟨forge, met⟩
end Rime.Witness.Controls.Tight
