import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Joined.Proof.Pool.LayeredStep
-- A copy of `Glaze.Joined.Proof.Pool.Layered` at the constants of ML-DSA-87.
/-! # The game is the caller over the layers -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix Glaze.Game.Hybrid.Lay
open Finset hiding image
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {K : Keys Γ} {Qa Qs : ℕ} {k : Public}

def joinsOf (w : Log (pooled Γ ν)) : List (Sid × Order Γ) := w.events.filterMap fun | .step _ _ (.inr (.list id _ B)) _ _ => some (id, B) | _ => none
theorem joinsOf_add (w : Log (pooled Γ ν)) (i run x y n) : joinsOf (w.add (.step i run x y n)) = joined (joinsOf w) x := by
  rcases x with x | x
  · rfl
  · cases x <;> rfl
variable (C K k) in
/-- The state of the game against the states of the caller and the layers. -/
structure Match (g : Config (pooled Γ ν)) (T : Table Γ) (y : Log (pooled Γ ν) × (Party Γ.ρ → Own Γ)) (w : TopSt Γ) : Prop where
  log : g.log = y.1
  bad : g.log.Corrupt = (· ∈ C)
  holds : ∀ i ∉ C, Holds K k i (g.state i) (y.2 i)
  both : Both C K k (joinsOf g.log) (fun i => (g.state i).2) (g.shared, T) w
theorem sim_public {J rs z T w} (h : Both C K k J rs (z, T) w) (x) : Sim (ro laws) (top ν C Qa) (call x) T (oracles x) w
    fun a T b w => a = b ∧ Both C K k J rs (z, T) w := by
  have := sim_oracles' (ν := ν) (Qa := Qa) h none x
  unfold Sim at this ⊢; rw [lawWith_call] at this ⊢
  exact this.of_map_left
theorem sim_move (x : Move (pooled Γ ν)) {g T y w} (h : Match C K k g T y w) :
    Sim (ro laws) (top ν C Qa) ((model₂ Γ _ _ Qa Qs).answer x g) T (calling ν C Qa Qs k x y) w fun a T b w => a.1 = b.1 ∧ Match C K k a.2 T b.2 w := by
  obtain ⟨log, st, z⟩ := g; obtain ⟨_, own⟩ := y; obtain ⟨rfl, bad, holds, both⟩ := h
  dsimp only at bad holds both
  cases x with
  | oracle x => exact .map ((sim_public both x).mono fun _ _ _ _ e => ⟨e.1, rfl, bad, holds, e.2⟩)
  | corrupt i =>
    simp only [Model.answer, calling, show ¬ (model₂ Γ _ _ Qa Qs).corruptible log i from id, false_and, if_false]
    exact .pure ⟨rfl, rfl, bad, holds, both⟩
  | ideal c x =>
    simp only [Model.answer, calling, bad]
    by_cases hc : ∀ i ∈ c, i ∈ C
    · rw [if_pos hc]
      refine .map (sim_mid ?_)
      unfold Sim; rw [lawWith_sample]
      exact ((sim_ideal both Qa hc x).mono fun _ _ e => ⟨e.1, rfl, bad, holds, e.2⟩).map_left
    · rw [if_neg hc]
      refine .map_right (sim_mid ?_)
      have : upper ν C Qa (.ideal c x) w.2.1 = pure (none, w.2.1) := by rcases x with x | x | x <;> exact if_neg hc
      rw [this]; exact .pure ⟨rfl, rfl, bad, holds, both⟩
  | step i run x =>
    simp only [Model.answer, calling, bad]
    refine .ite Iff.rfl (fun m => ?_) fun _ => .pure ⟨rfl, rfl, bad, holds, both⟩
    refine .congr_left (Prog.Same.sample_pure _ _ _ _ _) (.map_right ?_)
    rw [← bind_pure (stepping ..)]
    obtain ⟨e, key, tg⟩ := holds i m.1
    have := sim_step (ν := ν) (Qa := Qa) m.1 run x key tg both (by
      rintro id S B rfl; convert m.2.1.1
      refine congrArg (List.filterMap · _) (funext ?_)
      rintro (⟨_, _, _ | x, _, _⟩ | _) <;> [rfl; (cases x <;> rfl); rfl])
    rw [← e] at this
    refine .seq (.serve_left (P := fun a T b w => a.1.1 = (b.1, []) ∧ Holds K k i a.1.2 b.2 ∧
      Both C K k (joined (joinsOf log) x) (update (fun i => (st i).2) i a.1.2.2) (a.2, T) w) (.map_left ?_)) ?_
    · refine .of_laws ((lawWith_via ..).trans (congrArg (lawWith · _ _) (?_ : _ = bot ν C (some i)))) rfl (Cp.mono this fun _ _ e => ⟨by rw [e.1], e.2⟩)
      funext y s
      cases y <;> simp only [under, bot, Scheme.link, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp] <;> rfl
    rintro ⟨⟨_, s⟩, z⟩ T b w ⟨rfl, e, h⟩
    refine .pure ⟨rfl, rfl, ?_, fun l hl => ?_, ?_⟩
    · rw [← bad]; funext l; simp [Log.Corrupt, Log.add]
    · by_cases a : l = i
      · subst a; simp only [update_self]; exact e
      · simp only [update, dif_neg a]; exact holds l hl
    · rw [joinsOf_add]; refine Rel.rounds h fun l _ => ?_
      by_cases a : l = i
      · subst a; simp only [update_self]
      · simp only [update, dif_neg a]
theorem top_key (a b) (w : TopSt Γ) : lawWith (top ν C Qa) (mid (.key a b)) w = .pure (if a ∈ C ∨ b ∈ C then w.2.2.2.1.pair a b else 0, w) := by
  refine (top_mid _ w).trans ?_
  simp only [upper, lawWith_map]
  rw [low_keyed C _ w.2.2.1 w.2.2.2]; simp only [keyHost, PMF.pure_map]
theorem sim_playing (A : Adversary (pooled Γ ν) (Forgery (types Γ))) (a d) (K : Keys Γ) (key : ∀ i, Keyed i (d.heldBy i)) :
    let k : Public := (a, image a.2 d.secret); let pub := (k, d.estimate ∅); let st := fun i => (dealt k d K i, fun _ => none)
    Sim (ro laws) (top ν C Qa) ((A (pub, fun i => if i ∈ C then some (st i) else none)).serve (model₂ Γ _ _ Qa Qs).answer
        ⟨⟨pub, C.toList.map .corrupt⟩, st, fun _ => none, {}⟩ >>= fun r => (model₂ Γ _ _ Qa Qs).unapproved 0 r.1 r.2) (fun _ => none)
      (playing ν C Qa Qs A a d) (fun _ => none, {}, {}, { K := K }, {}, {}) fun a _ b _ => a = b := by
  intro k pub st
  refine .right_pure (law_each_pure fun i => law_each_pure fun l => top_key i l _) ?_
  have : (fun i => if i ∈ C then some ((k, {}, { key := d.heldBy i, pair := fun l => if i ∈ C ∨ l ∈ C then pairs K i l else 0 }), fun _ => none)
      else none : Party Γ.ρ → Option (State₂ Γ)) = fun i => if i ∈ C then some (st i) else none := by
    funext i; split_ifs with c
    · simp only [c, true_or, if_true]; rfl
    · rfl
  have both (J) : Both C K k J (fun _ _ => none) ((fun _ => none, {}), fun _ => none) (fun _ => none, {}, {}, { K := K }, {}, {}) :=
    ⟨⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun z => by cases z <;> rfl⟩, rfl, ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, rfl⟩,
      fun i _ id => .empty ⟨rfl, fun e => e⟩ rfl ⟨short_zero, nofun, nofun, nofun⟩, nofun, List.nil_sublist _⟩
  refine .seq (P := fun a T b w => a.1 = b.1 ∧ Match C K k a.2 T b.2 w) (.serve_left (.serve_right ?_)) ?_
  · refine this ▸ (Sim.run (Inv := fun s t => Match C K k s.1 s.2 t.1 t.2) (fun x s t _ h => .under_left (.under_right (sim_move x h))) (Runs.all _)
      ⟨rfl, by funext i; simp [Log.Corrupt], fun i _ => ⟨rfl, by dsimp only; exact key i, fun _ _ e => by cases e⟩, both _⟩).mono fun _ _ _ _ e => ⟨e.1, e.2.2⟩
  · rintro ⟨f, g⟩ T ⟨_, log, own⟩ w ⟨rfl, rfl, -, -, h⟩
    exact (Sim.via_right (Inv := fun T w => Both C K k _ _ (g.shared, T) w) (fun x _ _ _ h => sim_public h x) (Runs.all _) h).mono fun _ _ _ _ e => e.1
theorem keyed_of {R} (sound : Γ.Sound R) {d} (hd : d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support) (i) : Keyed i (d.heldBy i) := fun S r card listed m => by
  have : (d.heldBy i).heldBy i = d.heldBy i := by simp only [Deal.heldBy]; congr 1 <;> funext x <;> split_ifs <;> rfl
  rw [Dealer.rest, this]
  exact (sound.check d (given_passes (fun z => by simpa [z] using sound.rate) hd) S r card listed i m).1
end Glaze.Game.Joined.Hybrid.Lay
namespace Glaze.Game.Joined.Hybrid
open Common Common.Threshold Lay
theorem layered : Layered := by
  intro Γ ν C n A _ sound _ _
  have env : (world₂ Γ).env = Env.random Lay.laws :=
    congrArg Env.random (funext (g := Lay.laws) fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
  simp only [advantage₂, Model.adv, Game.Hybrid.odds]
  rw [env, Env.pr_eq_mean, mean_run]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one ..) ?_
  simp only [caller, aside, dealing, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_sample_seq, Model.game, Model.play, bind_assoc, pure_bind,
    Env.random, mean_pure]
  refine le_of_le_of_eq (mean_mono _ fun a _ => le_of_le_of_eq ?_ (mean_comm ..)) (mean_comm ..)
  exact mean_mono _ fun d hd => mean_mono _ fun K _ => (mean_pure ..).trans_le ((sim_playing A a d K (keyed_of sound hd)).event fun _ _ e => e ▸ id)

end Glaze.Game.Joined.Hybrid
