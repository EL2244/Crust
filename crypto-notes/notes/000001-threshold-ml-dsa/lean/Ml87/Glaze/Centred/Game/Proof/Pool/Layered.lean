import Ml87.Glaze.Centred.Game.Proof.Pool.LayeredStep
-- A copy of `Glaze.Centred.Game.Proof.Pool.Layered` at the constants of ML-DSA-87.
/-! # The game is the caller over the layers -/
noncomputable section
namespace Glaze.Game.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {K : Keys Γ} {Qa Qs Qr : ℕ} {k : Public}

def joinsOf (w : Log (scheme₂ Γ)) : List (B32 × Order Γ) := w.events.filterMap fun | .step _ _ (.inr (.pool1 id _ B)) _ _ => some (id, B) | _ => none
theorem joinsOf_add (w : Log (scheme₂ Γ)) (i run x y n) : joinsOf (w.add (.step i run x y n)) = joined (joinsOf w) x := by
  rcases x with x | x
  · rfl
  · cases x <;> rfl
variable (C K k) in
/-- The state of the game against the states of the caller and the layers. -/
structure Match (g : Config (scheme₂ Γ)) (T : Table Γ) (y : Log (scheme₂ Γ) × (Party Γ.ρ → Own Γ)) (w : TopSt Γ) : Prop where
  log : g.log = y.1
  bad : g.log.Corrupt = (· ∈ C)
  holds : ∀ i ∉ C, Holds K k i (g.state i) (y.2 i)
  both : Both C K k (joinsOf g.log) (fun i => (g.state i).2) (g.shared, T) w
theorem sim_public {J rs z T w} (h : Both C K k J rs (z, T) w) (x) : Sim (ro laws) (top C Qa Qr) (call x) T (oracles x) w
    fun a T b w => a = b ∧ Both C K k J rs (z, T) w := by
  have := sim_oracles' (Qa := Qa) (Qr := Qr) h none x
  unfold Sim at this ⊢; rw [lawWith_call] at this ⊢
  exact this.of_map_left
theorem sim_move (x : Move (scheme₂ Γ)) {g T y w} (h : Match C K k g T y w) :
    Sim (ro laws) (top C Qa Qr) ((model₂ Γ Qa Qs Qr).answer x g) T (calling C Qa Qs Qr k x y) w fun a T b w => a.1 = b.1 ∧ Match C K k a.2 T b.2 w := by
  obtain ⟨log, st, z⟩ := g; obtain ⟨_, own⟩ := y; obtain ⟨rfl, bad, holds, both⟩ := h
  dsimp only at bad holds both
  cases x with
  | oracle x => exact .map ((sim_public both x).mono fun _ _ _ _ e => ⟨e.1, rfl, bad, holds, e.2⟩)
  | corrupt i =>
    simp only [Model.answer, calling, show ¬ (model₂ Γ Qa Qs Qr).corruptible log i from id, false_and, if_false]
    exact .pure ⟨rfl, rfl, bad, holds, both⟩
  | ideal c x =>
    simp only [Model.answer, calling, bad]
    by_cases hc : ∀ i ∈ c, i ∈ C
    · rw [if_pos hc]
      refine .map (.mid ?_)
      have := sim_ideal both Qa Qr hc x
      unfold Sim at this ⊢; rw [bot_ask] at this; rw [lawWith_sample]
      exact (this.of_map_left.mono fun _ _ e => ⟨e.1, rfl, bad, holds, e.2⟩).map_left
    · rw [if_neg hc]
      refine .map_right (.mid ?_)
      show Sim _ _ _ _ (ite _ _ _) _ _
      rw [if_neg hc]; exact .pure ⟨rfl, rfl, bad, holds, both⟩
  | step i run x =>
    simp only [Model.answer, calling, bad]
    refine .ite Iff.rfl (fun m => ?_) fun _ => .pure ⟨rfl, rfl, bad, holds, both⟩
    refine .congr_left (Prog.Same.sample_pure _ _ _ _ _) (.map_right ?_)
    rw [← bind_pure (stepping ..)]
    obtain ⟨e, tg⟩ := holds i m.1
    have := sim_step (Qa := Qa) (Qr := Qr) m.1 run x (own i) tg both (by rintro id S B rfl; exact m.2.1)
    rw [← e] at this
    refine .seq (.serve_left (P := fun a T b w => a.1.1 = (b.1, []) ∧ Holds K k i a.1.2 b.2 ∧
      Both C K k (joined (joinsOf log) x) (update (fun i => (st i).2) i a.1.2.2) (a.2, T) w) ?_) ?_
    · rw [bot_link]; exact .map_left (this.mono fun _ _ _ _ e => ⟨by rw [e.1], e.2⟩)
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
theorem top_key (a b) (w : TopSt Γ) : lawWith (top C Qa Qr) (mid (.key a b)) w = .pure (if a ∈ C ∨ b ∈ C then w.2.2.2.1.pair a b else 0, w) := by
  refine (top_mid _ w).trans ?_
  simp only [upper, lawWith_map]
  rw [low_keyed C _ w.2.2.1 w.2.2.2]; simp only [keyHost, PMF.pure_map]
theorem sim_playing (A : Adversary (scheme₂ Γ) (Forgery (types Γ))) (a d) (K : Keys Γ) :
    let k : Public := (a, image a.2 d.secret); let pub := (k, d.estimate ∅); let st := fun i => (dealt k d K i, fun _ => none)
    Sim (ro laws) (top C Qa Qr) ((A (pub, fun i => if i ∈ C then some (st i) else none)).serve (model₂ Γ Qa Qs Qr).answer
        ⟨⟨pub, C.toList.map .corrupt⟩, st, {}⟩ >>= fun r => (model₂ Γ Qa Qs Qr).unapproved 0 r.1 r.2) (fun _ => none)
      (playing C Qa Qs Qr A a d) (fun _ => none, {}, {}, { K := K }, {}, {}) fun a _ b _ => a = b := by
  intro k pub st
  refine .right_pure (law_each_pure fun i => law_each_pure fun l => top_key i l _) ?_
  have : (fun i => if i ∈ C then some ((k, {}, { key := d.heldBy i, pair := fun l => if i ∈ C ∨ l ∈ C then pairs K i l else 0 }), fun _ => none)
      else none : Party Γ.ρ → Option (State₂ Γ)) = fun i => if i ∈ C then some (st i) else none := by
    funext i; split_ifs with c
    · simp only [c, true_or, if_true]; rfl
    · rfl
  refine .seq (P := fun a T b w => a.1 = b.1 ∧ Match C K k a.2 T b.2 w) (.serve_left (.serve_right ?_)) ?_
  · refine this ▸ (Sim.run (Inv := fun s t => Match C K k s.1 s.2 t.1 t.2) (fun x s t _ h => .under_left (.under_right (sim_move x h))) (Runs.all _)
      ⟨rfl, by funext i; simp [Log.Corrupt], fun i _ => ⟨rfl, fun _ _ e => by cases e⟩, ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun z => by cases z <;> rfl⟩, rfl,
        ⟨fun _ => rfl, fun _ => Iff.rfl⟩, fun i _ id => .empty rfl (fun _ => rfl) fun _ _ _ e => (by cases e), fun _ e => (by cases e), List.nil_sublist _⟩).mono fun _ _ _ _ e => ⟨e.1, e.2.2⟩
  · rintro ⟨f, g⟩ T ⟨_, log, own⟩ w ⟨rfl, rfl, -, -, h⟩
    exact (Sim.via_right (Inv := fun T w => Both C K k _ _ (g.shared, T) w) (fun x _ _ _ h => sim_public h x) (Runs.all _) h).mono fun _ _ _ _ e => e.1
end Glaze.Game.Hybrid.Lay
namespace Glaze.Game.Hybrid
open Common Common.Threshold Lay
theorem layered : Layered := by
  intro Γ C n Qr A _ _ _ _
  have env : (world₂ Γ).env = Env.random laws :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
  simp only [advantage₂, Model.adv, odds]
  rw [env, Env.pr_eq_mean, mean_run]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one ..) ?_
  simp only [caller, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_sample_seq, Model.game, Model.play, bind_assoc, pure_bind,
    Env.random, mean_pure]
  refine le_of_le_of_eq (mean_mono _ fun a _ => le_of_le_of_eq ?_ (mean_comm ..)) (mean_comm ..)
  exact mean_mono _ fun d _ => mean_mono _ fun K _ => (sim_playing A a d K).event fun _ _ e => e ▸ id

end Glaze.Game.Hybrid
