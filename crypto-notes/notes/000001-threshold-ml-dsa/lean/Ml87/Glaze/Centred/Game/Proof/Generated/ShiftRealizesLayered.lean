import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftRealizesCaller
import Ml87.Glaze.Centred.Game.Proof.Pool.Layered
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftRealizesLayered` at the constants of ML-DSA-87.
/-! # The game under a shifted key is the caller over the layers -/
noncomputable section
namespace Glaze.Game.Generated.Pooled
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Hybrid Hybrid.Lay
variable {Γ : Setting} {pass : Deal Γ.ρ → Prop} {C : Finset (Party Γ.ρ)} {K : PairKeys Γ.ρ} {Qa Qs Qr : ℕ} {V : Finset (Party Γ.ρ)}

/-- Public calls keep the relation for all keys at once. -/
theorem sim_early {J rs z T w} (h : ∀ k, Both C K k J rs (z, T) w) (y) : Lay.Sim (ro Lay.laws) (Lay.top C Qa Qr) (call y) T (oracles y) w
    fun a T b w => a = b ∧ ∀ k, Both C K k J rs (z, T) w := by
  have : Lay.Sim (bot C none) (Lay.top C Qa Qr) (call (.inl y)) (z, T) (oracles y) w fun a s b w => a = b ∧ ∀ k, Both C K k J rs s w := by
    rcases y with x | z' | z'
    · have a := Lay.top_hash (C := C) (Qa := Qa) (Qr := Qr) x w
      rw [← (h 0).tabs.hash] at a
      exact .of_laws (bot_ora C none (.inl x) z T) a (Cp.maps _ fun v hv => ⟨rfl, fun k => (h k).hash hv⟩)
    · exact .mid (.map_right ((sim_ora z' (h 0).start).mono fun _ _ _ _ e => ⟨e.1, fun k => (h k).still e.2⟩))
    · exact .mid (.map_right ((Lay.sim_oracle z' (h 0).start).mono fun _ _ _ _ e => ⟨e.1, fun k => (h k).still e.2⟩))
  unfold Lay.Sim at this ⊢; rw [lawWith_call] at this ⊢
  exact this.of_map_left
variable (C K) in
/-- The state of the game against the states of the caller and the layers, before and after the shift. -/
inductive Matched : Option (Config (scheme₂ Γ)) × Lay.Table Γ → Option (Keeping Γ) × TopSt Γ → Prop
  | early {T w} : (∀ k, Both C K k [] (fun _ _ => none) ({}, T) w) → Matched (none, T) (none, w)
  | late {g T k y w} : Match C K k g T y w → Matched (some g, T) (some (k, y), w)
theorem sim_late (a d) (m : Late (scheme₂ Γ)) {s t} (h : Matched C K s t) :
    Lay.Sim (ro Lay.laws) (Lay.top C Qa Qr) (shifting (model₂ Γ Qa Qs Qr) C (begun₂ (a, d, K)) m s.1) s.2 (callingLate C Qa Qs Qr (a, d, K) m t.1) t.2
      fun a T b w => a.1 = b.1 ∧ Matched C K (a.2, T) (b.2, w) := by
  rcases m with m | w <;> rcases h with h | h
  · cases m with
    | oracle y => exact .map ((sim_early h y).mono fun _ _ _ _ e => ⟨e.1, .early e.2⟩)
    | _ => exact .pure ⟨rfl, .early h⟩
  · exact .map ((sim_move m h).mono fun _ _ _ _ e => ⟨e.1, .late e.2⟩)
  · exact .pure ⟨rfl, .late ⟨rfl, by funext i; simp [Log.Corrupt], fun i _ => ⟨rfl, fun _ _ e => by cases e⟩,
      Lay.Rel.more (h _) (List.nil_sublist _)⟩⟩
  · exact .pure ⟨rfl, .late h⟩
theorem sim_playing_late (A : Shifter (scheme₂ Γ) (Forgery (types Γ))) (a d) (K : PairKeys Γ.ρ) :
    Lay.Sim (ro Lay.laws) (Lay.top C Qa Qr) ((A (early V C (a, d, K))).serve (shifting (model₂ Γ Qa Qs Qr) C (begun₂ (a, d, K))) none >>= fun r =>
        r.2.elim (pure False) fun g => do pure ((← (model₂ Γ Qa Qs Qr).unapproved 0 r.1 g) ∧ pass d)) (fun _ => none)
      (do playingLate pass C Qa Qs Qr V A (a, d, ← each _ fun i => each _ fun l => mid (.key i l)))
      (fun _ => none, {}, {}, { K := K }, {}, {}) fun a _ b _ => a = b := by
  refine .right_pure (law_each_pure fun i => law_each_pure fun l => Lay.top_key i l _) ?_
  refine (playing_keys pass C Qa Qs Qr V A a d K).symm ▸ ?_
  refine .seq (P := fun a T b w => a.1 = b.1 ∧ Matched C K (a.2, T) (b.2, w)) (.serve_left (.serve_right ?_)) ?_
  · exact (Lay.Sim.run (Inv := Matched C K) (fun x s t _ h => .under_left (.under_right (sim_late a d x h))) (Lay.Runs.all _)
      (.early fun k => ⟨⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun z => by cases z <;> rfl⟩, rfl, ⟨fun _ => rfl, fun _ => Iff.rfl⟩,
        fun i _ id => .empty rfl (fun _ => rfl) fun _ _ _ e => (by cases e), fun _ e => (by cases e), List.nil_sublist _⟩)).mono
      fun _ _ _ _ e => ⟨e.1, e.2.2⟩
  · rintro ⟨f, g⟩ T ⟨_, y⟩ w ⟨rfl, h⟩
    rcases h with h | @⟨g, _, k, ⟨log, own⟩, _, rfl, -, -, h⟩
    · exact .pure rfl
    · exact .seq ((Lay.Sim.via_right (Inv := fun T w => Both C K k _ _ (g.shared, T) w) (fun x _ _ _ h => sim_public h x) (Lay.Runs.all _) h).mono
        fun _ _ _ _ e => e.1) fun _ _ _ _ e => .pure (e ▸ rfl)
theorem layered_late (n : Numbers) (A) : late₂ pass C n Qr V A ≤
    Hybrid.odds (run C n.Qa Qr false false false (callerLate pass C n.Qa n.Qs Qr V A)) (·.1.1.1) := by
  have env : (world₂ Γ).env = Env.random Lay.laws :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
  have e : late₂ pass C n Qr V A = (Env.random Lay.laws).Pr (lateGame (model₂ Γ n.Qa n.Qs Qr) C begun₂ ((model₂ Γ n.Qa n.Qs Qr).unapproved 0) pass V A) :=
    congrArg (fun E : Env _ (Hashes₂ Γ) => E.Pr _) env
  rw [e, Hybrid.odds, Env.pr_eq_mean, mean_run]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one ..) ?_
  simp only [callerLate, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_sample_seq, lateGame, drawing, Env.random, mean_pure,
    mean_bind', mean_pure']
  refine le_of_le_of_eq (mean_mono _ fun a _ => le_of_le_of_eq ?_ (mean_comm ..)) (mean_comm ..)
  exact mean_mono _ fun d _ => mean_mono _ fun K _ => (sim_playing_late A a d K).event fun _ _ e => e ▸ id

end Glaze.Game.Generated.Pooled
