import ExactSeeds.SlotBatch.Witness.PlayedBesideCounts
import ExactSeeds.SlotBatch.Witness.JoinSigns
import ExactSeeds.SlotBatch.Proof.Joined.Beside
/-! # A signature comes out among 25 holders, of which eight are corrupt and follow the code -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Finset Function Common Setup
open ExactSeeds.Proof (muOf)
open ExactSeeds.Proof.Loop (capped cappedPass_eq expected_eq law_sample_seq law_pure)
open SlotBatch.Witness SlotBatch.Witness.Join

/-- An outcome near that of the loop delivers as often as a stock pass signs, less the terms. -/
theorem rate_of_near {Γ : Profile} {G : SlotRuns.Engine Γ} {J : Setup Γ G} (y : J.D.Order) {H : Bytes → Out} {a : Rho × Mat} {s : Pair}
    {msg : Bytes} {p : PMF Completes.Outcome} {ε : ℝ} {k : ℕ} (pos : 0 < k) (B : ℕ) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4)
    (near : statDist p (do
      let o ← Batch.openings J.D.batch y.r
      if ∀ i < k, o.Gives J.D.batch 0 y.r .low i then
        Completes.expected H a s msg fun mu => firstSome (Completes.cappedPass (LowerBounds.Exact.fixedHash H) Γ.σ a.2 s mu) k
      else pure (none, ∅, ∅)) ≤ ε) :
    Further.chance H a.2 s (muOf H (.of a (image a.2 s)) msg) - (0.195356 * Γ.σ.delta + ExactSeeds.wide B a.2) - short y k - ε ≤
      (p.toOuterMeasure {o | Delivered H a s msg o}).toReal := by
  rw [statDist_comm] at near
  have gap := (event_le_add_statDist _ _ {o | Delivered H a s msg o}).trans (add_le_add le_rfl near)
  refine sub_le_iff_le_add.2 (le_trans (sub_le_iff_le_add.2 (sub_le_iff_le_add.2
    ((SlotRuns.Witness.capped_often H Γ.σ B a.2 _ h1 h2).trans (add_le_add ?_ le_rfl)))) gap)
  rw [short, ← ENNReal.toReal_add (event_ne_top _ _) (event_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨event_ne_top _ _, event_ne_top _ _⟩) ?_
  rw [← mean_ind, ← mean_ind, show ∀ (p : PMF Batch.Opened) (f : Batch.Opened → PMF Completes.Outcome), p >>= f = p.bind f from
    fun _ _ => rfl, mean_bind, ← mean_add, ← mean_const (Batch.openings J.D.batch y.r) (mean (nonce 5) _)]
  refine mean_mono _ fun o _ => ?_
  by_cases all : ∀ i < k, o.Gives J.D.batch 0 y.r .low i
  · refine le_trans ?_ le_self_add
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
    rw [if_pos all, expected_eq, mean_map, firstSome_succ, cappedPass_eq, bind_assoc, law_sample_seq, mean_bind]
    refine mean_mono _ fun y _ => ?_
    rw [pure_bind]
    cases e : capped H Γ.σ a.2 s _ y with
    | none => exact (ind_neg (not_not.2 rfl)).le.trans zero_le
    | some σ =>
      rw [Option.elim_some, law_pure, mean_pure]
      exact ind_mono fun _ => Proof.delivered_of h2 e
  · exact (mean_ind_le_one _ _).trans (le_add_left (ind_pos all).ge)

variable {Γ : Profile} {G : SlotRuns.Engine Γ} {J : Setup Γ G} {C : Finset G.H} {x : J.Session} {m k' : ℕ}
theorem beside_rate {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {lead salt n} (B : ℕ) (f : J.Fits a.2 C k') (g : G.Fits C k')
    (X : x.Fits ∅ m) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (keeps : Keeps (x.signBeside H C (a, image a.2 s) lead salt) n) :
    Further.chance H a.2 s (muOf H (.of a (image a.2 s)) x.msg) - (0.195356 * Γ.σ.delta + ExactSeeds.wide B a.2) - short x.y m - x.loss n m k' ≤
      x.deliversBeside H C a s lead salt :=
  rate_of_near x.y X.sizes.1 B h1 h2 (by convert Proof.signsBeside H Γ G J C a s x lead salt m k' n f g X h1 h2 keeps)

variable (κ : Eight) (lever brief : Bool) (A : Mat) (msg : Bytes)
/-- The figures of the instance that the played games read: a bound on rounds, on calls, on the shortfall and on the loss. -/
theorem batch_rounds (x z) (h : (setup κ lever brief A).X.parse x = some z) : z.prog.last ≤ 142 :=
  ((setup_met κ lever brief A).size.2.2 x z h).1
theorem count : (142 + 6) * (((profile lever).N + 1) * stepCalls (setup κ lever brief A)) +
    (10 + (session κ lever brief A msg).y.r.attempts.length * (4 + 7)) * ((profile lever).N + 1) ≤ 2 ^ 26 := by
  have e₁ : stepCalls (setup κ lever brief A) = 2 + 25 * 465 :=
    (by decide : 2 + Fintype.card (Fin 25) * SeedEngine.parts 30 = 2 + 25 * 465)
  have e₂ : (session κ lever brief A msg).y.r.attempts.length = 36 := rfl
  have e₃ : (profile lever).N = 25 := rfl
  rw [e₁, e₂, e₃]
  norm_num
theorem short_small : short (session κ lever brief A msg).y 36 ≤ 1 / 2 ^ 30 := (short_le ..).trans (by norm_num)
theorem loss_small {m : ℕ} (hm : m ≤ 2 ^ 64) : (session κ lever brief A msg).loss (flat m) 36 (SlotRuns.Engine.least brief) ≤ 1 / 2 ^ 30 :=
  (loss_lt κ lever brief A msg hm).le.trans (by cases brief <;> norm_num [machinery])
theorem flat_capped {m : ℕ} (hm : m ≤ 2 ^ 64) : (flat m).Capped (setup κ lever brief A) brief := by
  refine ⟨(Full.bound_small κ A lever _ ?_ ?_ ?_ ?_ ?_).1, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;>
    simp only [flat, Counts.runs, SlotRuns.Engine.Counts.calls] <;> omega

theorem canSignBeside : CanSignBeside := fun lever brief => by
  obtain ⟨A, r⟩ := exists_regular
  refine ⟨profile lever, A, Join.wide lever, fun C few => ?_⟩
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 8) few (by decide : 8 ≤ Fintype.card (Fin 25))
  let κ : Eight := ⟨C, ⟨U, card⟩, sub⟩
  have keeps (msg H pk lead salt) := beside_keeps H C pk (session κ lever brief A msg) lead salt (L := 142)
    (fun ν z e => ⟨((setup_fits κ lever brief A).programs _ z e).2.2.1, batch_rounds κ lever brief A _ z e⟩) (levels_le κ lever brief)
  refine ⟨_, setup κ lever brief A, runs_met .., setup_met κ lever brief A, fun msg => ⟨session κ lever brief A msg, rfl, session_fits ..,
    rfl, fun H pk lead salt => ⟨_, keeps msg H pk lead salt, flat_capped κ lever brief A ((count ..).trans (by norm_num)),
      loss_lt κ lever brief A msg ((count ..).trans (by norm_num))⟩, ?_⟩⟩
  rintro H rho ⟨_, s₂⟩ lead salt rfl k
  exact (rate_ge r H _ k (short_small ..) (loss_small κ lever brief A msg ((count ..).trans (by norm_num)))).trans
    (beside_rate (x := session κ lever brief A msg) (a := (rho, A)) (s := (0, s₂)) ((8 + 1) * 1023) (setup_fits κ lever brief A)
      (engine_fits κ lever brief) (session_fits κ lever brief A msg) (by simp [size]) k (keeps msg H ((rho, A), image A (0, s₂)) lead salt))
end ExactSeeds.SlotBatch.Joined.Witness
