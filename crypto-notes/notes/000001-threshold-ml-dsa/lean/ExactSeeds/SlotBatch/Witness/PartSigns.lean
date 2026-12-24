import ExactSeeds.SlotBatch.Witness.PartLowered
import ExactSeeds.SlotBatch.Witness.PartRate
import ExactSeeds.SlotBatch.Proof.Joined.Approved
/-! # A signature comes out among 25 holders at the cap of 16 on runs -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.Part
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open Completes (onePass fails rate)
open ExactSeeds.Proof (digest_fixedHash leaves_all leaves_bind leaves_then leaves_map)
open SlotBatch.Witness SlotBatch.Witness.Join
set_option maxRecDepth 4000

variable (κ : Eight) (lever brief : Bool) (A : Mat) (msg : Bytes) {m g : ℕ}
/-- The session on the first batch, at the cap 16. -/
abbrev low : ((setup κ lever brief A).lowered 16).Session := Lowered.session 16 (session κ lever brief A msg)
theorem low_takes (hg : 1 ≤ g) (gm : g ≤ m) (hm : m ≤ 16) : (low κ lever brief A msg).Takes ∅ 36 m g :=
  Lowered.takes 16 (session_fits ..) ⟨by omega, by omega, hm⟩ ⟨hg, gm⟩
theorem low_short (hm : m ≤ 16) : short (low κ lever brief A msg).y m ≤ 90 / 2 ^ 70 :=
  (Lowered.short_le 16 (k := 36) (by omega)).trans (short_le ..)
theorem low_loss (hm : m ≤ 16) {c : ℕ} (hc : c ≤ 2 ^ 64) :
    (low κ lever brief A msg).loss (flat c) m (Engine.least brief) < 2 * machinery brief :=
  (Lowered.loss_le 16 (k := 36) (by omega) ..).trans_lt (loss_lt κ lever brief A msg hc)
theorem machinery_le : 2 * machinery brief ≤ 1 / 2 ^ 85 := by cases brief <;> norm_num [machinery]
theorem low_count (hm : m ≤ 16) : (142 + 6) * (((profile lever).N + 1) * stepCalls ((setup κ lever brief A).lowered 16)) +
    (10 + m * (4 + 7)) * ((profile lever).N + 1) ≤ 2 ^ 26 :=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show m ≤ 36 by omega)) _)) _)
    (count κ lever brief A [])
theorem low_atCap : (setup κ lever brief A).AtCap A κ.C lever brief := Lowered.atCap (runs_met ..) (setup_met ..) fun _ _ h => by
  obtain ⟨b, rid, rfl⟩ := order_eq κ lever brief A h
  change (Full.request b).attempts.length ≤ 64 ∧ (Full.request b).kept ≤ 64 ∧ (Full.request b).fresh ≤ 64 ∧ (Full.request b).gates ≤ 64
  cases b <;> decide
/-- Each request on attempts and gates of the first batch has slots that the parties hold. -/
theorem exists_held (r : RunReq 25) (within : ∀ a ∈ r.attempts ++ r.gates, a.1 = 0 ∧ a.2 < 36) :
    ∃ l, Lowered.Held (session κ lever brief A msg) r l := by
  obtain ⟨l, admits⟩ := admits_first κ lever brief A 0 (req := Full.request false) rfl 0 (Classical.arbitrary _) (Join.exact κ lever brief A)
    (fun _ _ h => by simpa [Join.exact] using h) r within
  refine ⟨l, fun c w t need => ?_⟩
  have held := admits c w t need
  unfold Setup.Holds at held
  rcases e : SlotRuns.Wire.batch c w with _ | b <;> rw [e] at held
  · exact (if_pos rfl).mpr held
  obtain ⟨B, hB, o, ho, z, hz, some⟩ := held
  obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hB)
  cases ho
  exact (if_neg nofun).mpr ⟨z, hz, fun n => some (congrArg (Option.map _) n)⟩
variable (m g) in
/-- Slots for each run in turn. -/
def plans (i : ℕ) : (engine κ lever brief).Plan :=
  if h : ∃ l, Lowered.Held (session κ lever brief A msg) ((session κ lever brief A msg).turn m g i) l then h.choose
  else (session κ lever brief A msg).plan
variable {t : ℕ}
theorem plans_held (gm : g ≤ m) (ht : t * m ≤ 36) (i) (hi : i < t) :
    Lowered.Held (session κ lever brief A msg) ((session κ lever brief A msg).turn m g i) (plans κ lever brief A msg m g i) := by
  have h := exists_held κ lever brief A msg ((session κ lever brief A msg).turn m g i) fun a ha => by
    have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
    have := Nat.mul_le_mul_left i gm
    simp only [Session.turn, List.mem_append, List.mem_map, List.mem_range] at ha
    obtain ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ := ha <;> exact ⟨rfl, by rw [Nat.succ_mul] at *; dsimp only; omega⟩
  rw [plans, dif_pos h]
  exact h.choose_spec
theorem turns_count (ht : t * m ≤ 36) (one : 1 ≤ m) : (142 + 6) * (((profile lever).N + 1) * stepCalls ((setup κ lever brief A).lowered 16)) +
    t * ((10 + m * (4 + 7)) * ((profile lever).N + 1)) ≤ 2 ^ 26 := by
  have e₁ : stepCalls ((setup κ lever brief A).lowered 16) = 2 + 25 * 465 :=
    (by decide : 2 + Fintype.card (Fin 25) * SeedEngine.parts 30 = 2 + 25 * 465)
  have := Nat.le_mul_of_pos_right t one
  rw [e₁, show (profile lever).N = 25 from rfl, ← mul_assoc t, mul_add t, ← mul_assoc t]
  omega
theorem turns_small (ht : t * m ≤ 36) (one : 1 ≤ m) {c : ℕ} (hc : c ≤ 2 ^ 64) :
    (session κ lever brief A msg).loss (flat c) 36 (Engine.least brief) + short (session κ lever brief A msg).y 36 +
      (t * (7 + m * (4 + 7)) : ℕ) * (engine κ lever brief).nodeChance < 1 / 2 ^ 63 := by
  have a := (loss_lt κ lever brief A msg hc).trans_le (machinery_le brief)
  have b := short_le κ lever brief A msg
  have n : t * (7 + m * (4 + 7)) ≤ 648 := by
    have := Nat.le_mul_of_pos_right t one
    rw [mul_add t, ← mul_assoc]
    omega
  have d := mul_le_mul (Nat.cast_le (α := ℝ).2 n) (runs_node κ lever brief) (by unfold Engine.nodeChance; positivity) (by positivity)
  have e : (1 / 2 ^ 85 + 90 / 2 ^ 70 + (648 : ℕ) * (1 / 2 ^ 240) : ℝ) ≤ 1 / 2 ^ 63 := by norm_num
  linarith
/-- With `s₁ = 0` all challenges are calm. -/
theorem calm_rate {A : Mat} (r : Further.Regular ((8 + 1) * 1023) A) (H mu) {s₂ : Vec 6 ℤ} (k : size s₂ ≤ 4) :
    0.176 ≤ onePass H design ((8 + 1) * 1023) A (0, s₂) mu := by
  have := onePass_ge (H := H) (mu := mu) (s := (0, s₂)) r (by simp [size]) k
  rw [ExactSeeds.Witness.calm_no_first H A _ k] at this
  exact le_trans (by norm_num) this
theorem rate_le {p x y : ℝ} (hx : x ≤ 90 / 2 ^ 70) (hy : y < 2 * machinery brief) : rate p m g 1 ≤ 1 - fails p 0.196 m g - x - y := by
  have := machinery_le brief
  have : (90 / 2 ^ 70 + 1 / 2 ^ 85 : ℝ) ≤ 1 / 2 ^ 60 := by norm_num
  rw [rate, pow_one]
  linarith

theorem canSignPart : CanSignPart := fun lever brief => by
  obtain ⟨A, r⟩ := exists_regular
  refine ⟨profile lever, engine nobody lever brief, A, setup nobody lever brief A, Join.wide lever, r, low_atCap ..,
    fun msg => ⟨low nobody lever brief A msg, rfl, fun m g hg gm hm => ?_⟩⟩
  have keeps (H pk) := keeps_flat (sign_calls H pk (low nobody lever brief A msg) m g (levels_le nobody lever brief))
  have few : ((Prep.Design.program (low nobody lever brief A msg).y).last + 16 + m * (4 + 7)) * ((profile lever).N + 1) ≤ 2 ^ 64 := by
    have := Full.last_eq nobody A lever false 0 0
    change ((Prep.Design.program (Full.order nobody A lever false 0 0)).last + 16 + m * (4 + 7)) * (25 + 1) ≤ _
    omega
  refine ⟨low_takes _ _ _ _ _ hg gm hm, fun H pk => ⟨_, keeps H pk, flat_capped nobody lever brief A few, low_loss _ _ _ _ _ hm few⟩, ?_⟩
  rintro H rho ⟨_, s₂⟩ rfl k
  exact (rate_le brief (low_short _ _ _ _ _ hm) (low_loss _ _ _ _ _ hm few)).trans (Proof.releasesPart H _ _ _ ∅ (rho, A) (0, s₂)
    (low nobody lever brief A msg) 36 m g _ _ _ _ _ (Lowered.setup_fits 16 (setup_fits ..)) (Lowered.engine_fits 16 (engine_fits ..))
    (low_takes _ _ _ _ _ hg gm hm) (by simp [size]) k (keeps ..) (digest_fixedHash ..) (by norm_num) (calm_rate r H _ k) (gate_le r).1
    (gate_le r).2)

theorem canSignPartBeside : CanSignPartBeside := fun lever brief => by
  obtain ⟨A, r⟩ := exists_regular
  refine ⟨profile lever, A, Join.wide lever, r, fun C few => ?_⟩
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 8) few (by decide : 8 ≤ Fintype.card (Fin 25))
  let κ : Eight := ⟨C, ⟨U, card⟩, sub⟩
  refine ⟨_, setup κ lever brief A, low_atCap κ lever brief A, fun msg => ⟨low κ lever brief A msg, rfl, rfl, fun m g hg gm hm => ?_⟩⟩
  have keeps (H pk lead salt) := keeps_flat (beside_calls H C pk (low κ lever brief A msg) m g (levels_le κ lever brief) lead salt (L := 142)
    fun ν z e => ⟨((setup_fits κ lever brief A).programs _ z e).2.2.1, batch_rounds κ lever brief A _ z e⟩)
  have small := (low_count κ lever brief A hm).trans (by norm_num : 2 ^ 26 ≤ 2 ^ 64)
  refine ⟨low_takes _ _ _ _ _ hg gm hm, fun H pk lead salt =>
    ⟨_, keeps H pk lead salt, flat_capped κ lever brief A small, low_loss _ _ _ _ _ hm small⟩, ?_⟩
  rintro H rho ⟨_, s₂⟩ lead salt rfl k
  have near := Proof.signsPartBeside H _ _ _ C (rho, A) (0, s₂) (low κ lever brief A msg) lead salt 36 m g _ _
    (Lowered.setup_fits 16 (setup_fits κ lever brief A)) (Lowered.engine_fits 16 (engine_fits κ lever brief))
    (low_takes _ _ _ _ _ hg gm hm) (by simp [size]) k (keeps H _ lead salt)
  have often := Proof.rate_part (x := low κ lever brief A msg) (a := (rho, A)) (s := (0, s₂)) ((8 + 1) * 1023) (by simp [size]) k (by norm_num)
    (calm_rate r H _ k) (gate_le r).1 (gate_le r).2 near
  exact (rate_le brief (low_short κ lever brief A msg hm) (low_loss κ lever brief A msg hm small)).trans often

theorem canSignInTurn_of (h : SignsInTurn) : CanSignInTurn := fun lever brief => by
  obtain ⟨A, r⟩ := exists_regular
  refine ⟨profile lever, A, Join.wide lever, r, fun C few => ?_⟩
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 8) few (by decide : 8 ≤ Fintype.card (Fin 25))
  let κ : Eight := ⟨C, ⟨U, card⟩, sub⟩
  refine ⟨_, setup κ lever brief A, low_atCap κ lever brief A, fun msg => ⟨low κ lever brief A msg, rfl, rfl,
    fun m g t hg gm hm one ht => ?_⟩⟩
  have X := Lowered.turns 16 (session_fits κ lever brief A msg) (plans_held κ lever brief A msg gm ht) ⟨ht, hm⟩ ⟨hg, gm⟩ one
  have keeps (H pk l lead salt) := keeps_flat (inTurn_calls H C pk (low κ lever brief A msg) m g (levels_le κ lever brief) l t lead salt
    (L := 142) fun ν z e => ⟨((setup_fits κ lever brief A).programs _ z e).2.2.1, batch_rounds κ lever brief A _ z e⟩)
  have small := (turns_count κ lever brief A ht (hg.trans gm)).trans (by norm_num : 2 ^ 26 ≤ 2 ^ 64)
  have loss := (Lowered.turnsLoss_le 16 ht (by decide : 1 ≤ 4) (levels_le κ lever brief) _ _).trans_lt
    (turns_small κ lever brief A msg ht (hg.trans gm) small)
  refine ⟨_, X, fun H pk lead salt => ⟨_, keeps H pk _ lead salt, flat_capped κ lever brief A small, loss⟩, ?_⟩
  rintro H rho ⟨_, s₂⟩ lead salt rfl k
  have near := h H _ _ _ C (rho, A) (0, s₂) (low κ lever brief A msg) lead salt 36 m g t _ _ _
    (Lowered.setup_fits 16 (setup_fits κ lever brief A)) (Lowered.engine_fits 16 (engine_fits κ lever brief)) X (by simp [size]) k
    (keeps H _ _ lead salt)
  exact le_trans (sub_le_sub_left (loss.le.trans (by norm_num)) _) ((Proof.rate_turns ((8 + 1) * 1023) (by simp [size]) k near).1
    (by norm_num) (calm_rate r H _ k) (gate_le r).1 (gate_le r).2)

/-- A session whose batch has more attempts than the cap gives no signature in the run on all of them. -/
theorem none_over {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (x : J.Session) (big : G.most < x.y.r.attempts.length)
    (some' : x.O.Nonempty) (H C a s) : x.delivers H C a s = 0 := by
  have run (streams d st) : Leaves (fun r => r.1 = none) ((x.run H (a, image a.2 s) d).serve (host H C a s streams) st) := by
    simp only [Session.run, serve_seq]
    refine leaves_bind (Proof.Shape.each_refused _ _ fun j => ?_) ?_
    · split_ifs
      · rw [serve_call, (Proof.overCap H Γ G J C st j _ (.inl (by simpa [Engine.Mem.naming, Session.request] using big))).1]
        exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · rintro ⟨o, st'⟩ ⟨ho, rfl⟩
      rw [if_pos (some'.imp fun j hj => ⟨hj, ho j⟩)]
      exact rfl
  have all : Leaves (fun r => r.1 = none) (play H C a s (x.sign H (a, image a.2 s))) := by
    refine leaves_then fun hid => leaves_map (Proof.leaves_under (P := fun r : Option Sig × J.State => r.1 = none) _ ?_ _) fun _ e => e
    rw [Session.sign, serve_seq]
    exact leaves_then fun r => run ..
  rw [Session.delivers, ENNReal.toReal_eq_zero_iff, ← mean_ind, outcome, mean_map, Env.mean_law]
  refine .inl (le_antisymm (mean_le _ fun e _ => ((mean_ind_eq_zero _ _).2 fun r hr ⟨σ, e, _⟩ => ?_).le) zero_le)
  cases (lawWith_leaves all _ r hr).symm.trans e
/-- **Control: the run on the whole batch is refused at the cap.** In the instance among 25 holders at the cap 16, the session whose run names
all 36 attempts gives no signature, for each hash, key and corrupt set. -/
theorem whole_refused (H C a s) : (low κ lever brief A msg).delivers H C a s = 0 :=
  none_over _ (by decide : min 16 (2 ^ 16) < 36) univ_nonempty H C a s
end ExactSeeds.SlotBatch.Joined.Witness.Part
