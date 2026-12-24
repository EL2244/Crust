import ExactSeeds.Joined.Witness.PartCap
import ExactSeeds.Joined.Witness.PartCounts
import ExactSeeds.Joined.Witness.PartRate
import ExactSeeds.Joined.Witness.BesideRate
import ExactSeeds.Joined.Witness.ControlsPlay
/-! # A signature comes out among nine holders at the cap 16 -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Setup
open Completes (GatedRate fails rate)
open ExactSeeds.Proof (digest_fixedHash leaves_bind leaves_then leaves_mono)
open Prep.Witness

section Nine
variable (C : Finset (Fin 9)) (plus : SeedEngine.Sets (Fin 9) 4) (within : C ⊆ plus.1) (A : Mat) (msg : Bytes) {m g t : ℕ}
/-- The session of 32 attempts, over the engine with the cap 16. -/
abbrev atCap := Cap.session 16 (session true C plus within A msg)
theorem atCap_takes (one : 1 ≤ g) (le : g ≤ m) (hm : m ≤ 16) : (atCap C plus within A msg).Takes ∅ 32 m g :=
  Cap.session_takes 16 (session_beside true C plus within A msg) one le hm (by decide)
theorem atCap_loss {n : Counts} (cap : Capped n) (hm : m ≤ 16) : (atCap C plus within A msg).loss n m (q ^ 11) < 1 / 2 ^ 119 :=
  (Cap.session_loss 16 _ n (hm.trans (by decide : 16 ≤ 32)) _).trans_lt (loss_lt true C plus within A msg cap)
theorem atCap_short {k : ℕ} (hk : k ≤ 32) : short (atCap C plus within A msg).y k ≤ 7 / 2 ^ 70 :=
  (Cap.session_short 16 _ hk).trans (short_le true C plus within A msg)
theorem atCap_count (hm : m ≤ 16) : (151 + 6) * (((nine true).N + 1) * stepCalls (Cap.setup 16 (setup true C plus within A))) +
    (10 + m * (4 + 7)) * ((nine true).N + 1) ≤ 2 ^ 23 := by
  have e₁ : stepCalls (Cap.setup 16 (setup true C plus within A)) = 2 + 9 * 406 :=
    (by decide : 2 + Fintype.card (Fin 9) * SeedEngine.parts 28 = 2 + 9 * 406)
  rw [e₁, show (nine true).N = 9 from rfl]
  omega
theorem atCap_keeps (hm : m ≤ 16) (H pk lead salt) :
    ∃ n, Capped n ∧ Keeps ((atCap C plus within A msg).signPartBeside H C pk m g lead salt) n := by
  have calls := signPartBeside_calls H C pk (atCap C plus within A msg) m g lead salt (l := 4) (levels_le true C plus within) (L := 151)
    fun ν z e => by cases e; exact ⟨Full.shape _ false 0, (Full.last_eq _ false 0).le⟩
  exact ⟨_, capped_flat ((atCap_count C plus within A hm).trans (by norm_num)), keeps_flat calls⟩
theorem atCap_turns (one : 1 ≤ g) (le : g ≤ m) (hm : m ≤ 16) (pos : 1 ≤ t) (all : t * m ≤ 32) :
    (atCap C plus within A msg).Turns 32 m g t := Cap.session_turns 16 (session_beside true C plus within A msg) one le hm pos all
theorem turns_count (one : 1 ≤ m) (all : t * m ≤ 32) :
    (151 + 6) * (((nine true).N + 1) * stepCalls (Cap.setup 16 (setup true C plus within A))) +
      t * ((10 + m * (4 + 7)) * ((nine true).N + 1)) ≤ 2 ^ 23 := by
  have e₁ : stepCalls (Cap.setup 16 (setup true C plus within A)) = 2 + 9 * 406 :=
    (by decide : 2 + Fintype.card (Fin 9) * SeedEngine.parts 28 = 2 + 9 * 406)
  have : t ≤ t * m := Nat.le_mul_of_pos_right _ one
  rw [e₁, show (nine true).N = 9 from rfl, show t * ((10 + m * (4 + 7)) * (9 + 1)) = 100 * t + 110 * (t * m) by ring]
  omega
theorem turns_keeps (one : 1 ≤ m) (all : t * m ≤ 32) (H pk lead salt) :
    ∃ n, Capped n ∧ Keeps ((atCap C plus within A msg).signInTurn H C pk m g t lead salt) n := by
  have calls := signInTurn_calls H C pk (atCap C plus within A msg) m g lead salt (l := 4) (levels_le true C plus within) (L := 151) t
    fun ν z e => by cases e; exact ⟨Full.shape _ false 0, (Full.last_eq _ false 0).le⟩
  exact ⟨_, capped_flat ((turns_count C plus within A one all).trans (by norm_num)), keeps_flat calls⟩
theorem turns_loss {n : Counts} (cap : Capped n) (one : 1 ≤ m) (all : t * m ≤ 32) :
    (atCap C plus within A msg).turnsLoss n m t (q ^ 11) < 1 / 2 ^ 63 := by
  have h₁ := terms_lt true C plus within A cap
  have h₂ := bound_nonneg (runs true C plus within) n.runs (q ^ 11)
  have h₃ : (Prep.Design.program (Full.order (key C plus within A) false 0)).nodeChance.toReal ≤ 1 / 2 ^ 240 :=
    (ENNReal.toReal_mono (by finiteness) (Full.node_le _ false 0)).trans_eq (by simp)
  have h₄ : ((t * (7 + m * ((runs true C plus within).levels (m == 1) + 7)) : ℕ) : ℝ) ≤ 1024 := by
    have a := Nat.mul_le_mul_left (t * m) (Nat.add_le_add_right (levels_le true C plus within (m == 1)) 7)
    have b : t ≤ t * m := Nat.le_mul_of_pos_right _ one
    exact_mod_cast (show t * (7 + m * ((runs true C plus within).levels (m == 1) + 7)) ≤ 1024 by rw [mul_add, ← mul_assoc]; omega)
  have h₅ : (15 / Fintype.card ((runs true C plus within).K .two) + 15 / Fintype.card ((runs true C plus within).K .short) : ℝ) ≤
      1 / 2 ^ 240 := le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ (4 : ℕ))) (runs_node true C plus within)
  have h₆ : (1 : ℝ) / 2 ^ 120 + 1 / 2 ^ 240 + 7 / 2 ^ 70 + 1024 * (1 / 2 ^ 240) < 1 / 2 ^ 63 := by norm_num
  exact (add_le_add (add_le_add (add_le_add ((le_add_of_nonneg_right h₂).trans h₁.le) h₃) (atCap_short C plus within A msg all))
    (mul_le_mul h₄ h₅ (by positivity) (by norm_num))).trans_lt h₆
theorem order_eq {z y} (h : y ∈ (setup true C plus within A).order z) : ∃ b, y.r = Full.request b := by
  have get : (setup true C plus within A).order z = some (Full.order (key C plus within A) z.2.isSome ((z.2.map Prod.fst).getD 0)) :=
    picker_order _ _ _ fun c => by rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at c; rw [c]; rfl
  obtain rfl : Full.order _ _ _ = y := Option.some.inj (get.symm.trans h)
  exact ⟨_, rfl⟩
/-- The set-up at the cap 16. -/
theorem setup_atCap : (Cap.setup 16 (setup true C plus within A)).AtCap A C where
  profile := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  runs := ⟨rfl, rfl, rfl, Cap.engine_fits 16 (runs_fits true C plus within), Cap.engine_sized 16 (runs_sized ..) (by norm_num)⟩
  batches := ⟨Cap.setup_fits 16 (setup_fits true C plus within A), (setup_rings ..).1, (setup_rings ..).2, Full.places_le _⟩
  small z y h := by
    obtain ⟨b, e⟩ := order_eq C plus within A h
    rw [show y.r = Full.request b from e]
    cases b <;> decide
theorem capped_low {n : Counts} (h : Capped n) : n.Capped (Cap.setup 16 (setup true C plus within A)) :=
  ⟨capped_batch true C plus within A h, h.runs⟩
end Nine

theorem rate_le {p c x y : ℝ} {m g : ℕ} (hx : x ≤ 7 / 2 ^ 70) (hy : y < 1 / 2 ^ 119) (h : 1 - fails p 0.196 m g - x - y ≤ c) :
    rate p m g 1 ≤ c := by
  have : (7 : ℝ) / 2 ^ 70 + 1 / 2 ^ 119 ≤ 1 / 2 ^ 60 := by norm_num
  rw [rate, pow_one]
  linarith
theorem canSignPart_of (h : SignsPart) (gr : GatedRate) : CanSignPart := by
  obtain ⟨A, r⟩ := exists_regular
  let plus : SeedEngine.Sets (Fin 9) 4 := ⟨{0, 1, 2, 3}, by decide⟩
  have cap := setup_atCap ∅ plus (empty_subset _) A
  have keeps (msg m g) (hm : m ≤ 16) (H pk) : ∃ n, Capped n ∧ Keeps ((atCap ∅ plus (empty_subset _) A msg).signPart H pk m g) n := by
    refine ⟨_, capped_flat ?_, signPart_keeps H pk _ m g (l := 4) (levels_le true ∅ plus (empty_subset _))⟩
    have := Full.last_eq (key ∅ plus (empty_subset _) A) false 0
    change ((Prep.Design.program (Full.order (key ∅ plus (empty_subset _) A) false 0)).last + 16 + m * (4 + 7)) * (9 + 1) ≤ _
    omega
  refine ⟨nine true, _, A, _, r, cap, fun msg => ⟨atCap ∅ plus (empty_subset _) A msg, rfl, fun m g one le hm =>
    ⟨atCap_takes ∅ plus _ A msg one le hm, fun H pk => ?_, ?_⟩⟩⟩
  · obtain ⟨n, c, k⟩ := keeps msg m g hm H pk
    exact ⟨n, k, capped_low ∅ plus _ A c, atCap_loss ∅ plus _ A msg c hm⟩
  rintro H rho ⟨_, s₂⟩ rfl k
  obtain ⟨n, c, kept⟩ := keeps msg m g hm H ((rho, A), image A (0, s₂))
  exact rate_le (atCap_short ∅ plus _ A msg (by omega)) (atCap_loss ∅ plus _ A msg c hm) (part_rate (a := (rho, A)) (s := (0, s₂)) gr _
    (by simp [size]) k (by norm_num) (pass_zero r H _ k) (gate_le r) (by norm_num) (atCap ∅ plus (empty_subset _) A msg) ⟨rfl, rfl⟩
    (h H _ _ _ ∅ (rho, A) (0, s₂) _ 32 m g _ n cap.batches.1 cap.runs.2.2.2.1 (atCap_takes ∅ plus _ A msg one le hm) (by simp [size]) k kept))
theorem canSignPartBeside_of (h : SignsPartBeside) (gr : GatedRate) : CanSignPartBeside := by
  obtain ⟨A, r⟩ := exists_regular
  refine ⟨nine true, A, r, fun C few => ?_⟩
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 4) few (by decide : 4 ≤ Fintype.card (Fin 9))
  have cap := setup_atCap C ⟨U, card⟩ sub A
  refine ⟨_, _, cap, fun msg => ⟨atCap C ⟨U, card⟩ sub A msg, rfl, subset_univ _, fun m g one le hm =>
    ⟨atCap_takes C _ sub A msg one le hm, fun H pk lead salt => ?_, ?_⟩⟩⟩
  · obtain ⟨n, c, keeps⟩ := atCap_keeps (g := g) C ⟨U, card⟩ sub A msg hm H pk lead salt
    exact ⟨n, keeps, capped_low C _ sub A c, atCap_loss C _ sub A msg c hm⟩
  rintro H rho ⟨_, s₂⟩ lead salt rfl k
  obtain ⟨n, c, keeps⟩ := atCap_keeps (g := g) C ⟨U, card⟩ sub A msg hm H ((rho, A), image A (0, s₂)) lead salt
  exact rate_le (atCap_short C _ sub A msg (by omega)) (atCap_loss C _ sub A msg c hm) (part_rate (a := (rho, A)) (s := (0, s₂)) gr _
    (by simp [size]) k (by norm_num) (pass_zero r H _ k) (gate_le r) (by norm_num) (atCap C ⟨U, card⟩ sub A msg) ⟨rfl, rfl⟩
    (h H _ _ _ C (rho, A) (0, s₂) _ lead salt 32 m g _ n cap.batches.1 cap.runs.2.2.2.1 (atCap_takes C _ sub A msg one le hm)
      (by simp [size]) k keeps))
theorem canSignInTurn_of (h : SignsInTurn) (gr : GatedRate) : CanSignInTurn := by
  obtain ⟨A, r⟩ := exists_regular
  refine ⟨nine true, A, r, fun C few => ?_⟩
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 4) few (by decide : 4 ≤ Fintype.card (Fin 9))
  have cap := setup_atCap C ⟨U, card⟩ sub A
  refine ⟨_, _, cap, fun msg => ⟨atCap C ⟨U, card⟩ sub A msg, rfl, subset_univ _, fun m g t one le hm pos all =>
    ⟨atCap_turns C _ sub A msg one le hm pos all, fun H pk lead salt => ?_, ?_⟩⟩⟩
  · obtain ⟨n, c, keeps⟩ := turns_keeps (g := g) C ⟨U, card⟩ sub A msg (one.trans le) all H pk lead salt
    exact ⟨n, keeps, capped_low C _ sub A c, turns_loss C _ sub A msg c (one.trans le) all⟩
  rintro H rho ⟨_, s₂⟩ lead salt rfl k
  obtain ⟨n, c, keeps⟩ := turns_keeps (g := g) C ⟨U, card⟩ sub A msg (one.trans le) all H ((rho, A), image A (0, s₂)) lead salt
  refine le_trans (sub_le_sub_left ((turns_loss C _ sub A msg c (one.trans le) all).le.trans (by norm_num)) _)
    (turns_rate (a := (rho, A)) (s := (0, s₂)) gr _ (by simp [size]) k (by norm_num) (pass_zero r H _ k) (gate_le r) (by norm_num)
      (h H _ _ _ C (rho, A) (0, s₂) _ lead salt 32 m g t _ n cap.batches.1 cap.runs.2.2.2.1 (atCap_turns C _ sub A msg one le hm pos all)
        (by simp [size]) k keeps))

/-- A run on more attempts than the cap gives no signature. -/
theorem over_none (binds : OverCap) {Γ : Profile} {G : Shares.Engine Γ} {J : Setup Γ G} (x : J.Session) {m : ℕ} (g : ℕ) (big : G.most < m)
    (some : x.O.Nonempty) (H : Bytes → Out) (C : Finset G.H) (a : Rho × Mat) (s : Pair) (pk) : x.gets H C a s (x.signPart H pk m g) = 0 := by
  have none : Leaves (fun r : Option Sig × J.State => r.1 = none) (play H C a s (x.signPart H pk m g)) := by
    refine leaves_then fun hid => leaves_aside ?_
    rw [Session.signPart, serve_seq]
    refine leaves_then fun r => ?_
    simp only [Session.runPart, serve_seq]
    refine leaves_bind (Proof.Shape.each_refused (st := r.2) _ _ fun j => ?_) fun o ho => ?_
    · split_ifs
      · rw [serve_call, (binds H Γ G J C r.2 j _ (.inl (by simpa [Shares.Engine.Mem.naming, Session.part] using big))).1]
        exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · rw [if_pos (some.imp fun j hj => ⟨hj, ho.1 j⟩)]
      exact rfl
  rw [Session.gets, ENNReal.toReal_eq_zero_iff, ← mean_ind]
  refine .inl ((mean_ind_eq_zero _ _).2 fun o ho ⟨σ, e, _⟩ => ?_)
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  cases (lawWith_leaves none u y hy).symm.trans e
theorem delivers_eq {Γ : Profile} {G : Shares.Engine Γ} {J : Setup Γ G} (x : J.Session) (H C a s) :
    x.delivers H C a s = x.gets H C a s (x.signPart H (a, image a.2 s) x.y.r.attempts.length x.y.r.gates) := rfl
/-- **Control: the run on the whole batch does not pass at the cap.** On the set-up among nine holders with the cap 16, the session that names
all 32 attempts and gates in one run gives no signature, for each hash, matrix, key and message. -/
theorem whole_refused_of (binds : OverCap) (plus : SeedEngine.Sets (Fin 9) 4) (msg : Bytes) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) :
    let x := atCap ∅ plus (empty_subset _) a.2 msg
    x.Lays ∅ 32 ∧ x.y.r.gates = 32 ∧ x.delivers H ∅ a s = 0 := by
  intro x
  have r : x.y.r = Full.request false := rfl
  refine ⟨(atCap_takes ∅ plus _ a.2 msg le_rfl le_rfl (by decide : 1 ≤ 16)).toLays, congrArg (·.gates) r,
    (delivers_eq x ..).trans (over_none binds x _ ?_ ⟨(0 : Fin 9), mem_univ _⟩ ..)⟩
  rw [r]
  exact (by decide : 16 < (Full.request false).attempts.length)
end ExactSeeds.Joined.Witness
