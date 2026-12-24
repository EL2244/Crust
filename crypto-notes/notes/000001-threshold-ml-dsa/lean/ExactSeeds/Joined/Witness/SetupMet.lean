import ExactSeeds.Joined.Witness.Setup
import ExactSeeds.Joined.Witness.SetupCounts
import ExactSeeds.Joined.Proof.Size
import ExactSeeds.Prep.Proof.ComputedDeals
import ExactSeeds.Witness.Game
/-! # All premises can be met at once, and the game can be won -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Setup
open Shares (Engine)
open Prep.Witness
open scoped BigOperators ENNReal

/-! ## The premises -/

/-- The caps on counts under which the sizes are claimed, for inputs with at most ten digests and nine holders. -/
structure Capped (n : Counts) : Prop where
  batch : n.batch.hashes + 4062 * n.batch.steps ≤ 2 ^ 128 ∧ n.batch.names ≤ 2 ^ 64 ∧ n.batch.tests ≤ 2 ^ 80 ∧ n.batch.salts ≤ 2 ^ 128
  runs : n.hashes + n.steps ≤ 2 ^ 128 ∧ n.tests ≤ 2 ^ 80 ∧ n.approvals ≤ 2 ^ 80
theorem capped_flat {m : ℕ} (h : m ≤ 2 ^ 64) : Capped (flat m) := by
  constructor <;> simp only [flat] <;> omega
theorem bound_nonneg {Γ : Profile} (G : Engine Γ) (n : Engine.Counts) (k : ℕ) : 0 ≤ G.bound n k := by
  unfold Engine.bound Engine.perCall
  positivity

section Nine
variable (b : Bool) (C : Finset (Fin 9)) (plus : SeedEngine.Sets (Fin 9) 4) (within : C ⊆ plus.1)
theorem capped_batch (A : Mat) {n : Counts} (h : Capped n) : n.batch.Capped (setup b C plus within A).X :=
  ⟨le_of_eq_of_le (congrArg (n.batch.hashes + · * n.batch.steps)
    (by decide : 2 + (Fintype.card (Fin 9) + 1) * SeedEngine.parts 28 = 4062)) h.batch.1,
    h.batch.2.1, h.batch.2.2.1, h.batch.2.2.2, (by decide : 10 ≤ 2 ^ 32)⟩
theorem terms_lt (A : Mat) {n : Counts} (h : Capped n) :
    (setup b C plus within A).term n (q ^ 11) + (runs b C plus within).bound n.runs (q ^ 11) < 1 / 2 ^ 120 :=
  Proof.size _ _ _ 256 n (setup_rings ..).1 (setup_rings ..).2 Subset.rfl (runs_sized ..) (capped_batch b C plus within A h)
    h.runs.1 h.runs.2.1 h.runs.2.2
theorem runs_node : (runs b C plus within).nodeChance ≤ 1 / 2 ^ 240 := by
  have two : Fintype.card ((runs b C plus within).K .two) = 2 ^ 256 := Shares.Witness.card_K .two
  rw [Engine.nodeChance, two, (runs_sized b C plus within).short, show (runs b C plus within).deep = 4 from rfl]
  norm_num
theorem levels_le (one : Bool) : (runs b C plus within).levels one ≤ 4 := by
  cases one
  exacts [(le_rfl : 4 ≤ 4), (by decide : 3 ≤ 4)]
variable (A : Mat) (msg : Bytes)
/-- At any counts within the caps, the loss of the session is under `2⁻¹¹⁹`. -/
theorem loss_lt {n : Counts} (cap : Capped n) : (session b C plus within A msg).loss n 32 (q ^ 11) < 1 / 2 ^ 119 := by
  have h₁ := terms_lt b C plus within A cap
  have h₂ := bound_nonneg (runs b C plus within) n.runs (q ^ 11)
  have h₃ : (Prep.Design.program (Full.order (key C plus within A) false 0)).nodeChance.toReal ≤ 1 / 2 ^ 240 :=
    (ENNReal.toReal_mono (by finiteness) (Full.node_le _ false 0)).trans_eq (by simp)
  have h₄ := mul_le_mul_of_nonneg_left (runs_node b C plus within) (Nat.cast_nonneg (α := ℝ) 32)
  have h₅ : (1 : ℝ) / 2 ^ 120 + 1 / 2 ^ 240 + (32 : ℕ) * (1 / 2 ^ 240) < 1 / 2 ^ 119 := by norm_num
  exact (add_le_add (add_le_add ((le_add_of_nonneg_right h₂).trans h₁.le) h₃) h₄).trans_lt h₅
theorem calls_le : calls (session b C plus within A msg) 4 ≤ 2 ^ 64 := by
  have := Full.last_eq (key C plus within A) false 0
  change ((Prep.Design.program (Full.order (key C plus within A) false 0)).last + 16 + 32 * (4 + 7)) * (9 + 1) ≤ _
  omega
theorem short_of {N : ℕ} (B : Batch.Program N) (r : BatchReq N) {k : ℕ} (h : Batch.made r .low = k ∧
      (Batch.openings B r).toOuterMeasure {o | ¬ ∀ P, ∀ i < Batch.made r P, o.Gives B 0 r P i} ≤ 7 / 2 ^ 70) :
    ((Batch.openings B r).toOuterMeasure {o | ¬ ∀ i < k, o.Gives B 0 r .low i}).toReal ≤ 7 / 2 ^ 70 := by
  have sub : {o : Batch.Opened | ¬ ∀ i < k, o.Gives B 0 r .low i} ⊆ {o | ¬ ∀ P, ∀ i < Batch.made r P, o.Gives B 0 r P i} :=
    fun o ho all => ho fun i hi => all .low i (h.1 ▸ hi)
  exact (ENNReal.toReal_mono (by finiteness) ((MeasureTheory.measure_mono sub).trans h.2)).trans_eq (by simp)
theorem short_eq {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (y : J.D.Order) (k : ℕ) {B r} (eB : J.D.batch = B) (er : y.r = r) :
    Setup.short y k = ((Batch.openings B r).toOuterMeasure {o | ¬ ∀ i < k, o.Gives B 0 r .low i}).toReal := by
  subst eB er; rfl
theorem short_nine {G : Engine (nine b)} {J : Setup (nine b) G} (y : J.D.Order) (B : Batch.Program 9) (r : BatchReq 9)
    (h : ((Batch.openings B r).toOuterMeasure {o | ¬ ∀ i < 32, o.Gives B 0 r .low i}).toReal ≤ 7 / 2 ^ 70)
    (eB : J.D.batch = B) (er : y.r = r) : Setup.short y 32 ≤ 7 / 2 ^ 70 := (short_eq y 32 eB er).trans_le h
theorem short_full (κ : Key) : ((Batch.openings (Full.design κ).batch (Full.request false)).toOuterMeasure
    {o | ¬ ∀ i < 32, o.Gives (Full.design κ).batch 0 (Full.request false) .low i}).toReal ≤ 7 / 2 ^ 70 :=
  short_of (N := 9) _ _ (Full.gives κ false).2
theorem short_le : Setup.short (session b C plus within A msg).y 32 ≤ 7 / 2 ^ 70 :=
  short_nine b _ _ _ (short_full (key C plus within A)) rfl rfl
end Nine

/-- **The premises of the claims on forgers can be met at once.** Among nine holders, all online, with or without the flag for a fixed online set and a round
of approval, each set of at most four corrupt holders has engines and a family of set-ups at the sizes of the design. Each forger
within the caps meets `Fits` with `ε = 2⁻¹²⁰`, and the bound on runs is under `2⁻¹²⁰` too. -/
theorem fits_met (b : Bool) (C : Finset (Fin 9)) (few : #C ≤ 4) :
    (nine b).Valid ∧ (nine b).σ = design ∧ (nine b).σ.delta < 1 ∧ ∃ (G : Engine (nine b)) (J : Mat → Setup (nine b) G),
      (∀ A, (J A).D.Sound) ∧ G.Sized ∧ (∀ A, (J A).E.Paired 256 ∧ (J A).E.Rings 256 (J A).X.used) ∧
      ∀ (B : Forger J) (n : Counts), (∀ pk, Keeps (B pk) n) → Capped n →
        Fits J C B n (q ^ 11) (1 / 2 ^ 120) ∧ G.bound n.runs (q ^ 11) < 1 / 2 ^ 120 := by
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq few (by decide : 4 ≤ Fintype.card (Fin 9))
  refine ⟨nine_valid b, rfl, ExactSeeds.Proof.designDelta.2.trans_lt (by norm_num), _, setup b C ⟨U, card⟩ sub,
    fun A => Prep.Proof.deals _ _ (setup_fits ..).design, runs_sized .., setup_rings b C _ sub, fun B n keeps cap =>
      ⟨⟨setup_fits b C _ sub, runs_fits .., keeps, fun A => ?_⟩, ?_⟩⟩
  · exact (le_add_of_nonneg_right (bound_nonneg ..)).trans (terms_lt b C ⟨U, card⟩ sub A cap).le
  · refine lt_of_le_of_lt (le_add_of_nonneg_left ?_) (terms_lt b C ⟨U, card⟩ sub 0 cap)
    unfold Setup.term SeedEngine.Setting.bound SeedEngine.Setting.Profile.perCall SeedEngine.Setting.perLink
    positivity
/-- **The premises of the claim on honest runs can be met,** among nine honest holders, for each hash, matrix, key and message. The
bound of the claim is then under `2⁻¹¹⁹`, and all 32 attempts give output but for a chance of `7 · 2⁻⁷⁰`. -/
theorem signs_met (b : Bool) (H : Bytes → Out) (pk : Online.Key) (msg : Bytes) :
    ∃ (G : Engine (nine b)) (J : Setup (nine b) G) (x : J.Session) (n : Counts),
      J.Fits pk.1.2 ∅ (q ^ 11) ∧ G.Fits ∅ (q ^ 11) ∧ x.Fits ∅ 32 ∧ x.msg = msg ∧ Keeps (x.sign H pk) n ∧
      x.loss n 32 (q ^ 11) < 1 / 2 ^ 119 ∧ short x.y 32 ≤ 7 / 2 ^ 70 :=
  let plus : SeedEngine.Sets (Fin 9) 4 := ⟨{0, 1, 2, 3}, by decide⟩
  ⟨_, _, session b ∅ plus (empty_subset _) pk.1.2 msg, _, setup_fits .., runs_fits .., session_fits .., rfl,
    sign_keeps H pk _ (levels_le b ∅ plus _), loss_lt b ∅ plus _ _ msg (capped_flat (calls_le b ∅ plus _ _ msg)), short_le ..⟩
theorem premisesMet : PremisesMet := by
  refine ⟨nine true, rfl, by decide, rfl, fun C few => ?_⟩
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 4) few (by decide : 4 ≤ Fintype.card (Fin 9))
  exact ⟨_, setup true C ⟨U, card⟩ sub, runs_fits .., runs_sized .., fun A => ⟨setup_fits .., (setup_rings ..).1,
    (setup_rings ..).2, (by decide : 10 ≤ 2 ^ 32), Full.places_le _, session true C _ sub A [], session_beside .., short_le ..,
    Full.last_eq _ false 0, Full.node_le _ false 0⟩⟩
/-- **The inputs of this set-up also hold carried parts.** Each list of salts, with the name and last digest of an earlier batch, gives a
party that knows this batch by the number `n` a request whose 32 attempts take the kept parts of batch `n` and new fresh parts. -/
theorem carried_met (b : Bool) (C : Finset (Fin 9)) (plus : SeedEngine.Sets (Fin 9) 4) (within : C ⊆ plus.1) (A : Mat)
    (salt : Fin 9 → SeedEngine.Witness.Digest) (rid g : SeedEngine.Witness.Digest) (new n : ℕ) :
    ∃ r, (setup b C plus within A).request (salt, some (rid, g)) new (fun _ => some n) = some r ∧
      r.attempts = (List.range 32).map fun i => ((n, i), (new, i)) := by
  have get : (setup b C plus within A).order (salt, some (rid, g)) = some (Full.order (key C plus within A) true rid) :=
    picker_order _ true rid nofun
  unfold Setup.request
  rw [get]
  exact ⟨_, rfl, rfl⟩

/-! ## A forger with no bound on its work -/

section Solver
variable {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (H : Bytes → Out) (e : Rho → Mat) (C : Finset G.H)
/-- The forger that finds a short key and signs on the nonce 0. It makes no call. -/
def solver : Forger J := fun pk => pure ([], ExactSeeds.Witness.zeroSig H pk.1 (ExactSeeds.Witness.someKey pk) [])
theorem solver_keeps (pk : Online.Key) : Keeps (solver J H pk) (flat 0) := keeps_flat trivial
theorem play_pure {α : Type} (J : Setup Γ G) (a : Rho × Mat) (s : Pair) (y : α) :
    (SeedEngine.Setting.real J.X).law (play H C a s (pure y : J.Caller α)) = PMF.pure (y, State.start J) :=
  ((SeedEngine.Setting.real J.X).law_sample_seq _ fun _ => pure (y, State.start J)).trans
    (by simp only [Env.law_pure, PMF.bind_const])
theorem start_attempts (J : Setup Γ G) : (State.start J).attempts C = 0 :=
  sum_eq_zero fun _ h => by simp [State.start] at h
theorem start_unsigned (J : Setup Γ G) (few : #C < Γ.approvers) (m : Bytes) : ¬ (State.start J).Signed C m := by
  rintro ⟨r, -, sub, card, all, -⟩
  obtain ⟨j, hj, out⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := r.S) (by omega)
  obtain ⟨_, ⟨_, h, -⟩, -⟩ := all j (mem_sdiff.2 ⟨by split_ifs; exacts [hj, sub hj], out⟩)
  exact List.not_mem_nil h
/-- **Control: the game can be won.** With fewer corrupt holders than approvers, a forger that finds a short key wins the ordinary
and the strong game surely, with no call and no attempt. So the bounds say something only through the stock signer. -/
theorem solver_wins (few : #C < Γ.approvers) (cap : ℕ) (strong : Bool) :
    (World.plain H e).Pr (game J H e C cap strong (solver J H)) = 1 := by
  have key (a : Rho × Mat) (s : Pair) (hs : s ∈ Stock.key.support) :
      (accepts (World.plain H e).hash 55 (.of a (image a.2 s)) []
        (ExactSeeds.Witness.zeroSig H a (ExactSeeds.Witness.someKey (a, image a.2 s)) []) : LowerBounds.Exact.Plain Prop) = pure True := by
    have h : ∃ s' : Pair, (size s'.1 ≤ 4 ∧ size s'.2 ≤ 4) ∧ image a.2 s' = image a.2 s := ⟨s, Stock.key_short hs, rfl⟩
    have k : ExactSeeds.Witness.someKey (a, image a.2 s) = h.choose := dif_pos h
    have := ExactSeeds.Witness.zeroSig_accepts H a [] h.choose_spec.1.1 h.choose_spec.1.2
    rwa [h.choose_spec.2, ← k] at this
  have draw {α : Type} (p : PMF α) (f : α → (World.plain H e).Prog Prop)
      (h : ∀ a ∈ p.support, mean ((World.plain H e).env.law (f a)) ind = 1) :
      mean ((World.plain H e).env.law (sample p >>= f)) ind = 1 := by
    rw [Env.law_sample_seq, mean_bind]
    exact (mean_congr _ h).trans (mean_const _ _)
  have : (World.plain H e).env.law (game J H e C cap strong (solver J H)) True = 1 := by
    rw [← mean_ind_true]
    refine draw (unif Rho) _ fun rho _ => draw Stock.key _ fun s hs => draw _ _ fun y hy => ?_
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 (play_pure H C _ _ s _ ▸ hy)
    refine (congrArg (fun p => mean ((World.plain H e).env.law (p >>= _)) ind) (key _ s hs)).trans ?_
    refine (congrArg (mean · ind) (Env.law_pure _ _)).trans ((mean_pure _ _).trans ?_)
    refine ind_pos ⟨trivial, (start_attempts C _).trans_le (Nat.zero_le _), ?_⟩
    split_ifs
    · rintro ⟨_, -, _, h, -⟩
      exact List.not_mem_nil h
    · exact start_unsigned C _ few _
  exact (congrArg ENNReal.toReal this).trans ENNReal.toReal_one
/-- **Limit: the count of corrupt holders matters.** With as many corrupt holders as approvers and no round of approval, each message
counts as signed in each state, so no forger wins the ordinary game and the claim on it says nothing. -/
theorem signed_all (J : Setup Γ G) (many : Γ.approvers ≤ #C) (none : Γ.approval = false) (st : J.State) (m : Bytes) :
    st.Signed C m := by
  obtain ⟨S, sub, card⟩ := exists_subset_card_eq many
  refine ⟨⟨m, S, S, [], [], false⟩, rfl, Subset.rfl, card, fun j hj => ?_, by simp [none]⟩
  rw [ite_self] at hj
  exact absurd (sub (mem_sdiff.1 hj).1) (mem_sdiff.1 hj).2
end Solver
end ExactSeeds.Joined.Witness
