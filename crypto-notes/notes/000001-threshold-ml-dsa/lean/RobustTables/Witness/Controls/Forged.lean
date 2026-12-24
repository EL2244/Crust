import RobustTables.Witness.Controls.GivesUp
import RobustTables.Witness.Controls.Met

/-! # Controls: two broken copies lose the forgery game -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (bits smoothFactor)
open MoulinTables.Witness (few made keysPass pr_zero)
open MoulinTables.Honest (only_bind only_call)
open Plays
open scoped ENNReal

/-! ## The forger -/
variable {X : Firm (few 0)} {r : Rules X} {ν : Shares → PMF Pair} {key : Key} {ε : ℝ}
/-- Commit on attempt 0, a second pass with `K = {0}`, and (A1). It gives the mask `μ` if both Commit and (A1) were answered. -/
def both : X.Player (Option (Vec 5 Fq)) := do
  let c ← act (.commit 0 0); act (.pass 0 0 {0}); let a ← act (.audit 0 0)
  pure (if c = none then none else a.map (·.2.μ))
/-- The rest of batch 0 after its kit, with the set `K` at the pass. The holder is asked to take the three items. -/
def taking (K : Finset Name) : X.Player Unit := do
  let _ ← plain (.coin 0); let _ ← plain (.nonce 0 0); naming 0; passing 0 0 K
  act (.hold 0 (.coin 0)); act (.hold 0 (.kit 0)); act (.hold 0 (.attempt 0))
def upToMask (K : Finset Name) : X.Player (Option (Vec 5 Fq)) := do
  taking K; let μ ← both; let _ ← plain (.take 0 0 0)
  pure μ
/-- **The forger.** It has one batch made, asks for Commit and (A1) on its attempt, and gives up if one of them is refused. Else it has `[0]` listed, reads
`s₁` from the response and signs the empty message. -/
def peeker (K : Finset Name) : X.Player (Bytes × Sig) := do
  (do let _ ← plain .key; act (.name none {} 0)); let _ ← plain (.kit 0 0)
  (← upToMask K).elim (pure junk) withMask

/-- The state after `taking`. -/
structure Taken (key : Key) (K : Finset Name) (F : X.Front) (W : X.Held) : Prop where
  front : F.stage 0 0 = .passed ∧ F.chosen 0 = some K
  keyed : W.desk.book.key = some key.pub
  marks : W.desk.book.mark 0 (.coin 0) = some .free ∧ W.desk.book.mark 0 (.kit 0) = some .free ∧ W.desk.book.mark 0 (.attempt 0) = some .waits
  rest : .attempt 0 ∈ W.desk.book.made ∧ W.desk.book.committed = ∅ ∧ W.desk.committed = ∅ ∧ W.desk.book.tries = 0 ∧ W.desk.book.signed = []
theorem taking_ends {G : Fix X} {K n} {V : Vault (few 0)} (three : Threes X) (hK : K ⊆ {0}) (may : r.audits → 0 ∉ K) :
    Ends r ∅ ∅ 1 G key (fun _ s => Taken key K s.1 s.2.1 ∧ s.2.2.kits = V.kits) (taking K)
    ({ names := update (fun _ => none) none (some {}), points := n }, { desk := { book := made (.kit 0) { key := some key.pub, keyed := True } } }, V) := by
  have bt (y) : X.batch y = number y := by rw [three.batch]
  rw [← bind_pure (taking K)]
  simp only [taking, naming, passing, LawfulMonad.bind_assoc]
  refine on_coin (by simp [made]) fun _ V₁ k₁ _ => ends_seq fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := (nonce_ends (by simp [made])).1 hy
  have k₂ : z.2.kits = V.kits := by
    simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hz
    obtain ⟨_, -, _, -, _, -, rfl⟩ := hz
    exact k₁
  clear hy hz
  iterate 3 refine on_name (by simp [made]) fun _ => ?_
  refine on_lock (by simp [Front.MayLock, three.crew, three.items]) fun _ _ => on_ready (by simp [Front.move])
    (on_pass (by simpa [Front.move, three.attempts] using hK) ?_)
  refine on_hold (by simp [MayHoldBy, Front.move, bt, number, made]) ⟨blank_begun, fun _ => rfl⟩ fun _ z₁ => ?_
  refine on_hold (by simp [MayHoldBy, Front.move, bt, number, made, Book.setMarks]) ⟨blank_begun, z₁⟩ fun _ z₂ => ?_
  refine on_hold (by simpa [three.mayHold, Front.move, made, Book.setMarks] using may) ⟨blank_begun, z₂⟩ fun _ z₃ => ends_pure ⟨⟨?_, rfl, ?_, ?_⟩, k₂⟩
  all_goals simp [Front.move, made, Book.setMarks, MoulinTables.Witness.fresh]
theorem both_ends {G : Fix X} {K F W} {V : Vault (few 0)} (ok : X.Fine ∅ ∅ ε) (three : Threes X) (top : (V.kits 0).coin.2 = 123)
    (hr : K = {0} ∧ ¬ r.audits ∨ K = ∅ ∧ ¬ r.onePass) (h : Taken key K F W) : Ends r ∅ ∅ 1 G key (fun a s => ∃ μ, a = some μ ∧ Primed key μ s)
    (do let μ ← both; let _ ← plain (.take 0 0 0); pure μ) (F, W, V) := by
  obtain ⟨hF, hk, m, rest⟩ := h
  have may : r.audits → 0 ∉ K := by rcases hr with ⟨-, h⟩ | ⟨rfl, -⟩; exacts [fun x => absurd x h, by simp]
  simp only [both, LawfulMonad.bind_assoc, pure_bind]
  refine on_commit ⟨by simpa [three.mayHold, hF] using may, by simp [Desk.Waits, m, rest]⟩ hk ⟨rest.1, by simp [rest], by simp [rest], split_sums ok _ _⟩ ?_
  obtain ⟨F', e', a⟩ : ∃ F' : X.Front, (∀ W, fixed G.all (moveBy r ∅ ∅ 1 key (.pass 0 0 {0}) (F, W, V)) = .pure ((), F', W, V)) ∧ F'.Audits 0 0 := by
    by_cases o : r.onePass
    · exact ⟨F, fun _ => by simp [moveBy, hF.1, o], by rcases hr with ⟨rfl, -⟩ | ⟨-, h⟩; exacts [by simp [three.audits, hF], absurd o h]⟩
    · exact ⟨_, fun _ => by simp only [moveBy]; rw [if_pos (.inr ⟨o, hF.1⟩)]; rfl, by simp [three.audits, Front.move]⟩
  refine ends_gives (e' _) (on_audit ⟨a, by simp [members]⟩ ?_)
  refine on_take ⟨hk, by simp [m]⟩ fun _ => ends_pure ⟨_, if_neg (Option.some_ne_none _), hk, ?_, ?_, rest.2.2.2.2, funext fun i => ?_, top⟩
  · simp [Book.setMarks, m]
  · simp
  · simp [claimed, Named.atZero, Points.fill, Points.phi]
theorem peeker_odds {K} (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hr : K = {0} ∧ ¬ r.audits ∨ K = ∅ ∧ ¬ r.onePass) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4)
    (hk : KeyTest key.2) : .ofReal 0.2 * .ofReal 0.135 ≤ odds r ∅ ∅ 1 ν key (peeker K) ({}, {}, {}) fun _ => none := by
  refine odds_calm (P := fun _ s => ∃ n, s = ({ names := update (fun _ => none) none (some {}), points := n },
    { desk := { book := { key := some key.pub, keyed := True } } }, {})) (only_bind (only_call trivial) fun _ => only_call trivial) (fun G => ends_seq fun y hy => ?_) ?_
  · rw [(key_ends hk).1 hy, ← bind_pure (act _)]
    exact on_name (by simp) fun n => ends_pure ⟨n, rfl⟩
  rintro _ _ U ⟨n, rfl⟩ hU
  refine odds_kit (by simp) fun _ V top => odds_calm ?_ (fun G => ends_then (taking_ends three ?_ ?_) fun _ _ _ _ h => both_ends ok three (h.2 ▸ top) hr h.1) ?_
  · simp only [upToMask, taking, naming, passing, both]
    repeat' first | refine only_bind ?_ fun _ => ?_ | exact only_call trivial | trivial
  · rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · rcases hr with ⟨-, h⟩ | ⟨rfl, -⟩; exacts [fun x => absurd x h, by simp]
  · rintro _ s U' ⟨μ, rfl, h⟩ hU'
    exact withMask_odds ok three h1 h2 h fun z => (hU' z).trans (hU z)

/-- A host that refuses one of the two requests leaves the forger with nothing. -/
theorem peeker_junk {Z σ : Type} {Y : Z → Type} {h : (x : Bytes ⊕ X.Move) → σ → Prog Z Y (Two (fun _ => Out) Firm.Move.Reply x × σ)} (front : σ → X.Front)
    (commit : ∀ s, Sure (fun y => y.1 = none ∨ (front y.2).MayHold 0 (.attempt 0)) (h (.inr (.commit 0 0)) s))
    (pass : ∀ s, Sure (fun y => front y.2 = (front s).note ∅ (.pass 0 0 {0})) (h (.inr (.pass 0 0 {0})) s))
    (audit : ∀ s, Sure (fun y => y.1 = none ∨ (front s).Audits 0 0) (h (.inr (.audit 0 0)) s)) (three : Threes X) (K s) :
    Sure (·.1 = junk) ((peeker K).serve h s) := by
  have b (s) : Sure (·.1 = none) (both.serve h s) := by
    simp only [both, act, serve_seq, serve_call]
    refine (commit s).bind fun y hy => (pass _).bind fun z hz => (audit _).bind fun w hw => Sure.pure ?_
    rcases hy with hy | hy
    · exact if_pos hy
    · have : (front y.2).note ∅ (.pass 0 0 {0}) = front y.2 := if_neg fun x => by
        have := hy.1; rw [three.batch, number, x.1] at this; cases this
      rw [hw.resolve_right (by rw [hz, this]; exact hy.2)]; exact ite_self _
  simp only [peeker, upToMask, taking, serve_seq, LawfulMonad.bind_assoc]
  iterate 10 refine Sure.seq fun _ => ?_
  exact (b _).bind fun y hy => Sure.seq fun _ => by simp only [hy]; exact Sure.pure rfl
theorem peeker_loses (three : Threes X) (K) (key : Key) : Sure (·.1 = junk) (played ∅ ∅ 1 key (peeker (X := X) K)) := by
  rw [played_eq]
  refine peeker_junk (·.1) (fun ⟨F, W, V⟩ => ?_) (fun _ => by exact rfl) (fun ⟨F, W, V⟩ => ?_) three K _ <;> rw [Plays.host, Firm.move] <;> split <;> rename_i c
  · exact Sure.seq fun _ => Sure.pure (by split_ifs; exacts [Or.inr c.1, Or.inr c.1, Or.inl rfl])
  · exact Or.inl rfl
  · exact (Sure.any _).mono fun _ _ => Or.inr c.1
  · exact Or.inl rfl
theorem peeker_ends (three : Threes X) (K) : Sure (·.1 = junk) ((peeker (X := X) K).serve (aheadHost ∅ ∅) {}) := by
  refine peeker_junk (·.front) (fun G => ?_) (fun _ => by exact rfl) (fun G => ?_) three K _ <;> simp only [aheadHost, aheadMove] <;> split_ifs with c
  · refine Sure.seq fun _ => ?_
    split
    · exact Sure.seq fun _ => Sure.seq fun _ => Sure.pure (.inr c)
    · exact Sure.pure (.inl rfl)
  · refine Sure.seq fun _ => ?_
    split
    · exact Sure.pure (.inr c)
    · exact Sure.pure (.inl rfl)
  · exact Sure.pure (.inl rfl)
  · exact (Sure.any _).mono fun _ _ => .inr c.1
  · exact Sure.pure (.inl rfl)
theorem peeker_calls (K) : (peeker (X := X) K).Calls 33 33 33 := by
  have : Prog.Calls (fun _ => true) (peeker (X := X) K) 33 := by
    have one {x : Bytes ⊕ X.Move} : Prog.Calls (fun _ => true) (call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) x) 1 := .call_one _
    have tail (μ : Vec 5 Fq) : Prog.Calls (fun _ => true) (withMask (X := X) μ) 15 := by
      refine .bind (a := 3) (b := 12) (.bind one fun _ => .bind one fun _ => .bind one fun _ => .pure _ 0) fun a => ?_
      cases a.1 with
      | none => exact .pure ..
      | some k =>
        simp only [Option.elim_some, digest, challengeOf, testOn, releaseOn, openFirst, signWith, LawfulMonad.bind_assoc, pure_bind]
        iterate 12 refine .bind_le one (fun _ => ?_) (Nat.add_comm 1 _).le
        exact .pure ..
    simp only [peeker, upToMask, taking, naming, passing, both, LawfulMonad.bind_assoc, pure_bind]
    iterate 18 refine .bind_le one (fun _ => ?_) (Nat.add_comm 1 _).le
    generalize @ite (Option (Vec 5 Fq)) _ (_) _ _ = μ
    cases μ
    exacts [.pure .., tail _]
  exact ⟨(this.of_le fun _ _ => rfl).law, (this.of_le fun _ _ => rfl).law, (this.of_le fun _ _ => rfl).law⟩

theorem peeker_wins {K} (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hr : K = {0} ∧ ¬ r.audits ∨ K = ∅ ∧ ¬ r.onePass) :
    1 / 64 ≤ Pr (gameBy r ∅ ∅ 1 ν fun _ => peeker K) := by
  rw [pr_gameBy]
  refine (ENNReal.ofReal_le_iff_le_toReal (mean_ne_top _ fun _ => PMF.coe_le_one _ _)).1 ?_
  refine le_trans ?_ (mean_mono (g := fun key => ind (KeyTest key.2) * (.ofReal 0.2 * .ofReal 0.135)) _ fun key hkey => ?_)
  · simp only [mean_mul_const, ideal, mean_bind', mean_pure', mean_const]
    refine le_trans ?_ (mul_le_mul_left (keysPass.trans_eq (mean_ind _ _).symm) _)
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · have s : key.2 ∈ Stock.key.support := by
      simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
      obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
    by_cases hk : KeyTest key.2
    · rw [ind_pos hk, one_mul]; exact peeker_odds ok three hr (Stock.key_short s).1 (Stock.key_short s).2 hk
    · rw [ind_neg hk, zero_mul]; exact zero_le
theorem peeker_bound (three : Threes X) (K) (μ : PMF Shift) {F : ℝ} (hF : 0 ≤ F ∧ F ≤ 2) :
    bound ∅ ∅ 1 (bits 256) ν μ F (fun _ => peeker (X := X) K) 33 33 33 ≤ bits 150 := by
  have a := Join.factor_le (Q := 1) (by norm_num)
  have c : (2 : ℝ) ^ (0.19 : ℝ) ≤ 2 := by simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (show (0.19 : ℝ) ≤ 1 by norm_num)
  have n (k : ℕ) {x : ℝ} (e : k ≤ x) : bits x ≤ 1 / 2 ^ k := Honest.bits_le e
  have pos := Honest.bits_pos
  rw [bound, end_junk _ _ _ _ _ (peeker_ends three K)]
  generalize e : (((33 + 1088 * 33 : ℕ) : ℝ) + 2 ^ 18 * ((66 * 33 : ℕ) + 1)) ^ 2 * bits 512 = y
  have y0 : 0 ≤ y := e ▸ mul_nonneg (sq_nonneg _) (pos _).le
  have y1 : y ≤ bits 192 := by
    have := n 256 (x := 512) (by norm_num)
    rw [← e, show bits 192 = 1 / 2 ^ 192 from Honest.bits_nat 192]; push_cast; linarith
  have b := Join.power_le (a := 192) y0
  have c' : (2 : ℝ) ^ (192 / 256 : ℝ) ≤ 2 := by simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (show (192 / 256 : ℝ) ≤ 1 by norm_num)
  rw [max_eq_right y1] at b
  have d := mul_le_mul (a.trans c) (b.trans (mul_le_mul c' (n 192 (by norm_num)) (pos _).le two_pos.le)) (Real.rpow_nonneg y0 _) two_pos.le
  generalize smoothFactor ^ (3 * 1) * Real.exp ((1 : ℕ) * Row.three.loss) * _ = z at d
  have t : (3 * (33 : ℕ) + 34 * (33 : ℕ)) * bits 256 + floor 1 (33 + 1088 * 33) (66 * 33) + z ≤ 1 / 2 ^ 158 := by
    have := n 256 (x := 256) (by norm_num); have := n 217 (x := 217) (by norm_num); have := n 256 (x := 299) (by norm_num)
    have := n 256 (x := 333) (by norm_num); have := n 256 (x := 490) (by norm_num); have := n 160 (x := 160) (by norm_num)
    simp only [floor, Row.floor, Row.farBits]; push_cast; linarith
  rw [show bits 150 = 1 / 2 ^ 150 from Honest.bits_nat 150, show 1 * (few 0).N = 1 from rfl, pow_one]
  nlinarith [mul_le_mul_of_nonneg_left t hF.1, hF.2]

/-- **A copy with no test on audited attempts loses the forgery game.** One holder signs alone, at a cap of one attempt, for each sampler. If an attempt in `K` may be held and
committed, `peeker {0}` wins with a chance of 1/64 or more. It makes at most 33 calls of each kind, the bound of `Unforgeable` at this forger is at most `2^-150`, and in the game it never wins. -/
theorem audit_forged (ok : X.Fine ∅ ∅ (bits 256)) (three : Threes X) (ν : Shares → PMF Pair) (μ : PMF Shift) {F : ℝ} (hF : 1 ≤ F ∧ F ≤ 2) :
    let A : KeyShown → X.Player (Bytes × Sig) := fun _ => peeker {0}
    (∀ w, (A w).Calls 33 33 33) ∧ 1 / 64 ≤ Pr (gameBy { audits := False } ∅ ∅ 1 ν A) ∧ bound ∅ ∅ 1 (bits 256) ν μ F A 33 33 33 ≤ bits 150 ∧
    Pr (Firm.game ∅ ∅ 1 ν A) = 0 :=
  ⟨fun _ => peeker_calls _, peeker_wins ok three (.inl ⟨rfl, id⟩), peeker_bound three _ μ ⟨zero_le_one.trans hF.1, hF.2⟩, game_junk _ _ _ _ (peeker_loses three _)⟩
/-- **A copy that takes a second set `K` after Commit loses the forgery game,** in the same setting, against `peeker ∅`. -/
theorem tally_forged (ok : X.Fine ∅ ∅ (bits 256)) (three : Threes X) (ν : Shares → PMF Pair) (μ : PMF Shift) {F : ℝ} (hF : 1 ≤ F ∧ F ≤ 2) :
    let A : KeyShown → X.Player (Bytes × Sig) := fun _ => peeker ∅
    (∀ w, (A w).Calls 33 33 33) ∧ 1 / 64 ≤ Pr (gameBy { onePass := False } ∅ ∅ 1 ν A) ∧ bound ∅ ∅ 1 (bits 256) ν μ F A 33 33 33 ≤ bits 150 ∧
    Pr (Firm.game ∅ ∅ 1 ν A) = 0 :=
  ⟨fun _ => peeker_calls _, peeker_wins ok three (.inr ⟨rfl, id⟩), peeker_bound three _ μ ⟨zero_le_one.trans hF.1, hF.2⟩, game_junk _ _ _ _ (peeker_loses three _)⟩
/-- **The premises can be met, with those of `Unforgeable`:** one holder, exact noise and the factor 1. -/
theorem forged_met : ∃ (X : Firm (few 0)) (ν : Shares → PMF Pair) (μ : PMF Shift), X.Fine ∅ ∅ (bits 256) ∧ Threes X ∧ Under 17 (few 0).dev ν μ 1 :=
  let ⟨X, ok, three⟩ := solo_met
  ⟨X, (exactNoise 17 (few 0).dev · 0), pure 0, ok, three, fun _ _ => by rw [ENNReal.ofReal_one, one_mul]; exact (congrFun (congrArg _ (PMF.pure_bind _ _)) _).ge⟩

end RobustTables.Witness.Controls
