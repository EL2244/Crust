import Sylvanite.Witness.PwBlindGuess
import Sylvanite.Witness.PwYardGuess
import Sylvanite.Spec.Code.Pw.YardArgon
/-! Controls for the budgets of `Claim.harden`: every kind of call reaches the code and has its price, and at 2^20 logins and 2^40 hash
queries all terms but those of the assumptions are small. -/
open ENNReal
namespace Sylvanite.Witness.PwBudget
open Final Final.Model Final.Uc Pw Pw.Yard Impl.Pw Headline
open PwYardLive (desk cfg served)

/-- One call of each kind, and one answer from each source. -/
noncomputable def kinds : List Op := [.key, .load [] [], .corrupt 0, .draw PwBlindGuess.two, .send [] [] ⟨[0], 0, false, fun _ => true⟩,
  .enrol (cfg 0 []) desk [] none, .enrol (cfg 0 []) desk [] (some []), .check (cfg 0 []) desk [] none, .check (cfg 0 []) desk [] (some []),
  .change (cfg 0 []) desk [] none (some []), .change (cfg 0 []) desk [] (some []) none, served 0, .answer desk 0 (.given []) false,
  .answer desk 0 (.fails none) true, .renew (cfg 1 [0]) desk 0, .steal [], .plant [] (some []), .plant [] none, .restore 0]

theorem prices : kinds.map (fun q => (Op.weights.key q, Op.weights.theft q, Op.weights.own q, Op.weights.call q, q.fee, q.toll)) =
    let r := 2 ^ 39 + 2
    [(1, 0, 0, 1, 2 ^ 31, 0), (0, 0, 0, 1, 2 ^ 31, 0), (0, 1, 0, 1, 0, 0), (0, 0, 0, 1, 0, 0), (0, 0, 0, 1, 0, 0), (0, 0, 1, 1, 0, 0),
      (0, 0, 1, 1, r, 0), (0, 0, 1, 1, 0, 0), (0, 0, 1, 1, r, 0), (0, 0, 1, 1, 0, 0), (0, 0, 1, 1, r, 0), (0, 0, 1, 1, 2 ^ 7, 2),
      (0, 0, 1, 1, 2 ^ 7, 2), (0, 0, 1, 1, 2 ^ 7, 2), (0, 0, 1, 1, r, 0), (0, 0, 0, 1, 0, 0), (0, 0, 0, 1, 0, 0), (0, 0, 0, 1, 0, 0),
      (0, 0, 0, 1, 0, 0)] := rfl

variable {Leak : Type} {M : Model Bytes H}
def script : List Op → Adv M Leak Op Op.Ans Unit
  | [] => .pure ()
  | q :: l => .query (.inr (.inl q)) fun _ => script l

theorem script_cost (w : (M.E ⊕ Bytes) ⊕ (Op ⊕ Unit) → ℕ) (l) :
    (script (M := M) (Leak := Leak) l).Cost w (l.map fun q => w (.inr (.inl q))).sum := by
  induction l with
  | nil => exact .pure ..
  | cons q l ih => exact .query _ _ _ fun _ => ih

theorem script_bounds : Op.weights.Bounds (RG := Op.Ans) (script (M := M) (Leak := Leak) kinds) ⟨0, 1, 1, 10, 19⟩ ∧
    Calls (script (M := M) (Leak := Leak) kinds) (Sum.elim Op.fee fun _ => 0) (2 ^ 42) :=
  by refine ⟨⟨?_, ?_, ?_, ?_, ?_, Nat.one_pos⟩, ?_⟩ <;> refine (script_cost _ _).mono ?_ <;>
    simp [kinds, served, Op.weights, Op.runs, Op.fee]

/-- No kind of call is refused before it reaches the code. -/
theorem kinds_small [Raid.Channel] (X : Setting) (rates t) (win : ∀ {K St SK}, Unit → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop)
    (tested real O) : ∀ q ∈ kinds, (YardPlay.onYard X rates t win O).small q ∧ (YardPlay.onYardOff X rates t win O).small q ∧
      (YardPlay.onKeptOff X rates t tested real win O).small q ∧
      (YardPlay.onHeeded X real rates t O).small q := by
  have : ∀ q ∈ kinds, (YardPlay.onYard X rates t win O).small q := by
    simp [kinds, YardPlay.onYard, YardPlay.yard, HardenPlay.short, HardenPlay.long, HardenPlay.okCfg, HardenPlay.okNet, WebPlay.okDesk,
      YardPlay.fits, YardPlay.okSrc, cfg, PwYardLive.desk, served]
  exact fun q h => ⟨this q h, this q h, this q h, this q h⟩

/-- One call of each kind in the games of the rules and of the quota for each tag. -/
def steps : List Rules.Op := [.load [] [], .visit (.enrol [] []), .visit (.check [] []), .visit (.change [] [] []), .renew 0,
  .answer 0 (.ok []), .answer 0 (.error none), .lose []].map (.step (cfg 0 []) desk) ++ [.plant [] []]
noncomputable def raids : List Raid.Op := let n : Harden.Net := ⟨[0], 0, false, fun _ => true⟩
  [.key, .load [] [], .corrupt 0, .draw PwBlindGuess.two, .send [] [] n, .enrol (cfg 0 []) [] [] [], .verify (cfg 0 []) [] (some []),
    .rekey (cfg 0 []) 0, .again (cfg 0 []) 0 (some []), .deliver 0 n, .reply 0 [], .steal 0]

/-- Nor in the games of the quotas and the rules, or behind honest failure counts. -/
theorem more_small [Raid.Channel] (X : Setting) (rates t n j t₀ t₁ p g off firm O) (l : Fin 1) (now : Set.Icc 0 0) :
    let rate : sylvanite_pw.quota.Rate := ⟨1#u64, 1#u64⟩
    (∀ q ∈ kinds, (YardPlay.onOverdrawing X rates t O).small q ∧ (YardPlay.onDraining X rates t n j t₀ t₁ p O).small q ∧
      ((YardPlay.onGuessingOff X rates t off g p O).kept (rateV rate) 1 0 0).small (q, l, now) ∧
      (YardPlay.onLive X firm rate 1 0 0 rates t O).small (q, l, now)) ∧
    (∀ q ∈ steps, (RulesPlay.onCurrent X O).small q) ∧
    ∀ q ∈ raids, (LimitPlay.onRaid X mapLedger rate (fun _ => 0#u64) 1 0 0 rates firm false
      (Raid.raid X.shapes (ratesV rates) firm fun (_ : Unit) _ => True) id O).small (q, l, now) := by
  intro rate
  obtain ⟨now, h⟩ := now
  obtain rfl : now = 0 := Nat.le_zero.1 h.2
  have d : WebPlay.okDesk (holding (rateV rate) 0 0 desk) := by
    refine ⟨by decide, by decide, by decide, fun x h => ?_⟩
    have : x ∈ [0, 1] := by revert x; show ∀ x, some x ∈ [some 0, some 0, some 1, some 0] → _; simp
    simp at this; omega
  have k : ∀ q ∈ kinds, (YardPlay.onYard X rates t (fun (_ : Unit) _ _ => True) O).small (q.desk (holding (rateV rate) 0 0)) := by
    simp [kinds, Op.desk, d, YardPlay.onYard, YardPlay.yard, HardenPlay.short, HardenPlay.long, HardenPlay.okCfg, HardenPlay.okNet,
      YardPlay.fits, YardPlay.okSrc, cfg, served]
  refine ⟨fun q h => have := (kinds_small X rates t (fun _ _ _ => True) (fun _ => true) true O q h).1; ⟨this, this, k q h, k q h⟩, ?_, ?_⟩
  · simp [steps, RulesPlay.onCurrent, RulesPlay.current, CodeGame.watch, RulesPlay.game, HardenPlay.short, HardenPlay.okCfg, WebPlay.okDesk,
      ProbePlay.okEvent, cfg, PwYardLive.desk]
  · simp [raids, LimitPlay.onRaid, LimitPlay.raid, RaidPlay.raid, HardenPlay.short, HardenPlay.long, HardenPlay.okCfg, HardenPlay.okNet, cfg]
    simpa using PwBlindGuess.short_two

/-- Nor at the one set of costs that these calls name, where a call of Argon2id at lower costs is. -/
theorem kinds_dear [Raid.Channel] (X : Setting) (rates t) (win : ∀ {K St SK}, Unit → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop)
    (F O) : let c := YardPlay.onArgon X (· = ⟨19456, 2, 1⟩) rates t win F O
    (∀ q ∈ kinds, c.small (.inl q)) ∧ ∀ s y, c.small (.inr (⟨19456, 2, 1⟩, s, y)) ∧ ¬ c.small (.inr (⟨8, 1, 1⟩, s, y)) := by
  have : ∀ q ∈ kinds, q.costly (· = ⟨19456, 2, 1⟩) := by
    have e : Stored (· = ⟨19456, 2, 1⟩) (some []) := by rintro _ ⟨⟩ _ ⟨⟩
    have e' : Stored (· = ⟨19456, 2, 1⟩) none := nofun
    simp [kinds, Op.costly, cfg, served, e, e']
  exact ⟨fun q h => ⟨(kinds_small X rates t win (fun _ => true) true O q h).1, this q h⟩,
    fun _ _ => ⟨⟨trivial, rfl⟩, fun h => nomatch h.2⟩⟩

/-- 2^20 logins of two calls each, 2^40 hash queries, one key; `fees` if all logins are of other users. -/
def busy : Budget := ⟨2 ^ 40, 1, 1, 2 ^ 21, 2 ^ 22⟩
def fees : ℕ := 2 ^ 20 * (2 ^ 39 + 2 + 2 ^ 7) + 2 ^ 31

set_option exponentiation.threshold 500 in
/-- The terms beside `p` and the OPRF's, online, offline and with 2^30 calls of Argon2id, for 2^30 guesses. -/
theorem rest_small : let b := busy.playing fees; let b' := busy.aided 2 8; let work := Raid.raidWork (2 ^ 31) (2 ^ 42)
    let w := Raid.Argon.argWork (2 ^ 31) (2 ^ 42) (b.playing (2 ^ 30 + b.own)); let β := slipErr romErr (2 ^ 31) (2 ^ 42) b
    romTwin (2 ^ 30) (work b) + romErr b.calls (work b) + 2 * β ≤ 1 / 2 ^ 110 ∧
    romTwin (2 ^ 30) (work b') + romErr b'.calls (work b') + 2 * romErr 0 (work b') ≤ 1 / 2 ^ 110 ∧
    romTwin (2 ^ 30) w + Raid.Argon.argErr b.calls w + β ≤ 1 / 2 ^ 110 := by
  have r : Quantum.rt ((2 ^ 30 : ℕ) : ℝ≥0∞) = 2 ^ 15 := by
    rw [Quantum.rt, show ((2 ^ 30 : ℕ) : ℝ≥0∞) = (2 ^ 15) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]; norm_num
  simp only [romTwin, r, romErr, slipErr, Raid.Argon.argErr, Raid.raidWork, Raid.Argon.argWork, Harden.rogueWork, Budget.aided,
    Budget.playing, busy, fees]
  refine ⟨?_, ?_, ?_⟩ <;> rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] <;>
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow] <;> norm_num

theorem counts : (Op.weights.count (busy.playing fees)).key = 1 ∧ (Op.weights.count (busy.playing fees)).start = 2 ^ 22 ∧
    (Op.weights.count (busy.playing fees)).finish = 2 ^ 22 := by decide +kernel

set_option exponentiation.threshold 500 in
/-- The OPRF's term is 15 times the advantages against Module-LWE and the PRF, plus 2^-70; on the open channel plus 2^-17, or `R / 2^39`
behind the failure counts. -/
theorem term_small (s : SuiteId) (ht : s.tagged) (hard) {G RG α} (γ : Game G RG α) (A : Adv Rom (Option Bool) G RG α) (R : ℕ) :
    let b := busy.playing fees; let n := Op.weights.count b; let x := Op.weights.extra b
    let o := s.D.plainOprf Impl.Code.noAttempt hard s.plain; let v := s.D.verOprf Impl.Code.noAttempt hard s.plain
    let ε lim m := 15 * assumed (against (setup₀ s.D) (s.D.ucRed Impl.Code.noAttempt lim 1 (n.hash + x.1) m (env hard γ A))) + 1 / 2 ^ 70
    o.fits n x (2 ^ 92) ∧ v.fits n x (2 ^ 92) ∧ o.err γ A n x (2 ^ 92) ≤ ε ⊤ n.finish ∧ (s.verifiable →
      v.err γ A n x (2 ^ 92) ≤ ε n.finish 0 + 1 / 2 ^ 17 ∧ (v.cap R).err γ A n x (2 ^ 92) ≤ ε (min R n.finish : ℕ) 0 + R / 2 ^ 39) := by
  intro b n x o v ε
  have k (F) : bound (setup₀ s.D) s.plain F n (2 ^ 92) ≤ 15 * assumed (against (setup₀ s.D) F) + 1 / 2 ^ 70 := by
    simp only [bound, Numbers.server, show n.key = 1 from counts.1, show n.start = 2 ^ 22 from counts.2.1, Nat.cast_one, one_mul, mul_add, add_assoc]
    refine add_le_add (mul_le_mul_left (by cases s <;> cases ht <;> simp [SuiteId.K] <;> norm_num) _) ?_
    cases s <;> cases ht <;> simp only [Numbers.client, SuiteId.K, SuiteId.simBits] <;>
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] <;>
      simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow] <;> norm_num
  refine ⟨by change _ ≤ 2 ^ 92; decide +kernel, by change _ ≤ 2 ^ 92; decide +kernel, k _, fun hv => ?_⟩
  have e : s.plain.e = 39 := by cases s <;> cases ht <;> first | rfl | cases hv
  refine ⟨add_le_add (k _) ?_, add_le_add (k _) ?_⟩
  · rw [e, show n.finish = 2 ^ 22 from counts.2.2, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; norm_num
  · rw [e]; exact ENNReal.div_le_div_right (Nat.cast_le.2 (min_le_left ..)) _

end Sylvanite.Witness.PwBudget
