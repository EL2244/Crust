import Sylvanite.Witness.PwYardGuess
import Sylvanite.Witness.PwYardSealedOff
import Sylvanite.Witness.PwYardQuota
import Sylvanite.Witness.PwBlindGuess
import Sylvanite.Witness.PwProbeQuota
import Sylvanite.Spec.Passwords.RaidQuota
import Sylvanite.Proof.Impl.Pw.YardArgon
/-! Controls for verdicts of the games of `Claim.harden` that no other witness reads. -/
open ENNReal
namespace Sylvanite.Witness.PwPins
open Final Pw Pw.Yard Pw.Harden Impl.Pw
open PwYardLive (shape rates desk cfg served bending blunt host)
local instance : Raid.Channel := .closed

section
open PwYardGuess
/-- Steals the record, moves it to another name, and lets the user log in there. -/
noncomputable def move (s : World) : Plan World := do
  let (r, s) ← step (.steal []) (← calls before s)
  calls [.plant [2] r, .check (cfg 0 []) desk [2] none, served 4] s

/-- With constant tags a moved record opens, and that wins `forging` without a guess; with sound tags nothing is forged. -/
theorem move_forges : (∃ o, exec (host blunt fun _ t _ => some t) (move (drawn [7])) (1, 0) = some o ∧
      (forging shape rates [] 0 1).judge () o.1) ∧
    (exec (host PwYardLive.mix fun _ t _ => some t) (move (drawn [7])) (1, 0)).map (·.1.first.isNone) = some true := by
  refine ⟨?_, by rw [PwYardLive.exec_eq]; decide +kernel⟩
  have : (exec (host blunt fun _ t _ => some t) (move (drawn [7])) (1, 0)).map (·.1.first.map (·.guesses false)) = some (some 0) := by
    rw [PwYardLive.exec_eq]; decide +kernel
  obtain ⟨o, e, x⟩ := Option.map_eq_some_iff.1 this
  obtain ⟨b, f, x⟩ := Option.map_eq_some_iff.1 x
  exact ⟨o, e, @decide_eq_true _ (_) ⟨b, f, x.le, fun _ _ _ _ => Privacy.Pr_le_one ..⟩⟩

/-- Calls in the game `draining`. -/
noncomputable def drain (r : Rate × Rate) (n j t₀ t₁ : ℕ) (p : ℝ≥0∞) : List Op → World × ℕ → Plan (World × ℕ)
  | [], s => pure s
  | q :: l, s => do drain r n j t₀ t₁ p l (← (draining shape r [] n j t₀ t₁ p).step q s).2

theorem drain_stays {r n j t₀ t₁ p d} (l) :
    ∀ {s : World × ℕ}, s.1.book.pw = some d → (drain r n j t₀ t₁ p l s).All (·.1.book.pw = some d) := by
  induction l with
  | nil => exact fun h => .pure _ h
  | cons q l ih => exact fun h => Comp.All.bind (Φ := (·.2.1.book.pw = some d)) (.map (step_stays (r := r) q h)) fun _ => ih

/-- A uniform password of one byte. -/
noncomputable def byte : PMF Bytes := PMF.uniformOfFinset (Finset.univ.image fun b : Byte => [b]) (by simp)

open Account.Wit (defaults) in
/-- At the library's default rates, `wins l k i w` says that naming the password after the calls `l` wins `draining` exactly if `k`
allowances and `i` tries are allowed, the window holds the times `w` and the law meets the bound. An enrolment and a try need no
window. A request under the tag of a record that was enrolled and used a year earlier needs only its own time, also before the
theft. A login on the record of another user brings in the calls of that user. After the theft of record and key, or after a
lapse, nothing wins. A window of one day allows 40 requests, and 41 passwords of one byte have mass at most 41/256. -/
theorem drains (n j t₀ t₁ p) : let day := 86400000
    let won l := (exec bending (drain defaults n j t₀ t₁ p l ({ book.pw := some (byte, [7]) }, 0)) (1, 0)).map
      (fun o => (draining shape defaults [] n j t₀ t₁ p).judge [7] o.1) = some true
    let wins l k i (w : List ℕ) :=
      won l ↔ k ≤ n ∧ i ≤ j ∧ (∀ t ∈ w, t₀ ≤ t ∧ t ≤ t₁) ∧ Dict (n * allowance defaults t₀ t₁ + j + 1) p byte
    let try₁ := before ++ [.check (cfg 0 []) desk [] (some [7]), served 4]
    let ask (t : ℕ) : Op := .send [] (List.replicate 32 4 ++ [1, 1, 0, 0, 0, 1, 200]) ⟨[0], t, false, fun _ => true⟩
    wins try₁ 1 1 [] ∧ wins (before ++ [.steal [], ask (365 * day)]) 1 0 [365 * day] ∧
    wins (before ++ [ask (365 * day), .steal []]) 1 0 [365 * day] ∧ wins (before ++ [.check (cfg 0 []) desk [1] none]) 2 0 [0, 0] ∧
    ¬ won (try₁ ++ [.steal [], .corrupt 0]) ∧
    ¬ won [.key, .corrupt 0, .enrol (cfg 0 []) desk [] none, .answer desk 0 (.given [1]) false, .steal []] ∧
    Window defaults (365 * day) (366 * day) ∧ allowance defaults (365 * day) (366 * day) = 40 ∧ Dict (1 * 40 + 0 + 1) (41 / 256) byte := by
  intro day won wins try₁ ask
  have k l {x} (h : (exec bending (drain defaults 0 0 0 0 0 l ({ book.pw := some (byte, [7]) }, 0)) (1, 0)).map (fun o => let b := o.1.1.book
      (o.1.2, b.tried, (b.calls.filter fun c => c.1 ∉ b.mine ∧ (c.1.1, c.1.2.1) ∈ b.exposed).map (·.2),
        o.1.1.first.isNone && !b.lost && b.exposed.all (!b.holds ·.1))) = some x) :
      won l ↔ x.2.2.2 ∧ x.1 ≤ n ∧ x.2.1 ≤ j ∧ (∀ t ∈ x.2.2.1, t₀ ≤ t ∧ t ≤ t₁) ∧ Dict (n * allowance defaults t₀ t₁ + j + 1) p byte := by
    have e l : drain defaults n j t₀ t₁ p l = drain defaults 0 0 0 0 0 l := by
      induction l with | nil => rfl | cons q l ih => funext s; simp only [drain, ih]; rfl
    obtain ⟨o, a, rfl⟩ := Option.map_eq_some_iff.1 h
    have z := ends (drain_stays l rfl) a
    simp only [won, e, a, Option.map_some, Option.some.injEq]
    refine (@decide_eq_true_iff _ (_)).trans ?_
    simp only [Drains, Yard.Spent, Inside, z, List.forall_mem_map, List.mem_filter, decide_eq_true_eq, and_imp, Bool.and_eq_true,
      Option.isNone_iff_eq_none, List.all_eq_true, Bool.not_eq_true', Bool.not_eq_true, Option.map_some, Option.mem_def,
      Option.some.injEq, forall_eq']
    tauto
  refine ⟨(k _ (x := (_, _, _, true)) ?_).trans (and_iff_right rfl), (k _ (x := (_, _, _, true)) ?_).trans (and_iff_right rfl),
    (k _ (x := (_, _, _, true)) ?_).trans (and_iff_right rfl), (k _ (x := (_, _, _, true)) ?_).trans (and_iff_right rfl),
    (k _ (x := (1, 1, [], false)) ?_).not.2 nofun, (k _ (x := (1, 0, [], false)) ?_).not.2 nofun, by constructor <;> decide, by decide, ?_⟩
  iterate 6 rw [PwYardLive.exec_eq]; decide +kernel
  have := Recover.dict_uniform (s := Finset.univ.image fun b : Byte => [b]) (by simp) 41
  rw [Finset.card_image_of_injective _ fun _ _ h => List.head_eq_of_cons_eq h, Finset.card_univ,
    show Fintype.card Byte = 256 from (Fintype.card_congr BitVec.equivFin.toEquiv).trans (Fintype.card_fin _)] at this
  exact_mod_cast this
end

open PwYardSealedOff in
/-- The thief of record and key wins `sealedOff` with one guess, and only if offline search is allowed. -/
theorem robberOff_wins (r off : Bool) : ∃ o, exec bending (robberOff r) (1, 0) = some o ∧
    (sealedOff shape rates [] (fun _ => true) off 1 1 r).judge o.1.1 o.1.2 = (r && off) := by
  have : (exec bending (robberOff r) (1, 0)).map (fun o => decide (o.1.1 = r ∧ o.1.2.2.Whole ∧ o.1.2.1.first.isNone ∧
      o.1.2.1.book.guesses off = if off then 1 else ⊤)) = some true := by cases r <;> cases off <;> decide +kernel
  obtain ⟨o, e, x⟩ := Option.map_eq_some_iff.1 this
  obtain ⟨a, b, c, d⟩ := of_decide_eq_true x
  refine ⟨o, e, Bool.eq_iff_iff.2 ((@decide_eq_true_iff _ (_)).trans ⟨fun x => ?_, fun x => ?_⟩)⟩
  · have := x.1.2.1.1
    cases off <;> simp_all
  · obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.1 x
    exact ⟨⟨a, ⟨d.le, fun _ _ _ _ => Privacy.Pr_le_one ..⟩, Option.isNone_iff_eq_none.1 c⟩, b⟩

/-- Each clause of the quotas can fail: two tags for one call; one evaluation too many under an exposed tag, or under any tag. -/
theorem quota_clauses : let r : Rate × Rate := (⟨1, 9⟩, ⟨2, 9⟩); let a (x : Byte) : Ask := ([], [1], [x])
    let b : Raid.Site Unit Unit Unit := { asked := [a 0, a 1], calls := [(a 0, 3), (a 1, 3)] }
    Overdrawn r 1 ({ exposed := [([], [1]), ([], [2])] } : Raid.Site Unit Unit Unit) ∧ Overdrawn r 1 { b with exposed := [([], [1])] } ∧
      ¬ b.Metered r := by
  have W : Window ((⟨1, 9⟩, ⟨2, 9⟩) : Rate × Rate) 3 3 := by constructor <;> decide
  exact ⟨.inl (by decide), .inr ⟨3, 3, W, .inl (by decide)⟩, fun h => absurd (h.2 3 3 W [1]) (by decide)⟩

/-- The games of the quotas on the code read the same clauses. -/
theorem quota_read [Raid.Channel] (X : Setting) (O T J rate zero u t₀ t₁ x) :
    let r := Aeneas.Std.Array.make 2#usize [(⟨1#u64, 9#u64⟩ : sylvanite_pw.quota.Rate), ⟨2#u64, 9#u64⟩]; let a (x : Byte) : Ask := ([], [1], [x])
    (YardPlay.onOverdrawing X r [] O).judge () ({ site.book.exposed := [([], [1]), ([], [2])] }, 1) ∧
    (LimitPlay.onRaid (T := T) X J rate zero u t₀ t₁ r x false (Raid.raid X.shapes (ratesV r) x fun (_ : Unit) s => ¬ s.Metered (ratesV r)) id O).judge ()
      ({ book := { asked := [a 0, a 1], calls := [(a 0, 3), (a 1, 3)] } }, fun _ => zero) := by
  have W : Window ((⟨1, 9⟩, ⟨2, 9⟩) : Rate × Rate) 3 3 := by constructor <;> decide
  exact ⟨@decide_eq_true _ (_) (.inl (show 1 < (List.dedup [[1], [2]] : List Bytes).length by decide)),
    @decide_eq_true _ (_) fun h => absurd (h.2 3 3 W [1]) (by show ¬ 2 ≤ 1; decide)⟩

open ProbePlay RulesPlay in
/-- The game of the rules on the code is won if its steps begin to set a password under a key that the settings do not name, or
change a record when a call begins. -/
theorem planted_steps {η K St SK} (I : sylvanite_pw.host.Host η K St SK) (h : η) (p k y) :
    let wins (run : Box K St → Box K St) (e : Probe.Event) := let g := current I fun _ _ _ s => pure (none, run s)
      ∀ r ∈ (g.step (.step (cfg 0 []) desk e) (({}, { decoy := [] }), false)).support, ∃ o, r h = some (o, h) ∧ g.judge () o.2
    wins (fun s => { s with jobs := [some (.Set p k none)] }) (.lose []) ∧
    wins (fun s => { s with records := fun _ => some y }) (.visit (.check [] [])) ∧ ¬ wins id (.lose []) := by
  simp only [current, CodeGame.watch, RulesPlay.game, PMF.pure_map, PMF.support_pure]
  refine ⟨by rintro _ rfl; exact ⟨_, rfl, by simp [Rules.behind, Box.view, Probe.Box.ref, AccountPlay.errandV]⟩,
    ?_, fun x => ?_⟩
  · rintro _ rfl
    refine ⟨_, rfl, ?_⟩
    have : ¬ Rules.Keeps {} ({ decoy := [] } : Box K St).view (.visit (.check [] [])) none
        ({ decoy := [], records := fun _ => some y } : Box K St).view := fun x => nomatch congrFun x.1 []
    simp [this]
  · obtain ⟨_, ⟨⟩, z⟩ := x _ rfl
    simp [Rules.behind, Rules.Keeps, Box.view] at z
    exact @of_decide_eq_false _ (_) z trivial

/-- The games with Argon2id on the code end as those of the specification. -/
theorem argon_same [Raid.Channel] (X : Setting) (rates) {t : Bytes} (ht : t.length < 2 ^ 20) (dear g p F O) :
    (∀ A, RaidPlay.winsBoth .rom (YardPlay.onGuessingArgon X dear rates t g p) A =
      X.played (guessingOff X.shapes (ratesV rates) t true g p).stretched ((YardPlay.onGuessingArgon X dear rates t g p F O).clip A) true) ∧
    ∀ A, RaidPlay.winsBoth .rom (YardPlay.onForgingArgon X dear rates t g p) A =
      X.played (forgingOff X.shapes (ratesV rates) t true g p).stretched ((YardPlay.onForgingArgon X dear rates t g p F O).clip A) true := by
  exact ⟨fun A => YardPlay.winsBoth_yard X _ dear rates ht (fun x b f => b.pw.map Prod.snd = some x ∧ b.Fair true g (g + 1) p ∧ f = none)
      (guessingOff_linear _ _ t true g p) A F O,
    fun A => YardPlay.winsBoth_yard X _ dear rates ht (fun _ _ f => ∃ b ∈ f, b.Fair true g g p) (forgingOff_linear _ _ t true g p) A F O⟩

end Sylvanite.Witness.PwPins
