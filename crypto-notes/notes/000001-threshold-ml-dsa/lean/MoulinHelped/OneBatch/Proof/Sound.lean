import MoulinHelped.OneBatch.Statement
import MoulinHelped.Proof.AllNames
import MoulinHelped.Proof.Further
import MoulinHelped.Proof.Tight
import Common.Tools.Prog
/-! # The proofs on one batch -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.OneBatch
set_option exponentiation.threshold 400
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Further
open Moulin.Proof.Box (Ora X)
open Quantum
open scoped ENNReal
variable {G : Setup} {α β : Type}

theorem sameRun : SameRun := fun G B c n i => by
  have e : (do let a ← askCorrupt {}; batch (c a).1 (c a).2.1 a.key (c a).2.2 n : Coordinator G _) =
      Prod.snd <$> (do let a ← askCorrupt {}; (a, ·) <$> batch (c a).1 (c a).2.1 a.key (c a).2.2 n) := by
    simp only [_root_.map_bind, Functor.map_map, id_map']
  simp only [Further.once, told, e, StateT.run_map, Quantum.serve_map, Functor.map_map]
  rfl

/-- An event that no path shows while the check holds and the keys are consistent has chance at most the term for blame. -/
theorem held_le (ok : G.Ok) (A : Adversary G α) (bad : α → State G → Prop) [∀ a s, Decidable (bad a s)]
    (out : ∀ a s runs, bad a { s with runs := runs } ↔ bad a s)
    (h : ∀ g, ∀ r ∈ (lawWith (step Task.plan (strict G g)) (A ()) (.empty, GameState.init.2, false)).support, r.2.2.2 = false →
      ¬ r.2.2.1.BrokenAt g → ¬ bad r.1 r.2.2.1) : (game fun y s => pure (decide (bad y s))).chance A ≤ Tight.blameError G := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set last : α → State G → X Bool := fun y s => pure (decide (bad y s)) with hlast
  set A' : Adversary G Unit := fun _ => (fun _ => ()) <$> A () with hA'
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((game last).play A) true ≤
      0 * fixed g (pure false : X Bool) true + fixed g ((game inconsistent).play A') true + d := by
    obtain ⟨hU, he⟩ := ends G _ g last A ok fun a s runs => congrArg pure (decide_eq_decide.2 (out a s runs))
    let pay : Pay (later G g) α := fun y s => if s.2 then 0 else if bad y s.1 ∧ ¬ s.1.BrokenAt g then 1 else 0
    have hp : (later G g).Ok pay := ⟨fun y s => by dsimp only [pay]; split_ifs <;> simp,
      ⟨hU.lost.1, fun y s e => if_pos e, hU.lost.2.2⟩, hU.kin⟩
    have zero : worth Task.plan (strict G g) pay (A ()) (GameState.init.2, false) = 0 := by
      refine le_antisymm ((avg_le_avg (F' := fun _ => 0) fun r hr => le_of_eq ?_).trans (by simp [avg])) zero_le
      dsimp only [pay]
      split_ifs with h1 h2
      · rfl
      · exact absurd h2.1 (h g r hr (by simpa using h1) h2.2)
      · rfl
    have stop := stops keeps shifts G _ Task.plan (later G g) pay (A ()) (GameState.init.2, false) ok (planned G ok) hp World.ideal
    rw [he, (ends G _ g inconsistent A' ok (broken_outer G)).2, zero_mul, zero_add]
    refine le_trans ?_ (add_le_add le_rfl (stop.trans (le_of_eq ((congrArg (· + d) zero).trans (zero_add d)))))
    simp only [worth, Hop.val, hA', lawWith_map, avg_map]
    rw [← avg_add']
    refine avg_le_avg fun r _ => ?_
    simp only [paid, pay, fixed_broken, hlast, fixed_pure, PMF.pure_apply]
    by_cases l : r.2.2.2 <;> by_cases a : r.2.2.1.BrokenAt g <;> by_cases b : bad r.1 r.2.2.1 <;> simp [l, a, b]
  have l := lazy_le Ora.law _ _ _ _ d fix
  have w := Tight.kw2_holds G A' ok
  rw [chance_eq] at w
  rw [zero_mul, zero_add] at l
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, dt⟩) l
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) dt, hd, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at this
  rw [chance_eq]
  refine this.trans ((add_le_add w le_rfl).trans ?_)
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left half_le nb0
  simp only [Tight.blameError]
  have e : (G.maxRuns : ℝ) / 2 ^ 329 = G.maxRuns * (1 / 2 ^ 329) := by ring
  have p : (0 : ℝ) ≤ G.maxRuns * (1 / 2 ^ 329) := by positivity
  rw [e]; linarith

/-- The union bound, where the second event reads a part of the output. -/
theorem either_le (ok : G.Ok) (A : Adversary G α) (f : α → β) (E E₁ : α → State G → Prop) (E₂ : β → Prop) [∀ a s, Decidable (E a s)]
    [∀ a s, Decidable (E₁ a s)] [∀ b, Decidable (E₂ b)] (o : ∀ a s runs, E a { s with runs := runs } ↔ E a s)
    (o₁ : ∀ a s runs, E₁ a { s with runs := runs } ↔ E₁ a s) (h : ∀ a s, E a s → E₁ a s ∨ E₂ (f a)) :
    (game fun y s => pure (decide (E y s))).chance A ≤
      (game fun y s => pure (decide (E₁ y s))).chance A + (game fun y _ => pure (decide (E₂ y))).chance fun i => f <$> A i := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have l := lazy_le Ora.law ((game fun y s => pure (decide (E y s))).play A) ((game fun y s => pure (decide (E₁ y s))).play A)
    ((game fun y _ => pure (decide (E₂ y))).play fun i => f <$> A i) 1 0 fun g => by
      rw [(ends G _ g _ A ok fun a s runs => congrArg pure (decide_eq_decide.2 (o a s runs))).2,
        (ends G _ g _ A ok fun a s runs => congrArg pure (decide_eq_decide.2 (o₁ a s runs))).2,
        (ends G _ g _ (fun i => f <$> A i) ok fun _ _ _ => rfl).2, one_mul, add_zero]
      simp only [worth, Hop.val, lawWith_map, avg_map]
      rw [← avg_add']
      refine avg_le_avg fun r _ => ?_
      simp only [paid, fixed_pure, PMF.pure_apply]
      by_cases l : r.2.2.2
      · simp [l]
      by_cases a : E r.1 r.2.2.1
      · rcases h _ _ a with b | b <;> simp [l, a, b]
      · simp [l, a]
  have n (p : PMF Bool) := PMF.apply_ne_top p true
  rw [one_mul, add_zero] at l
  simp only [chance_eq]
  rw [← ENNReal.toReal_add (n _) (n _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨n _, n _⟩) l

variable {g : Oracles} {z : St (later G g)} {m : CoordRuns G}
/-- On a task that is not valid the honest parties refuse, and the finding of round 1 is sound. -/
theorem refused_rule (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {S : List (Party G)} {key : KeyInfo} {K : Size}
    (no : ¬ (Task.batch S.toFinset key K).Ok) (hS : ∃ j ∈ S, j ∉ G.corrupt) (i : Party G) (n : ℕ) :
    Gives (strict G g) (batch S i key K n) m z fun y m' _ => ∀ x ∈ y.1, x.HoldsIn (Task.batch S.toFinset key K).afterCommit S.toFinset m' := by
  set t : Task G := .batch S.toFinset key K with ht
  have first : Gives (strict G g) (gather t {} true fun j => move (.start j t)) m z fun y m' _ =>
      (sortMessages t y.2.1 Sends).Holds t m' ∧ (sortMessages t y.2.1 Sends).Nonempty := by
    refine (Gives.gather (fun _ _ => True) (fun _ _ _ => True) (fun _ y _ _ => y.1 = .quiet)
      (fun j hj m z _ _ => Gives.visit fun z₁ n e => Gives.move fun r hr z₃ n' e' => ?_)
      (fun m m' z z' hf le _ => ⟨trivial, fun _ _ _ => id⟩) trivial fun _ _ => trivial).mono ?_
    · refine ⟨le_grown .., trivial, ?_, fun _ _ _ => ⟨id, fun _ => id⟩⟩
      rcases start_cases (moves_of hG hρ hr) with ⟨s, -⟩ | hy
      exacts [absurd s.1 no, congrArg Prod.fst hy]
    · rintro y m' z' ⟨-, -, said, hd, hp⟩
      obtain ⟨j, hj, hc⟩ := hS
      have hj' : j ∈ t.parties \ G.corrupt := mem_sdiff.2 ⟨List.mem_toFinset.2 hj, hc⟩
      exact ⟨taken_holds hd fun j hj => .inl ⟨rfl, hp j hj⟩, by_contra fun hn => (taken_none hd hn hj').2.1 (hp j hj')⟩
  obtain ⟨k, hk⟩ : ∃ k, t.plan.party t i = .send {} k := ⟨_, rfl⟩
  rw [batch, ← ht, hk]
  simp only [coordBeforeCommit, List.length_nil, decide_true, ↓reduceIte]
  refine Gives.bind (Gives.bind (first.mono fun y m' z' ⟨h, ne⟩ => ?_))
  split
  swap
  · exact absurd ne ‹_›
  refine Gives.pure (Gives.pure fun x hx => ?_)
  cases hx
  simp only [Finding.HoldsIn, Task.after_home]
  exact h

variable {B : Cheaters G} {c : CorruptReply G → List (Party G) × Party G × Size} {n : ℕ}
theorem told_rule (hG : G.Ok) (hc : ∀ a, Chosen a.key (c a)) (u : ℕ → Vals) :
    Gives (strict G g) (do let a ← askCorrupt {}; (a, ·) <$> batch (c a).1 (c a).2.1 a.key (c a).2.2 n) {}
      (.empty, GameState.init.2, false) fun y m' z' => Reached g z' ∧ (Bad g y.1.key u z' ∨
        ¬ Told.Unsound ⟨y.1.key, c y.1, y.2.1, m'.missed⟩) := by
  have hρ := planned G hG
  have start : Reached g ((.empty, GameState.init.2, false) : St (later G g)) := .refl
  refine Gives.bind (Gives.hear fun a z hf => Gives.map ?_)
  have hz := reached_steady.free hf start
  have fine {y : Option (Finding G)} {m : CoordRuns G}
      (h : ∀ x ∈ y, x.HoldsIn (Task.batch (c a).1.toFinset a.key (c a).2.2).afterCommit (c a).1.toFinset m) :
      ¬ Told.Unsound ⟨a.key, c a, y, m.missed⟩ := by
    rintro ⟨f, hf, no⟩
    have := h f hf
    rw [Finding.HoldsIn, Task.after_home] at this
    refine no ?_
    by_cases e : f.misfit.isSome
    · rw [if_pos e] at this ⊢; exact this
    · rw [if_neg e] at this ⊢; exact this
  by_cases ok : (Task.batch (c a).1.toFinset a.key (c a).2.2).Ok
  · exact (batch_rule hG hρ ok hz _ (fun _ => (hc a).2.1) n u).both reached_steady hz fun y m' z' h1 h2 => ⟨h1, h2.imp_right (fine ·.2)⟩
  · exact (refused_rule hG hρ ok (hc a).1 _ n).both reached_steady hz fun y m' z' h1 h2 => ⟨h1, .inr (fine h2)⟩

theorem odds_le (ok : G.Ok) (bad : Told G → Prop)
    (h : ∀ g, ∀ r ∈ (lawWith (step Task.plan (strict G g)) (told B c n ()) (.empty, GameState.init.2, false)).support, r.2.2.2 = false →
      ¬ r.2.2.1.BrokenAt g → (∃ j, (j, r.1.key) ∈ r.2.2.1.reports) → ¬ bad r.1) : odds B c n bad ≤ Tight.blameError G :=
  held_le ok _ (fun y s => bad y ∧ ∃ j, (j, y.key) ∈ s.reports) (fun _ _ _ => .rfl) fun g r hr k w b => h g r hr k w b.2 b.1
theorem odds_or (ok : G.Ok) (bad bad₁ : Told G → Prop) (E : Option (Finding G) → Prop) [∀ b, Decidable (E b)]
    (h : ∀ y, bad y → bad₁ y ∨ E y.finding) :
    odds B c n bad ≤ odds B c n bad₁ + (game fun y _ => pure (decide (E y))).chance (Further.once B c n) := by
  rw [funext (sameRun G B c n)]
  exact either_le ok (told B c n) (·.finding) (fun y s => bad y ∧ ∃ j, (j, y.key) ∈ s.reports)
    (fun y s => bad₁ y ∧ ∃ j, (j, y.key) ∈ s.reports) E (fun _ _ _ => .rfl) (fun _ _ _ => .rfl) fun _ _ e => (h _ e.1).imp (⟨·, e.2⟩) id

theorem sound : Sound := fun G B c n hG hc => odds_le hG _ fun g r hr kept whole ⟨j, hj⟩ => by
  obtain ⟨k, hk⟩ : ∃ k, ∀ x ∈ r.2.2.1.reports, x.2.keyNo = r.1.key.keyNo → r.2.2.1.Consistent (g (.a x.2.rho)) x.2 k :=
    by_contra fun e => whole ⟨_, e⟩
  obtain ⟨-, -, -, u, -, hu⟩ := hk _ hj rfl
  rw [told, lawWith_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  obtain ⟨hz, h⟩ := Wp.sound B (told_rule hG hc u) B.first y hy
  refine h.resolve_left ?_
  rintro (e | ⟨i, hi, x, hx, e⟩)
  · rw [kept] at e; cases e
  · exact e ((glob hG (planned G hG) hz).single i _ _ _ hx (hu.2 i hi))

theorem fair : Fair := fun G B c n hG hc =>
  (odds_or hG _ _ (fun y => ∃ f ∈ y, ¬ f.Nonempty) fun _ => id).trans (add_le_add (sound G B c n hG hc) (oneBatch G B c n hG hc))
end MoulinHelped.OneBatch
