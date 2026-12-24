import Moulin.ClockQ
import Moulin.QTest
import Oracle.GenBaseA
/-! Controls: a play with a clock whose ticks stay below the lifetime, and a classical play in a quantum game, have at least the chance of the
static classical play, with a clock on coins that it dates. No theorem uses them. -/
namespace Threshold.Moulin.Contains
open Skel Skel.Q Skel.Dist Classical LazyTools
open E2E (Y)
variable {Q σ T D F ρ : Type} {W : Num → Com}

/-- The command with the period at the time t behind the coins of a start. -/
def dated (C : Clock) (t : Nat) : Cmd Q → Cmd Q
  | .start p e d a b inp seed => .start p e d a b inp (seed ++ (List.range 8).map fun i => Fin.ofNat 256 (t / C.per / 256 ^ i))
  | c => c
/-- Eight zero bytes behind the coins of a start. -/
def zeroed : Cmd Q → Cmd Q
  | .start p e d a b inp seed => .start p e d a b inp (seed ++ .replicate 8 0)
  | c => c
theorem dated_zero (C : Clock) : dated (Q := Q) C 0 = zeroed := funext fun c => by
  cases c <;> first | rfl | (simp only [dated, zeroed, Nat.zero_div]; rfl)
/-- The play without its ticks: it keeps the time itself and dates its coins. -/
def flat (C : Clock) (get : T → Timed Q) (put : T → Cmd Q → D) : Prog T Ans F → Nat → Prog D Ans F
  | .ret o, _ => .ret o
  | .coin d k, t => .coin d fun b => flat C get put (k b) t
  | .ask c k, t => match get c with
    | .tick d => flat C get put (k (.seen [])) (if t + d < 2 ^ 64 then t + d else t)
    | .base x => .ask (put c (dated C t x)) fun a => flat C get put (k a) t
def paid (f : Cmd Q → Nat) : Timed Q → Nat | .tick _ => 0 | .base c => f c
theorem paid_cost {A : Prog (Timed Q) Ans F} {f n} (h : A.Budget (paid f) n) : A.Budget (·.cost f) n :=
  (show paid f = (·.cost f) from funext fun c => by cases c <;> rfl) ▸ h
def ticks : Timed Q → Nat | .tick d => d | .base _ => 0

theorem step_procs (m : Machine Q σ) (w : World σ) (c : Cmd Q) :
    Rets (fun r => r.2.procs.length ≤ w.procs.length + (match c with | .start .. | .copy .. => 1 | _ => 0)) (step m W w c) := by
  cases c <;> simp only [step]
  case xof => exact fun _ => Nat.le_refl _
  case make => split; exact fun _ _ => rets_map _ fun _ => Nat.le_refl _; exact Nat.le_refl _
  case claim => simp only [Rets]; split <;> exact Nat.le_refl _
  case copy h kg =>
    simp only [Rets, List.length_append]
    refine Nat.add_le_add_left (Nat.le_trans (List.length_filter_le ..) ?_) _
    cases w.procs[h]? <;> simp
  case start =>
    split
    · split
      · exact rets_map _ fun _ => by simp
      · exact Nat.le_succ _
    · exact Nat.le_succ _
  case call =>
    split
    · split
      · exact rets_map _ fun _ => by simp
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  all_goals (split; exact rets_map _ fun _ => Nat.le_refl _; exact Nat.le_refl _)
/-- Before the first lifetime has passed, a command of the game with a clock is the dated command of the game. -/
theorem stepT_base (m : Machine Q σ) (C : Clock) (w : World σ) (t : Time) (h : w.procs.length ≤ t.procs.length) (l : t.now < C.life) (x : Cmd Q) :
    ∃ u : Ans × World σ → Time, stepT m W C (w, t) (.base x) = (step m W w (dated C t.now x)).map (fun r => (r.1, r.2, u r)) ∧
      Rets (fun r => (u r).now = t.now ∧ r.2.procs.length ≤ (u r).procs.length) (step m W w (dated C t.now x)) := by
  have k := step_procs (W := W) m w (dated C t.now x)
  cases x
  case start => exact ⟨_, rfl, k.mono fun r z => by simp only [dated] at z; dsimp only; split <;> simp <;> omega⟩
  case copy => exact ⟨_, rfl, k.mono fun r z => by simp only [dated] at z; dsimp only; split <;> simp <;> omega⟩
  case call j e inp msg =>
    cases a : w.procs[j]? with
    | none => exact ⟨fun _ => t, by simp only [stepT, dated, step, a]; rfl, k.mono fun r z => ⟨rfl, Nat.le_trans z h⟩⟩
    | some P =>
      have b : j < t.procs.length := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 a).1 h
      refine ⟨_, by simp only [stepT, dated, a, List.getElem?_eq_getElem b]; rw [if_neg (by omega)], k.mono fun r z => ?_⟩
      split <;> exact ⟨rfl, Nat.le_trans z h⟩
  all_goals exact ⟨fun _ => t, rfl, k.mono fun r z => ⟨rfl, Nat.le_trans z h⟩⟩
theorem flat_le (C : Clock) {get : T → Timed Q} {put : T → Cmd Q → D} (M : T → Machine Q σ) {sd : World σ → D → Prog Q Y (Ans × World σ)}
    (hs : ∀ w c x, sd w (put c x) = step (M c) W w x) (o : Step ρ Q Y) {fin : F × World σ → Prog Q Y Bool} {fin' : F × World σ × Time → Prog Q Y Bool}
    (hf : ∀ a w t u, ((fin (a, w)).run o u).Pr (·.1) ≤ ((fin' (a, w, t)).run o u).Pr (·.1)) (A : Prog T Ans F) :
    ∀ w (t : Time) L u, A.Budget (fun c => ticks (get c)) L → t.now + L < C.life → w.procs.length ≤ t.procs.length →
    ((((flat C get put A t.now).via sd w).bind fin).run o u).Pr (·.1) ≤
      (((A.via (fun s c => stepT (M c) W C s (get c)) (w, t)).bind fin').run o u).Pr (·.1) := by
  unfold Pr at hf ⊢
  induction A with
  | ret a => exact fun w t _ u _ _ _ => hf a w t u
  | coin d k ih =>
    intro w t L u b l h
    simp only [flat, Prog.via, Prog.bind, Prog.run, E_bind]
    exact E_mono_supp fun y z => ih y w t L u (b y z) l h
  | ask c k ih =>
    intro w t L u b l h
    have b1 := b.1; have b2 := b.2
    rw [flat, Prog.via]
    cases e : get c with
    | tick d =>
      simp only [e, ticks] at b1 b2
      simp only [stepT, Prog.bind]
      split
      · exact ih _ w { t with now := t.now + d } (L - d) u (b2 _) (by dsimp only; omega) h
      · exact ih _ w t (L - d) u (b2 _) (by omega) h
    | base x =>
      simp only [e, ticks] at b1 b2
      obtain ⟨v, p, r⟩ := stepT_base (W := W) (M c) C w t h (by omega) x
      simp only [Prog.via, hs, p, Prog.E_run_bind, Prog.E_run_map]
      refine r.E_mono o u fun y z => ?_
      have := ih y.1.1 y.1.2 (v y.1) L y.2 (b2 _) (by rw [z.1]; exact l) z.2
      rw [z.1] at this
      simpa only [Prog.E_run_bind] using this
theorem won_le (m : Machine Q σ) (C : Clock) (v) (o : Step ρ Q Y) (a : Forgery) (w : World σ) (t : Time) (u : ρ) :
    ((won m W w v a).run o u).Pr (·.1) ≤ ((wonT m W C v a (w, t)).run o u).Pr (·.1) := by
  unfold won wonT
  split
  · exact Rat.le_refl
  · split
    · next k => rw [if_pos ⟨.inr k.1, k.2⟩]
    · simp only [Pr, Prog.run, E_pure]; exact E_nonneg _ fun _ => ind_nonneg _
theorem flat_base (C : Clock) {up : D → T} {get : T → Timed Q} {put : T → Cmd Q → D} {cmd : D → Cmd Q} (h : ∀ c, get (up c) = .base (cmd c))
    (A : Prog D Ans F) : flat C get put (A.mapQ up) 0 = A.mapQ fun c => put (up c) (zeroed (cmd c)) := by
  induction A with
  | ret a => rfl
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  | ask c k ih => simp only [Prog.mapQ, flat, h, dated_zero, ih]
theorem mapQ_id {R : Type} (A : Prog D R F) : A.mapQ id = A := by
  induction A with
  | ret a => rfl
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  | ask c k ih => exact congrArg (Prog.ask c) (funext ih)
theorem budget_up {R : Type} {up : D → T} {f : T → Nat} {A : Prog D R F} : ∀ {n}, A.Budget (fun c => f (up c)) n → (A.mapQ up).Budget f n := by
  induction A with
  | ret a => exact fun _ => trivial
  | coin d k ih => exact fun h b z => ih b (h b z)
  | ask c k ih => exact fun h => ⟨h.1, fun a => ih a (h.2 a)⟩
theorem budget_none {R : Type} (A : Prog D R F) : A.Budget (fun _ => 0) 0 := by
  induction A with
  | ret a => trivial
  | coin d k ih => exact fun b _ => ih b
  | ask c k ih => exact ⟨Nat.le_refl _, ih⟩

/-- The budgets of Secure, for a play whose command c acts as cmd c. -/
structure Moves (cmd : D → Cmd Q) (A : Prog D Ans F) (q n k r g : Nat) : Prop where
  xof : A.Budget (fun c => (cmd c).isXof) q
  call : A.Budget (fun c => (cmd c).isCall) n
  make : A.Budget (fun c => (cmd c).isMake) k
  run : A.Budget (fun c => (cmd c).isKeyRun) r
  gen : A.Budget (fun c => (cmd c).isKeygen) g

/-- The chance of a win in the game with a clock. -/
noncomputable def succT (m : Machine XQ σ) (W : Num → Com) (C : Clock) (v : Bytes → Bytes → Bytes → Orc (Option Bool)) (A : Prog (Timed XQ) Ans Forgery) : Rat :=
  (((A.via (stepT m W C) (start σ, {})).bind fun s => wonT m W C v s.1 s.2).run (lazy (MM.univ Y)) []).Pr (·.1)
theorem same_eq : (inferInstance : DecidableEq XQ) = fun a b => propDecidable (a = b) := Subsingleton.elim ..
/-- **While its ticks add up to less than the lifetime, a play with a clock wins at least as often as the static play on the dated coins.** -/
theorem clock_contains (m : Machine XQ σ) (C : Clock) (v) (A : Prog (Timed XQ) Ans Forgery) {L : Nat} (b : A.Budget ticks L) (l : L < C.life) :
    succ m W v (flat C id (fun _ x => x) A 0) ≤ succT m W C v A := by
  unfold succ succT
  rw [← same_eq]
  generalize lazy (X := XQ) (MM.univ Y) = o
  exact flat_le C (get := id) (put := fun _ x => x) (sd := step m W) (fun _ => m) (fun _ _ _ => rfl) o (fin := fun r => won m W r.2 v r.1)
    (fin' := fun s => wonT m W C v s.1 s.2) (fun a w t u => won_le m C v o a w t u) A (start σ) {} L [] b
    (by simpa using l) (Nat.le_refl _)
/-- With no tick, the coins end in eight zero bytes. -/
theorem clock_still (m : Machine XQ σ) (C : Clock) (v) (A : Adv XQ) (l : 0 < C.life) :
    succ m W v (A.mapQ zeroed) ≤ succT m W C v (A.mapQ .base) := by
  have := clock_contains (W := W) m C v (A.mapQ .base) (budget_up (budget_none A)) l
  rwa [flat_base C (up := .base) (get := id) (cmd := id) fun _ => rfl] at this

/-- **A classical play in a quantum game has its classical chance**, for all steps that pass queries on to the oracles. -/
theorem quantum_contains {S : Type} (R : Reg XQ Y) {up : Cmd XQ → T} {st : S → T → Orc (Ans × S)}
    (hs : ∀ s p, st s (up (.xof p)) = .ask p fun y => .ret (.y y, s)) (s : S) (fin : F × S → Orc Bool) (A : Prog T Ans F) :
    (((((QP.ofProg A : QP R T Ans F).den fun U => (asXof U).mapQ up).via st s).bind fin).run (lazy (MM.univ Y)) []).Pr (·.1) =
      (((A.via st s).bind fin).run (lazy (MM.univ Y)) []).Pr (·.1) := by
  have l : ∀ U : Orc (XQ → Y), ((asXof U).mapQ up).via st s = U.map (·, s) := fun U => by
    induction U with
    | ret a => rfl
    | ask p k ih =>
      simp only [asXof, Prog.mapQ, Prog.via, hs, Prog.bind, Prog.map] at ih ⊢
      simp only [ih]
    | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  unfold QP.den
  rw [pvia_bind, l, Orc.map_bind', prog_bind_assoc]
  simp only [QP.born_ofProg]
  exact Test.skip_read _ _ (List.ne_nil_of_mem (MM.mem_univ fun _ => 0)) R.y0 R.pts _ [] ind
theorem clock_quantum (R : Reg XQ Y) (m : Machine XQ σ) (C : Clock) (v) (A : Prog (Timed XQ) Ans Forgery) :
    succT m W C v ((QP.ofProg A : QP R _ _ _).den fun U => (asXof U).mapQ .base) = succT m W C v A :=
  quantum_contains R (fun _ _ => rfl) _ _ A
theorem clock_both (R : Reg XQ Y) (m : Machine XQ σ) (C : Clock) (v) (A : Adv XQ) (l : 0 < C.life) :
    succ m W v (A.mapQ zeroed) ≤ succT m W C v ((QP.ofProg (A.mapQ .base) : QP R _ _ _).den fun U => (asXof U).mapQ .base) := by
  rw [clock_quantum]; exact clock_still m C v A l
theorem large_le {X X' : Type} {x y : Rat} {f : List X → List X' → Rat} (e : x ≤ y) (h : Large fun z => Large fun z' => y ≤ f z z') :
    Large fun z => Large fun z' => x ≤ f z z' := h.imp fun _ h z a b => (h z a b).imp fun _ h z' a b => Rat.le_trans e (h z' a b)
end Threshold.Moulin.Contains

/-- info: 'Threshold.Moulin.Contains.clock_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.clock_contains
/-- info: 'Threshold.Moulin.Contains.clock_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.clock_still
/-- info: 'Threshold.Moulin.Contains.quantum_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.quantum_contains
/-- info: 'Threshold.Moulin.Contains.clock_quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.clock_quantum
