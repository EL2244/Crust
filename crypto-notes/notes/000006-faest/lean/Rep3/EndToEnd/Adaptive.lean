import Rep3.EndToEnd.AdaptiveCall
import Rep3.EndToEnd.Main
/-! The theorems of `Spec/AdaptiveGame.lean`. -/
namespace Faest.Rep3.E2E.Adaptive
open Prog hiding pure bind
open Keys (Mean)
variable {α σ : Type} {S S' : Sig} (D : Scenario) (g : Option Party)

theorem expect_closed (h : Handler Sig.empty Sig.empty Unit) (p : Prog Sig.empty α) (f) :
    (p.simulate h ()).expect f = p.expect fun a => f (a, ()) := by
  induction p with
  | pure => rfl
  | unif n k ih => simp only [simulate_unif, expect_unif, ih]
  | query q => exact nomatch q

theorem stat_eq (owner : Option (Owner D.C)) (κ : KeyFn D.C) (p : Prog (Api D.C) α) (mem nets) (f : α × Memory D.C → Rat) :
    (((p.simulate ((D.corrupting g).parties owner) mem).lift (S := Needs D.C) ((D.corrupting g).fixKeys κ)).simulate
      (realBoxes (D.corrupting g)) nets).expect (fun r => f r.1) = (p.simulate (stat D g owner κ) (mem, nets)).expect fun r => f (r.1, r.2.1) := by
  rw [simulate_lift, simulate_simulate, expect_bind]
  refine congrArg (fun h => (p.simulate h (mem, nets)).expect fun r => f (r.1, r.2.1)) (funext fun q => funext fun t => ?_)
  refine congrArg (Prog.bind · _) ((parties_closed D κ g owner (fun _ _ => rfl) ..).trans ?_)
  exact congrArg (closed D κ g owner · t.1 t.2 q) (funext fun m => funext fun s => simulate_ask (S := Boxes D.C) (staticBox D g) m s)

theorem right_guess (strong) (A : Attacker D.C) :
    (D.drawOwner (S := Sig.empty)).expect (fun owner =>
      (((A (owner.map (·.pk))).simulate (oracles D (realBox D) owner) {}).simulate (drawKeys D.C _) []).expect fun r =>
        ind (r.1.2.corrupt = g ∧ wins D owner strong r.1.1 r.1.2 = true)) ≤ (D.corrupting g).advantage strong (guessing D g A) := by
  simp only [Scenario.advantage, Scenario.experiment, prob_eq, bind_eq, pure_eq, simulate_bind, simulate_pure, expect_bind, expect_pure]
  rw [Keys.drawOwner_simulate (D.corrupting g), expect_bind]
  refine expect_mono _ fun owner => ?_
  have start : (dealt D g owner).map (·.1) = owner.map (·.pk) := by cases owner <;> rfl
  generalize hX : A (owner.map (·.pk)) = X
  have m := mean_drawKeys (S := Sig.empty) (σ := Unit) (α := (Bits × List Bits) × Game D.C) (fun q => nomatch q)
    (fun r _ => ind (r.2.corrupt = g ∧ wins D owner strong r.1 r.2 = true)) (X.simulate (oracles D (realBox D) owner) {}) [] ()
  simp only [expect_closed] at m
  have m₂ := Keys.mean_keys (α := (Bits × List Bits) × Memory D.C) (D.corrupting g) (realBoxes (D.corrupting g))
    (fun r _ => ind ((D.corrupting g).wins owner strong r.1 r.2 = true))
    ((guessing D g A (dealt D g owner)).simulate ((D.corrupting g).parties owner) {}) [] fun _ => {}
  refine mean_mix (Φ := fun κ₂ κ₁ => ((X.simulate (copy D g (dealt D g owner)) {}).simulate (low D g owner κ₁ κ₂) ({}, fun _ => {})).expect
    fun r => ind ((D.corrupting g).wins owner strong r.1.1 r.2.1 = true)) (fun name => ∀ i ∈ name.2, g ≠ some i) m m₂ (fun κ₂ => ?_) fun κ₂ κ₁ => ?_
  · have m₁ := mean_drawKeys (α := (Bits × List Bits) × Game D.C) (stat D g owner κ₂)
      (fun r t => ind ((D.corrupting g).wins owner strong r.1 t.1 = true)) (X.simulate (copy D g (dealt D g owner)) {}) [] ({}, fun _ => {})
    simp only [simulate_lift] at m₁
    refine (congrArg (Mean _) ((stat_eq D g owner κ₂ _ _ _ fun r => ind ((D.corrupting g).wins owner strong r.1 r.2 = true)).trans ?_)).mpr m₁
    simp only [guessing, start, hX, simulate_bind, simulate_pure, expect_bind, expect_pure]
  · have n (job) : net D g job {} = {} := congrArg (Net.mk · _) (funext fun _ => ite_self _)
    have e : (({}, fun _ => {}) : Whole D.C) = st D g (fun _ => {}) [] (kept D g {}) := by simp only [st, n]; rfl
    simp only [lift_simulate, e]
    exact Rel.run (a := {}) (w := {}) owner ⟨.inl rfl, rfl, fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, rfl, fun _ _ => rfl,
      fun job _ _ => by simp only [n]; rfl, List.nodup_nil, fun _ => id⟩
      ⟨fun name i e m => (ite_eq_right fun k => of_decide_eq_true (p := ∀ i ∈ name.2, g ≠ some i) k i m e).symm, fun name k => (ite_eq_left (decide_eq_true k)).symm⟩ strong X

theorem overGuesses_mono {f f' : Option Party → Rat} (h : ∀ c, f c ≤ f' c) : overGuesses f ≤ overGuesses f' := by
  have add {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind
  exact add (add (add (h _) (h _)) (h _)) (h _)

theorem ind_guesses (c : Option Party) (P : Prop) : ind P = overGuesses fun g => ind (c = g ∧ P) := by
  match c with
  | none | some 0 | some 1 | some 2 => simp [overGuesses, ind_false id, Rat.add_zero, Rat.zero_add]

theorem advantage_le (strong A) : advantage D strong A ≤ overGuesses fun c => (D.corrupting c).advantage strong (guessing D c A) := by
  refine Rat.le_trans ?_ (overGuesses_mono fun g => right_guess D g strong A)
  simp only [advantage, overGuesses, prob_eq, bind_eq, pure_eq, expect_bind, expect_pure, ← expect_add]
  exact expect_mono _ fun _ => expect_mono _ fun r => Std.le_of_eq (ind_guesses r.1.2.corrupt _)

/-! ## A static adversary is an adaptive one -/

theorem static_call (owner : Option (Owner D.C)) (κ : KeyFn D.C) (q : Call D.C) (mem : Memory D.C) (runs) (hv : ∀ v ∈ mem.votes, g ≠ some v.party) :
    Twins (fun x y => x = (y.1, y.2.memory, fun job => net D g job (y.2.runs job)) ∧ y.2.corrupt = g ∧ ∀ v ∈ y.2.memory.votes, g ≠ some v.party)
      (stat D g owner κ q (mem, fun job => net D g job (runs job))) (fixedGame D owner κ (.call q) ⟨g, mem, runs⟩) := by
  have self (p : Prog Sig.empty (Run D.C)) : Twins (· = ·) p p := by
    induction p with
    | pure => exact .pure rfl
    | unif _ _ ih => exact .unif ih
    | query q => exact nomatch q
  have box (m) : Twins (fun x y => x = (y.1, fun job => net D g job (y.2 job)))
      (staticBox D g m fun job => net D g job (runs job)) (boxA D κ g m runs) := by
    rw [staticBox_eq D g m _ (runs m.job) rfl]
    simp only [boxA, serve, realBox, bind_eq, pure_eq, lift_bind, lift_pure, step_lift, bind_assoc', pure_bind']
    exact (self _).bind fun a b e => .pure (by rw [e, update_map (net D g)])
  rw [fixedGame, real_call]
  refine Twins.bind (R := fun x y => x = (y.1, fun job => net D g job (y.2 job)) ∧ ∀ v ∈ y.1.2.votes, g ≠ some v.party) ?_
    fun x y e => .pure ⟨by rw [e.1], rfl, e.2⟩
  cases q with
  | send | deliver => simp only [closed]; exact (box _).bind fun x y e => .pure ⟨by rw [e], hv⟩
  | round2 | sign => exact .pure ⟨rfl, hv⟩
  | join job i d =>
    simp only [closed]
    cases offer D κ g owner mem i job
    · exact .pure ⟨rfl, hv⟩
    cases allowed D mem.started i job
    · exact .pure ⟨rfl, hv⟩
    simp only [Option.elim_some]
    exact (box _).bind fun x y e => .pure ⟨by rw [e], hv⟩
  | round1 ses i Q msg key =>
    refine .pure ⟨rfl, ?_⟩
    dsimp only
    cases e : answer1 D κ g owner mem ses i Q msg key
    · exact hv
    refine List.forall_mem_cons.2 ⟨fun c => ?_, hv⟩
    simp [answer1, readyAt_eq, show held D g owner mem i = none from ite_eq_left c] at e

theorem static_run (owner : Option (Owner D.C)) (κ : KeyFn D.C) (strong) (X : Prog (Api D.C) (Bits × List Bits)) (mem : Memory D.C) (runs)
    (hv : ∀ v ∈ mem.votes, g ≠ some v.party) :
    (X.simulate (stat D g owner κ) (mem, fun job => net D g job (runs job))).expect (fun r => ind ((D.corrupting g).wins owner strong r.1 r.2.1 = true)) ≤
    ((X.lift (S := Api D.C) fun q => ask (S := Requests D.C) (.call q)).simulate (fixedGame D owner κ) ⟨g, mem, runs⟩).expect
      fun r => ind (wins D owner strong r.1 r.2 = true) := by
  induction X generalizing mem runs with
  | pure out =>
    refine ind_mono fun h => ?_
    simp only [wins]
    rw [List.filter_eq_self.2 fun v m => decide_eq_true (hv v m)]; exact h
  | unif n k ih => simp only [lift_unif, simulate_unif, expect_unif]; exact avg_mono fun i => ih i _ _ hv
  | query q k ih =>
    show (Prog.bind _ _).expect _ ≤ ((fixedGame D owner κ (.call q) ⟨g, mem, runs⟩).bind _).expect _
    rw [expect_bind, expect_bind]
    refine (static_call D g owner κ q mem runs hv).le ?_
    rintro _ ⟨r, c, m, R⟩ ⟨rfl, e, h⟩
    obtain rfl : c = g := e
    exact ih r m R h

theorem staticIsAdaptive : StaticIsAdaptive := fun D g A strong => by
  simp only [Scenario.advantage, Scenario.experiment, advantage, prob_eq, bind_eq, pure_eq, simulate_bind, simulate_pure, expect_bind, expect_pure]
  rw [Keys.drawOwner_simulate (D.corrupting g), expect_bind]
  refine expect_mono _ fun owner => ?_
  have m := mean_drawKeys (S := Sig.empty) (σ := Unit) (α := (Bits × List Bits) × Game D.C) (fun q => nomatch q)
    (fun r _ => ind (wins D owner strong r.1 r.2 = true)) ((atOnce g A (owner.map (·.pk))).simulate (oracles D (realBox D) owner) {}) [] ()
  simp only [expect_closed] at m
  have m₂ := Keys.mean_keys (α := (Bits × List Bits) × Memory D.C) (D.corrupting g) (realBoxes (D.corrupting g))
    (fun r _ => ind ((D.corrupting g).wins owner strong r.1 r.2 = true))
    ((A (dealt D g owner)).simulate ((D.corrupting g).parties owner) {}) [] fun _ => {}
  refine m₂.le m fun κ => Rat.le_trans (Std.le_of_eq (stat_eq D g owner κ _ _ _ fun r => ind ((D.corrupting g).wins owner strong r.1 r.2 = true))) ?_
  have n (job) : net D g job {} = {} := congrArg (Net.mk · _) (funext fun _ => ite_self _)
  have r := static_run D g owner κ strong (A (dealt D g owner)) {} (fun _ => {}) nofun
  simp only [n] at r
  rw [lift_simulate]
  clear m m₂ n
  cases g <;> cases owner <;> exact r

/-! ## The budgets -/

structure Online {C : Ctx} (c : Call C → Bool) : Prop where
  join : ∀ a b d, c (.join a b d) = false
  send : ∀ a b d, c (.send a b d) = false
  deliver : ∀ a b d, c (.deliver a b d) = false
  key : ∀ a b d e k k', c (.round1 a b d e k) = c (.round1 a b d e k')

theorem online_request {C} : Online (C := C) Call.isRequest := by constructor <;> intros <;> rfl
theorem online_sign {C} : Online (C := C) Call.isSign := by constructor <;> intros <;> rfl

def outward {C : Ctx} (c : Call C → Bool) : (Keyed C (Api C)).Q → Bool := Sum.elim c fun _ => false

theorem drawKeys_count {C} (c : Call C → Bool) (q s) : AtMost (S := Api C) c (drawKeys C (Api C) q s) (if outward c q then 1 else 0) := by
  cases q with
  | inl q => exact (atMost_ask (S := Api C) (p := c) q).map (·, s)
  | inr n =>
    simp only [drawKeys, Group.lazily]; split
    · trivial
    · exact (atMost_bits _ _).map _

theorem copy_count {c : Call D.C → Bool} (h : Online c) (start q s) : AtMost (outward c) (copy D g start q s) (if Request.is c q then 1 else 0) := by
  have one (q) : AtMost (outward c) (static q) (if c q then 1 else 0) := atMost_ask (S := Keyed D.C (Api D.C)) (p := outward c) (.inl q)
  have zero {q} (e : c q = false) : AtMost (outward c) (static q) 0 := by simpa [e] using one q
  have stp (k m R) : AtMost (outward c) (step D k m R) 0 := by
    unfold step; split
    · exact (atMost_bits _ 0).bind (m := 0) fun _ => (atMost_bits _ 0).map _
    all_goals trivial
  have rel (k m R) : AtMost (outward c) (relay D g k m R) 0 := by
    simp only [relay]; split <;> split
    · exact stp ..
    · exact (zero (h.join ..)).map _
    · exact (zero (h.send ..)).bind (m := 0) fun _ => stp ..
    · trivial
    · unfold Option.elim; split
      · exact (zero (h.send ..)).map _
      · trivial
    · exact (zero (h.deliver ..)).bind (m := 0) fun _ => (zero (h.deliver ..)).map _
  have own (o q n) : AtMost (outward c) (oracles D (relayBox D g) o q s) n := by
    cases q with
    | call q =>
      refine (AtMost.map (Thr.Count.sim1 (S := Needs D.C) (p := fun _ => false) (fun q _ => ?_) (atMost_false _ _) _) _)
      cases q with
      | box m => exact AtMost.map ((rel ..).bind (m := 0) fun _ => (zero (h.deliver ..)).map _) _
      | key => exact fun _ => trivial
    | corrupt => simp only [oracles]; split <;> trivial
    | key =>
      simp only [oracles]; split
      · exact fun _ => trivial
      · trivial
  cases q with
  | corrupt | key => simp only [copy]; exact own ..
  | call q =>
    cases q with
    | join | send | deliver => simp only [copy]; exact own ..
    | sign => exact (one _).map _
    | round2 =>
      simp only [copy]; split
      · exact own ..
      · exact (one _).map _
    | round1 a b d e k =>
      simp only [copy]; split
      · exact own ..
      · exact fun _ => ((one _).map _).mono (Nat.le_of_eq (by rw [h.key a b d e _ k]; rfl))

theorem guessing_bounded {A : Attacker D.C} {qr qs} (h : A.Bounded qr qs) : (guessing D g A).Bounded qr qs := fun start =>
  have go {c n} (o : Online c) (h : (A (start.map (·.1))).AtMost (Request.is c) n) : (guessing D g A start).AtMost c n :=
    AtMost.map (Thr.Count.sim1 (drawKeys_count c) (Thr.Count.sim1 (S := Requests D.C) (copy_count D g o start) h _) _) _
  ⟨go online_request (h _).1, go online_sign (h _).2⟩

theorem guessingWorks : Guessing := fun D A => ⟨fun strong => advantage_le D strong A, fun c _ _ => guessing_bounded D c⟩

theorem realised_corrupting {M ε} (h : D.Realised M ε) : (D.corrupting g).Realised M ε := fun job pk p => by
  cases job <;> exact h _ pk p

theorem adaptiveComposes : AdaptiveComposes := fun D M hD hR A qr qs hA strong η hη =>
  Rat.le_trans (advantage_le D strong A) (overGuesses_mono fun c =>
    composes (D.corrupting c) M hD (realised_corrupting D c hR) _ qr qs (guessing_bounded D c hA) strong η hη)

end Faest.Rep3.E2E.Adaptive
