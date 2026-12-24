import RimeCapped.Levers.Proof.Front.Rules
/-! # Refine in the game and in the middle game -/
noncomputable section
namespace RimeCapped.Levers.Mid
open Classical Finset Function Common Levers.Row
open RimeCapped.Mid (each_map_law)
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair} {b k N Q : ℕ} {t : St ρ} {ω : Hidden ρ} {T T' : Table D} {g : Dig}

namespace Refine
abbrev Result (ρ : Row) := Option (Vec 6 Fq × ρ.Places × Vec 6 ℤ)
/-- The outcome of one attempt as a function of the coins. -/
def pick (D : Draws ρ) (A : Mat) (y : Pair) (os : ρ.Offsets) (base : ρ.Low) (keys : ρ.Keys) (e : Option (Fin ρ.J)) (c : D.Coins) : Result ρ :=
  e.bind fun e => (offer os base keys e).bind fun v => (D.finer A y v.2 c).map (v.1, v.2, ·)
theorem outcome_eq (y : Pair) (os : ρ.Offsets) (base : ρ.Low) (keys : ρ.Keys) (e : Option (Fin ρ.J)) :
    outcome (D := D) a y os base keys e = pick D a.2 y os (low (idx a.2 y) + base) keys e <$> D.coins := by
  unfold outcome pick
  rcases e with _ | e
  · exact (PMF.map_const D.coins none).symm
  · simp only [Option.elim_some, Option.bind_some]
    rcases offer os (low (idx a.2 y) + base) keys e with _ | v
    · exact (PMF.map_const D.coins none).symm
    · exact PMF.map_comp _ _ _
theorem need_bind {α β : Type} (o : Option α) (f : α → Step D β) : (need o >>= f).run = o.elim (pure none) fun v => (f v).run := by
  cases o <;> rfl
theorem lift_bind {α β : Type} (d : Code D α) (f : α → Step D β) : ((liftM d : Step D α) >>= f).run = d >>= fun v => (f v).run :=
  Prog.bind_assoc d _ _
theorem step_bind {α β : Type} (d : Step D α) (f : α → Step D β) : (d >>= f).run = d.run >>= fun o => o.elim (pure none) fun v => (f v).run :=
  congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl)
/-- The party's code for one attempt. -/
def one (D : Draws ρ) (A : Mat) (s : Opened ρ) (lows : Fin ρ.T → LowPads ρ) (sds : Fin ρ.T → Seed) (es : Fin ρ.K → Option (Fin ρ.J))
    (j : Fin ρ.K) : Code D (Option (ρ.Fine × Kept ρ)) := OptionT.run do
  let e ← need (es j)
  let v ← need (offer (ρ.offsets s.pk s.file) (low (s.S j) - ∑ l, lows l j) (← Code.ask D (.order s.vw sds j)) e)
  let r ← need (D.finer A (s.y j) v.2 (← Code.ask D (.draw s.tk 1 j)))
  pure (steps v.2 r + s.fine j, (⟨v.1, v.2, (s.y j).1, (s.y j).2 + r⟩ : Kept ρ))
def shown (s : Opened ρ) (j : Fin ρ.K) (r : Vec 6 Fq × ρ.Places × Vec 6 ℤ) : ρ.Fine × Kept ρ :=
  (steps r.2.1 r.2.2 + s.fine j, ⟨r.1, r.2.1, (s.y j).1, (s.y j).2 + r.2.2⟩)
theorem run_one {A : Mat} {s : Opened ρ} {lows sds es j key c} (h : T.order s.vw sds j = some key) (h' : T (cell (.draw s.tk 1 j)) = some c) :
    run (one D A s lows sds es j) T = .pure ((pick D A (s.y j) (ρ.offsets s.pk s.file) (low (s.S j) - ∑ l, lows l j) key (es j) c).map (shown s j), T) := by
  have e : one D A s lows sds es j = (es j).elim (pure none) fun e => call (cell (.order s.vw sds j)) >>= fun (key : ρ.Keys) =>
      (offer (ρ.offsets s.pk s.file) (low (s.S j) - ∑ l, lows l j) key e).elim (pure none) fun I => call (cell (.draw s.tk 1 j)) >>= fun (c : D.Coins) =>
        pure (((D.finer A (s.y j) I.2 c).map (I.1, I.2, ·)).map (shown s j)) := by
    simp only [one, need_bind, lift_bind]
    refine congrArg _ (funext fun e => congrArg _ (funext fun key => congrArg _ (funext fun I => congrArg _ (funext fun c => ?_))))
    rcases D.finer A (s.y j) I.2 c with _ | r <;> rfl
  rw [e, pick]
  rcases es j with _ | e
  · rfl
  · simp only [Option.elim_some, Option.bind_some]
    rw [run_bind, run_known h, PMF.pure_bind]
    show run ((offer _ _ key e).elim _ _) T = _
    rcases offer (ρ.offsets s.pk s.file) (low (s.S j) - ∑ l, lows l j) key e with _ | I
    · rfl
    · simp only [Option.elim_some, Option.bind_some]
      rw [run_bind, run_known h', PMF.pure_bind]; rfl
theorem refine_run (A : Mat) (s : Opened ρ) (sds es) {β : Type} (f : (Fin ρ.K → Option ρ.Fine) × Refined ρ → β) :
    (Levers.refine D A g s sds es >>= fun r => pure (f r) : Step D β).run = (lows D g s.list sds).run >>= fun o => o.elim (pure none) fun lows =>
      each ρ.K (one D A s lows sds es) >>= fun r => pure (some (f (fun j => (r j).map (·.1), ⟨s, lows, fun j => (r j).map (·.2)⟩))) := by
  show (((lows D g s.list sds) >>= _) >>= _ : Step D β).run = _
  rw [bind_assoc, step_bind]
  refine congrArg _ (funext fun o => ?_)
  rcases o with _ | l
  · rfl
  · simp only [Option.elim_some, bind_assoc, pure_bind, lift_bind]
    rfl

variable {u : Opened ρ} {sent : Fin ρ.K → ρ.Index} {others : Option (Fin ρ.T → Seed × LowPads ρ)} {keys : Fin ρ.K → ρ.Keys}
  {sds : Fin ρ.T → Seed} {es : Fin ρ.K → Option (Fin ρ.J)}
/-- The end of the step in the middle game, and the strings that the party's own pads give. -/
def tail (t : St ρ) (k : ℕ) (u : Opened ρ) (sent : Fin ρ.K → ρ.Index) (lows : Fin ρ.T → LowPads ρ) (r : Fin ρ.K → Result ρ)
    (v : Fin ρ.K → ρ.Fine) (S : Table D) : Done D (Fin ρ.K → Option ρ.Fine) :=
  (some (fun j => (r j).map fun _ => v j, t.put k (.refined (refined u lows r v) sent)), S)
def padded (r : Fin ρ.K → Result ρ) (fine : Fin ρ.K → ρ.Fine) : Fin ρ.K → ρ.Fine := fun j => (r j).elim 0 fun r => steps r.2.1 r.2.2 + fine j
/-- The step of the middle game, with the strings drawn by ξ. -/
def stepWith (a : Rho × Mat) (t : St ρ) (T : Table D) (k : ℕ) (g : Dig) (u : Opened ρ) (sent : Fin ρ.K → ρ.Index)
    (others : Option (Fin ρ.T → Seed × LowPads ρ)) (keys : Fin ρ.K → ρ.Keys) (sds : Fin ρ.T → Seed) (es : Fin ρ.K → Option (Fin ρ.J))
    (ξ : (Fin ρ.K → Result ρ) → PMF (Fin ρ.K → ρ.Fine)) : PMF (Done D (Fin ρ.K → Option ρ.Fine)) :=
  (run (lows D g u.list sds).run T).bind fun l => l.1.elim (pure (none, l.2)) fun lows =>
    (others.filter fun o => (fun l => (o l).1) = sds).elim (pure (none, l.2)) fun o =>
      (each ρ.K fun j => outcome (D := D) a (u.y j) (ρ.offsets u.pk u.file) (low (u.S j) - low (sent j) - ∑ l, (o l).2 j) (keys j) (es j)).bind fun r =>
        (ξ r).bind fun v => pure (tail t k u sent lows r v l.2)
theorem tail_congr {lows r} {v v' : Fin ρ.K → ρ.Fine} (h : ∀ j, (r j).isSome → v j = v' j) (S : Table D) :
    tail t k u sent lows r v S = tail t k u sent lows r v' S := by
  have e : (fun j => (r j).map fun _ => v j) = fun j => (r j).map fun _ => v' j := funext fun j => by
    have := h j; rcases hr : r j with _ | y <;> simp_all
  have e' : refined u lows r v = refined u lows r v' := by
    unfold refined; congr 3; funext j
    have := h j; rcases hr : r j with _ | y <;> simp_all
  rw [tail, tail, e, e']
theorem fines_padded {lows r} (f : Fin ρ.K → ρ.Fine) : fines (refined u lows r (padded r f)) f = f := funext fun j => by
  rcases hr : r j with _ | y <;> simp [fines, refined, padded, hr]
theorem same_refl (v : Rec ρ) (σ : Secret ρ) : v.Same σ σ := ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, by cases v <;> simp⟩

/-- The strings of the party are uniform, and what stays hidden is untouched. -/
theorem late (hk : k < t.count) (Φ : Done D (Fin ρ.K → Option ρ.Fine) → Hidden ρ → ℝ≥0∞) (hΦ : Stable Φ) :
    mean (hidden D a.2 t.count) (fun ω => mean (stepWith a t T' k g u sent others keys sds es fun r => pure (padded r (ω k).fine)) (Φ · ω)) =
      mean (stepWith a t T' k g u sent others keys sds es fun _ => unif _) fun r => mean (hidden D a.2 t.count) (Φ r) := by
  simp only [stepWith, mean_bind]
  rw [mean_comm]
  refine congrArg _ (funext fun l => ?_)
  rcases l with ⟨_ | lows, S⟩
  · exact (congrArg _ (funext fun ω => mean_pure' _ _)).trans (mean_pure' (none, S) fun r => mean _ (Φ r)).symm
  show mean _ (fun ω => mean ((others.filter _).elim _ _) _) = mean ((others.filter _).elim _ _) _
  generalize Option.filter _ others = f
  rcases f with _ | o
  · exact (congrArg _ (funext fun ω => mean_pure' _ _)).trans (mean_pure' (none, S) fun r => mean _ (Φ r)).symm
  show mean _ (fun ω => mean (PMF.bind _ _) _) = mean (PMF.bind _ _) _
  simp only [mean_bind, mean_pure']
  rw [mean_comm]
  refine congrArg _ (funext fun r => ?_)
  rw [redraw_refine hk fun j => (r j).map fun y => steps y.2.1 y.2.2]
  refine congrArg _ (funext fun v => congrArg _ (funext fun ω => ?_))
  rw [update_self, tail_congr (v' := v) fun j hj => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hj
    simp [padded, hy]]
  refine hΦ _ _ _ _ fun k' _ => ?_
  by_cases c : k' = k
  · subst c
    simp only [St.put, update_self]
    refine ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, funext fun j => ?_⟩
    rcases hr : r j with _ | y <;> simp [fines, refined, hr]
  · rw [update_of_ne c]; exact same_refl _ _

theorem base_eq {lows : Fin ρ.T → LowPads ρ} {o : Fin ρ.T → Seed × LowPads ρ} (h : lows i = lowPads a.2 sent u.y) (h0 : (o i).2 = 0)
    (h1 : ∀ l, l ≠ i → lows l = (o l).2) (j : Fin ρ.K) :
    low (u.S j) - ∑ l, lows l j = low (idx a.2 (u.y j)) + (low (u.S j) - low (sent j) - ∑ l, (o l).2 j) := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun l => (o l).2 j) (mem_univ i), h, h0,
    sum_congr rfl fun l hl => congrFun (h1 l (ne_of_mem_erase hl)) j]
  simp only [lowPads, Pi.zero_apply]; abel

/-- The step of the party against the step of the middle game with the party's pads. -/
theorem early (h : ℕ) (hh : t.handles[h]? = some k) (hu : t.log k = .opened u sent others keys) (hg : t.gid = some g)
    (H : Tabs i a b t ω T T') (hQ : b + ρ.T ≤ Q) (hN : t.count ≤ N) :
    Below (Ends i a (b + ρ.T + ρ.K) t k ω) (ind (Keyed i t ω (cell (.low g i (sds i)))) + ρ.T * clash Q N)
      (Levers.refine D a.2 g { u with tk := (ω k).tk, sd' := (ω k).sd', fine := (ω k).fine } sds es >>= fun r =>
        pure (r.1, { t.real ω with sessions := (t.real ω).sessions.set h (.refined r.2) }) : Step D _).run T
      (stepWith a t T' k g u sent others keys sds es fun r => pure (padded r (ω k).fine)) := by
  have hk := H.shape.lt_count hh
  rw [refine_run]
  refine Below.unless _ fun c => ?_
  refine ((lockstep H (open_lows u.list sds c) hQ hN).bind (e' := 0) ?_).weaken (add_zero _).le
  rintro ⟨o, S⟩ ⟨o', S'⟩ ⟨rfl, HS, hs⟩
  rcases o with _ | lows
  · exact Below.pure ⟨rfl, (HS.lose k).mono le_self_add⟩
  have hl := mem_lows hs
  have hG := HS.guard g hg k hk
  have hH := HS.holds g hg k hk
  rw [hu] at hG hH
  obtain ⟨o, rfl, rfl⟩ := Option.map_eq_some_iff.1 (hG sds fun l => ⟨_, hl l⟩)
  obtain ⟨e1, e2, e3, e4⟩ := hH
  obtain ⟨e5, e6, e7⟩ := e4 o rfl
  have li : lows i = lowPads a.2 sent u.y := by
    have : S.low g i (o i).1 = _ := hl i
    rw [e5] at this
    replace this := e2.symm.trans this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact this.2.symm
  have lo : ∀ l, l ≠ i → lows l = (o l).2 := fun l hl' => by
    have := (hl l).symm.trans (e6 l hl')
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact this.2
  have inj : Injective fun j : Fin ρ.K => cell (ρ := ρ) (.draw (ω k).tk 1 j) := fun _ _ e => by simpa using e
  have un : ∀ (n : Fin 3) j, n ≠ 0 → S (cell (.draw (ω k).tk n j)) = none := fun n j hn => HS.unread k hk _ (by rw [hu]; exact ⟨rfl, hn⟩)
  have gr := fun w : Fin ρ.K → D.Coins => Grows.puts (fun j => un 1 j (by decide)) w
  simp only [Option.elim_some, Option.filter_some, decide_true, if_true, outcome_eq, ← base_eq li (congrArg Prod.snd e5) lo]
  rw [each_map_law, show ∀ (f : (Fin ρ.K → D.Coins) → _) p, f <$> p = PMF.map f p from fun _ _ => rfl, PMF.bind_map]
  refine Below.puts inj (fun j => un 1 j (by decide)) D.coins (fun _ v => v) (fun _ => (PMF.map_id _).symm) fun w => ?_
  set s : Opened ρ := { u with tk := (ω k).tk, sd' := (ω k).sd', fine := (ω k).fine }
  let r := fun j => pick D a.2 (u.y j) (ρ.offsets u.pk u.file) (low (u.S j) - ∑ l, lows l j) (keys j) (es j) (w j)
  have loop := run_each_pure (f := one D a.2 s lows (fun l => (o l).1) es) (v := fun j => (r j).map (shown s j))
    fun j => run_one (gr w _ _ (e7 j)) (puts_self inj w j)
  have rec' : (Rec.refined (refined u lows r (padded r (ω k).fine)) sent).fill (ω k) =
      .refined ⟨s, lows, fun j => ((r j).map (shown s j)).map (·.2)⟩ := by
    simp only [Rec.fill, fines_padded, Option.map_map]; rfl
  refine (Below.pure (v := some (fun j => ((r j).map (shown s j)).map (·.1), { t.real ω with
    sessions := (t.real ω).sessions.set h (.refined ⟨s, lows, fun j => ((r j).map (shown s j)).map (·.2)⟩) }))
    (b := tail t k u sent lows r (padded r (ω k).fine) S') (And.intro ?_ ?_)).congr (by rw [run_bind, loop, PMF.pure_bind]) (PMF.pure_bind _ _)
  · rw [← rec', real_set H.shape hh]
    refine congrArg some (Prod.ext (funext fun j => ?_) rfl)
    rcases hr : r j with _ | y <;> simp [padded, shown, hr, s]
  · have H1 := (HS.drop k).add_draws hk (s := true) (s' := false) (by simp [St.put, hu, Rec.drop, Rec.shown, Rec.shown']) 1
      (fun j => un 1 j (by decide)) w
    have H2 := H1.put (k := k) (u := .refined (refined u lows r (padded r (ω k).fine)) sent) hg
      (by simp [St.put, hu, Rec.drop, Rec.shown]) (by simp [St.put, hu, Rec.drop, Rec.shown'])
      ⟨by simp [refined, e1], li, by rw [fines_padded]; exact gr w _ _ e3⟩ trivial fun tk n j ⟨c1, c2⟩ => by
        subst c1 c2
        rw [puts_other _ fun j' => by simp]; exact un 2 j (by decide)
    simp only [St.put, update_idem] at H2
    exact H2
/-- The two steps on a session. -/
def realStep (D : Draws ρ) (a : Rho × Mat) (h : ℕ) (sds : Fin ρ.T → Seed) (es : Fin ρ.K → Option (Fin ρ.J)) (s : State ρ) :
    Session ρ → Step D ((Fin ρ.K → Option ρ.Fine) × State ρ)
  | .opened u => do
    let r ← Levers.refine D a.2 (← need s.gid) u sds es; pure (r.1, { s with sessions := s.sessions.set h (.refined r.2) })
  | _ => failure
def midStep (a : Rho × Mat) (t : St ρ) (T : Table D) (sds : Fin ρ.T → Seed) (es : Fin ρ.K → Option (Fin ρ.J)) (k : ℕ) :
    Rec ρ → PMF (Done D (Fin ρ.K → Option ρ.Fine))
  | .opened u sent others keys => t.gid.elim (pure (none, T)) fun g => refine a t T k g u sent others keys sds es
  | _ => pure (none, T)
end Refine

theorem step_refine (h sds es) : StepAt D i a x (.refine h sds es) := by
  intro t T' b Q N hQ hN
  have hc : cost (ρ := ρ) (.refine h sds es) = ρ.T + 2 * ρ.K + 8 + ρ.K * (ρ.G * 2) := rfl
  rw [hc] at hQ ⊢
  have hN' : t.count ≤ N := le_self_add.trans hN
  have e : answer D i a x (.refine h sds es) (t, T') = take t T' h (Refine.midStep a t T' sds es) := rfl
  have e' : Levers.answer D i a x (.refine h sds es) = fun s => s.take D h (Refine.realStep D a h sds es s) := rfl
  have hc := answer_count (D := D) (i := i) (a := a) (x := x) (t := t) (T := T') (.refine h sds es) nofun
  rw [e] at hc ⊢
  rw [e']
  refine matches_take h (Refine.realStep D a h sds es) (Refine.midStep a t T' sds es) le_self_add (fun _ => rfl) hc fun k hh hs => ?_
  have fail := fun ω T (H : Tabs i a b t ω T T') =>
    below_fail (β := Fin ρ.K → Option ρ.Fine) (k := k) H (b' := b + (ρ.T + 2 * ρ.K + 8 + ρ.K * (ρ.G * 2))) le_self_add
  have hk := hs.lt_count hh
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (hs.gid (by omega))
  rcases hu : t.log k with _ | ⟨u, sent, others, keys⟩ | _ | _ | _ | _
  case opened =>
    refine ⟨fun ω => Refine.stepWith a t T' k g u sent others keys sds es fun r => pure (Refine.padded r (ω k).fine),
      fun ω => ind (Keyed i t ω (cell (.low g i (sds i)))) + ρ.T * clash Q N, fun ω T H => ?_, fun Φ hΦ => ?_, ?_⟩
    · refine ((Refine.early h hh hu hg H (by omega) hN').mono (fun r r' c => ?_) le_rfl).congr ?_ rfl
      · rcases r' with ⟨_ | v, S⟩ <;> exact ⟨c.1, c.2.mono (by omega)⟩
      · show run (need (M := Code D) t.gid >>= _).run T = _
        rw [hg]; rfl
    · rw [Refine.late hk Φ hΦ, Refine.midStep, hg]; rfl
    · rw [mean_add_const]
      refine (add_le_add_left (mean_keyed (fun _ e => by cases e) hN') _).trans (le_trans ?_ le_self_add)
      rw [mul_add]
      gcongr
      · exact le_mul_of_one_le_left' (by norm_cast; omega)
      · omega
  all_goals exact ⟨fun _ => pure (none, T'), fun _ => 0, fail, fun Φ _ => by simp only [Refine.midStep, mean_pure']; rfl, by simp⟩
end RimeCapped.Levers.Mid
