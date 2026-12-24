import RimeCapped.Proof.Front.Rules
/-! # Sign -/
noncomputable section
namespace RimeCapped.Mid
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair} {b h k N Q : ℕ} {t : St ρ} {ω : Hidden ρ} {T T' : Table D} {g : Dig}

/-- The party's code for one attempt, once the pads are known. -/
def flagCode (D : Draws ρ) (A : Mat) (x : Pair) (s : Revealed ρ) (pads : Fin ρ.T → HighPads ρ) (j : Fin ρ.K) : Step D (Ready ρ) := do
  let S' ← need (s.live j); let a ← need (s.kept j)
  let w := highs A a.e a.I (s.S j - ∑ l, pad (s.lows l j) (pads l j).1) (S' - ∑ l, (pads l j).2)
  let (_, c) ← (challengeOf (Code.hash D) s.mu w : Code D _)
  test (ρ.admits a.I c ∧ D.accept (theta a.I c (real x) a.y) (← Code.ask D (.draw s.tk 2 j)))
  pure (⟨a.I, a.y, s.mu ++ w1Encode w, c⟩ : Ready ρ)
theorem sign_run (A : Mat) (s : Revealed ρ) (sds : Fin ρ.T → Seed) : (RimeCapped.sign D A g x s sds).run =
    (highs' D g s.list sds).run >>= fun o => o.elim (pure none) fun pads => some <$> each _ fun j => (flagCode D A x s pads j).run := by
  show (highs' D g s.list sds >>= fun pads => (monadLift (each _ fun j => (flagCode D A x s pads j).run : Code D _) : Step D _)).run = _
  rw [OptionT.run_bind]
  refine congrArg _ (funext fun o => ?_)
  simp
/-- The outcome of the test on given coins. -/
def pick (D : Draws ρ) (x : Pair) (v : Option (Ready ρ)) (c : D.Coins) : Option (Ready ρ) :=
  v.filter fun v => ρ.admits v.I v.c ∧ D.accept (theta v.I v.c (real x) v.y) c
theorem flag_eq (v : Option (Ready ρ)) : flag (D := D) x v = pick D x v <$> D.coins := by
  refine ext_mean fun φ => ?_
  rcases v with _ | v
  · simp [flag, pick]
  · by_cases c : ρ.admits v.I v.c <;> simp [flag, pick, c, Draws.laws, Option.filter]
theorem run_flagCode {u : Revealed ρ} {pads j v c} (tk : Dig) (h : Aimed a T u pads j v) (hc : T (cell (.draw tk 2 j)) = some c) :
    run (flagCode D a.2 x { u with tk := tk } pads j).run T = .pure (pick D x v c, T) := by
  rcases hl : u.live j with _ | S'
  · rw [h.2 (.inl hl)]; simp [flagCode, hl, need, pick, run_pure]
  rcases hb : u.kept j with _ | y
  · rw [h.2 (.inr hb)]; simp [flagCode, hl, hb, need, pick, run_pure]
  obtain ⟨ch, h1, rfl⟩ := h.1 S' y hl hb
  obtain ⟨ct, h2⟩ := run_challengeOf h1
  have h3 : run (Code.ask D (.draw tk 2 j)) T = .pure (c, T) := run_known hc
  by_cases e : ρ.admits y.I ch ∧ D.accept (theta y.I ch (real x) y.y) c <;>
    simp [flagCode, hl, hb, need, test, pick, run_pure, run_bind, run_map, h2, h3, e, Option.filter, PMF.pure_map]

theorem below_sign {u seeds aimed} (sds : Fin ρ.T → Seed) (H : Tabs i a b t ω T T') (hg : t.gid = some g) (hk : t.handles[h]? = some k)
    (hu : t.log k = .revealed u seeds aimed) (hz : ¬ Keyed i t ω (cell (.high g i (sds i)))) (hQ : b + ρ.T ≤ Q) (hN : t.count ≤ N) :
    Below (Ends i a (b + ρ.T + ρ.K) t k ω) (ρ.T * clash Q N)
      ((RimeCapped.sign D a.2 g x { u with tk := (ω k).tk } sds).run >>= fun o => pure (o.map fun r => (fun j => (r j).isSome,
        { t.real ω with
          sessions := (t.real ω).sessions.set h (.flagged u.first r)
          flagged := (List.ofFn r).filterMap (·.map (·.input)) ++ t.flagged })))
      T (sign x t T' k g u seeds aimed sds) := by
  have lt := H.shape.lt_count hk
  rw [sign_run, bind_assoc, ← add_zero (ρ.T * clash Q N)]
  refine (lockstep H (open_highs u.list sds hz) hQ hN).bind ?_
  rintro ⟨o, S⟩ ⟨_, S'⟩ ⟨rfl, HS, hr⟩
  rcases o with _ | pads
  · simp only [Option.isSome_none, Bool.false_eq_true, false_and, if_false, Option.elim, pure_bind]
    exact .pure ⟨rfl, (HS.lose k).mono le_self_add⟩
  have hp := mem_highs hr
  have hs : seeds = some sds := (hu ▸ HS.guard g hg k lt : Guard g S (.revealed u seeds aimed)) sds fun l => ⟨_, hp l⟩
  obtain ⟨pads', hp', ha⟩ := (hu ▸ HS.holds g hg k lt : Holds i a g (ω k) S (.revealed u seeds aimed)) sds hs
  obtain rfl : pads = pads' := funext fun l => by simpa using (hp l).symm.trans (hp' l)
  have hn (j) : S (cell (.draw (ω k).tk 2 j)) = none := HS.unread k lt _ (by rw [hu]; exact ⟨rfl, rfl⟩)
  have inj : Injective fun j : Fin ρ.K => cell (ρ := ρ) (.draw (ω k).tk 2 j) := fun _ _ e => by simpa using e
  simp only [Option.isSome_some, hs, and_self, if_true, Option.elim, flag_eq, each_map_law, bind_map_left]
  refine Below.puts inj hn D.coins (fun _ c => c) (fun _ => (PMF.map_id _).symm) fun w => ?_
  have gr := Grows.puts (T := S) hn w
  have H2 := (HS.drop k).add_draws (k := k) lt (update_self ..) 2 hn w
  have H3 := H2.put (k := k) (u := .flagged u.first fun j => pick D x (aimed j) (w j)) hg (by simp [St.put, hu, Rec.drop, Rec.shown])
    (by simp [St.put, hu, Rec.drop, Rec.shown']) trivial trivial fun _ _ _ c => c.2.elim
  have H4 := H3.books t.books ((List.ofFn fun j => pick D x (aimed j) (w j)).filterMap (·.map (·.input)) ++ t.flagged)
  simp only [St.put, update_idem] at H4
  refine (Below.pure (v := some _) (b := (some _, S')) ⟨rfl, H4⟩).congr ?_ rfl
  rw [run_bind, run_each_pure fun j => run_flagCode (ω k).tk ⟨fun S' y c c' => ?_, (ha j).2⟩ (puts_self inj w j),
    PMF.pure_bind]
  · have := real_set (ω := ω) H.shape hk (.flagged u.first fun j => pick D x (aimed j) (w j))
    simp only [Rec.fill] at this
    simp only [Option.map_some, this]; rfl
  · obtain ⟨ch, c1, c2⟩ := (ha j).1 S' y c c'
    exact ⟨ch, c1.grows gr, c2⟩

/-- The step in the game and in the middle game. -/
def signStep (D : Draws ρ) (A : Mat) (x : Pair) (h : ℕ) (sds : Fin ρ.T → Seed) (s : State ρ) :
    Session ρ → Step D ((Fin ρ.K → Bool) × State ρ)
  | .revealed u => do
    let r ← RimeCapped.sign D A (← need s.gid) x u sds
    pure (fun j => (r j).isSome, { s with
      sessions := s.sessions.set h (.flagged u.first r), flagged := (List.ofFn r).filterMap (·.map (·.input)) ++ s.flagged })
  | _ => failure
def signStep' (x : Pair) (t : St ρ) (T : Table D) (sds : Fin ρ.T → Seed) (k : ℕ) : Rec ρ → PMF (Done D (Fin ρ.K → Bool))
  | .revealed u seeds aimed => t.gid.elim (pure (none, T)) fun g => sign x t T k g u seeds aimed sds
  | _ => pure (none, T)
theorem step_sign (h : ℕ) (sds : Fin ρ.T → Seed) : StepAt D i a x (.sign h sds) := by
  intro t T' b Q N hQ hN
  have hc : cost (.sign h sds : Move ρ) = ρ.T + 3 * ρ.K + 7 := rfl
  rw [hc] at hQ ⊢
  have e : RimeCapped.answer D i a x (.sign h sds) = fun s => s.take D h (signStep D a.2 x h sds s) :=
    funext fun s => by rw [RimeCapped.answer]; rfl
  have e' : answer D i a x (.sign h sds) (t, T') = take t T' h (signStep' x t T' sds) :=
    by rw [answer]; rfl
  have ec := answer_count (D := D) (i := i) (a := a) (x := x) (t := t) (T := T') (.sign h sds) nofun
  rw [e'] at ec
  rw [e, e']
  refine matches_take h _ _ le_self_add (fun _ => rfl) ec fun k hk hs => ?_
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (hs.gid (Nat.zero_lt_of_lt (hs.lt_count hk)))
  refine ⟨fun _ => signStep' x t T' sds k (t.log k), fun ω => ind (Keyed i t ω (cell (.high g i (sds i)))) + ρ.T * clash Q N, fun ω T H => ?_,
    fun Φ _ => (mean_comm _ _ _).le, ?_⟩
  · rcases hu : t.log k with _ | _ | _ | ⟨u, seeds, aimed⟩ | _ | _
    case revealed =>
      refine .unless _ fun hz => ?_
      refine ((below_sign (x := x) sds H hg hk hu hz (by omega) (by omega)).mono (fun r r' c => ?_) le_rfl).congr ?_ (by simp [signStep', hg])
      · unfold Ends at c ⊢
        rcases r' with ⟨_ | v, S⟩ <;> exact ⟨c.1, c.2.mono (by omega)⟩
      · congr 1
        simp [signStep, Rec.fill, St.real, hg, need, Option.elimM]
    all_goals exact (below_fail H le_self_add).weaken zero_le
  · rw [mean_add_const]
    refine le_trans ?_ le_self_add
    rw [mul_add]
    gcongr
    · exact (mean_keyed (fun _ e => by cases e) (by omega)).trans (le_mul_of_one_le_left' (by norm_cast; omega))
    · norm_cast; omega
end RimeCapped.Mid
