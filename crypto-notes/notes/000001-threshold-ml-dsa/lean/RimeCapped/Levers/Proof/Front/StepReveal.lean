import RimeCapped.Levers.Proof.Front.Rules
/-! # The step Reveal -/
noncomputable section
namespace RimeCapped.Levers.Mid
open Classical Finset Function Common Levers.Row
open RimeCapped.Mid (mean_comm₂)
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair} {b k N Q : ℕ} {t : St ρ} {ω : Hidden ρ} {T T' : Table D} {g : Dig}

/-! ## The challenge of one attempt -/
section Aim
variable {u : Refined ρ} {sent : Fin ρ.K → ρ.Index} {mu : Bytes} {live : Fin ρ.K → Option ρ.Fine}
  {others : Option (Fin ρ.T → Seed × HighPads ρ)} {j : Fin ρ.K}
/-- The vector a that Reveal fixes. -/
def aimBits (i : Fin ρ.T) (a : Rho × Mat) (u : Refined ρ) (sent : Fin ρ.K → ρ.Index) (o : Fin ρ.T → Seed × HighPads ρ) (S' : ρ.Fine) (v : Kept ρ)
    (j : Fin ρ.K) : Vec 6 ℤ :=
  position v.o v.I (u.S j - (sent j - idx a.2 (u.y j)) - ∑ l ∈ univ.erase i, pad (u.lows l j) ((o l).2 j).1) (S' - u.fine j - ∑ l, ((o l).2 j).2)
theorem aim_some {o S' v} (ho : others = some o) (hl : live j = some S') (hk : u.kept j = some v) :
    (aim (D := D) i a u sent mu live others j).run = challenges (Code.hash D) mu v.I (aimBits i a u sent o S' v j) >>= fun cs =>
      pure (some (chosen u.pk mu v (aimBits i a u sent o S' v j) cs)) := by
  subst ho
  simp only [aim, hl, hk, need]
  exact bind_assoc (challenges (Code.hash D) mu v.I (aimBits i a u sent o S' v j)) _ _
theorem aim_none (h : others = none ∨ live j = none ∨ u.kept j = none) : (aim (D := D) i a u sent mu live others j).run = pure none := by
  rcases others with _ | o
  · rfl
  rcases hl : live j with _ | S'
  · simp only [aim, hl]; rfl
  rcases hk : u.kept j with _ | v
  · simp only [aim, hl, hk]; rfl
  simp [hl, hk] at h
theorem aim_cases (others : Option (Fin ρ.T → Seed × HighPads ρ)) (j : Fin ρ.K) : (others = none ∨ live j = none ∨ u.kept j = none) ∨
    ∃ o S' v, others = some o ∧ live j = some S' ∧ u.kept j = some v := by
  rcases others with _ | o <;> rcases live j with _ | S' <;> rcases u.kept j with _ | v <;> simp
theorem aim_calls {o : Spot ρ → Bool} {n : ℕ} (h : ∀ y, (Code.hash D y).Calls o n) :
    (each ρ.K fun j => (aim (D := D) i a u sent mu live others j).run).Calls o (ρ.K * (ρ.G * (2 * n))) := by
  refine Prog.Calls.each fun j => ?_
  rcases aim_cases (u := u) (live := live) others j with c | ⟨o, S', v, h1, h2, h3⟩
  · rw [aim_none c]; trivial
  · rw [aim_some h1 h2 h3]; exact (calls_challenges h _ _ _).bind_le (fun _ => .pure _ 0) le_rfl
/-- What the table holds for the attempt j after the challenges were read. -/
def AimedAt (i : Fin ρ.T) (a : Rho × Mat) (u : Refined ρ) (sent : Fin ρ.K → ρ.Index) (mu : Bytes) (live : Fin ρ.K → Option ρ.Fine)
    (others : Option (Fin ρ.T → Seed × HighPads ρ)) (j : Fin ρ.K) (r : Option (Fin ρ.k → Option (Ready ρ))) (S : Table D) : Prop :=
  (∀ o S' v, others = some o → live j = some S' → u.kept j = some v → ∃ cs,
    (∀ m, Challenged S (mu ++ w1Encode (candidate v.I (aimBits i a u sent o S' v j) m)) (cs m)) ∧
    r = some (chosen u.pk mu v (aimBits i a u sent o S' v j) cs)) ∧ (live j = none ∨ u.kept j = none → r = none)
theorem mem_aims : ∀ r ∈ (run (each ρ.K fun j => (aim (D := D) i a u sent mu live others j).run) T).support, ∀ j,
    AimedAt i a u sent mu live others j (r.1 j) r.2 := by
  refine mem_run_each (fun j v S S' hg h => ⟨fun o s b h1 h2 h3 => ?_, h.2⟩) fun j S _ r hr => ⟨fun o s b h1 h2 h3 => ?_, fun c => ?_⟩
  · obtain ⟨c, hc, e⟩ := h.1 o s b h1 h2 h3
    exact ⟨c, fun m => (hc m).grows hg, e⟩
  · rw [aim_some h1 h2 h3] at hr
    obtain ⟨y, hy, hr⟩ := mem_run_bind.1 hr
    rw [mem_run_pure.1 hr]
    exact ⟨_, mem_challenges hy, rfl⟩
  · rw [aim_none (.inr c)] at hr
    rw [mem_run_pure.1 hr]
/-- The vector a of Sign is that which Reveal fixed. -/
theorem aimBits_eq {o S' v} {f : Fin ρ.K → ρ.Fine} (hl : u.lows i = lowPads a.2 sent u.y) (ho : (o i).2 = 0) (hk : u.kept j = some v) :
    let pads := update (fun l => (o l).2) i (highPads a.2 sent u.y (fines u f))
    position v.o v.I (u.S j - ∑ l, pad (u.lows l j) (pads l j).1) (S' - ∑ l, (pads l j).2) = aimBits i a u sent o S' v j := by
  intro pads
  have e (l) (h : l ∈ univ.erase i) : pads l = (o l).2 := update_of_ne (mem_erase.1 h).1 _ _
  have e' : pads i = highPads a.2 sent u.y (fines u f) := update_self ..
  unfold aimBits
  congr 1
  · rw [← add_sum_erase _ _ (mem_univ i), sum_congr rfl fun l h => by rw [e l h], e', hl, sub_sub]
    simp only [lowPads, highPads, ← low_sub, pad_low_top]
  · rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun l => ((o l).2 j).2) (mem_univ i), sum_congr rfl fun l h => by rw [e l h], e', ho,
      sub_sub]
    simp [highPads, fines, hk]
end Aim

/-! ## The step on both sides -/
variable (D i a) in
def realReveal (h : ℕ) (msg : Bytes) (live : Fin ρ.K → Option ρ.Fine) (s : State ρ) : Session ρ → Step D (Seed × State ρ)
  | .refined u => do
    let v ← Levers.reveal D (.of a (← need s.key)) u msg live
    pure (u.sd', { s with sessions := s.sessions.set h (.revealed v), approved := msg :: s.approved })
  | _ => failure
variable (i a t T') in
def midReveal (msg : Bytes) (live : Fin ρ.K → Option ρ.Fine) (k : ℕ) : Rec ρ → PMF (Done D Seed)
  | .refined u sent => t.gid.elim (pure (none, T')) fun g => t.key.elim (pure (none, T')) fun key => reveal i a t T' k g key u sent msg live
  | _ => pure (none, T')
theorem real_reveal (h msg live) : Levers.answer D i a x (.reveal h msg live) = fun s => s.take D h (realReveal D a h msg live s) := by
  funext s; rw [Levers.answer]; congr 1
theorem mid_reveal (h msg live) : answer D i a x (.reveal h msg live) (t, T') = take t T' h (midReveal i a t T' msg live) := by
  rw [answer]; congr 1
theorem run_reveal {h msg live v} {s : State ρ} {u : Refined ρ} (hv : s.key = some v) (c : ∀ j, (live j).isSome → (u.kept j).isSome) :
    (realReveal D a h msg live s (.refined u)).run = digest (Code.hash D) (.of a v) msg >>= fun mu =>
      pure (some (u.sd', { s with sessions := s.sessions.set h (.revealed ⟨u, mu, live⟩), approved := msg :: s.approved })) := by
  simp only [realReveal, Levers.reveal, hv, need, test, if_pos c]
  exact (bind_assoc _ _ _).trans (bind_assoc (digest (Code.hash D) (.of a v) msg) _ _)
variable (i a t k g) (u : Refined ρ) (sent : Fin ρ.K → ρ.Index) (msg : Bytes) (live : Fin ρ.K → Option ρ.Fine)
/-- The seeds that are read off the table, the calls for the challenges, and the end of the step in the middle game. -/
def readHigh (sd : Seed) (S : Table D) : Option (Fin ρ.T → Seed × HighPads ρ) :=
  Front.found i sd fun l x p => S.high g l x = some ((u.list l).2, some p)
def aims (m : Bytes × Table D) (sd : Seed) : Code D (Fin ρ.K → Option (Fin ρ.k → Option (Ready ρ))) :=
  each ρ.K fun j => (aim (D := D) i a u sent m.1 live (readHigh i g u sd m.2) j).run
def revealEnd (m : Bytes × Table D) (sd : Seed) (r : (Fin ρ.K → Option (Fin ρ.k → Option (Ready ρ))) × Table D) (ns : Fin ρ.K → Fin ρ.k)
    (spare : Fin ρ.K → ρ.Fine) : Done D Seed :=
  (some (sd, { t.put k (.revealed ⟨{ u with sd' := sd, fine := fines u spare }, m.1, live⟩ ((readHigh i g u sd m.2).map fun o l => (o l).1)
    fun j => (r.1 j).bind (· (ns j))) with approved := msg :: t.approved, aimed := m.1 :: t.aimed }),
    ranked (update r.2 (cell (.high g i sd)) (some (u.cm', some (highPads a.2 sent u.y (fines u spare))))) u.vw (readHigh i g u sd m.2) ns)
variable {i a t k g u sent msg live}
theorem reveal_eq {v} (c : ∀ j, (live j).isSome → (u.kept j).isSome) : reveal i a t T' k g v u sent msg live =
    (run (digest (Code.hash D) (.of a v) msg) T').bind fun m => (unif Seed).bind fun sd => (run (aims i a g u sent live m sd) m.2).bind fun r =>
      (each ρ.K fun _ => residue ρ.k).bind fun ns => (unif (Fin ρ.K → ρ.Fine)).bind fun spare =>
        pure (revealEnd i a k t g u sent msg live m sd r ns spare) := by
  rw [reveal, if_pos c]; rfl
theorem put_put (t : St ρ) (k : ℕ) (u u' : Rec ρ) : (t.put k u).put k u' = t.put k u' := by simp only [St.put, update_idem]

theorem rank_inj (vw : Dig) (sds : Fin ρ.T → Seed) : Injective fun j : Fin ρ.K => cell (ρ := ρ) (.rank vw sds j) := fun _ _ e => by simpa using e
theorem ranked_other {vw others ns} {c : Cell ρ} (h : ∀ vw sds j, c ≠ .rank vw sds j) : ranked T vw others ns (cell c) = T (cell c) := by
  cases others with
  | none => rfl
  | some o => exact puts_other _ fun j e => h _ _ j (by simpa using e)
/-- The relation after the step. -/
theorem tabs_reveal {v mu b'} {r : Fin ρ.K → Option (Fin ρ.k → Option (Ready ρ))} {S S' U U' : Table D} (hg : t.gid = some g) (hv : t.key = some v) (hk : k < t.count)
    (hu : t.log k = .refined u sent) (h1 : Tabs i a b t ω S S') (h2 : Tabs i a b' t ω U U') (hd : Digests S (.of a v) msg mu)
    (hr : (r, U) ∈ (run (aims i a g u sent live (mu, S') (ω k).sd') S).support) :
    let others := readHigh i g u (ω k).sd' S'
    (∀ o, others = some o → ∀ j, U (cell (.rank u.vw (fun l => (o l).1) j)) = none) ∧ ∀ ns,
      let e := revealEnd i a k t g u sent msg live (mu, S') (ω k).sd' (r, U') ns (ω k).fine
      ∀ w, e.1 = some w → Tabs i a (b' + ρ.K) w.2 ω (ranked U u.vw others ns) e.2 := by
  intro others
  have hS := h1.holds g hg k hk; have hU := h2.holds g hg k hk
  rw [hu] at hS hU
  have gr : Grows S U := run_grows _ _ _ hr
  have fr (l y) : U.high g l y = S.high g l y :=
    run_frame (o := (·.isRight)) (aim_calls (n := 0) fun _ => .call_zero rfl 0) _ hr (cell (.high g l y)) rfl
  obtain ⟨f1, f2⟩ := h1.found_high u.list (hS.1 ▸ hS.2.2)
  obtain ⟨s1, s2⟩ := h2.show_high hg hk (by rw [hu]; rfl) hU.2.2
  have s3 (o) (ho : others = some o) (j) := s2 u.vw (fun l => (o l).1) j (by simp [(f1 o ho).1])
  refine ⟨fun o ho j => (s3 o ho j).1, fun ns => ?_⟩
  intro e w hw
  cases hw
  have gr' : Grows U (ranked U u.vw others ns) := by
    rcases ho : others with _ | o
    exacts [.refl U, .puts (fun j => (s3 o ho j).1) ns]
  have h3 : Tabs i a (b' + ρ.K) (t.put k (.gone (t.log k).shown true)) ω (ranked U u.vw others ns) e.2 := by
    show Tabs i a _ _ ω (ranked U u.vw others ns) (ranked _ u.vw others ns)
    rcases ho : others with _ | o
    · exact s1.mono le_self_add
    · exact s1.add_ranks u.vw _ (fun j => (s3 o ho j).2) (fun j => (s3 o ho j).1) ns
  have h4 := h3.put (k := k) (u := .revealed ⟨{ u with sd' := (ω k).sd', fine := fines u (ω k).fine }, mu, live⟩
    (others.map fun o l => (o l).1) fun j => (r j).bind (· (ns j))) hg (by simp [St.put, hu, Rec.shown]) (by simp [St.put, Rec.shown']) ?_ ?_ ?_
  · rw [put_put] at h4
    exact h4.approve hv (hd.grows (gr.trans gr'))
  · intro sds hs
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨oi, ol⟩ := f1 o ho
    refine ⟨update (fun l => (o l).2) i (highPads a.2 sent u.y (fines u (ω k).fine)), ns, fun l => ?_, fun j => ⟨?_, ?_⟩⟩
    · by_cases c : l = i
      · subst c; rw [update_self]; refine gr' _ _ ?_; show U.high g l (o l).1 = some ((u.list l).2, _); rw [oi, hS.1]; exact hU.2.2
      · rw [update_of_ne c]; exact gr' _ _ (gr _ _ (ol l c))
    · show ranked U u.vw others ns _ = _
      rw [ho]; exact puts_self (rank_inj u.vw _) ns j
    · obtain ⟨p1, p2⟩ := mem_aims _ hr j
      refine ⟨fun s d e1 e2 => ?_, fun c => congrArg (Option.bind · (· (ns j))) (p2 c)⟩
      obtain ⟨cs, c1, c2⟩ := p1 o s d ho e1 e2
      rw [← aimBits_eq (f := (ω k).fine) hS.2.1 (by rw [oi]) e2] at c1 c2
      exact ⟨cs, fun m => (c1 m).grows gr', congrArg (Option.bind · (· (ns j))) c2⟩
  · exact fun sds hs => f2 sds fun l => by
      obtain ⟨p, e⟩ := hs l
      exact ⟨p, (fr l _).symm.trans ((ranked_other (by simp)).symm.trans e)⟩
  · exact fun tk n j c => (ranked_other (by simp)).trans (h2.unread k hk _ (by rw [hu]; exact c))

theorem below_reveal {h v} (hg : t.gid = some g) (hv : t.key = some v) (hk : t.handles[h]? = some k) (hu : t.log k = .refined u sent)
    (c : ∀ j, (live j).isSome → (u.kept j).isSome) (hT : Tabs i a b t ω T T') {b'} (hb : b + 2 + ρ.K * (ρ.G * 2) + ρ.K ≤ b') (hQ : b' ≤ Q) (hN : t.count ≤ N) :
    Below (Ends i a b' t k ω) ((2 + ρ.K * (ρ.G * 2) : ℕ) * clash Q N) (realReveal D a h msg live (t.real ω) ((t.log k).fill (ω k))).run T
      ((run (digest (Code.hash D) (.of a v) msg) T').bind fun m => (run (aims i a g u sent live m (ω k).sd') m.2).bind fun r =>
        (each ρ.K fun _ => residue ρ.k).bind fun ns => pure (revealEnd i a k t g u sent msg live m (ω k).sd' r ns (ω k).fine)) := by
  rw [hu, Rec.fill, run_reveal (s := t.real ω) hv (by exact c), Nat.cast_add, add_mul]
  refine (lockstep hT (open_digest _ _) (by omega) hN).bind ?_
  rintro ⟨mu, S⟩ ⟨_, S'⟩ ⟨rfl, h1, hm⟩
  refine .early (aims i a g u sent live (mu, S') (ω k).sd') ?_
  have ho : Open i t ω (aims i a g u sent live (mu, S') (ω k).sd') (ρ.K * (ρ.G * 2)) :=
    ⟨aim_calls fun y => (open_hash (i := i) (t := t) (ω := ω) y).1, aim_calls (n := 0) fun y => (open_hash y).2⟩
  refine ((lockstep h1 ho (by omega) hN).bind ?_).weaken (add_zero _).le
  rintro ⟨r, U⟩ ⟨_, U'⟩ ⟨rfl, h2, hr⟩
  obtain ⟨o1, o2⟩ := tabs_reveal (msg := msg) hg hv (hT.shape.lt_count hk) hu h1 h2 (mem_digest hm) hr
  have fin (ns) : Below (Ends i a b' t k ω) 0 (pure (some ((ω k).sd', ({ t.real ω with
      sessions := (t.real ω).sessions.set h (.revealed ⟨{ u with tk := (ω k).tk, sd' := (ω k).sd', fine := fines u (ω k).fine }, mu, live⟩),
      approved := msg :: t.approved } : State ρ)))) (ranked U u.vw (readHigh i g u (ω k).sd' S') ns)
      (pure (revealEnd i a k t g u sent msg live (mu, S') (ω k).sd' (r, U') ns (ω k).fine)) := by
    refine .pure ⟨?_, (o2 ns _ rfl).mono hb⟩
    exact congrArg (fun v => some ((ω k).sd', ({ t.real ω with sessions := v, approved := msg :: t.approved } : State ρ)))
      (real_set hT.shape hk (.revealed ⟨{ u with sd' := (ω k).sd', fine := fines u (ω k).fine }, mu, live⟩
        ((readHigh i g u (ω k).sd' S').map fun o l => (o l).1) fun j => (r j).bind (· (ns j))))
  rcases ho : readHigh i g u (ω k).sd' S' with _ | o <;> rw [ho] at fin
  · exact (Below.right _ (e := fun _ => 0) fun ns _ => fin ns).weaken (by simp)
  · exact Below.puts (rank_inj u.vw _) (o1 o ho) (residue ρ.k) (fun _ v => v) (fun _ => (PMF.map_id _).symm) fin

theorem mean_reveal {v} (hk : k < t.count) (c : ∀ j, (live j).isSome → (u.kept j).isSome) (Φ : Done D Seed → Hidden ρ → ℝ≥0∞) (hΦ : Stable Φ) :
    mean (hidden D a.2 t.count) (fun ω => mean ((run (digest (Code.hash D) (.of a v) msg) T').bind fun m =>
      (run (aims i a g u sent live m (ω k).sd') m.2).bind fun r => (each ρ.K fun _ => residue ρ.k).bind fun ns =>
        pure (revealEnd i a k t g u sent msg live m (ω k).sd' r ns (ω k).fine)) (Φ · ω)) =
    mean (reveal i a t T' k g v u sent msg live) fun r => mean (hidden D a.2 t.count) (Φ r) := by
  rw [reveal_eq c]
  simp only [mean_bind, mean_pure']
  rw [mean_comm]
  refine congrArg _ (funext fun m => ?_)
  rw [redraw_reveal hk]
  refine congrArg _ (funext fun sd => ?_)
  simp only [update_self]
  rw [mean_comm₂ (run _ _)]
  refine congrArg _ (funext fun f => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun r => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun ns => congrArg _ (funext fun ω => hΦ _ _ _ _ fun k' _ => ?_))
  by_cases e : k' = k
  · subst e; simp [St.put, Rec.Same, Rec.shown, Rec.shown']
  · rw [update_of_ne e]
    refine ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
    split <;> simp

theorem step_reveal (h msg live) : StepAt D i a x (.reveal h msg live) := by
  intro t T' b Q N hb hN
  rw [real_reveal, mid_reveal]
  refine matches_take h _ _ le_self_add (fun _ => rfl) (mid_reveal (x := x) h msg live ▸ answer_count (.reveal h msg live) nofun) fun k hk hs => ?_
  have fail (e1 : ∀ ω, (realReveal D a h msg live (t.real ω) ((t.log k).fill (ω k))).run = pure none)
      (e2 : midReveal i a t T' msg live k (t.log k) = pure (none, T')) := And.intro
    (fun ω T (hT : Tabs i a b t ω T T') => (below_fail (β := Seed) (k := k) hT (le_self_add : b ≤ b + cost (.reveal h msg live))).congr
      (congrArg (run · T) (e1 ω)) rfl) e2
  have hlt := hs.lt_count hk
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (hs.gid (by omega))
  by_cases main : ∃ u sent v, t.log k = .refined u sent ∧ t.key = some v ∧ ∀ j, (live j).isSome → (u.kept j).isSome
  · obtain ⟨u, sent, v, hu, hv, c⟩ := main
    simp only [cost, Move.isOracle, Bool.false_eq_true, if_false] at hb hN ⊢
    refine ⟨_, fun _ => _, fun ω T hT => below_reveal hg hv hk hu c hT (by omega) hb (le_self_add.trans hN), fun Φ hΦ => ?_, ?_⟩
    · rw [mean_reveal hlt c Φ hΦ, hu, midReveal, hg, hv]; rfl
    · rw [mean_const]
      exact (mul_le_mul' (Nat.cast_le.2 (by omega)) le_add_self).trans le_self_add
  · refine (fail (fun ω => ?_) ?_).elim fun e1 e2 => ⟨fun _ => pure (none, T'), fun _ => 0, e1, fun Φ _ => by simp [e2], by simp⟩
    · rcases hu : t.log k with _ | _ | ⟨u, sent⟩ | _ | _ | _ <;> try rfl
      rcases hv : t.key with _ | v
      · simp only [Rec.fill, realReveal, St.real, hv]; rfl
      · have c : ¬ ∀ j, (live j).isSome → (u.kept j).isSome := fun c => main ⟨u, sent, v, hu, hv, c⟩
        simp only [Rec.fill, realReveal, Levers.reveal, St.real, hv, test, if_neg c]; rfl
    · rcases hu : t.log k with _ | _ | ⟨u, sent⟩ | _ | _ | _ <;> try rfl
      rcases hv : t.key with _ | v
      · simp only [midReveal, hg, hv]; rfl
      · have c : ¬ ∀ j, (live j).isSome → (u.kept j).isSome := fun c => main ⟨u, sent, v, hu, hv, c⟩
        simp only [midReveal, hg, hv, Option.elim, reveal, if_neg c]
end RimeCapped.Levers.Mid
