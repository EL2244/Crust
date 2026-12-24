import RimeCapped.Levers.Proof.Any.Front.Chances
import Common.Tools.Calls
/-! # Any T of N: calls in step on both tables -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
variable {G : Sharing} {D : Draws G} {α β : Type} {a : Rho × Mat} {b b' k m N Q : ℕ} {t : St G} {ω : Hidden G.ρ}
  {T T' : Table D} {g : Dig} {e : ℝ≥0∞}

/-! ## Calls in step -/
/-- Code that makes no marked call leaves the marked cells as they are. -/
theorem run_frame {o : Spot G → Bool} {d : Code D α} (hd : d.Calls o 0) : ∀ r ∈ (run d T).support, ∀ z, o z → r.2 z = T z := by
  induction d generalizing T with
  | ret v => intro r hr z _; rw [mem_run_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨v, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih v (hd v) r hb
  | ask y k ih =>
    intro r hr z hz
    obtain ⟨v, hv, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have hy : o y = false := by have := hd.1; cases h : o y <;> simp_all
    rw [ih v.1 (by simpa [hy] using hd.2 v.1) r hb z hz, (mem_ro _ hv).1, update_of_ne fun e => by subst e; simp_all]
/-- The code makes at most m calls, and none at a cell that a secret names. -/
def Open (t : St G) (ω : Hidden G.ρ) (d : Code D α) (m : ℕ) : Prop :=
  d.Calls (fun _ => true) m ∧ d.Calls (fun z => decide (Covered t ω z)) 0
/-- Both runs give one result, the relation stays, and the result is one that the run on T can give. -/
def Both (a : Rho × Mat) (b : ℕ) (t : St G) (ω : Hidden G.ρ) (d : Code D α) (T : Table D) (r r' : α × Table D) : Prop :=
  r.1 = r'.1 ∧ Tabs a b t ω r.2 r'.2 ∧ r ∈ (run d T).support
theorem lockstep₀ {d : Code D α} (h : Tabs a b t ω T T') (hd : Open t ω d m) (hQ : b + m ≤ Q) (hN : t.count ≤ N) :
    Below (Both a (b + m) t ω d T) (m * clash Q N) d T (run d T') := by
  induction d generalizing T T' b m with
  | ret v =>
    intro F Φ _ _ hr
    rw [show run (Prog.ret v) T = .pure (v, T) from rfl, show run (Prog.ret v) T' = .pure (v, T') from rfl, mean_pure, mean_pure]
    exact (hr (v, T) (v, T') ⟨rfl, h.mono le_self_add, mem_run_pure.2 rfl⟩).trans le_self_add
  | draw l k ih =>
    have := Below.sample (post := Both a (b + m) t ω (Prog.draw l k) T) l (f := k) (q := fun v => run (k v) T') (e := fun _ => m * clash Q N)
      fun v hv => (ih v h ⟨hd.1 v, hd.2 v⟩ hQ).mono (fun r r' c => ⟨c.1, c.2.1, (PMF.mem_support_bind_iff _ _ _).2 ⟨v, hv, c.2.2⟩⟩) le_rfl
    rwa [mean_const] at this
  | ask z k ih =>
    have hz : ¬ Covered t ω z := fun c => by simpa [c] using hd.2.1
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hd.1.1; simp at this; omega⟩
    have hk (v) : Open t ω (k v) m := ⟨hd.1.2 v, by simpa using hd.2.2 v⟩
    have e := h.same z hz
    rcases hT : T z with _ | v
    · have := Below.of_mean (post := Both a (b + (m + 1)) t ω (Prog.ask z k) T) (d := Prog.ask z k) (T := T) (oracle D z) (f := k)
        (S := fun v => update T z (some v)) (q := fun v => run (k v) (update T' z (some v))) (e := fun v => ind (Hits t T z v) + m * clash Q N)
        (fun _ _ => by rw [Prog.ask_eq, run_bind, run_fresh hT, mean_bind, mean_map]) fun v hv => .unless _ fun c =>
          (ih v (h.add_open hz hT c) (hk v) (by omega)).mono (fun r r' c => ⟨c.1, c.2.1.mono (by omega), mem_run_bind.2
            ⟨(v, update T z (some v)), by rw [run_fresh hT]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨v, hv, rfl⟩, c.2.2⟩⟩) le_rfl
      refine (this.weaken ?_).congr rfl (by rw [Prog.ask_eq, run_bind, run_fresh (e ▸ hT), PMF.bind_map]; rfl)
      rw [mean_add_const, Nat.cast_add_one, add_one_mul, add_comm]
      gcongr
      exact mean_hits (h.size.trans (by exact_mod_cast (by omega : b ≤ Q))) (h.shape.length.trans hN) z
    · refine (Below.known hT ((ih v h (hk v) (by omega)).mono (fun r r' c => ⟨c.1, c.2.1.mono (by omega), mem_run_bind.2
        ⟨(v, T), by rw [run_known hT]; simp, c.2.2⟩⟩) (by gcongr; simp))).congr rfl ?_
      rw [Prog.ask_eq, run_bind, run_known (e ▸ hT), PMF.pure_bind]
/-- The relation need only hold at values that the right side can give. -/
theorem Below.support {post : α × Table D → β → Prop} {d : Code D α} {q : PMF β} (h : Below post e d T q) :
    Below (fun r r' => post r r' ∧ r' ∈ q.support) e d T q := fun F Φ h1 hn hr =>
  (h F (fun r' => if r' ∈ q.support then Φ r' else ⊤) h1 hn fun r r' c => by split_ifs with s; exacts [hr r r' ⟨c, s⟩, le_top]).trans_eq
    (congrArg (· + e) (mean_congr _ fun r' s => if_pos s))
theorem lockstep {d : Code D α} (h : Tabs a b t ω T T') (hd : Open t ω d m) (hQ : b + m ≤ Q) (hN : t.count ≤ N) :
    Below (fun r r' => r.1 = r'.1 ∧ Tabs a (b + m) t ω r.2 r'.2 ∧ r ∈ (run d T).support ∧ r' ∈ (run d T').support) (m * clash Q N) d T (run d T') :=
  (lockstep₀ h hd hQ hN).support.mono (fun _ _ c => ⟨c.1.1, c.1.2.1, c.1.2.2, c.2⟩) le_rfl
theorem open_hash (y : Bytes) : Open (D := D) t ω (Code.hash D y) 1 :=
  ⟨.call_one _, .call_zero (o := fun z => decide (Covered t ω z)) (decide_eq_false (not_covered_hash y)) _⟩
theorem open_ask {c : Cell G} (h : ¬ Covered t ω (cell c)) : Open t ω (Code.ask D c) 1 :=
  ⟨.call_one _, .call_zero (o := fun z => decide (Covered t ω z)) (decide_eq_false h) _⟩
theorem open_digest (pk : PK) (msg : Bytes) : Open (D := D) t ω (digest (Code.hash D) pk msg) 2 :=
  ⟨.digest (fun y => (open_hash (t := t) (ω := ω) y).1) pk msg, .digest (fun y => (open_hash y).2) pk msg⟩
theorem calls_each {o : Spot G → Bool} {n c : ℕ} {f : Fin n → Step D α} (h : ∀ l, (f l).run.Calls o c) : (each n f).run.Calls o (n * c) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine Prog.Calls.bind_le (b := n * c) (h 0) (fun v => ?_) (by rw [Nat.succ_mul, add_comm])
    cases v with
    | none => trivial
    | some v => exact .bind_le (b := 0) (ih fun l => h l.succ) (fun w => by cases w <;> trivial) le_rfl
theorem look_run (c : Cell G) (P : c.Ans D → Prop) (f : c.Ans D → Option α) :
    (do let x ← Code.ask D c; test (P x); need (f x) : Step D α).run = (fun x => if P x then f x else none) <$> Code.ask D c := by
  refine congrArg (Prog.ask _) (funext fun v => ?_)
  show (test (P v) >>= fun _ => need (f v) : Step D α).run = pure (if P v then f v else none)
  by_cases h : P v <;> simp only [test, h, ↓reduceIte] <;> rfl
theorem calls_look {o : Spot G → Bool} (c : Cell G) (P : c.Ans D → Prop) (f : c.Ans D → Option α) :
    (do let x ← Code.ask D c; test (P x); need (f x) : Step D α).run.Calls o (o (cell c)).toNat := by
  rw [look_run]; exact .map (.call _)
theorem open_lows (S : Signers G) (list sds) (h : ¬ ∃ m, Covered t ω (cell (.low g (S.at m) (sds m)))) : Open t ω (lows D g S list sds).run G.ρ.T :=
  ⟨(calls_each (c := 1) fun l => by exact calls_look ..).mono (mul_one _).le, calls_each (c := 0) fun l => (calls_look ..).mono (by
    rw [decide_eq_false fun c => h ⟨l, c⟩]; rfl)⟩
theorem open_highs (S : Signers G) (list sds) (h : ¬ ∃ m, Covered t ω (cell (.high g (S.at m) (sds m)))) :
    Open t ω (highs' D g S list sds).run G.ρ.T :=
  ⟨(calls_each (c := 1) fun l => by exact calls_look ..).mono (mul_one _).le, calls_each (c := 0) fun l => (calls_look ..).mono (by
    rw [decide_eq_false fun c => h ⟨l, c⟩]; rfl)⟩

/-! ## What results say of the table -/
theorem mem_digest {pk msg} {r : Bytes × Table D} (h : r ∈ (run (digest (Code.hash D) pk msg) T).support) : Digests r.2 pk msg r.1 := by
  obtain ⟨x, hx, h⟩ := mem_run_bind.1 h
  obtain ⟨y, hy, h⟩ := mem_run_bind.1 h
  rw [mem_run_pure.1 h]
  exact ⟨x.1, y.1, (mem_run_call hy).1 _ _ (mem_run_call hx).2, (mem_run_call hy).2, rfl⟩
theorem mem_challengeOf {mu w} {r : (Bytes × Challenge) × Table D} (h : r ∈ (run (challengeOf (Code.hash D) mu w) T).support) :
    Challenged r.2 (mu ++ w1Encode w) r.1.1 r.1.2 := by
  have key (f : Out → Challenge) (y : Bytes) (h : r ∈ (run (Code.hash D y >>= fun o => Code.hash D (Common.take 48 o) >>= fun o' =>
      pure (Common.take 48 o, f o')) T).support) : ∃ o o', r.2.hash y = some o ∧ r.1.1 = Common.take 48 o ∧ r.2.hash r.1.1 = some o' ∧ r.1.2 = f o' := by
    obtain ⟨x, hx, h⟩ := mem_run_bind.1 h
    obtain ⟨y, hy, h⟩ := mem_run_bind.1 h
    rw [mem_run_pure.1 h]
    exact ⟨x.1, y.1, (mem_run_call hy).1 _ _ (mem_run_call hx).2, rfl, (mem_run_call hy).2, rfl⟩
  exact key sampleInBall _ h
theorem run_hash {y o} (h : T.hash y = some o) : run (Code.hash D y) T = .pure (o, T) := run_known h
theorem run_challengeOf {mu w ct c} (h : Challenged T (mu ++ w1Encode w) ct c) : run (challengeOf (Code.hash D) mu w) T = .pure ((ct, c), T) := by
  obtain ⟨o, _, h, rfl, h', hc⟩ := h
  exact (run_bind _ _ _).trans <| (congrArg (PMF.bind · _) (run_hash h)).trans <| (PMF.pure_bind _ _).trans <|
    (run_bind _ _ _).trans <| (congrArg (PMF.bind · _) (run_hash h')).trans <| (PMF.pure_bind _ _).trans <|
      congrArg (fun c => PMF.pure ((Common.take 48 o, c), T)) hc.symm
theorem open_viewOf (F S list sums) : Open (D := D) t ω (viewOf D g F S list sums) 2 := by
  have a := open_ask (D := D) (t := t) (ω := ω) (not_covered_file (g := g) (F := F))
  have b (fd : Dig) := open_ask (D := D) (t := t) (ω := ω) (not_covered_view (g := g) (fd := fd) (S := S) (list := list) (sums := sums))
  exact ⟨Prog.Calls.bind_le (b := 1) a.1 (fun fd => (b fd).1) le_rfl, Prog.Calls.bind_le (b := 0) a.2 (fun fd => (b fd).2) le_rfl⟩
theorem mem_viewOf {F S list sums} {r : Dig × Table D} (h : r ∈ (run (viewOf D g F S list sums) T).support) : Viewed r.2 g F S list sums r.1 := by
  obtain ⟨x, hx, h⟩ := mem_run_bind.1 h
  exact ⟨x.1, (mem_run_call h).1 _ _ (mem_run_call hx).2, (mem_run_call h).2⟩
theorem mem_listed {mu} {I : G.ρ.Places} {w} {r : (Fin G.ρ.G → Bytes × Challenge) × Table D} (h : r ∈ (run (listed D mu I w) T).support) (m : Fin G.ρ.G) :
    Challenged r.2 (mu ++ w1Encode (candidate I w m)) (r.1 m).1 (r.1 m).2 :=
  mem_run_each (P := fun m (c : Bytes × Challenge) S => Challenged S (mu ++ w1Encode (candidate I w m)) c.1 c.2) (fun _ _ _ _ hg c => c.grows hg)
    (fun _ _ _ _ hv => mem_challengeOf hv) r h m
theorem run_listed {mu} {I : G.ρ.Places} {w} {hs : Fin G.ρ.G → Bytes × Challenge} (h : ∀ m, Challenged T (mu ++ w1Encode (candidate I w m)) (hs m).1 (hs m).2) :
    run (listed D mu I w) T = .pure (hs, T) := run_each_pure fun m => run_challengeOf (h m)
theorem calls_listed {o : Spot G → Bool} {n : ℕ} (h : ∀ y, (Code.hash D y).Calls o n) (mu) (I : G.ρ.Places) (w) :
    (listed D mu I w).Calls o (G.ρ.G * (2 * n)) := Prog.Calls.each fun _ => Prog.Calls.challengeOf h _ _
theorem mem_each_step {n : ℕ} {f : Fin n → Step D α} {P : Fin n → α → Table D → Prop} (hP : ∀ j v S S', Grows S S' → P j v S → P j v S')
    (h : ∀ j S v S', (some v, S') ∈ (run (f j).run S).support → P j v S') {p S} (hr : (some p, S) ∈ (run (each n f).run T).support) (j : Fin n) :
    P j (p j) S := by
  induction n generalizing T with
  | zero => exact j.elim0
  | succ n ih =>
    obtain ⟨⟨_ | v, S₁⟩, hx, hr⟩ := mem_run_bind.1 hr
    · cases mem_run_pure.1 hr
    obtain ⟨⟨_ | w, S₂⟩, hy, hr⟩ := mem_run_bind.1 hr
    · cases mem_run_pure.1 hr
    cases mem_run_pure.1 hr
    exact Fin.cases (hP _ _ _ _ (run_grows _ _ _ hy) (h 0 _ _ _ hx))
      (fun j => ih (P := fun j => P j.succ) (fun j => hP j.succ) (fun j => h j.succ) hy j) j
theorem mem_look {c : Cell G} {P : c.Ans D → Prop} {f : c.Ans D → Option α} {v S}
    (h : (some v, S) ∈ (run (do let x ← Code.ask D c; test (P x); need (f x) : Step D α).run T).support) :
    ∃ x, S (cell c) = some x ∧ P x ∧ f x = some v := by
  rw [look_run] at h
  obtain ⟨x, hx, h⟩ := mem_lawWith_map.1 h
  obtain ⟨e, rfl⟩ := Prod.ext_iff.1 h
  refine ⟨x.1, (mem_run_call hx).2, ?_⟩
  by_cases c : P x.1 <;> simp_all
theorem mem_lows {S list sds p} {U : Table D} (h : (some p, U) ∈ (run (lows D g S list sds).run T).support) (l : Fin G.ρ.T) :
    U.low g (S.at l) (sds l) = some ((list l).1, some (p l)) :=
  mem_each_step (P := fun l v U => U.low g (S.at l) (sds l) = some ((list l).1, some v)) (fun _ _ _ _ c => c _ _)
    (fun _ _ _ _ c => by obtain ⟨x, e, e', e''⟩ := mem_look c; rw [← e', ← e'']; exact e) h l
theorem mem_highs {S list sds p} {U : Table D} (h : (some p, U) ∈ (run (highs' D g S list sds).run T).support) (l : Fin G.ρ.T) :
    U.high g (S.at l) (sds l) = some ((list l).2, some (p l)) :=
  mem_each_step (P := fun l v U => U.high g (S.at l) (sds l) = some ((list l).2, some v)) (fun _ _ _ _ c => c _ _)
    (fun _ _ _ _ c => by obtain ⟨x, e, e', e''⟩ := mem_look c; rw [← e', ← e'']; exact e) h l
theorem need_bind (o : Option α) (f : α → Step D β) : (need o >>= f).run = o.elim (pure none) fun v => (f v).run := by cases o <;> rfl
theorem test_bind (p : Prop) (f : Unit → Step D β) : (test p >>= f).run = if p then (f ()).run else pure none := by
  unfold test; split <;> rfl
theorem lift_bind (d : Code D α) (f : α → Step D β) : ((liftM d : Step D α) >>= f).run = d >>= fun v => (f v).run := Prog.bind_assoc d _ _
theorem step_bind (d : Step D α) (f : α → Step D β) : (d >>= f).run = d.run >>= fun o => o.elim (pure none) fun v => (f v).run :=
  congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl)
end RimeCapped.Levers.Any.Middle
