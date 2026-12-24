import RimeCapped.Levers.Proof.Front.Rules
/-! # The moves that draw no secret -/
noncomputable section
namespace RimeCapped.Levers.Mid
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair}

/-- A call of the adversary at a cell outside F. -/
theorem matches_call {t : St ρ} {T' : Table D} {b Q N : ℕ} (z : Spot ρ) (hz : ∀ d, z ≠ .inr (.inr d)) (hQ : b + 1 ≤ Q) (hN : t.count ≤ N) :
    Matches i a b (b + 1) t T' (guess N + clash Q N) (fun s => (·, s) <$> (call z : Code D _)) ((fun r => (r.1, t, r.2)) <$> run (call z) T') := by
  refine matches_plain (fun ω => ind (Keyed i t ω z) + clash Q N) (fun ω T hT => Below.unless _ fun nk => ?_) (fun r hr => ?_) ?_
  · have o : Open (D := D) i t ω (call z) 1 := ⟨Prog.Calls.call_one z, Prog.Calls.call_zero (by simpa using nk) 0⟩
    exact ((lockstep hT o hQ hN).map fun r r' h => ⟨h.1, rfl, h.2.1⟩).weaken (by simp)
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl
  · rw [mean_add_const]; gcongr; exact mean_keyed hz hN
theorem step_hash (y : Bytes) : StepAt D i a x (.hash y) := fun t T' b Q N hQ hN G h1 hn =>
  (matches_call (i := i) (a := a) (T' := T') (.inl y) nofun hQ hN G h1 hn).trans (add_le_add le_rfl (by simp [cost, Move.isOracle]))
theorem step_ask (c : Cell ρ) : StepAt D i a x (.ask c) := fun t T' b Q N hQ hN G h1 hn =>
  (matches_call (i := i) (a := a) (T' := T') (cell c) nofun hQ hN G h1 hn).trans (add_le_add le_rfl (by simp [cost, Move.isOracle]))

/-- A move that is certain on both sides and leaves the tables as they are. -/
theorem matches_pure {α : Type} {t t' : St ρ} {T' : Table D} {b b' : ℕ} {e : ℝ≥0∞} {d : State ρ → Code D (α × State ρ)} (v : α) (hb : b ≤ b')
    (hc : t'.count = t.count) (hd : ∀ ω, d (t.real ω) = pure (v, t'.real ω)) (h : ∀ ω T, Tabs i a b t ω T T' → Tabs i a b t' ω T T') :
    Matches i a b b' t T' e d (pure (v, t', T')) :=
  matches_plain (fun _ => 0) (fun ω T hT => hd ω ▸ Below.pure ⟨rfl, rfl, (h ω T hT).mono hb⟩)
    (fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hc) (by simp)
theorem step_deal (rest : Vec 6 Fq) : StepAt D i a x (.deal rest) := by
  intro t T' b Q N _ _
  by_cases c : t.key.isSome
  · have e : answer D i a x (.deal rest) (t, T') = pure (none, t, T') := congrArg pure (if_pos c)
    rw [e]
    exact matches_pure _ le_self_add rfl (fun ω => congrArg pure (if_pos c)) fun _ _ h => h
  · have e : answer D i a x (.deal rest) (t, T') =
      pure (some (image a.2 (whole x)), { t with key := some (image a.2 (whole x) + rest) }, T') := congrArg pure (if_neg c)
    rw [e]
    refine matches_pure _ le_self_add rfl (fun ω => congrArg pure (if_neg c)) fun _ _ h =>
      ⟨h.same, h.blank, h.apart, h.size, h.clean, h.holds, h.guard, h.unread, fun mu hm => ?_, ⟨h.shape.1, h.shape.2, h.shape.3⟩⟩
    obtain ⟨_, -, v, hv, -⟩ := h.aimed mu hm
    simp [hv] at c
theorem step_name (gid : Dig) : StepAt D i a x (.name gid) := by
  intro t T' b Q N _ _
  by_cases c : t.key.isSome ∧ t.gid = none
  · have e : answer D i a x (.name gid) (t, T') = pure ((), { t with gid := some gid }, T') :=
      congrArg (fun s => pure ((), s, T')) (if_pos c)
    rw [e]
    refine matches_pure _ le_self_add rfl (fun ω => congrArg (fun s => pure ((), s)) (if_pos c)) fun ω _ h => ?_
    have z : t.count = 0 := by
      by_contra n
      simpa [c.2] using h.shape.gid (Nat.pos_of_ne_zero n)
    have k (y) : Keyed i { t with gid := some gid } ω y ↔ Keyed i t ω y := by simp [Keyed, z]
    exact ⟨fun y n => h.same y (mt (k y).2 n), fun y n => h.blank y ((k y).1 n), by simp [z], h.size, h.clean, by simp [z], by simp [z],
      by simp [z], h.aimed, ⟨h.shape.1, h.shape.2, fun _ => rfl⟩⟩
  · have e : answer D i a x (.name gid) (t, T') = pure ((), t, T') := congrArg (fun s => pure ((), s, T')) (if_neg c)
    rw [e]
    exact matches_pure _ le_self_add rfl (fun ω => congrArg (fun s => pure ((), s)) (if_neg c)) fun _ _ h => h

def respondReal (D : Draws ρ) (x : Pair) (j : Fin ρ.K) (s : State ρ) : Session ρ → Step D (Vec 5 ℤ × State ρ)
  | .flagged first ready => do
    let r ← need (ready j); test (s.books.MayAnswer (first + j % ρ.ns))
    pure (r.y.1 + scale r.c (whole x).1, { s with books := s.books.answered (first + j % ρ.ns) r.I r.c })
  | _ => failure
def respondMid (x : Pair) (t : St ρ) (T : Table D) (j : Fin ρ.K) (_ : ℕ) : Rec ρ → PMF (Done D (Vec 5 ℤ))
  | .flagged first ready => pure (respond x t first ready j, T)
  | _ => pure (none, T)
theorem step_respond (h : ℕ) (j : Fin ρ.K) : StepAt D i a x (.respond h j) := by
  intro t T' b Q N _ _
  have e1 : Levers.answer D i a x (.respond h j) = fun s => s.take D h (respondReal D x j s) := rfl
  have e2 : answer D i a x (.respond h j) (t, T') = take t T' h (respondMid x t T' j) := rfl
  have cnt := answer_count (D := D) (i := i) (a := a) (x := x) (t := t) (T := T') (.respond h j) nofun
  rw [e2] at cnt
  rw [e1, e2]
  refine matches_take h (respondReal D x j) (respondMid x t T' j) le_self_add (fun _ => rfl) cnt fun k hk hs =>
    ⟨fun _ => respondMid x t T' j k (t.log k), fun _ => 0, fun ω T hT => ?_, fun Φ _ => (mean_comm _ _ _).le, by simp⟩
  have fail := below_fail (β := Vec 5 ℤ) (k := k) hT (le_self_add : b ≤ b + cost (ρ := ρ) (.respond h j))
  rcases t.log k with _ | _ | _ | _ | ⟨first, ready⟩ | _
  any_goals exact fail
  rcases hr : ready j with _ | r
  · exact fail.congr (by simp only [Rec.fill, respondReal, hr]; rfl) (by simp [respondMid, respond, hr])
  by_cases c : t.books.MayAnswer (first + j % ρ.ns)
  · refine (Below.pure (v := some (r.y.1 + scale r.c (whole x).1, St.real { t with books := t.books.answered (first + j % ρ.ns) r.I r.c } ω))
      (b := (some (r.y.1 + scale r.c (whole x).1, { t with books := t.books.answered (first + j % ρ.ns) r.I r.c }), T'))
      ⟨rfl, (hT.books _ t.flagged).mono le_self_add⟩).congr ?_ (by simp [respondMid, respond, hr, c, Option.filter])
    simp only [Rec.fill, respondReal, hr, test, show (t.real ω).books = t.books from rfl, if_pos c]; rfl
  · refine fail.congr ?_ (by simp [respondMid, respond, hr, c])
    simp only [Rec.fill, respondReal, hr, test, show (t.real ω).books = t.books from rfl, if_neg c]; rfl

theorem Nice.comp {α β : Type} {G : β × Table D → ℝ≥0∞} (h : Nice G) (f : α → β) : Nice fun r : α × Table D => G (f r.1, r.2) :=
  fun v T z hz => h (f v) T z hz
theorem step_expire (h : ℕ) : StepAt D i a x (.expire h) := by
  intro t T' b Q N _ _ G h1 hn
  have cnt : ∀ r ∈ (take (β := Unit) t T' h fun _ _ => pure (none, T')).support, r.2.1.count = t.count := fun r hr =>
    answer_count (D := D) (i := i) (a := a) (x := x) (.expire h) nofun ((), r.2) ((PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩)
  have := matches_take (i := i) (a := a) (e := 0) h (fun _ _ => failure) (fun _ _ => pure (none, T'))
    (le_self_add : b ≤ b + cost (ρ := ρ) (.expire h)) (fun _ => rfl) cnt
    (fun k _ _ => ⟨fun _ => pure (none, T'), fun _ => 0, fun ω T hT => below_fail hT le_self_add, fun Φ _ => by simp, by simp⟩)
    (fun r => G (((), r.1.2), r.2)) (fun _ => h1 _) (hn.comp fun r : Option Unit × State ρ => ((), r.2))
  have e1 : Levers.answer D i a x (.expire h) = fun s => (fun r => ((), r.2)) <$> s.take (β := Unit) D h fun _ => failure := rfl
  have e2 : answer D i a x (.expire h) (t, T') = (fun r => ((), r.2)) <$> take (β := Unit) t T' h fun _ _ => pure (none, T') := rfl
  rw [e1, e2, mean_map']
  simp only [run_map, mean_map]
  exact this.trans (by gcongr; exact zero_le)
end RimeCapped.Levers.Mid
