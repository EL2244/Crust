import ExactSeeds.Robust.Proof.StepReplyTable
/-! The test of a list in both games, and calls on tallies. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Taking
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {s : X.Party} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {r : Request X.Γ} {au : Bool}

/-- A bad step stays bad under calls on tallies before and after it, and under notes in the memory. -/
theorem break_carry {m' : X.Mem} {T₁ T₂ T₃ : X.Tb} {V : X.Vals} (h : X.Break m T₁ none m T₂ V) (b : Beside T T₁) (b' : Beside T₂ T₃)
    (e : Noted m m') : X.Break m T none m' T₃ V := by
  obtain ⟨_, _, _, rfl⟩ := e
  rcases h with ⟨z, y, h₁, h₂, c⟩ | ⟨g, h, -⟩ | h
  · obtain ⟨d, h, -⟩ := id c
    exact .inl ⟨z, y, (b.gives h).symm.trans h₁, (b'.gives h).trans h₂, b.clash c⟩
  · cases h
  · exact .inr (.inr fun c => h (b'.safe.1 c))

/-- The test marks the seat at most, and a pass means that the party may pass. -/
theorem test_support {t : X.G.tallies.State} {d E z} (h : z ∈ (tallyLaw (t.test d True i E) T).support) :
    Marked t z.1.2 ∧ (z.1.1 = some True → ∃ w, t.seat d i = some w ∧ t.May d w) := by
  unfold tallyLaw RobustTools.Committing.State.test at h
  have none {z : (Option Prop × X.G.tallies.State) × X.Tb} (h : z = ((none, t), T)) :
      Marked t z.1.2 ∧ (z.1.1 = some True → ∃ w, t.seat d i = some w ∧ t.May d w) := by
    subst h; exact ⟨.refl t, nofun⟩
  split at h
  · rename_i w hw
    split at h
    · split_ifs at h
      · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 h
        exact ⟨.listed hw, fun c => ⟨w, hw, (of_eq_true (Option.some.inj c)).2 trivial⟩⟩
      · exact none (mem_lawWith_pure.1 h)
    · exact none (mem_lawWith_pure.1 h)
  · exact none (mem_lawWith_pure.1 h)
/-- If a party may pass, all honest online parties have sent on the view of the reveal. -/
theorem whole_of_may (o : Order p pend) (l : p.Leads u) (sd : p.said u.g i) (q : u.Reveals X.t) {w}
    (h : p.tally.seat u.prev i = some w) (may : p.tally.May u.prev w) : p.Whole u ∧ p.tally.tight u.prev := by
  obtain r₀ | ⟨u₀, l₀, s₀⟩ := Leads.back l
  · exact absurd q ((Leads.grown l).first r₀).not_reveals
  have e₀ : u.prev = u₀.g := by obtain ⟨e, y, -, -, rfl⟩ := s₀; exact next_g.2
  have ne {v : X.G.Sight} (h : v.Reveals X.t) : v.step X.t ≠ .stop := by obtain ⟨_, _, _, h⟩ := h; rw [h]; nofun
  have seat (j z) (h : p.tally.seat u.prev j = some z) : z.frame.P = u.O ∧ (z.root ≠ none → p.said u.g j) := by
    obtain ⟨u₁, c, l₁, e, ch, f, -, rt⟩ := o.seats _ j z h
    obtain rfl : u₁ = u₀ := Leads.unique o.tidy l₁ l₀ (e.trans e₀)
    refine ⟨by rw [f]; exact (after_key (path_after (.single s₀))).2.1.symm, fun b => ?_⟩
    obtain ⟨v, sv, rv, sv'⟩ := rt b
    obtain rfl := Steps.forced (Leads.grown l₀) (.inl (by simp [ch])) sv s₀ (ne rv) (ne q)
    exact sv'
  obtain ⟨tt, all⟩ := may.2.resolve_left (o.freed _)
  refine ⟨⟨l, (o.of_said l sd).2.1, fun j hj => ?_⟩, tt⟩
  obtain ⟨z, hz, rt⟩ := all j (by rw [(seat i w h).1]; simpa only [mem_sdiff] using hj)
  exact (seat j z hz).2 rt
/-- Both games run the same test on the list. A pass clears the view. -/
theorem both_test (I : Inv μ none ((m, s), L, T) ((m, x), (st', W), T)) (run : (m.tasks au i)[n]? = some (some u))
    (q : u.Reveals X.t) (E : X.G.H → X.G.Shown) :
    Coupled (fun r r' => ∃ ok s₁ x₁ T₁, r = ((ok, s₁), L, T₁) ∧ r' = ((ok, x₁), (st', W), T₁) ∧ Beside T T₁ ∧
        Inv μ none ((m, s₁), L, T₁) ((m, x₁), (st', W), T₁) ∧
        (ok = some True → Cleared (pub ((m, s₁), L, T₁) ((m, x₁), (st', W), T₁)) u)) 1 0
      (lawWith X.leftHost ((X.boxed μ).passes i u.prev E s) (L, T))
      (lawWith (X.rightHost μ) (X.revealer.passes i u.prev E x) ((st', W), T)) := by
  have e : s.1.2 = x.tally := I.tied.tally
  have l : lawWith X.leftHost ((X.boxed μ).passes i u.prev E s) (L, T) =
      (tallyLaw (x.tally.test u.prev True i E) T).map fun r => ((r.1.1, (s.1.1, r.1.2), s.2), L, r.2) := by
    change lawWith X.leftHost ((fun r => (r.1, r.2, s.2)) <$> (fun r => (r.1, s.1.1, r.2)) <$>
      (s.1.2.test u.prev True i E).via fun z => call (R := Left.Ans X) (Sum.inr (Hash.tally z))) _ = _
    rw [lawWith_map, lawWith_map, beside_code, e, PMF.map_comp, PMF.map_comp]; rfl
  have l' : lawWith (X.rightHost μ) (X.revealer.passes i u.prev E x) ((st', W), T) =
      (tallyLaw (x.tally.test u.prev True i E) T).map fun r => ((r.1.1, { x with tally := r.1.2 }), (st', W), r.2) := by
    change lawWith (X.rightHost μ) ((fun r => (r.1, ({ x with tally := r.2 } : X.G.Log))) <$>
      (x.tally.test u.prev True i E).via fun z => call (R := Right.Ans X) (Sum.inr (Hash.tally z))) _ = _
    rw [lawWith_map, beside_code, PMF.map_comp]; rfl
  rw [l, l']
  refine Coupled.map ((coupled_self _).mono ?_ le_rfl le_rfl)
  rintro z _ ⟨rfl, hz⟩
  obtain ⟨mk, may⟩ := test_support hz
  have b := tallyLaw_beside hz
  refine ⟨_, _, _, _, rfl, rfl, b, inv_table I b mk, fun c _ => ?_⟩
  obtain ⟨w, hw, may⟩ := may c
  obtain ⟨-, -, ld, -, sd, -⟩ := I.order.tasks au i n u run nofun
  obtain ⟨wh, tt⟩ := whole_of_may I.order ld sd q hw may
  exact ⟨(congrFun (whole_table (p := pub ((m, s), L, T) ((m, x), (st', W), T)) (t := z.1.2) b) u).mpr wh,
    (congrFun mk.tight u.prev).mpr tt⟩

/-- In the first game a close keeps the table, the values, and the memory but for notes. -/
theorem closes_support {z} (h : z ∈ (lawWith X.leftHost (closes (X.boxed μ) m i au n s) (L, T)).support) :
    Beside T z.2.2 ∧ z.1.2.2.1.1.values = s.1.1.values ∧ Noted m z.1.2.1 := by
  obtain ⟨w, e, vs⟩ : ∃ w : X.Party, (if au then pure s else Prod.snd <$> (X.boxed μ).rules (.closeRun i n) s) = pure w ∧
      w.1.1.values = s.1.1.values := by
    split_ifs
    · exact ⟨s, rfl, rfl⟩
    simp only [boxed, withAccounts, parties, memory, host]
    split
    · split_ifs <;> exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
  rw [closes, e, map_pure, mem_lawWith_pure] at h
  subst h
  exact ⟨.refl T, vs, _, _, _, rfl⟩
theorem sends_support {last z} (h : z ∈ (lawWith X.leftHost ((X.boxed μ).sends m i u last s) (L, T)).support) :
    z.2.2 = T ∧ z.1.2 = s := by
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 h
  obtain ⟨w', hw', hw⟩ := mem_lawWith_seq.1 hw
  rw [lawWith_call] at hw'
  obtain ⟨w'', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw'
  obtain rfl := mem_lawWith_pure.1 hw
  exact ⟨rfl, rfl⟩
theorem commits_support {c z} (h : z ∈ (lawWith X.leftHost ((X.boxed μ).commits m i u c s) (L, T)).support) :
    Beside T z.2.2 ∧ z.1.2.1.1 = s.1.1 := by
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 h
  dsimp only at hw
  split_ifs at hw
  · obtain ⟨w', hw', hw⟩ := mem_lawWith_seq.1 hw
    rw [lawWith_call] at hw'
    obtain ⟨w'', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw'
    obtain ⟨w₁, h₁, rfl⟩ := mem_lawWith_map.1 hw
    erw [beside_code] at h₁
    obtain ⟨w₂, h₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₁
    exact ⟨(tallyLaw_beside h₂ :), rfl⟩
  · obtain rfl := mem_lawWith_pure.1 hw
    exact ⟨.refl T, rfl⟩
/-- In the first game the act of sending keeps the table off tallies, the values, and the memory but for notes. -/
theorem left_speaks {last root z} (h : z ∈ (lawWith X.leftHost (speaks X.pk (X.boxed μ) m i n u last root s) (L, T)).support) :
    Beside T z.2.2 ∧ z.1.2.2.1.1.values = s.1.1.values ∧ Noted m z.1.2.1 := by
  obtain ⟨⟨⟨w, s₁⟩, L₁, T₁⟩, hw, h₁⟩ := mem_lawWith_seq.1 h
  clear h
  obtain ⟨rfl, rfl⟩ : T₁ = T ∧ s₁ = s := sends_support hw
  dsimp only at h₁
  by_cases q : u.Reveals X.t
  · rw [if_pos q] at h₁
    obtain ⟨c, t, e⟩ : ∃ c t, (X.boxed μ).reveals i u.prev root s₁ = pure (c, (s₁.1.1, t), s₁.2) := ⟨_, _, rfl⟩
    rw [e, pure_bind] at h₁
    rcases c with _ | c
    · exact (closes_support h₁ :)
    · obtain rfl := mem_lawWith_pure.1 h₁
      exact ⟨.refl _, rfl, _, _, _, rfl⟩
  · rw [if_neg q] at h₁
    obtain ⟨z', hz, h₂⟩ := mem_lawWith_seq.1 h₁
    clear h₁
    obtain rfl := mem_lawWith_pure.1 h₂
    rcases c : u.check X.t with _ | c'
    · rw [c] at hz
      obtain rfl := mem_lawWith_pure.1 hz
      exact ⟨.refl _, rfl, _, _, _, rfl⟩
    · rw [c] at hz
      obtain ⟨b, e⟩ := commits_support hz
      exact ⟨b, congrArg State.values e, _, _, _, rfl⟩
end ExactSeeds.Robust.Proof.Setup.Taking
