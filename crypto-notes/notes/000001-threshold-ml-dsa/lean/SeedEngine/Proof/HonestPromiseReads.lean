import SeedEngine.Proof.HonestPromiseStep
/-! A further invariant of the functionality with its log: the known streams, and what parties read out. -/
noncomputable section
namespace SeedEngine.Proof.Promise
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {l : G.Log} {s s' : G.Func}

theorem Move.later (h : Inv X l s) {T c a} (m : Move X M s T c a s') : Later s s' := by
  have upd : ∀ {rid B B'}, s.records rid = some B → Ext B B' → ∀ n C, s.records n = some C →
      ∃ C', update s.records rid (some B') n = some C' ∧ Ext C C' := fun b e =>
    records_update fun _ k => Option.some.inj (b.symm.trans k) ▸ e
  cases m with
  | fix k => exact ⟨fun d => by obtain ⟨w, d⟩ := Option.isSome_iff_exists.1 d; simp [d], rfl, records_same, fun _ => id⟩
  | start i x b y rid B p f _ hB bx bp =>
    refine ⟨fun _ => rfl, rfl, records_update fun B₀ k => ?_, fun _ => id⟩
    obtain rfl : B₀ = B := hB.elim (fun b => Option.some.inj (k.symm.trans b)) fun b => by simp [b.1] at k
    refine ⟨rfl, rfl, fun j a k => (update_of_ne (by rintro rfl; simp [bp] at k) ..).trans k, id, fun d => ?_⟩
    obtain ⟨w, d⟩ := Option.isSome_iff_exists.1 d
    have R := h.each _ _ k
    obtain rfl : B₀.req = y := Option.some.inj (R.parse.symm.trans (bx ▸ p))
    have := (R.first w.1 w.2 d).2.1 i f.1 (h.salt i (by rw [f.2.1]; rfl)).1
    simp [strip, bp] at this
  | name rid e B h1 _ h3 =>
    refine ⟨fun _ => rfl, rfl, upd h1 ⟨rfl, rfl, fun _ _ => id, id, fun d => ?_⟩, fun _ => id⟩
    obtain ⟨w, d⟩ := Option.isSome_iff_exists.1 d
    exact absurd ((h.each _ _ h1).first w.1 w.2 d).2.2.1 (not_le.2 h3)
  | enter i n e offset rid r B x y u _ _ h3 =>
    exact ⟨fun _ => rfl, rfl, upd h3 ⟨rfl, rfl, fun _ _ => id, id, fun _ => rfl⟩, fun _ => id⟩
  | spoil rid B h1 => exact ⟨fun _ => rfl, rfl, upd h1 ⟨rfl, rfl, fun _ _ => id, fun _ => trivial, fun _ => rfl⟩, fun _ => id⟩
  | pass i n g e got y rid r B x _ h2 _ _ h5 =>
    refine ⟨fun _ => rfl, rfl, upd h2 ⟨rfl, rfl, fun _ _ => id, id, fun k => ?_⟩, fun g' k => ?_⟩
    · obtain ⟨w, k⟩ := Option.isSome_iff_exists.1 k
      have : w.1 = g := by simpa [k] using h5
      have : some (g, (B.first.map (·.2)).getD y) = B.first := by simp [k, ← this]
      rw [this]
    · by_cases d : g' = g
      · subst d; simp
      · simpa only [update_of_ne d] using k
  | _ => exact ⟨fun _ => rfl, rfl, records_same, fun _ => id⟩

/-- The invariant. -/
structure Reads (X : G.Profile) (l : G.Log) (s : G.Func) : Prop where
  fixed : s.known = l.fixed
  one : ∀ i n x a rid x' a' rid', l.Started i n x a rid → l.Started i n x' a' rid' → rid = rid'
  went : ∀ i n y, s.went i n = some y → ∃ x a B, l.Started i n x a y.2 ∧ s.records y.2 = some B ∧ B.req.prog = y.1
  peek : ∀ i n (late : Bool) r, ⟨.inl (.peek i n late), some r⟩ ∈ l → ∃ y, s.went i n = some y ∧ (late → ∃ C, Closed s y.2 C) ∧
    r = (if late then y.1.late else y.1.early) i (Program.held i (s.streams y.1 y.2))

theorem reads_first (t : G.Dg → G.Stream) : Reads X [] (first t) := ⟨rfl, nofun, nofun, nofun⟩

theorem Reads.move (h : Inv X l s) (k : Reads X l s) {T c a} (m : Move X M s T c a s') : Reads X (⟨c, a⟩ :: l) s' := by
  have later := m.later h
  have keep : ∀ i n y, s.went i n = some y → s'.went i n = some y := fun i n y e => by
    cases m with
    | go j o rid B h1 h2 =>
      rcases put_cases s.went j o (some (B.req.prog, rid)) i n with ⟨rfl, rfl, c⟩ | ⟨-, c⟩
      · obtain ⟨x, b, C, s1, s2, s3⟩ := k.went _ _ _ e
        obtain ⟨x', b', s4⟩ := h.back _ _ _ (.inl h1)
        obtain rfl := k.one _ _ _ _ _ _ _ _ s1 s4
        obtain rfl := Option.some.inj (s2.symm.trans h2)
        exact c.trans (by rw [s3])
      · exact c.trans e
    | _ => exact e
  have grow : ∀ i n (y : G.Program × G.Dg), (∃ x b B, l.Started i n x b y.2 ∧ s.records y.2 = some B ∧ B.req.prog = y.1) →
      ∃ x b B, Log.Started (⟨c, a⟩ :: l) i n x b y.2 ∧ s'.records y.2 = some B ∧ B.req.prog = y.1 := fun i n y ⟨x, b, B, s1, s2, s3⟩ =>
    let ⟨B', d, e⟩ := later.records _ _ s2
    ⟨x, b, B', List.mem_cons_of_mem _ s1, d, e.req ▸ s3⟩
  refine ⟨?_, fun i n x b rid x' b' rid' d d' => ?_, fun i n y e => grow i n y ?_, fun i n late r d => ?_⟩
  · cases m with
    | fix w => exact congrArg (fun o : Option _ => some (o.getD w)) k.fixed
    | still c a _ nf => cases c <;> first | exact k.fixed | exact absurd rfl (nf _)
    | _ => exact k.fixed
  · have new : ∀ {x b rid x' b' rid'}, (⟨.inl (.start i x b), some (rid, n)⟩ : (c : G.Both) × Both.Ans G c) = ⟨c, a⟩ →
        ¬ l.Started i n x' b' rid' := fun e st => by
      cases e
      obtain ⟨_, -, -, -, w⟩ := h.run _ _ _ _ _ st
      generalize e : (some (_, n) : Both.Ans G (.inl (.start i _ _))) = o at m
      cases m with
      | start _ _ _ y _ _ _ f =>
        obtain rfl : n = s.count i := (Prod.mk.inj (Option.some.inj e)).2
        rcases h.used i _ (fun z => by rw [z] at w; exact w) with z | z
        · exact lt_irrefl _ z
        · simp [f.2.1] at z
      | _ => cases e
    rcases List.mem_cons.1 d with d | d <;> rcases List.mem_cons.1 d' with d' | d'
    · cases d.trans d'.symm; rfl
    · exact absurd d' (new d)
    · exact absurd d (new d')
    · exact k.one _ _ _ _ _ _ _ _ d d'
  · cases m with
    | go j o rid B h1 h2 =>
      rcases put_cases s.went j o (some (B.req.prog, rid)) i n with ⟨rfl, rfl, c⟩ | ⟨-, c⟩
      · obtain rfl := Option.some.inj (c.symm.trans e)
        obtain ⟨x, b, s4⟩ := h.back _ _ _ (.inl h1)
        exact ⟨x, b, B, s4, h2, rfl⟩
      · exact k.went _ _ _ (c.symm.trans e)
    | _ => exact k.went _ _ _ e
  · rcases List.mem_cons.1 d with d | d
    · cases d
      generalize e : (some r : Both.Ans G (.inl (.peek i n late))) = o at m
      cases m
      obtain ⟨y, e1, e2⟩ := Option.bind_eq_some_iff.1 e.symm
      refine ⟨y, e1, ?_⟩
      cases late with
      | false => exact ⟨nofun, (Option.some.inj e2).symm⟩
      | true =>
        simp only [if_true] at e2
        split_ifs at e2 with z
        obtain ⟨B, z1, z2⟩ := z
        exact ⟨fun _ => ⟨_, B, z1, rfl, z2⟩, (Option.some.inj e2).symm⟩
    · obtain ⟨y, e1, e2, e3⟩ := k.peek i n late r d
      obtain ⟨-, -, B, -, b, -⟩ := k.went _ _ _ e1
      exact ⟨y, keep _ _ _ e1, fun z => (e2 z).imp fun _ => later.closed, by rwa [later.streams (h.each _ _ b).known]⟩

/-- An entry that is no start that is taken and no call that names streams may be dropped. -/
theorem Reads.drop {e : (c : G.Both) × Both.Ans G c} (k : Reads X (e :: l) s) (ns : ∀ i x a r, e ≠ ⟨.inl (.start i x a), some r⟩)
    (nf : ∀ w, e ≠ ⟨.inr (.fix w), ()⟩) : Reads X l s := by
  refine ⟨k.fixed.trans ?_, fun _ _ _ _ _ _ _ _ d d' => k.one _ _ _ _ _ _ _ _ (List.mem_cons_of_mem _ d) (List.mem_cons_of_mem _ d'),
    fun i n y d => ?_, fun i n late r d => k.peek i n late r (List.mem_cons_of_mem _ d)⟩
  · obtain ⟨c | c, a⟩ := e
    · rfl
    · cases c <;> first | rfl | exact absurd rfl (nf _)
  · obtain ⟨x, a, B, s1, s2⟩ := k.went i n y d
    exact ⟨x, a, B, (List.mem_cons.1 s1).resolve_left fun z => ns _ _ _ _ z.symm, s2⟩

/-- Each log that occurs has a state with both invariants. -/
theorem occurs_reads (h : l.Occurs X M) : ∃ s, Inv X l s ∧ Reads X l s := by
  obtain ⟨α, A, h⟩ := h
  obtain ⟨s₀, h0, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨t, rfl⟩ := mem_start h0
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  refine ⟨y.2.1, (lawWith_serve_inv (g := host X M)
    (Inv := fun (l : G.Log) (u : G.Func × Tb G) => (Inv X l u.1 ∧ Reads X l u.1) ∧ Stood u.1)
    (fun c l u hu r hr => ?_) A ⟨⟨inv_first t, reads_first t⟩, fun _ _ _ _ e => by cases e⟩ y hy).1⟩
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_call] at hw
  have m := (step c u w hw).1
  exact ⟨⟨hu.1.1.move hu.2 m, hu.1.2.move hu.1.1 m⟩, hu.2.move m⟩

end SeedEngine.Proof.Promise
