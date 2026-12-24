import ExactSeeds.SlotBatch.Proof.Joined.EngineJudge
/-! # Calls of the preparation that reach the ideal game -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Backs
open Classical Finset Function Setup
open Common hiding law
open SlotRuns (Engine)
open SeedEngine.Setting (Hash)
open ExactSeeds.Proof.Reduce (Draws)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap k₀ : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {k : Clerk J h a.2}
  {ends : (J a.2).Table → ℕ → (J a.2).E.Dg → (J a.2).E.Str → (J a.2).Offer (h a.2) → Prop} {x₀ : Ideal J h} {T : Tape G}
  {d d' : (J a.2).Desk (h a.2)} {u : Ideal J h × Tape G × Unit} {want : Option (J a.2).E.Dg}

theorem Core.start {x} (c : Core C cap k ends d d' x) {rid B} (hB : d.state.1.records rid = some B) :
    ∃ B₀, k.inner.desk.state.1.records rid = some B₀ ∧ B₀.x = B.x ∧ B₀.req = B.req := by
  have := c.fixed rid
  rw [hB] at this
  obtain ⟨B₀, e, p⟩ := Option.map_eq_some_iff.1 this
  exact ⟨B₀, e, Prod.mk.inj p⟩

theorem twin_offer (m : Mid C cap k ends x₀ T d d' u) {y : (J a.2).Offer (h a.2)} {B} (hB : d.state.1.records y.rid = some B) :
    Twin (below J h H E C cap a s hid) (fun g g' u => g = g' ∧ Mid C cap k ends x₀ T { d with offers := update d.offers g (some y) }
      { d' with offers := update d'.offers g (some y) } u) ((truth _ _).offer y) ((k.back (.plain H E)).offer y) u := by
  obtain ⟨x, T', ⟨⟩⟩ := u
  obtain ⟨c, st, rfl⟩ := m
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (c.record _ B hB).1
  obtain ⟨B₀, h₀, e1, e2⟩ := c.start hB
  refine .of_laws (Draws.sample _) (l' := (unif (J a.2).E.Dg).map fun g =>
    (g, (x.1.offer ((J a.2).digest g) (offerOf k.names t B y), x.2), T', ())) ?_ ?_
  · simp only [Clerk.back, h₀, ht, Option.elim_some, Option.getD_some, e1, e2]
    rw [lawWith_seq, below_offer _ fun z => by simp [c.known.1.1 z] at ht, ← unif_map_equiv (J a.2).digest, PMF.map_comp,
      PMF.bind_map, PMF.map]
    congr 1
    funext g
    simp only [comp, lawWith_pure, Equiv.symm_apply_apply, offerOf]
  · have := Coupled.map (f := id) (g := fun g => (g, (x.1.offer ((J a.2).digest g) (offerOf k.names t B y), x.2), T', ()))
      (Rel := fun g r => g = r.1 ∧ Mid C cap k ends x₀ T' { d with offers := update d.offers g (some y) }
        { d' with offers := update d'.offers g (some y) } r.2)
      ((Coupled.refl (unif (J a.2).E.Dg)).mono (fun g g' e => e ▸ ⟨rfl, c.offer hB ht g, ⟨st.mem, st.state⟩, rfl⟩) le_rfl le_rfl)
    rwa [PMF.map_id] at this

theorem Mid.table (m : Mid C cap k ends x₀ T d d' u) (tb : (J a.2).Table) :
    Mid C cap k ends x₀ T { d with table := tb } { d' with table := tb } u :=
  ⟨m.1.near (Kept.of_eq rfl) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl m.1.same.2.2.2, m.2⟩
theorem agrees_hash {z} : Agrees C cap k ends x₀ T (below J h H E C cap a s hid) (k.back (.plain H E)) want (.inr (.hash z)) := by
  rintro ⟨st, tb, ofs, we⟩ ⟨st', tb', ofs', we'⟩ u m
  obtain ⟨rfl, rfl, -⟩ : tb' = tb ∧ ofs' = ofs ∧ _ := m.1.same
  have e {Q : Type} {R : Q → Type} (back : (J a.2).Back (h a.2) Q R) (d : (J a.2).Desk (h a.2)) : base back ends want (.inr (.hash z)) d =
      (fun y => (y.1, { d with table := y.2.1, offers := y.2.2 })) <$> answers back ends z (d.table, d.offers) := by
    show atop back ends d ((·, d.state) <$> call z) = _
    simp only [atop, serve_map, serve_call, Functor.map_map]
  rw [e, e]
  refine .map ?_
  simp only [answers]
  split
  · exact .pure ⟨rfl, m⟩
  refine .map ?_
  have plain (z : (J a.2).E.Hash) : Twin (below J h H E C cap a s hid)
      (fun y y' u => y.1 = y'.1 ∧ Mid C cap k ends x₀ T ⟨st, update tb' z (some y.1), y.2, we⟩
        ⟨st', update tb' z (some y'.1), y'.2, we'⟩ u)
      ((·, ofs') <$> sample (Hash.law _ z)) ((·, ofs') <$> sample (Hash.law _ z)) u := .map (.sample _ fun _ => ⟨rfl, m.table _⟩)
  cases z with
  | chain r g e =>
    simp only [fresh]
    split_ifs with q
    · obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 (m.1.ends _ _ _ _ _ q.choose_spec)
      refine (twin_offer m hB).bind ?_
      rintro g' _ u ⟨rfl, m⟩
      refine Twin.bind (.sample _ (Rel := fun c c' u' => c = c' ∧ u' = u) fun _ => ⟨rfl, rfl⟩) ?_
      rintro c _ _ ⟨rfl, rfl⟩
      exact .pure ⟨rfl, m.table _⟩
    · exact plain _
  | _ => exact plain _

theorem twin_go (F : (J a.2).Fits a.2 C k₀) (m : Mid C cap k ends x₀ T d d' u) {y : (J a.2).Offer (h a.2)} {B B' g}
    (hB : d.state.1.records y.rid = some B) (j : B.Joined) (hv : d.state.2 y.rid = none) (hg : d.offers g = some y)
    (hn : ∀ g k, 0 ≤ y.named g k ∧ y.named g k ≤ (J a.2).E.f * 1023) (gives) :
    Twin (below J h H E C cap a s hid) (fun held held' u => Mid C cap k ends x₀ T
      ⟨(d.state.1, update d.state.2 y.rid (some (held, gives))), d.table, d.offers, update d.went y.rid (some g)⟩
      ⟨(d'.state.1, update d'.state.2 y.rid (some (held', gives))), d'.table, d'.offers, update d'.went y.rid (some g)⟩ u)
      ((truth _ _).go g y B) ((k.back (.plain H E)).go g y B') u := by
  obtain ⟨x, T', ⟨⟩⟩ := u
  obtain ⟨c, st, rfl⟩ := m
  obtain ⟨U, hU, -⟩ := c.batch hB
  obtain ⟨o, r⟩ := c.ready F hB hU
  have ho := c.offers g
  rw [hg] at ho
  obtain ⟨t, -, B₁, hB₁, ho, -⟩ := ho
  rw [Option.mem_def, hB] at hB₁; cases hB₁
  obtain ⟨g1, g2, g3, g4⟩ := c.may_go hB j hv hU
  refine .of_laws (draws_go _ _ _ _ _ _ _ _ 0) (l' := (goLaw (rule J h) Γ.σ a.2 (k.names.idxOf B.x) U.req ⟨a.2, y.z, o.r⟩ y.named
    x.2.values).map fun v => (Held.empty _, gone x ((J a.2).digest g) (k.names.idxOf B.x) U v, T', ())) ?_ ?_
  · simp only [Clerk.back]
    rw [lawWith_map, below_go ho hU ⟨g1, g2, g3, g4, F.sets.1 ▸ hn⟩, PMF.map_comp]
    simp only [offerOf, r.req]
    rfl
  · rw [← PMF.map_id (goLaw _ _ _ 0 _ _ _ _), F.slots, r.req]
    refine Coupled.map ((r.coupled F.matrix Γ.σ y.z).mono (fun held v p => ⟨c.go F hB j hv hU g gives p.1 p.2, ⟨st.mem, ?_⟩, rfl⟩)
      le_rfl le_rfl)
    exact ⟨st.state.1, st.state.2.1, st.state.2.2.1, 
      (map_set_same (l := x.2.batches) (y := { U with going := true }) (fun T => (T.req, T.passed)) hU rfl).trans st.state.2.2.2⟩
theorem agrees_draw (F : (J a.2).Fits a.2 C k₀) {rid z named gives} :
    Agrees C cap k ends x₀ T (below J h H E C cap a s hid) (k.back (.plain H E)) want (.inr (.draw rid z named gives)) := by
  rintro ⟨⟨f, v⟩, tb, ofs, we⟩ ⟨⟨f', v'⟩, tb', ofs', we'⟩ u m
  obtain ⟨rfl, rfl, rfl, e⟩ : tb' = tb ∧ ofs' = ofs ∧ we' = we ∧ hollow f' = hollow f := m.1.same
  have hv : v' rid = none ↔ v rid = none := by
    have : (v' rid).map (·.2) = (v rid).map (·.2) := (m.1.held rid).1
    rw [← Option.map_eq_none_iff (f := (·.2)), this, Option.map_eq_none_iff]
  simp only [base]
  rcases hollow_cases e rid with ⟨p, q⟩ | ⟨B, car, p, q, -⟩ <;> rw [p, q] <;> dsimp only
  · exact .pure ⟨trivial, m⟩
  have : SeedEngine.Setting.Record.Joined { B with car := car } ↔ B.Joined := .rfl
  simp only [this, hv]
  split_ifs with ok
  · refine Twin.bind (Rel := fun g g' u => g = g' ∧ Mid C cap k ends x₀ T ⟨(f, v), tb', update ofs' g (some ⟨rid, z, named⟩), we'⟩
      ⟨(f', v'), tb', update ofs' g (some ⟨rid, z, named⟩), we'⟩ u) ?_ ?_
    · cases hw : want.filter (ofs' · = some ⟨rid, z, named⟩) with
      | none => exact twin_offer (y := ⟨rid, z, named⟩) m p
      | some g =>
        have : ofs' g = some ⟨rid, z, named⟩ := by simpa using (Option.filter_eq_some_iff.1 hw).2
        exact .pure ⟨rfl, by rwa [← this, update_eq_self]⟩
    · rintro g _ u ⟨rfl, m⟩
      exact (twin_go (y := ⟨rid, z, named⟩) F m p ok.1 ok.2.1 (update_self g _ ofs') ok.2.2 gives).bind
        fun _ _ _ m => .pure ⟨trivial, m⟩
  · exact .pure ⟨trivial, m⟩
theorem agrees_spoil {rid} :
    Agrees C cap k ends x₀ T (below J h H E C cap a s hid) (k.back (.plain H E)) want (.inr (.spoil rid)) := by
  rintro ⟨⟨f, v⟩, tb, ofs, we⟩ ⟨⟨f', v'⟩, tb', ofs', we'⟩ ⟨x, T', ⟨⟩⟩ m
  obtain ⟨rfl, rfl, rfl, e⟩ : tb' = tb ∧ ofs' = ofs ∧ we' = we ∧ hollow f' = hollow f := m.1.same
  have hv : (v' rid).map (·.2) = (v rid).map (·.2) := (m.1.held rid).1
  simp only [base]
  rcases hollow_cases e rid with ⟨p, q⟩ | ⟨B, car, p, q, hc⟩ <;> rw [p, q]
  · simp only [Prep.preparing, p, q]; exact .pure ⟨rfl, m⟩
  rcases hw : v rid with _ | ⟨held, gives⟩ <;> rcases hw' : v' rid with _ | ⟨held', gives'⟩ <;> rw [hw, hw'] at hv <;> cases hv
  · simp only [Prep.preparing, p, q, hw, hw']; exact .pure ⟨rfl, m⟩
  dsimp only
  split_ifs with ok
  · obtain ⟨c, st, rfl⟩ := m
    obtain ⟨⟨r, g1, g2, g3⟩, hU, -⟩ := c.batch p
    obtain ⟨-, -, -, s4⟩ := c.stage _ _ hU
    obtain ⟨t1, t2, t3, -⟩ := s4 rid B p rfl
    obtain rfl : g1 = true := t1.2 (by simp [hw])
    obtain rfl : g2 = false := by simpa [ok.2] using t2
    obtain rfl : g3 = false := by simpa [ok.1] using t3
    obtain ⟨B₀, h₀, e1, -⟩ := c.start p
    obtain ⟨-, mm, ζ, ω, m1, m2, m3⟩ := c.values rid B _ held gives p hU hw
    refine Twin.bind (Rel := fun y y' u => y = (held, B.car) ∧ y' = ({ held' with spoils := fun _ => held.spoils 0 }, B.car) ∧
      u = (spoilt x (k.names.idxOf B.x) r, T', ())) ?_ ?_
    · refine .of_laws (Draws.pure _) (l' := .pure (({ held' with spoils := fun _ => held.spoils 0 }, B.car),
        spoilt x (k.names.idxOf B.x) r, T', ())) ?_ (.pure ⟨rfl, rfl, rfl⟩)
      simp only [Clerk.back, h₀, Option.elim_some, e1]
      rw [lawWith_seq, below_spoil hU, PMF.pure_bind, m1, m2, m3]
      simp only [update_self, Option.map_some, lawWith_pure]
      rfl
    · rintro _ _ _ ⟨rfl, rfl, rfl⟩
      simp only [Prep.preparing, SeedEngine.Setting.Func.note, update_self, update_idem, if_pos ok.1]
      refine .pure ⟨rfl, c.spoil (held' := { held' with spoils := fun _ => held.spoils 0 }) p hU hw rfl
        ⟨rfl, by rw [← hw, update_eq_self], rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ?_, ⟨st.mem, st.state.1, st.state.2.1, st.state.2.2.1,
          (map_set_same (l := x.2.batches) (y := ⟨r, true, true, false⟩) (fun T => (T.req, T.passed)) hU rfl).trans st.state.2.2.2⟩, rfl⟩
      exact (hollow_note f' rid _).trans (Eq.trans (by rw [e]) (hollow_note f rid _).symm)
  · simp only [Prep.preparing, p, q, hw, hw']
    by_cases z : B.first = none
    · have sp : B.spoiled := by_contra fun n => ok ⟨z, n⟩
      obtain rfl := hc sp
      have hs : held'.spoils 0 = held.spoils 0 := by simpa [hw, hw'] using (m.1.held rid).2 B p sp
      simp only [if_pos z, hs]
      exact .pure ⟨rfl, m.func (.of_note p rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp [sp], id⟩ fun _ _ _ => ⟨.rfl, id⟩)
        ((hollow_note f' rid _).trans (Eq.trans (by rw [e]) (hollow_note f rid _).symm))⟩
    · simp only [if_neg z]; exact .pure ⟨rfl, m⟩
end ExactSeeds.SlotBatch.Joined.Proof.Backs
