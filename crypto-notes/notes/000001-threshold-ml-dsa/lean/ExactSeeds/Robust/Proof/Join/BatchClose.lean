import ExactSeeds.Robust.Proof.Join.BatchEnds
/-! # The end of a batch in both games -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Batching
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Shares (Rg Wire)
open Engine (front parties memory)
open LowerBounds.Exact (law)
open SlotBatch.Joined.Proof.Ending (coupled_support coupled_then coupled_left coupled_map_left under_keeps_left under_keeps_right kept'
  law_leaves pure_inj forall₂_get forall₂_set get_set map_set_same)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams}

theorem ends_both (rr : RulesRenamed) (ms : MarksStay) (f : (J a.2).Fits a.2) (f' : G.Fits) {st : (J a.2).State} {kn sd} {T : Tapes (J a.2)}
    {T' : Tape G} {w w' : (J a.2).Inner' (h a.2) × Flags (J a.2)} {k k' : Clerk J h a.2} {x x' : Ideal J h}
    (r : Rel H s (⟨st, kn, sd⟩, T, w) (k, x, T', ())) {i : G.H} {n : ℕ} {B B' : (J a.2).Book}
    (eB : (st.party i).books[n]? = some B) (eB' : (k.books i)[n]? = some B') (hj : (st.party i).mind.joined n = some true)
    (tidy : Tidy w'.1 w'.2) (m : Moved (some ((J a.2).holder i, B.run)) w.1.desk w'.1.desk) (desks : Desks w'.1 k' x')
    (still : Still x x') (hk : k' = { k with inner := k'.inner }) (hc : w'.1.desk.state.1.count = w.1.desk.state.1.count)
    {out out' : Option (J a.2).E.Result} (ho : out'.map hollowOut = out.map hollowOut)
    (hp : ∀ o, out = some o ↔ w'.1.desk.state.1.stand ((J a.2).holder i) B.run = .passed o) :
    ∃ st₁ k₁ x₁, ends H a s st i n B out = pure st₁ ∧
      lawWith (below J h H E cap a s hid) (k'.ends (.plain H E) i n B' out') (x', T', ()) = .pure (k₁, x₁, T', ()) ∧
      ((∀ j, Usable (st₁.party j)) → Rel H s (⟨st₁, kn, sd⟩, T, w') (k₁, x₁, T', ())) := by
  obtain ⟨mem, ss, tl⟩ := x'
  have hb : Beside w.1.desk k x i (st.party i) := r.party i
  have us := hb.usable
  have k1 : k'.names = k.names := by rw [hk]
  have k2 : k'.books = k.books := by rw [hk]
  have hn : k'.number i = k.number i := number_congr (by rw [k2]) k1
  obtain ⟨_, e'', b1, b2, b3, b4, -, b5⟩ := forall₂_get hb.books eB
  rw [eB'] at e''; cases e''
  obtain ⟨hi, ⟨R₀, eR₀, c2, -⟩, ⟨T₀, eT₀, -⟩, c5, -⟩ := hb.record n B eB
  obtain ⟨R, eR, r1, -⟩ := m.fore eR₀
  obtain ⟨U, eU, -⟩ := (still_reqs still).fore eT₀
  have idx : k'.names.idxOf R.x = k.number i n := by simp only [Clerk.number, eB', Option.elim, k1, r1, c2, b1]
  have len : ((st.party i).books.map (·.req)).length = (st.party i).books.length := List.length_map _
  have hlt : n < ((st.party i).books.map (·.req)).length := len ▸ (List.getElem?_eq_some_iff.1 eB).1
  have eq : ((st.party i).books.map (·.req))[n]? = some B.req := by simp [eB]
  have holds : Stands (k.number i) ((st.party i).books.map (·.req)) ss := stands hb (still_reqs still)
  have minds : Minds (k.number i) ((st.party i).books.map (·.req)).length (st.party i).mind (ss.party i) := by
    rw [len, show ss.party i = x.2.1.party i from congrFun still.state.1 i]; exact hb.minds
  have some' : out'.isSome = out.isSome := by simpa using congrArg Option.isSome ho
  have passed (o) (e : out = some o) : ∃ y, R.first = some (o.digest, y) ∧ U.going = true ∧ U.spoiled = false := by
    have := m.runs _ _ _ c5
    rw [RunsOn, (hp o).1 e] at this
    obtain ⟨R', held, y, eR', hv, hf, -⟩ := this
    rw [eR] at eR'; cases eR'
    obtain ⟨a1, a2, -⟩ := (desks.stage _ U eU).2.2.2 _ R eR idx
    refine ⟨y, hf, a1.2 (by rw [hv]; simp), Bool.eq_false_iff.2 fun z => ?_⟩
    rw [((tidy.first _ R eR).1 (a2.1 z)).2] at hf; cases hf
  have pass : decide (∃ o ∈ out', k'.inner.desk.went B'.rid = some o.digest) = out.isSome := by
    cases out with
    | none =>
      obtain rfl : out' = none := Option.map_eq_none_iff.1 ho
      simp
    | some o =>
      obtain ⟨o', rfl, z⟩ := Option.map_eq_some_iff.1 ho
      obtain ⟨y, hf, -⟩ := passed o rfl
      have := ((tidy.first _ R eR).2 _ y hf).1
      simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Option.isSome_some, decide_eq_true_eq]
      rw [desks.same.2.2.2.2.2.1, b3, this]
      exact congrArg (some ·.digest) z.symm
  obtain ⟨o₁, p₁, o₁', s₁, e₁, e₁', alt, m₁, -, q1, q2, q3, -⟩ := rr Γ G (J a.2) (rule J h) H cap a s (Empty ⊕ G.Hash)
    (Two (fun _ => Unit) Engine.Hash.Ans) (k.number i) _ i (.verdict i n out.isSome) _ ss f'.profile ⟨rfl, hlt⟩ minds holds
    fun b z V eV => by
      simp only [Robust.Ask.verdict.injEq, true_and] at z
      obtain ⟨rfl, z⟩ := z
      obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 z
      rw [Option.mem_def, eU] at eV; cases eV
      exact (passed o e).choose_spec.2
  rw [rules_verdict _ hi eq hj] at e₁
  cases pure_inj e₁
  obtain rfl : o₁' = .done := alt.elim (·.2) fun z => by cases z.1
  obtain ⟨d1, d2, d3⟩ := memory_verdict e₁'
  obtain ⟨V, eV, d3⟩ := d3 rfl
  rw [Option.mem_def, eV] at eU; cases eU
  let pts : G.H → G.Wires := fun l => (J a.2).spread fun s x =>
    (((k'.inner.desk.state.1.records B'.rid).bind (·.first)).elim 0 (·.2) : (J a.2).E.Outs) s x ((J a.2).holder l)
  let mem₁ : G.Mem (rule J h) := if out.isSome ∧ ¬ mem.passed (k.number i n) then
    { mem.name (some (k.number i n)) pts with passed := update mem.passed (k.number i n) True } else mem
  obtain ⟨p₂, o₂, s₂, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := clears_both (E := E) (hid := hid) (cap := cap) (H := H)
    (a := a) (s := s) rr f'.profile hlt mem₁ tl T'
    (out.elim [] fun o => unused i n B.req ((J a.2).gives B.x o.shown))
    (by cases out; exacts [fun _ z => (nomatch z), clears_unused i n _ _]) _ s₁ .refused m₁
    (fun b q e => by
      obtain ⟨⟨V', eV', z⟩, y⟩ := holds b q e
      refine ⟨?_, y⟩
      have : (s₁.batches[k.number i b]?).map (·.req) = some V'.req := by
        rw [← List.getElem?_map, d3, map_set_same _ eV (y := { U with passed := U.passed || out.isSome }) rfl, List.getElem?_map, eV']
        rfl
      obtain ⟨V'', e'', z'⟩ := Option.map_eq_some_iff.1 this
      exact ⟨V'', e'', z'.trans z⟩)
  have lists : (out'.elim [] fun o => unused i (k.number i n) B'.req ((J a.2).gives B'.x o.shown)) =
      (out.elim [] fun o => unused (ρ := noRule) i n B.req ((J a.2).gives B.x o.shown)).map (onAsk (ρ' := rule J h) (k.number i)) := by
    cases out with
    | none =>
      obtain rfl : out' = none := Option.map_eq_none_iff.1 ho
      simp
    | some o =>
      obtain ⟨o', rfl, z⟩ := Option.map_eq_some_iff.1 ho
      have : o'.shown = o.shown := congrArg (·.shown) z
      simp only [Option.elim, b5, b1, this, unused_on (ρ := noRule)]
  have mk {β : Type} (f : G.Mem (rule J h) → β) (z : f { mem.name (some (k.number i n)) pts with
      passed := update mem.passed (k.number i n) True } = f mem) : f mem₁ = f mem := by
    simp only [mem₁]; split_ifs; exacts [z, rfl]
  have mp (b : ℕ) : mem₁.passed b ↔ mem.passed b ∨ (b = k.number i n ∧ out.isSome = true) := by
    simp only [mem₁]
    split_ifs with z
    · by_cases y : b = k.number i n
      · subst y; simp [z.1]
      · simp [update_of_ne y, y]
    · exact ⟨.inl, fun y => y.elim id fun y => y.1 ▸ by_contra fun c => z ⟨y.2, c⟩⟩
  have reqs : SameReqs x (mem₁, s₂, tl) := fun b => by
    refine Eq.trans ?_ (still_reqs still b)
    dsimp only
    rw [← List.getElem?_map, f9, d3, map_set_same _ eV (y := { U with passed := U.passed || out.isSome }) rfl, List.getElem?_map]
  refine ⟨st.put i { st.party i with
      mind := p₂, books := (st.party i).books.set n { B with out := out } }, { k' with
      books := update k'.books i ((k'.books i).set n { B' with out := out' })
      waits := update k'.waits i (update (k'.waits i) n false) }, (mem₁, s₂, tl), ?_, ?_, fun us₁ => ?_⟩
  · unfold ends
    simp only [List.foldlM_cons]
    rw [rules_verdict _ hi eq hj, map_pure, pure_bind, f1, pure_bind]
  · unfold Clerk.ends
    simp only [hn, pass, some']
    rw [lawWith_seq, below_verdict _ e₁', PMF.pure_bind, lawWith_seq, lists]
    erw [f2]
    rw [PMF.pure_bind, lawWith_pure]
  · obtain ⟨g1, g2⟩ := marks_keep ms f f' r (grows_book (q := p₂) eB (us.waiting _ _ eB hj) f4 B.said out)
    have mr : (∀ j au, mem₁.tasks au j = x.1.tasks au j) ∧ mem₁.ended = x.1.ended :=
      ⟨fun j au => by rw [(mk (·.tasks) rfl).trans still.mem.2.2.2.1], (mk (·.ended) rfl).trans still.mem.2.2.2.2⟩
    have both {P : G.H → Notes (G := G) → Prop} (z : ∀ j, P j (st.party j).notes) (j) : P j ((st.put i { st.party i with
        mind := p₂, books := (st.party i).books.set n { B with out := out } }).party j).notes := by
      by_cases c : j = i
      · subst c; simp only [Setup.State.put, update_self]; exact z j
      · simp only [Setup.State.put, update_of_ne c]; exact z j
    refine ⟨by rw [hk]; exact r.tape, tidy, desks_verdict desks rfl rfl rfl (mk (·.reqs) rfl) (mk (·.known) rfl) (mk (·.offers) rfl)
      (mk (·.digest) rfl) (mk (·.shown) rfl) mp (f7.trans q2) (f8.trans q3) eV (f9.trans d3) fun z => ?_, by rw [hk]; exact r.known,
      by rw [hk]; exact r.said, ⟨still.state.2.2.2.1.trans r.tally.1, by rw [hk]; exact r.tally.2⟩, fun j => ?_,
      fun l c y hy => ?_, fun rid R' g y e hf => ?_, fun j => ?_, fun j au => ⟨both (P := fun _ t => ∀ o ∈ t.tasks au, ∀ y ∈ o, Walked H a s y)
        (fun l => (r.walked l au).1) j, ?_⟩, fun z hz => g1 z (r.signed z ?_), fun z hz => g2 _ _ (r.given z ?_),
      fun j => ⟨both (P := fun _ t => ∀ z ∈ t.ended, Ending H a s z) (fun l => (r.shut l).1) j, ?_⟩⟩
    · obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 z
      obtain ⟨y, hf, hg, -⟩ := passed o e
      refine ⟨hg, fun rid R' e' q => ?_⟩
      obtain rfl := same_name tidy eR e' (q.trans idx.symm) (desks.names.2.2.2 _ _ e')
      rw [eR] at e'; cases e'
      rw [hf]; simp
    · by_cases z : j = i
      · subst z
        have := us₁ j
        simp only [Setup.State.put, update_self] at this ⊢
        exact beside_book (said := B.said) hb eB eB' hj m ho (fun o => (hp o).1) (by simp only [update_self, k2, ← b4]) k1 (by rw [hk])
          (len ▸ f3) ⟨mr.1 j, congrFun mr.2 j⟩ reqs ⟨by rw [hk], hc⟩ (.inl ⟨by simp only [update_self]; rw [hk], f5⟩) this
      · simp only [Setup.State.put, update_of_ne z]
        refine beside_move (r.party j) m _ (by simp only [update_of_ne z, k2]) k1 ⟨by simp only [update_of_ne z]; rw [hk], by rw [hk]⟩
          (((f6 j z).trans (q1 j z)).trans (congrFun still.state.1 j)) ⟨mr.1 j, congrFun mr.2 j⟩ reqs
          ⟨by rw [hk]; exact (r.party j).salts.1, by rw [hc]; exact (r.party j).salts.2⟩ fun b o y => ?_
        rwa [m.others _ _ fun c => z ?_] at y
        simp only [Option.some.injEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at c
        exact c.1.symm
    · refine (mk (·.named l c y) ?_).trans ((congrFun (congrFun (congrFun still.mem.1 l) c) y).trans (r.key l c y hy))
      simp [Engine.Mem.name, hy]
    · obtain ⟨R₁, e₀, z1, -⟩ := m.back e
      dsimp only
      rcases m.first rid R₁ R' e₀ e with z | ⟨z, j, b, ρ, o, y1, y2, y3⟩
      · obtain ⟨a1, a2⟩ := r.named rid R₁ g y e₀ (z ▸ hf)
        dsimp only at a1 a2
        rw [← still.mem.2.2.1] at a1
        rw [k1, z1]
        refine ⟨(mp _).2 (.inl a1), fun l c v hv => Eq.trans ?_ ((congrFun (congrFun (congrFun still.mem.1 l) c) v).trans (a2 l c v hv))⟩
        simp only [mem₁]
        split_ifs with y
        · have : k.names.idxOf R₁.x ≠ k.number i n := fun q => y.2 (q ▸ a1)
          simp [Engine.Mem.name, hv, this]
        · rfl
      · cases y1
        rw [RunsOn, y2] at c5
        dsimp only at c5
        subst c5
        rw [eR] at e; cases e
        rw [Option.mem_def, e₀] at eR₀; cases eR₀
        have e := (hp o).2 y3
        have np : ¬ mem.passed (k.number i n) := by
          rw [show mem.passed = x.1.passed from still.mem.2.2.1]
          intro c
          obtain ⟨a1, -, -, a4⟩ := r.desks.stage _ T₀ eT₀
          exact (a4 _ R₀ e₀ (by rw [← idx, k1, r1])).2.2.1 (a1.1 c) z
        rw [idx]
        refine ⟨(mp _).2 (.inr ⟨rfl, by rw [e]; rfl⟩), fun l c v hv => ?_⟩
        have hy : (k'.inner.desk.state.1.records B'.rid).bind (·.first) = some (g, y) := by
          rw [hollow_first desks.same.2.2.2.2.2.2, b3, eR]; exact hf
        simp only [mem₁, e, Option.isSome_some, np, not_false_eq_true, and_self, if_true, Engine.Mem.name, hv, pts, hy, Option.elim]
    · by_cases z : j = i
      · subst z; simp only [Setup.State.put, update_self, Closed]; rw [f4]; exact r.closed j
      · simp only [Setup.State.put, update_of_ne z]; exact r.closed j
    · dsimp only; rw [mr.1]; exact (r.walked j au).2
    · exact still.state.2.1 ▸ d1 ▸ f10 ▸ hz
    · exact still.state.2.2.1 ▸ d2 ▸ f11 ▸ hz
    · dsimp only; rw [mr.2]; exact (r.shut j).2
end ExactSeeds.Robust.Join.Proof.Batching
