import ExactSeeds.Robust.Proof.Join.BatchDesks
/-! # The end of a batch at a party, and a reply that it notes -/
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

theorem same_name {J : Setup Γ G} {h : J.D.Sound} {w : J.Inner' h} {φ : Flags J} (t : Tidy w φ) {names : List J.E.Name} {rid rid' R R'}
    (e : w.desk.state.1.records rid = some R) (e' : w.desk.state.1.records rid' = some R')
    (q : names.idxOf R'.x = names.idxOf R.x) (m' : R'.x ∈ names) : rid' = rid := by
  have : R'.x = R.x := (List.idxOf_inj m').1 q
  have z := (t.named rid' R' e').1
  rw [this, (t.named rid R e).1] at z
  exact (Option.some.inj z).symm

theorem number_set {A : Mat} {k k' : Clerk J h A} {i : G.H} {n : ℕ} {B B' : (J A).Book} (e : (k.books i)[n]? = some B)
    (h1 : k'.books i = (k.books i).set n B') (hx : B'.x = B.x) (h2 : k'.names = k.names) : k'.number i = k.number i := by
  funext b
  have := congrArg (·[b]?) (map_set_same (·.x) e hx)
  simp only [List.getElem?_map] at this
  simp only [Clerk.number, h1, h2]
  revert this
  cases ((k.books i).set n B')[b]? <;> cases (k.books i)[b]? <;> simp +contextual

/-- The party changes its book on batch `n`. It either ends this batch with the result `out`, or keeps the result and its waits. -/
theorem beside_book {d d' : (J a.2).Desk (h a.2)} {k k' : Clerk J h a.2} {x x' : Ideal J h} {i : G.H}
    {p : (J a.2).Party} {n : ℕ} {B B' : (J a.2).Book} {out out' : Option (J a.2).E.Result} {said} {q : Local Γ}
    (hb : Beside d k x i p) (eB : p.books[n]? = some B) (eB' : (k.books i)[n]? = some B') (hj : p.mind.joined n = some true)
    (m : Moved (some ((J a.2).holder i, B.run)) d d') (ho : out'.map hollowOut = out.map hollowOut)
    (hp : ∀ o, out = some o → d'.state.1.stand ((J a.2).holder i) B.run = .passed o)
    (h1 : k'.books i = (k.books i).set n { B' with said := said, out := out' }) (h2 : k'.names = k.names) (h3 : k'.notes i = k.notes i)
    (h4 : Minds (k.number i) p.books.length q (x'.2.1.party i))
    (h5 : (∀ au, x'.1.tasks au i = x.1.tasks au i) ∧ x'.1.ended i = x.1.ended i) (h6 : SameReqs x x')
    (h7 : k'.salts i = k.salts i ∧ d'.state.1.count = d.state.1.count)
    (h8 : (k'.waits i = update (k.waits i) n false ∧ q.joined = update p.mind.joined n (some false)) ∨
      (k'.waits i = k.waits i ∧ q.joined = p.mind.joined ∧ ∀ o, d'.state.1.stand ((J a.2).holder i) B.run ≠ .passed o))
    (us : Usable { p with mind := q, books := p.books.set n { B with said := said, out := out } }) :
    Beside d' k' x' i { p with mind := q, books := p.books.set n { B with said := said, out := out } } := by
  have hn : k'.number i = k.number i := number_set eB' h1 rfl h2
  obtain ⟨B'', e'', rel⟩ := forall₂_get hb.books eB
  rw [eB'] at e''; cases e''
  have keep {n' : ℕ} {A : (J a.2).Book} (e : p.books[n']? = some A) := hb.record n' A e
  have reqs : (mem (ρ := noRule) (p.books.set n { B with said := said, out := out }) p.notes).reqs = (mem (ρ := noRule) p.books p.notes).reqs :=
    map_set_same Book.req eB (y := { B with said := said, out := out }) rfl
  have digest (b : ℕ) (z : (mem (ρ := noRule) p.books p.notes).digest b ≠ none) :
      (mem (ρ := noRule) (p.books.set n { B with said := said, out := out }) p.notes).digest b = (mem (ρ := noRule) p.books p.notes).digest b := by
    have ne : n ≠ b := by
      rintro rfl
      exact z (by simp only [mem, eB, Option.bind_some, hb.usable.waiting _ _ eB hj, Option.map_none])
    simp only [mem, List.getElem?_set_ne ne]
  refine ⟨⟨h7.1.trans hb.salts.1, by rw [h7.2]; exact hb.salts.2⟩, fun b => ?_, ?_, h3.trans hb.notes, fun b A e => ?_, fun rid R e hq => ?_,
    by rw [hn]; simpa only [List.length_set] using h4, fun au => ?_, ?_, us⟩
  · dsimp only
    rcases h8 with ⟨z1, z2⟩ | ⟨z1, z2, -⟩ <;> rw [z1, z2]
    · by_cases z : b = n
      · subst z; simp
      · rw [update_of_ne z, update_of_ne z]; exact hb.waits b
    · exact hb.waits b
  · rw [h1]
    exact forall₂_set hb.books n ⟨rel.1, rel.2.1, rel.2.2.1, rfl, ho, rel.2.2.2.2.2⟩
  · have lift : ∃ A₀ : (J a.2).Book, p.books[b]? = some A₀ ∧ A.x = A₀.x ∧ A.run = A₀.run ∧ A.rid = A₀.rid ∧ A.req = A₀.req ∧
        ((b = n ∧ A.out = out) ∨ (b ≠ n ∧ A.out = A₀.out)) := by
      rcases get_set eB e with ⟨rfl, rfl⟩ | ⟨z, e⟩
      exacts [⟨B, eB, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩, ⟨A, e, rfl, rfl, rfl, rfl, .inr ⟨z, rfl⟩⟩]
    obtain ⟨A₀, e₀, q1, q2, q3, q4, q5⟩ := lift
    obtain ⟨c1, ⟨R, eR, c2, c3⟩, ⟨T, eT, c4⟩, c5, c6, c7, c8⟩ := keep e₀
    obtain ⟨R', eR', r1, -, r3⟩ := m.fore eR
    obtain ⟨T', eT', r4⟩ := h6.fore eT
    rw [hn, q1, q2, q3, q4]
    refine ⟨c1, ⟨R', eR', r1.trans c2, by rw [r3]; exact c3⟩, ⟨T', eT', r4.trans c4⟩, m.runs _ _ _ c5, fun o ho => ?_,
      fun hw o => ?_, fun b' A' e' z => ?_⟩
    · rcases q5 with ⟨rfl, z⟩ | ⟨-, z⟩
      · rw [eB] at e₀; cases e₀
        have := m.runs _ _ _ c5
        rwa [RunsOn, hp o (z ▸ ho)] at this
      · exact m.passedOn (c6 o (z ▸ ho))
    · dsimp only at hw
      rcases q5 with ⟨rfl, -⟩ | ⟨z, -⟩
      · rw [eB] at e₀; cases e₀
        rcases h8 with ⟨-, z⟩ | ⟨-, -, z⟩
        exacts [by simp [z] at hw, z o]
      · have hw' : p.mind.joined b = some true := by
          rcases h8 with ⟨-, y⟩ | ⟨-, y, -⟩ <;> rw [y] at hw
          exacts [(update_of_ne z ..).symm.trans hw, hw]
        rw [m.others _ _ fun y => z ?_]
        · exact c7 hw' o
        · simp only [Option.some.injEq, Prod.mk.injEq, true_and] at y
          exact ((keep eB).2.2.2.2.2.2 b A₀ e₀ y.symm)
    · rcases get_set eB e' with ⟨rfl, rfl⟩ | ⟨-, e'⟩
      exacts [c8 _ B eB z, c8 _ A' e' z]
  · obtain ⟨R₀, e₀, -, -, z⟩ := m.back e
    obtain ⟨A, hA, y⟩ := hb.joined rid R₀ e₀ (by rw [← z]; exact hq)
    have : rid ∈ (p.books.set n { B with said := said, out := out }).map (·.rid) := by
      rw [map_set_same (·.rid) eB (y := { B with said := said, out := out }) rfl]; exact List.mem_map.2 ⟨A, hA, y⟩
    exact List.mem_map.1 this
  · rw [hn, h5.1]
    exact views_keep (hb.tasks au) reqs digest
  · rw [hn, h5.2]
    exact closes_keep hb.ended reqs digest

/-- A step that changes one book on which the party waits, and no run. -/
theorem grows_book {st : (J a.2).State} {i : G.H} {n : ℕ} {B : (J a.2).Book} (eB : (st.party i).books[n]? = some B) (hB : B.out = none)
    {q : Local Γ} (hq : q.runs = (st.party i).mind.runs) (said out) :
    Grows st (st.put i { st.party i with mind := q, books := (st.party i).books.set n { B with said := said, out := out } }) := by
  refine ⟨fun _ => rfl, fun j b A e => ?_, fun j u hu => ⟨u, ?_, rfl, fun _ => rfl⟩⟩
  · by_cases z : j = i
    · subst z
      simp only [Setup.State.put, update_self]
      by_cases y : n = b
      · subst y
        rw [eB] at e; cases e
        exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 eB).1, rfl, rfl, fun c => (c hB).elim⟩
      · exact ⟨A, (List.getElem?_set_ne y).trans e, rfl, rfl, fun _ => rfl⟩
    · exact ⟨A, by simp only [Setup.State.put, update_of_ne z]; exact e, rfl, rfl, fun _ => rfl⟩
  · by_cases z : j = i
    · subst z; simp only [Setup.State.put, update_self]; rw [hq]; exact hu
    · simp only [Setup.State.put, update_of_ne z]; exact hu

/-- A party notes a reply in its book. -/
theorem rel_said (ms : MarksStay) (f : (J a.2).Fits a.2) (f' : G.Fits) {q : Quiet (J a.2)} {T : Tapes (J a.2)} {T' : Tape G} {w}
    {k : Clerk J h a.2} {x : Ideal J h} (r : Rel H s (q, T, w) (k, x, T', ())) {i : G.H} {n : ℕ} {B B' : (J a.2).Book}
    (eB : (q.st.party i).books[n]? = some B) (eB' : (k.books i)[n]? = some B') (hj : (q.st.party i).mind.joined n = some true) (said) :
    let st := q.st.put i { q.st.party i with books := (q.st.party i).books.set n { B with said := said } }
    (∀ j, Usable (st.party j)) → Rel H s ({ q with st := st }, T, w)
      ({ k with books := update k.books i ((k.books i).set n { B' with said := said }) }, x, T', ()) := by
  intro st us
  have hb : Beside w.1.desk k x i (q.st.party i) := r.party i
  have out := hb.usable.waiting _ _ eB hj
  obtain ⟨g1, g2⟩ := marks_keep ms f f' r (grows_book eB out rfl said B.out)
  have self : st.party i = { q.st.party i with books := (q.st.party i).books.set n { B with said := said } } := update_self ..
  have other {j} (z : j ≠ i) : st.party j = q.st.party j := update_of_ne z ..
  have both {P : G.H → (J a.2).Party → Prop} (z : ∀ j, P j (q.st.party j))
      (y : P i { q.st.party i with books := (q.st.party i).books.set n { B with said := said } }) (j) : P j (st.party j) := by
    by_cases c : j = i
    exacts [c ▸ self ▸ y, other c ▸ z j]
  refine ⟨r.tape, r.tidy, { r.desks with }, r.known, r.said, r.tally, fun j => ?_, r.key, r.named,
    both (P := fun _ p => Closed H a s p) r.closed (r.closed i), fun j au => ⟨?_, (r.walked j au).2⟩, fun z hz => g1 z (r.signed z hz),
    fun z hz => g2 _ _ (r.given z hz), fun j => ⟨?_, (r.shut j).2⟩⟩
  · by_cases z : j = i
    · subst z
      have u := us j
      dsimp only
      rw [self] at u ⊢
      obtain ⟨B'', e'', rel⟩ := forall₂_get hb.books eB
      rw [eB'] at e''; cases e''
      exact beside_book (out := B.out) (out' := B'.out) hb eB eB' hj (.refl _ _) rel.2.2.2.2.1 (fun o e => by rw [out] at e; cases e)
        (update_self ..) rfl rfl hb.minds ⟨fun _ => rfl, rfl⟩ (fun _ => rfl) ⟨rfl, rfl⟩
        (.inr ⟨rfl, rfl, (hb.record n B eB).2.2.2.2.2.1 hj⟩) u
    · dsimp only
      rw [other z]
      exact beside_move (r.party j) (.refl none _) _ (update_of_ne z ..) rfl ⟨rfl, rfl⟩ rfl ⟨fun _ => rfl, rfl⟩ (fun _ => rfl)
        (r.party j).salts fun _ _ => id
  · exact both (P := fun _ p => ∀ o ∈ p.notes.tasks au, ∀ y ∈ o, Walked H a s y) (fun l => (r.walked l au).1) (r.walked i au).1 j
  · exact both (P := fun _ p => ∀ z ∈ p.notes.ended, Ending H a s z) (fun l => (r.shut l).1) (r.shut i).1 j
end ExactSeeds.Robust.Join.Proof.Batching
