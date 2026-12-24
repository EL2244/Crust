import ExactSeeds.SlotBatch.Proof.Joined.BatchDesks
/-! # The end of a batch at a party -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Ending
open Classical Finset Function Common Setup
open SlotRuns (Engine Rg Wire)
open SlotRuns.Engine (front parties memory)
open SeedEngine.Setting (Call)
open LowerBounds.Exact (law)
open Protocol (Local)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams}

theorem same_name {J : Setup Γ G} {h : J.D.Sound} {w : J.Inner h} {φ : Flags J} (t : Tidy w φ) {names : List J.E.Name} {rid rid' R R'}
    (e : w.desk.state.1.records rid = some R) (e' : w.desk.state.1.records rid' = some R')
    (q : names.idxOf R'.x = names.idxOf R.x) (m' : R'.x ∈ names) : rid' = rid := by
  have : R'.x = R.x := (List.idxOf_inj m').1 q
  have z := (t.named rid' R' e').1
  rw [this, (t.named rid R e).1] at z
  exact (Option.some.inj z).symm

/-- The party that ends its batch `n`. -/
theorem beside_ends {t : Vec 6 Fq} {d d' : (J a.2).Desk (h a.2)} {k k' : Clerk J h a.2} {x x' : Ideal J h} {i : G.H}
    {p : (J a.2).Party} {n : ℕ} {B B' : (J a.2).Book} {out out' : Option (J a.2).E.Result} {q : Local Γ.N}
    (hb : Beside C t d k x i p) (eB : p.books[n]? = some B) (eB' : (k.books i)[n]? = some B') (hj : p.mind.joined n = some true)
    (m : Moved (some ((J a.2).holder i, B.run)) d d') (ho : out'.map hollowOut = out.map hollowOut)
    (hp : ∀ o, out = some o → d'.state.1.stand ((J a.2).holder i) B.run = .passed o)
    (h1 : k'.books i = (k.books i).set n { B' with out := out' }) (h2 : k'.names = k.names)
    (h3 : k'.waits i = update (k.waits i) n false) (h4 : Minds (k.number i) p.books.length q (x'.2.party i))
    (h5 : x'.1.runs i = x.1.runs i) (h6 : SameReqs x x') (h7 : k'.salts i = k.salts i ∧ d'.state.1.count = d.state.1.count)
    (h8 : q.joined = update p.mind.joined n (some false))
    (us : Usable { p with mind := q, books := p.books.set n { B with out := out } }) :
    Beside C t d' k' x' i { p with mind := q, books := p.books.set n { B with out := out } } := by
  have hn : k'.number i = k.number i := by
    funext b
    have := congrArg (·[b]?) (map_set_same (·.x) eB' (y := { B' with out := out' }) rfl)
    simp only [List.getElem?_map] at this
    simp only [Clerk.number, h1, h2]
    revert this
    cases ((k.books i).set n { B' with out := out' })[b]? <;> cases (k.books i)[b]? <;> simp +contextual
  obtain ⟨B'', e'', rel⟩ := forall₂_get hb.books eB
  rw [eB'] at e''; cases e''
  have keep {n' : ℕ} {A : (J a.2).Book} (e : p.books[n']? = some A) := hb.record n' A e
  refine ⟨⟨h7.1.trans hb.salts.1, by rw [h7.2]; exact hb.salts.2⟩, fun b => ?_, ?_, fun b A e => ?_, fun rid R e hq => ?_,
    by rw [hn]; simpa only [List.length_set] using h4, ?_, us⟩
  · dsimp only
    rw [h3, h8]
    by_cases z : b = n
    · subst z; simp
    · rw [update_of_ne z, update_of_ne z]; exact hb.waits b
  · rw [h1, hn]
    exact forall₂_set hb.books n ⟨rel.1, rel.2.1, rel.2.2.1, ho, rel.2.2.2.2⟩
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
      rw [h8] at hw
      rcases q5 with ⟨rfl, -⟩ | ⟨z, -⟩
      · simp at hw
      · rw [update_of_ne z] at hw
        rw [m.others _ _ fun y => z ?_]
        · exact c7 hw o
        · simp only [Option.some.injEq, Prod.mk.injEq, true_and] at y
          exact ((keep eB).2.2.2.2.2.2 b A₀ e₀ y.symm)
    · rcases get_set eB e' with ⟨rfl, rfl⟩ | ⟨-, e'⟩
      exacts [c8 _ B eB z, c8 _ A' e' z]
  · obtain ⟨R₀, e₀, -, -, z⟩ := m.back e
    obtain ⟨A, hA, y⟩ := hb.joined rid R₀ e₀ (by rw [← z]; exact hq)
    have : rid ∈ (p.books.set n { B with out := out }).map (·.rid) := by
      rw [map_set_same (·.rid) eB (y := { B with out := out }) rfl]; exact List.mem_map.2 ⟨A, hA, y⟩
    exact List.mem_map.1 this
  · rw [hn, h5]
    have old := hb.sights
    have us₀ := hb.usable
    rw [List.forall₂_iff_get] at old ⊢
    refine ⟨old.1, fun j j1 j2 => ?_⟩
    have z := old.2 j j1 j2
    have ej : p.sights[j]? = some (p.sights.get ⟨j, j1⟩) := List.getElem?_eq_getElem j1
    dsimp only at z ⊢
    revert z ej
    rcases p.sights.get ⟨j, j1⟩ with _ | ⟨b, u⟩ <;> rcases (x.1.runs i).get ⟨j, j2⟩ with _ | u' <;> try exact fun z _ => z
    rintro ⟨z1, z2⟩ ej
    obtain ⟨v, ev, y⟩ := us₀.sights.2 j b u ej
    refine ⟨z1, z2.req, z2.plan, z2.same, z2.seen, fun c y' hy => ?_, z2.gate⟩
    obtain ⟨a1, a2, a3, a4⟩ := z2.names c y' hy
    obtain ⟨⟨A, eA, o, eo, -⟩, -⟩ := (us₀.runs v (List.mem_of_getElem? ev)).1 y' (y ▸ List.mem_of_getElem? hy)
    have ne : n ≠ y'.1 := by
      rintro rfl
      rw [Option.mem_def, eB] at eA; cases eA
      rw [us₀.waiting _ _ eB hj] at eo; cases eo
    refine ⟨a1, a2.trans ?_, ?_, a4⟩
    · simp only [Engine.Mem.tag, Party.mem, List.getElem?_set_ne ne]
    · simp only [Party.mem, map_set_same (·.req) eB (y := { B with out := out }) rfl]
      exact a3
end ExactSeeds.SlotBatch.Joined.Proof.Ending
