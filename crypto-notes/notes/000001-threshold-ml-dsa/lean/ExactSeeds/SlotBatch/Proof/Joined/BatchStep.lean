import ExactSeeds.SlotBatch.Proof.Joined.BatchClose
/-! # One call of the engine in both games -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Ending
open Classical Finset Function Common Setup
open SlotRuns (Engine Rg Wire)
open SlotRuns.Engine (front parties memory)
open SeedEngine.Setting (Call)
open LowerBounds.Exact (law)
open Protocol (Local)

theorem coupled_map_left {α α' β : Type} {Rel : α' → β → Prop} {p : PMF α} {p' : PMF β} {f : α → α'} {k ε : ENNReal}
    (c : Coupled (fun x y => Rel (f x) y) k ε p p') : Coupled Rel k ε (p.map f) p' := by
  have := Coupled.map (g := id) c
  rwa [PMF.map_id] at this

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {k₀ : ℕ}

theorem marks_last (ts : TidyStays) (S : Set J C a k₀) {α : Type} (q : (J a.2).Code α) (T : Tape G)
    {w : (J a.2).Inner (h a.2) × Flags (J a.2)} (hw : w.2.clash ∨ w.2.missed) :
    ∀ r ∈ (lawWith (lower (J a.2) (h a.2)) q (T, w)).support, r.2.2.2.clash ∨ r.2.2.2.missed := by
  refine lawWith_inv (Inv := fun u : Tape G × (J a.2).Inner (h a.2) × Flags (J a.2) => u.2.2.clash ∨ u.2.2.missed)
    (fun c u hu r hr => ?_) q hw
  obtain ⟨T, w⟩ := u
  cases c with
  | inl c =>
    rw [lower, under_keeps_left, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    obtain ⟨a1, a2, -⟩ := ts Γ G _ _ _ C k₀ S.batches c w y hy
    exact hu.imp a1 a2
  | inr c =>
    rw [lower, under_keeps_right, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr
    exact hu

/-- What holds after a call of the engine that sets no mark. -/
structure After (c : (J a.2).E.Call) (w : (J a.2).Inner (h a.2) × Flags (J a.2)) (k : Clerk J h a.2) (x : Ideal J h)
    (o o' : Call.Ans (J a.2).E c) (w' : (J a.2).Inner (h a.2) × Flags (J a.2)) (k' : Clerk J h a.2) (x' : Ideal J h) : Prop where
  alike : Alike c o o'
  desks : Desks w'.1 k' x'
  still : Still x x'
  clerk : k' = { k with inner := k'.inner }
  tidy : Tidy w'.1 w'.2
  moves : Moves c w.1.desk w'.1.desk
  mem : (o, w') ∈ (law (watch c w)).support

/-- The relation at the end of a call of the forger, once the memories are known to be usable. -/
def Goal (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (s : Pair) {α : Type}
    (r : (α × (J a.2).State) × Tape G × (J a.2).Inner (h a.2) × Flags (J a.2))
    (r' : (α × Clerk J h a.2) × Ideal J h × Tape G × Unit) : Prop :=
  (∀ j, Usable (r.1.2.party j)) →
    Bad (h := h) C cap (r.1.2, r.2) ∨ (r'.1.1 = r.1.1 ∧ Rel (h := h) H C s (r.1.2, r.2) (r'.1.2, r'.2))

/-- A call of the engine, and what follows it on both sides. -/
theorem engine_then (es : EngineStep) (ts : TidyStays) (S : Set J C a k₀) {α : Type} (c : (J a.2).E.Call)
    {w : (J a.2).Inner (h a.2) × Flags (J a.2)} {k : Clerk J h a.2} {x : Ideal J h} (T : Tape G) (h1 : ∀ i y p, c ≠ .start i y p)
    (h2 : ∀ t, c = .fix t → k.known ≠ none) (tidy : Tidy w.1 w.2) (desks : Desks w.1 k x) (room : Room C cap w.1 k x)
    {f : Call.Ans (J a.2).E c → (J a.2).Code (α × (J a.2).State)}
    {f' : Call.Ans (J a.2).E c × Clerk J h a.2 → G.Caller (rule J h) (.plain H E) (α × Clerk J h a.2)}
    (next : ∀ o o' w' k' x', After c w k x o o' w' k' x' → Coupled (Goal H C cap s) 1 0
      (lawWith (lower (J a.2) (h a.2)) (f o) (T, w')) (lawWith (below J h H E C cap a s hid) (f' (o', k')) (x', T, ()))) :
    Coupled (Goal H C cap s) 1 0 (lawWith (lower (J a.2) (h a.2)) (engine c >>= f) (T, w))
      (lawWith (below J h H E C cap a s hid) (k.engine (.plain H E) c >>= f') (x, T, ())) := by
  rw [lawWith_seq, lawWith_seq, lower_engine]
  refine coupled_then (coupled_map_left (Rel := fun r r' => (r.2.2.2.clash ∨ r.2.2.2.missed) ∨
      (r.2.1 = T ∧ r'.2.2 = (T, ()) ∧ After c w k x r.1 r'.1.1 r.2.2 r'.1.2 r'.2.1))
    (coupled_support (es Γ G J h H E C cap a s hid k₀ S c w k x T h1 h2 tidy desks room) fun r hr r' z => ?_)) ?_
  · rcases z with z | z | ⟨z1, z2, z3, z4, z5⟩
    exacts [.inl (.inl z), .inl (.inr z), ((ts Γ G _ _ _ C k₀ S.batches c w r hr).2.2 tidy).elim (.inl <| .inl ·) fun y =>
      y.elim (.inl <| .inr ·) fun y => .inr ⟨rfl, Prod.ext z4 rfl, z1, z2, z3, z5, y.1, y.2 h1, hr⟩]
  · rintro ⟨o, T₁, w'⟩ ⟨⟨o', k'⟩, x', T₂⟩ (z | ⟨z1, z2, z3⟩)
    · exact coupled_left fun r hr _ _ => .inl ((marks_last ts S _ T₁ z r hr).elim .inl fun y => .inr (.inl y))
    · cases z1; cases z2
      exact next o o' w' k' x' z3

/-- A call that is no Verdict and names no stream keeps the relation, with the counts of salts `σ`. -/
theorem After.rel {c : (J a.2).E.Call} {st : (J a.2).State} {T : Tape G} {w w' : (J a.2).Inner (h a.2) × Flags (J a.2)}
    {k k' : Clerk J h a.2} {x x' : Ideal J h} {o o'} (z : After c w k x o o' w' k' x') (r : Rel H C s (st, T, w) (k, x, T, ()))
    (hv : ∀ j n y, c ≠ .verdict j n y) (σ : G.H → ℕ) (hσ : ∀ i, w'.1.desk.state.1.count ((J a.2).holder i) = σ i) :
    Rel H C s (⟨st.known, fun i => { st.party i with salts := σ i }⟩, T, w') ({ k' with salts := σ }, x', T, ()) :=
  rel_quiet (k' := { k' with salts := σ }) r z.tidy (moves_moved z.moves) { z.desks with } z.still σ (by rw [z.clerk]) hσ fun j n y e =>
    (z.moves.passes j n y e).elim id fun ⟨y, q⟩ => (hv _ _ _ q).elim
theorem After.same {c : (J a.2).E.Call} {st : (J a.2).State} {T : Tape G} {w w' : (J a.2).Inner (h a.2) × Flags (J a.2)}
    {k k' : Clerk J h a.2} {x x' : Ideal J h} {o o'} (z : After c w k x o o' w' k' x') (r : Rel H C s (st, T, w) (k, x, T, ()))
    (hv : ∀ j n y, c ≠ .verdict j n y) (hd : ∀ j, c ≠ .draw j) : Rel H C s (st, T, w') (k', x', T, ()) := by
  have e : k'.salts = fun i => (st.party i).salts := by rw [z.clerk]; exact funext fun i => (r.party i).salts.1
  have := z.rel r hv _ fun i => (z.moves.count _ hd).1.trans (r.party i).salts.2
  rwa [← e] at this

/-- Both sides wait on the same batches. -/
theorem waiting_both {α : Type} {st : (J a.2).State} {T : Tape G} {w : (J a.2).Inner (h a.2) × Flags (J a.2)} {k : Clerk J h a.2}
    {x : Ideal J h} (r : Rel H C s (st, T, w) (k, x, T, ())) (i : G.H) (n : ℕ) (no : α)
    {f : (J a.2).Book → (J a.2).Code (α × (J a.2).State)}
    {f' : (J a.2).Book → G.Caller (rule J h) (.plain H E) (α × Clerk J h a.2)}
    (next : ∀ B B', (st.party i).books[n]? = some B → (k.books i)[n]? = some B' → (st.party i).mind.joined n = some true →
      B'.run = B.run → Coupled (Goal H C cap s) 1 0 (lawWith (lower (J a.2) (h a.2)) (f B) (T, w))
        (lawWith (below J h H E C cap a s hid) (f' B') (x, T, ()))) :
    Coupled (Goal H C cap s) 1 0 (lawWith (lower (J a.2) (h a.2)) (if (st.party i).mind.joined n = some true then
        (st.party i).books[n]?.elim (pure (no, st)) f else pure (no, st)) (T, w))
      (lawWith (below J h H E C cap a s hid) (if k.waits i n = true then (k.books i)[n]?.elim (pure (no, k)) f' else pure (no, k))
        (x, T, ())) := by
  have hw : k.waits i n = true ↔ (st.party i).mind.joined n = some true := (r.party i).waits n
  by_cases hj : (st.party i).mind.joined n = some true
  · rw [if_pos hj, if_pos (hw.2 hj)]
    have lt : n < (st.party i).books.length := by
      by_contra c
      have := ((r.party i).minds.above n (not_lt.1 c)).2.2
      dsimp only at this
      rw [hj] at this; cases this
    obtain ⟨B', e', z⟩ := forall₂_get (r.party i).books (List.getElem?_eq_getElem lt)
    dsimp only at e'
    rw [e', List.getElem?_eq_getElem lt]
    exact next _ B' (List.getElem?_eq_getElem lt) e' hj z.2.1
  · rw [if_neg hj, if_neg fun z => hj (hw.1 z)]
    exact Coupled.pure fun _ => .inr ⟨rfl, r⟩

/-- The end of a batch as a coupling. -/
theorem ends_goal (rr : RulesRenamed) (ms : MarksStay) (S : Set J C a k₀) {st : (J a.2).State} {T : Tape G}
    {w w' : (J a.2).Inner (h a.2) × Flags (J a.2)} {k k' : Clerk J h a.2} {x x' : Ideal J h}
    (r : Rel H C s (st, T, w) (k, x, T, ())) {i : G.H} {n : ℕ} {B B' : (J a.2).Book}
    (eB : (st.party i).books[n]? = some B) (eB' : (k.books i)[n]? = some B') (hj : (st.party i).mind.joined n = some true)
    (tidy : Tidy w'.1 w'.2) (m : Moved (some ((J a.2).holder i, B.run)) w.1.desk w'.1.desk) (desks : Desks w'.1 k' x')
    (still : Still x x') (hk : k' = { k with inner := k'.inner }) (hc : w'.1.desk.state.1.count = w.1.desk.state.1.count)
    {out out' : Option (J a.2).E.Result} (ho : out'.map hollowOut = out.map hollowOut)
    (hp : ∀ o, out = some o ↔ w'.1.desk.state.1.stand ((J a.2).holder i) B.run = .passed o) :
    Coupled (Goal H C cap s) 1 0 (lawWith (lower (J a.2) (h a.2)) (ends H C a s st i n B out) (T, w'))
      (lawWith (below J h H E C cap a s hid) (k'.ends (.plain H E) i n B' out') (x', T, ())) := by
  obtain ⟨o, st₁, k₁, x₁, e, e', z⟩ := ends_both (E := E) (cap := cap) (hid := hid) rr ms S r eB eB' hj tidy m desks still hk hc ho hp
  rw [e, e', lawWith_pure]
  exact Coupled.pure fun u => .inr ⟨rfl, z u⟩
/-- The end with no result, from a state in which the relation holds. -/
theorem fails_goal (rr : RulesRenamed) (ms : MarksStay) (S : Set J C a k₀) {st : (J a.2).State} {T : Tape G}
    {w : (J a.2).Inner (h a.2) × Flags (J a.2)} {k : Clerk J h a.2} {x : Ideal J h} (r : Rel H C s (st, T, w) (k, x, T, ()))
    {i : G.H} {n : ℕ} {B B' : (J a.2).Book} (eB : (st.party i).books[n]? = some B) (eB' : (k.books i)[n]? = some B')
    (hj : (st.party i).mind.joined n = some true) :
    Coupled (Goal H C cap s) 1 0 (lawWith (lower (J a.2) (h a.2)) (ends H C a s st i n B none) (T, w))
      (lawWith (below J h H E C cap a s hid) (k.ends (.plain H E) i n B' none) (x, T, ())) :=
  ends_goal rr ms S r eB eB' hj r.tidy (.refl _ _) r.desks ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ rfl rfl rfl fun o =>
    ⟨fun z => (nomatch z), fun z => (((r.party i).record n B eB).2.2.2.2.2.1 hj o z).elim⟩

theorem rel_fix (ms : MarksStay) (S : Set J C a k₀) {st : (J a.2).State} {T : Tape G} {w : (J a.2).Inner (h a.2) × Flags (J a.2)}
    {k : Clerk J h a.2} {m : G.Mem (rule J h)} {ss : Protocol.State Γ.N (Held (rule J h))}
    (r : Rel H C s (st, T, w) (k, (m, ss), T, ())) (hk : st.known = none) (t : G.Streams) (key : G.H → G.Wires) :
    Rel H C s ({ st with known := some (t, key) }, T, w)
      ({ k with known := some t }, ({ m.name none key with known := some t }, ss), T, ()) := by
  obtain ⟨g1, g2⟩ := (ms Γ G J h H (fun _ => a.2) C 0 a s t k₀ S st { st with known := some (t, key) } ⟨fun z => (z hk).elim,
    fun _ _ B e => ⟨B, e, rfl, rfl, fun _ => rfl⟩, fun _ u hu => ⟨u, hu, rfl, fun _ => rfl, id⟩⟩).2 fun j =>
      ⟨(r.party j).usable, r.closed j, has_known r j⟩
  refine ⟨rfl, r.tidy, desks_fix r.desks (r.known.trans (by rw [hk]; rfl)) t key, rfl, fun i => { r.party i with }, fun l c y hy => ?_,
    fun rid B g y e hf => ⟨(r.named rid B g y e hf).1, fun l c v hv => Eq.trans ?_ ((r.named rid B g y e hf).2 l c v hv)⟩, r.closed,
    r.walked, fun z hz => g1 z (r.signed z hz), fun z hz => g2 _ _ (r.given z hz)⟩
  · simp [Engine.Mem.name, hy]
  · dsimp only at hv
    simp [Engine.Mem.name, hv]
end ExactSeeds.SlotBatch.Joined.Proof.Ending
