import ExactSeeds.Robust.Proof.Join.BatchClose
/-! # One call of the batches in both games -/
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

theorem marks_last (ts : TidyStays) (f : (J a.2).Fits a.2) {α : Type} (q : (J a.2).Code α) (T : Tapes (J a.2))
    {w : (J a.2).Inner' (h a.2) × Flags (J a.2)} (hw : w.2.clash ∨ w.2.missed) :
    ∀ r ∈ (lawWith (lowest (J a.2) (h a.2)) q (T, w)).support, r.2.2.2.clash ∨ r.2.2.2.missed := by
  refine lawWith_inv (Inv := fun u : Tapes (J a.2) × (J a.2).Inner' (h a.2) × Flags (J a.2) => u.2.2.clash ∨ u.2.2.missed)
    (fun c u hu r hr => ?_) q hw
  obtain ⟨T, w⟩ := u
  rcases c with (c | c) | c
  · rw [← lawWith_call (h := lowest (J a.2) (h a.2))] at hr
    erw [lowest_engine, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    obtain ⟨a1, a2, -⟩ := ts Γ G _ _ _ f c w y hy
    exact hu.imp a1 a2
  · cases mem_lawWith_pure.1 hr
    exact hu
  · rw [lowest_hash, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr
    exact hu

/-- What holds after a call of the batches that sets no mark. -/
structure After (c : (J a.2).extra.Call) (w : (J a.2).Inner' (h a.2) × Flags (J a.2)) (k : Clerk J h a.2) (x : Ideal J h)
    (o o' : Extra.Call.Ans (J a.2).extra c) (w' : (J a.2).Inner' (h a.2) × Flags (J a.2)) (k' : Clerk J h a.2) (x' : Ideal J h) : Prop where
  alike : Alike c o o'
  desks : Desks w'.1 k' x'
  still : Still x x'
  clerk : k' = { k with inner := k'.inner }
  tidy : Tidy w'.1 w'.2
  moves : Moves c w.1.desk w'.1.desk
  mem : (o, w') ∈ (law (watch c w)).support

/-- The relation at the end of a call of the forger, once the memories are known to be usable. -/
def Goal (H : Bytes → Out) (cap : ℕ) (s : Pair) (kn : Option (J a.2).Tables) (sd : G.accounts.veils.Said) {α : Type}
    (r : (α × (J a.2).State) × Tapes (J a.2) × (J a.2).Inner' (h a.2) × Flags (J a.2))
    (r' : (α × Clerk J h a.2) × Ideal J h × Tape G × Unit) : Prop :=
  (∀ j, Usable (r.1.2.party j)) →
    Bad (h := h) cap (⟨r.1.2, kn, sd⟩, r.2) ∨ (r'.1.1 = r.1.1 ∧ Rel (h := h) H s (⟨r.1.2, kn, sd⟩, r.2) (r'.1.2, r'.2))

variable {kn : Option (J a.2).Tables} {sd : G.accounts.veils.Said} {st : (J a.2).State} {T : Tapes (J a.2)} {T' : Tape G}
  {w w' : (J a.2).Inner' (h a.2) × Flags (J a.2)} {k k' : Clerk J h a.2} {x x' : Ideal J h}

/-- A call of the batches, and what follows it on both sides. -/
theorem engine_then (es : EngineStep) (ts : TidyStays) (f : (J a.2).Fits a.2) (f' : G.Fits) {α : Type} (c : (J a.2).extra.Call)
    (h1 : ∀ i y p, c ≠ .inr (.start i y p)) (h2 : ∀ t t', c = .inr (.fix t t') → k.known ≠ none) (tidy : Tidy w.1 w.2) (desks : Desks w.1 k x)
    (room : Room cap w.1 k x) {g : Extra.Call.Ans (J a.2).extra c → (J a.2).Code (α × (J a.2).State)}
    {g' : Extra.Call.Ans (J a.2).extra c × Clerk J h a.2 → G.Caller (rule J h) (.plain H E) (α × Clerk J h a.2)}
    (next : ∀ o o' w' k' x', After c w k x o o' w' k' x' → Coupled (Goal H cap s kn sd) 1 0
      (lawWith (lowest (J a.2) (h a.2)) (g o) (T, w')) (lawWith (below J h H E cap a s hid) (g' (o', k')) (x', T', ()))) :
    Coupled (Goal H cap s kn sd) 1 0 (lawWith (lowest (J a.2) (h a.2)) (engine c >>= g) (T, w))
      (lawWith (below J h H E cap a s hid) (k.engine (.plain H E) c >>= g') (x, T', ())) := by
  rw [lawWith_seq, lawWith_seq, lowest_engine]
  refine coupled_then (coupled_map_left (Rel := fun r r' => (r.2.2.2.clash ∨ r.2.2.2.missed) ∨
      (r.2.1 = T ∧ r'.2.2 = (T', ()) ∧ After c w k x r.1 r'.1.1 r.2.2 r'.1.2 r'.2.1))
    (coupled_support (es Γ G J h H E cap a s hid f f' c w k x T' h1 h2 tidy desks room) fun r hr r' z => ?_)) ?_
  · rcases z with z | z | ⟨z1, z2, z3, z4, z5⟩
    exacts [.inl (.inl z), .inl (.inr z), ((ts Γ G _ _ _ f c w r hr).2.2 tidy).elim (.inl <| .inl ·) fun y =>
      y.elim (.inl <| .inr ·) fun y => .inr ⟨rfl, Prod.ext z4 rfl, z1, z2, z3, z5, y.1, y.2 h1, hr⟩]
  · rintro ⟨o, T₁, w'⟩ ⟨⟨o', k'⟩, x', T₂⟩ (z | ⟨z1, z2, z3⟩)
    · exact coupled_left fun r hr _ _ => .inl ((marks_last ts f _ T₁ z r hr).elim .inl fun y => .inr (.inl y))
    · cases z1; cases z2
      exact next o o' w' k' x' z3

/-- A call that makes nobody ready keeps the relation, with the counts of salts `σ`. -/
theorem After.rel {c : (J a.2).extra.Call} {o o'} (z : After c w k x o o' w' k' x') (r : Rel H s (⟨st, kn, sd⟩, T, w) (k, x, T', ()))
    (hv : (∀ j n y, c ≠ .inr (.ready j n y)) ∨ w'.1.desk = w.1.desk) (σ : G.H → ℕ)
    (hσ : ∀ i, w'.1.desk.state.1.count ((J a.2).holder i) = σ i) :
    Rel H s (⟨{ st with party := fun i => { st.party i with salts := σ i } }, kn, sd⟩, T, w') ({ k' with salts := σ }, x', T', ()) :=
  rel_quiet (k' := { k' with salts := σ }) r z.tidy (moves_moved z.moves) { z.desks with } z.still σ (by rw [z.clerk]) hσ fun j n y e =>
    hv.elim (fun hv => (z.moves.passes j n y e).elim id fun ⟨y, q⟩ => (hv _ _ _ q).elim) fun q => q ▸ e
theorem After.same {c : (J a.2).extra.Call} {o o'} (z : After c w k x o o' w' k' x') (r : Rel H s (⟨st, kn, sd⟩, T, w) (k, x, T', ()))
    (hv : (∀ j n y, c ≠ .inr (.ready j n y)) ∨ w'.1.desk = w.1.desk) (hd : ∀ j, c ≠ .inr (.draw j)) :
    Rel H s (⟨st, kn, sd⟩, T, w') (k', x', T', ()) := by
  have e : k'.salts = fun i => (st.party i).salts := by rw [z.clerk]; exact funext fun i => (r.party i).salts.1
  have := z.rel r hv _ fun i => (z.moves.count _ hd).1.trans (r.party i).salts.2
  rwa [← e] at this

/-- Both sides hold the same books. -/
theorem book_both {α : Type} (r : Rel H s (⟨st, kn, sd⟩, T, w) (k, x, T', ())) (i : G.H) (n : ℕ) (no : α)
    {g : (J a.2).Book → (J a.2).Code (α × (J a.2).State)} {g' : (J a.2).Book → G.Caller (rule J h) (.plain H E) (α × Clerk J h a.2)}
    (next : ∀ B B', (st.party i).books[n]? = some B → (k.books i)[n]? = some B' → B'.run = B.run → B'.x = B.x ∧ B'.said = B.said →
      Coupled (Goal H cap s kn sd) 1 0 (lawWith (lowest (J a.2) (h a.2)) (g B) (T, w)) (lawWith (below J h H E cap a s hid) (g' B') (x, T', ()))) :
    Coupled (Goal H cap s kn sd) 1 0 (lawWith (lowest (J a.2) (h a.2)) ((st.party i).books[n]?.elim (pure (no, st)) g) (T, w))
      (lawWith (below J h H E cap a s hid) ((k.books i)[n]?.elim (pure (no, k)) g') (x, T', ())) := by
  cases e : (st.party i).books[n]? with
  | none =>
    have len : (st.party i).books.length = (k.books i).length := (r.party i).books.length_eq
    rw [List.getElem?_eq_none_iff.2 (len ▸ List.getElem?_eq_none_iff.1 e)]
    exact Coupled.pure fun _ => .inr ⟨rfl, r⟩
  | some B =>
    obtain ⟨B', e', z⟩ := forall₂_get (r.party i).books e
    dsimp only at e'
    rw [e']
    exact next B B' e e' z.2.1 ⟨z.1, z.2.2.2.1⟩
/-- Both sides wait on the same batches. -/
theorem waiting_both {α : Type} (r : Rel H s (⟨st, kn, sd⟩, T, w) (k, x, T', ())) (i : G.H) (n : ℕ) (no : α)
    {g : (J a.2).Book → (J a.2).Code (α × (J a.2).State)} {g' : (J a.2).Book → G.Caller (rule J h) (.plain H E) (α × Clerk J h a.2)}
    (next : ∀ B B', (st.party i).books[n]? = some B → (k.books i)[n]? = some B' → (st.party i).mind.joined n = some true →
      B'.run = B.run → B'.x = B.x ∧ B'.said = B.said → Coupled (Goal H cap s kn sd) 1 0 (lawWith (lowest (J a.2) (h a.2)) (g B) (T, w))
        (lawWith (below J h H E cap a s hid) (g' B') (x, T', ()))) :
    Coupled (Goal H cap s kn sd) 1 0 (lawWith (lowest (J a.2) (h a.2)) (if (st.party i).mind.joined n = some true then
        (st.party i).books[n]?.elim (pure (no, st)) g else pure (no, st)) (T, w))
      (lawWith (below J h H E cap a s hid) (if k.waits i n = true then (k.books i)[n]?.elim (pure (no, k)) g' else pure (no, k))
        (x, T', ())) := by
  have hw : k.waits i n = true ↔ (st.party i).mind.joined n = some true := (r.party i).waits n
  by_cases hj : (st.party i).mind.joined n = some true
  · rw [if_pos hj, if_pos (hw.2 hj)]
    exact book_both r i n no fun B B' e e' => next B B' e e' hj
  · rw [if_neg hj, if_neg fun z => hj (hw.1 z)]
    exact Coupled.pure fun _ => .inr ⟨rfl, r⟩

/-- The end of a batch as a coupling. -/
theorem ends_goal (rr : RulesRenamed) (ms : MarksStay) (f : (J a.2).Fits a.2) (f' : G.Fits) (r : Rel H s (⟨st, kn, sd⟩, T, w) (k, x, T', ()))
    {i : G.H} {n : ℕ} {B B' : (J a.2).Book}
    (eB : (st.party i).books[n]? = some B) (eB' : (k.books i)[n]? = some B') (hj : (st.party i).mind.joined n = some true)
    (tidy : Tidy w'.1 w'.2) (m : Moved (some ((J a.2).holder i, B.run)) w.1.desk w'.1.desk) (desks : Desks w'.1 k' x')
    (still : Still x x') (hk : k' = { k with inner := k'.inner }) (hc : w'.1.desk.state.1.count = w.1.desk.state.1.count)
    {out out' : Option (J a.2).E.Result} (ho : out'.map hollowOut = out.map hollowOut)
    (hp : ∀ o, out = some o ↔ w'.1.desk.state.1.stand ((J a.2).holder i) B.run = .passed o) {α : Type} {y y' : α} (hy : y' = y) :
    Coupled (Goal H cap s kn sd) 1 0 (lawWith (lowest (J a.2) (h a.2)) ((y, ·) <$> ends H a s st i n B out) (T, w'))
      (lawWith (below J h H E cap a s hid) ((y', ·) <$> k'.ends (.plain H E) i n B' out') (x', T', ())) := by
  obtain ⟨st₁, k₁, x₁, e, e', z⟩ := ends_both (E := E) (cap := cap) (hid := hid) rr ms f f' r eB eB' hj tidy m desks still hk hc ho hp
  rw [e, lawWith_map _ (k'.ends ..), e', map_pure, lawWith_pure, PMF.pure_map]
  exact Coupled.pure fun u => .inr ⟨hy, z u⟩
/-- The end with no result, from a state in which the relation holds. -/
theorem fails_goal (rr : RulesRenamed) (ms : MarksStay) (f : (J a.2).Fits a.2) (f' : G.Fits) (r : Rel H s (⟨st, kn, sd⟩, T, w) (k, x, T', ()))
    {i : G.H} {n : ℕ} {B B' : (J a.2).Book} (eB : (st.party i).books[n]? = some B) (eB' : (k.books i)[n]? = some B')
    (hj : (st.party i).mind.joined n = some true) {α : Type} (y : α) :
    Coupled (Goal H cap s kn sd) 1 0 (lawWith (lowest (J a.2) (h a.2)) ((y, ·) <$> ends H a s st i n B none) (T, w))
      (lawWith (below J h H E cap a s hid) ((y, ·) <$> k.ends (.plain H E) i n B' none) (x, T', ())) :=
  ends_goal (out := none) (out' := none) rr ms f f' r eB eB' hj r.tidy (.refl _ _) r.desks (still_refl _) rfl rfl rfl (fun o =>
    ⟨fun z => (nomatch z), fun z => (((r.party i).record n B eB).2.2.2.2.2.1 hj o z).elim⟩) rfl

theorem rel_fix (ms : MarksStay) (f : (J a.2).Fits a.2) (f' : G.Fits) {m : G.Mem (rule J h)} {ss}
    (r : Rel H s (⟨st, kn, sd⟩, T, w) (k, (m, ss), T', ())) (hk : st.known = none) (z : (J a.2).Tables) (t : G.Streams) (key : G.H → G.Wires) :
    Rel H s (⟨{ st with known := some (t, key) }, some z, sd⟩, T, w)
      ({ k with known := some ((z.1, z.2, t), key) }, ({ m.name none key with known := some t }, ss), T', ()) := by
  obtain ⟨g1, g2⟩ := marks_keep ms f f' r (st' := { st with known := some (t, key) }) ⟨fun z => (z hk).elim,
    fun _ _ B e => ⟨B, e, rfl, rfl, fun _ => rfl⟩, fun _ u hu => ⟨u, hu, rfl, fun _ => rfl⟩⟩
  refine ⟨r.tape, r.tidy, desks_fix r.desks (r.known.1.trans (by rw [hk]; rfl)) (z.1, z.2, t) key, ⟨rfl, by simp⟩, r.said, r.tally,
    fun i => { r.party i with }, fun l c y hy => ?_,
    fun rid B g y e hf => ⟨(r.named rid B g y e hf).1, fun l c v hv => Eq.trans ?_ ((r.named rid B g y e hf).2 l c v hv)⟩, r.closed,
    r.walked, fun z hz => g1 z (r.signed z hz), fun z hz => g2 _ _ (r.given z hz), r.shut⟩
  · simp [Engine.Mem.name, hy]
  · dsimp only at hv
    simp [Engine.Mem.name, hv]
end ExactSeeds.Robust.Join.Proof.Batching
