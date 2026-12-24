import ExactSeeds.SlotBatch.Proof.Joined.KeysNear
/-! # Many keys: one call of the forger, with all keys true and with one key planted -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {F : Family S} {rho : Rho} {O : Single S rho} {s₀ : Pair}
  (M : Mirrors F O s₀) (k : ℕ) {C : Finset G.H}

/-- The parties have stored the same keys, with the same points on all keys of other runs than `p`. -/
def SameKeys (p : Option S.E.Dg) (m m' : S.Memory) : Prop :=
  ∀ i kid, (m'.keys i kid = none ↔ m.keys i kid = none) ∧ (p ≠ some kid.1 → m'.keys i kid = m.keys i kid)
variable (rho s₀) in
abbrev stored (m : S.Memory) (rid : S.E.Dg) (i : G.H) : Prop := m.keys i (kidOf rho s₀ rid) ≠ none
/-- The two games stand side by side. -/
structure Both (u : Left F) (v : Right F O) : Prop where
  good : ∃ N, Good F N u
  salts : v.1.1.salts = u.1.1.salts
  runs : v.1.1.runs = u.1.1.runs
  keys : SameKeys u.2.2.1.1.2[k]? u.1.1 v.1.1
  upper : v.2.1 = u.2.1
  near : Near M k (stored rho s₀ u.1.1) u.2.2 v.2.2
/-- What a pass stores. -/
def storing (m : S.Memory) (i : G.H) (rid : S.E.Dg) (o : S.E.Result) : G.H → S.Kid → Option G.Wires :=
  update m.keys i (update (m.keys i) (rid, (S.K.decode o.shown).rho, (S.K.decode o.shown).t.getD 0)
    (some (S.spread fun s x => (o.held s x).elim 0 (·.point))))
/-- The same after a call from the memories `m` and `m'` and the desk `d`, before the facts on the new state are read. -/
structure Moved (m m' : S.Memory) (d : Desk S × Tape S) (u : Left F) (v : Right F O) : Prop where
  grows : Grows d u.2.2.1
  salts : v.1.1.salts = u.1.1.salts
  runs : v.1.1.runs = u.1.1.runs
  upper : v.2.1 = u.2.1
  near : Near M k (stored rho s₀ m) u.2.2 v.2.2
  keys : (u.1.1.keys = m.keys ∧ v.1.1.keys = m'.keys) ∨ ∃ i run rid o o', (run, rid, false) ∈ u.1.1.runs i ∧
    u.2.2.1.1.1.1.stand (S.holder i) run = .passed o ∧ v.2.2.1.1.1.1.stand (S.holder i) run = .passed o' ∧
    u.1.1.keys = storing m i rid o ∧ v.1.1.keys = storing m' i rid o'
variable {M k}

theorem Near.more {D D'} {z : Ground F} {z' : Field F O} (n : Near M k D z z') (h : ∀ rid i, D rid i → D' rid i) : Near M k D' z z' :=
  ⟨n.tape, n.twin, n.worlds, n.seat.imp id fun ⟨rid, p, m⟩ => ⟨rid, p, M.more _ _ _ _ _ _ _ m (.inr rfl) (h rid)⟩⟩
theorem Moved.both {m m' : S.Memory} {d} {u : Left F} {v : Right F O} (x : Moved M k m m' d u v) (same : SameKeys d.1.2[k]? m m')
    (good : ∃ N, Good F N u) : Both M k u v := by
  have same : SameKeys u.2.2.1.1.2[k]? m m' := fun i kid => ⟨(same i kid).1, fun h => (same i kid).2 fun e => h (x.grows.planted e)⟩
  obtain ⟨e, e'⟩ | ⟨i, run, rid, o, o', mem, st, st', e, e'⟩ := x.keys
  · exact ⟨good, x.salts, x.runs, fun i kid => by rw [e, e']; exact same i kid, x.upper, x.near.more fun _ _ h => by rwa [stored, e]⟩
  obtain ⟨N, sane, kept⟩ := id good
  have rel : o'.shown = o.shown ∧ (u.2.2.1.1.2[k]? ≠ some rid → o' = o) := by
    obtain c | ⟨a, a', r, h, h', -, sh, p, R, y, hR, hy⟩ := x.near.twin.stand (S.holder i) run
    · obtain rfl : o' = o := SeedEngine.Setting.Stand.passed.inj (st'.symm.trans (c.trans st))
      exact ⟨rfl, fun _ => rfl⟩
    · obtain rfl := SeedEngine.Setting.Stand.passed.inj (st.symm.trans h)
      obtain rfl := SeedEngine.Setting.Stand.passed.inj (st'.symm.trans h')
      refine ⟨sh, fun c => absurd p ?_⟩
      have ho := (kept.runs i _ mem).1
      simp only [On, st] at ho
      obtain ⟨R', y', _, hR', hy', -⟩ := ho
      rwa [sane.apart _ _ _ _ _ _ _ hR hR' hy hy']
  refine ⟨good, x.salts, x.runs, fun j kid => ?_, x.upper, x.near.more fun r j h => ?_⟩
  · rw [e, e', storing, storing, rel.1]
    by_cases c : j = i
    · subst c
      by_cases c : kid = (rid, (S.K.decode o.shown).rho, (S.K.decode o.shown).t.getD 0)
      · subst c
        simp only [update_self, reduceCtorEq, true_and]
        exact fun h => by rw [rel.2 h]
      · simpa only [update_self, update_of_ne c] using same j kid
    · simpa only [update_of_ne c] using same j kid
  · rw [stored, e, storing]
    by_cases c : j = i
    · subst c
      by_cases c : kidOf rho s₀ r = (rid, (S.K.decode o.shown).rho, (S.K.decode o.shown).t.getD 0)
      · simp [c]
      · simpa only [update_self, update_of_ne c] using h
    · simpa only [update_of_ne c] using h

section Steps
variable {m m' : S.Memory} {up : Upper S} {z : Ground F} {z' : Field F O} (n : Near M k (stored rho s₀ m) z z')
variable (M k m m' z) in
abbrev Next {α : Type} (r : (α × S.Memory × Unit) × Upper S × Ground F) (r' : (α × S.Memory × Unit) × Upper S × Field F O) : Prop :=
  Spoilt k r.2.2 ∨ (r.1.1 = r'.1.1 ∧ Moved M k m m' z.1 (r.1.2, r.2) (r'.1.2, r'.2))
include n
theorem next_pure {α : Type} {a : α} {x x' : S.Memory} (h : x'.salts = x.salts ∧ x'.runs = x.runs ∧ x.keys = m.keys ∧ x'.keys = m'.keys) :
    Coupled (Next M k m m' z) 1 0 (lawWith (downL F rho s₀ k) (pure (a, x, ())) (up, z))
      (lawWith (downR F O s₀ k) (pure (a, x', ())) (up, z')) :=
  .pure (.inr ⟨rfl, .refl _, h.1, h.2.1, rfl, n, .inl h.2.2⟩)
theorem next_call {α : Type} (c : S.E.Call) (hc : ∀ i n, c ≠ .result i n) {f f' : Call.Ans S.E c → α × S.Memory × Unit}
    (h : ∀ a, (f a).1 = (f' a).1 ∧ (f' a).2.1.salts = (f a).2.1.salts ∧ (f' a).2.1.runs = (f a).2.1.runs ∧
      (f a).2.1.keys = m.keys ∧ (f' a).2.1.keys = m'.keys) :
    Coupled (Next M k m m' z) 1 0 (lawWith (downL F rho s₀ k) (f <$> call (R := Down.Ans) (.inl c)) (up, z))
      (lawWith (downR F O s₀ k) (f' <$> call (R := Down.Ans) (.inl c)) (up, z')) := by
  rw [lawWith_map, lawWith_map, lawWith_call, lawWith_call]
  refine Coupled.map ((near_engine n up c hc).mono ?_ le_rfl le_rfl)
  rintro ⟨a, r⟩ ⟨a', r'⟩ ⟨g, b | ⟨rfl, e, n⟩⟩
  exacts [.inl b, .inr ⟨(h a).1, g, (h a).2.1, (h a).2.2.1, e.symm, n, .inl (h a).2.2.2⟩]
end Steps

theorem takes_iff {p} {m m' : S.Memory} (same : SameKeys p m m') (kid : S.Kid) (x : kid.J.Calls) :
    m'.Takes C kid x ↔ m.Takes C kid x := by
  rcases x with x | x
  · rfl
  · simp only [Memory.Takes]
    cases x.party <;> simp [(same _ kid).1]

theorem next_under {m m' : S.Memory} {up : Upper S} {z : Ground F} {z' : Field F O} (n : Near M k (stored rho s₀ m) z z')
    (same : SameKeys z.1.1.2[k]? m m') (kept : Kept m z.1.1) (kid : S.Kid) (x : kid.J.Calls) (takes : m.Takes C kid x) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ r.2.2.1 = z.1 ∧ Near M k (stored rho s₀ m) r.2.2 r'.2.2) 1 0
      (downL F rho s₀ k (.inr ⟨kid, fun i => (m.keys i kid).getD 0, x⟩) (up, z))
      (downR F O s₀ k (.inr ⟨kid, fun i => (m'.keys i kid).getD 0, x⟩) (up, z')) := by
  obtain ⟨d, w, hit⟩ := z
  obtain ⟨d', w', u⟩ := z'
  have ord : d'.1.2 = d.1.2 := n.twin.order
  rw [downL, downR, under_upper_key, under_upper_key]
  refine Coupled.map ?_
  by_cases e : IsPlanted rho s₀ k d.1 kid
  · obtain ⟨rid, r, t⟩ := kid
    obtain ⟨e₁, e₂, p⟩ := e
    dsimp only at e₁ e₂ p
    subst e₁ e₂
    simp only [low, lowOn, ord]
    rw [dif_pos ⟨trivial, trivial, p⟩]
    have named : namedOn d'.1 rid = namedOn d.1 rid := by unfold namedOn; rw [n.twin.func]
    obtain ⟨no, -⟩ | ⟨rid', p', mt⟩ := n.seat
    · exact absurd (no.symm.trans p) (by simp)
    obtain rfl : rid' = rid := Option.some.inj (p'.symm.trans p)
    have key (i) (h : stored r s₀ m rid' i) : ∃ y, namedOn d.1 rid' = some y ∧
        (m.keys i (kidOf r s₀ rid')).getD 0 = truePoints (S.J (S.K.expandA r)) (S.K.expandA r) s₀ y i := by
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h
      obtain ⟨y, κ, hy, hκ, -, rfl⟩ := kept.keys i _ q hq
      obtain rfl := Option.some.inj (hκ.symm.trans (n.twin.plant _ p).1)
      exact ⟨y, hy, by rw [hq]; rfl⟩
    have st := M.step rid' _ _ _ _ (fun i => (m.keys i (kidOf r s₀ rid')).getD 0) x mt (fun y hy i h => by
      obtain ⟨y', hy', e⟩ := key i h
      obtain rfl := Option.some.inj (hy'.symm.trans hy)
      exact e) (by
      rcases x with x | x
      · trivial
      simp only [Memory.Takes] at takes
      have : ∃ i, stored r s₀ m rid' i := by
        cases e : x.party <;> rw [e] at takes
        exacts [takes.imp fun _ h => h.2, ⟨_, takes⟩]
      obtain ⟨i, hi⟩ := this
      obtain ⟨y, hy, -⟩ := key i hi
      exact ⟨by simp [hy], fun j hj => by rw [Option.mem_def.1 hj] at takes; exact takes⟩)
    rw [named]
    simp only [Family.call, PMF.map_comp]
    refine Coupled.map (st.mono ?_ le_rfl le_rfl)
    rintro a a' ⟨e, mt⟩
    refine ⟨e, trivial, rfl, n.tape, n.twin, fun j hj => ?_, .inr ⟨rid', p, by simpa using mt⟩⟩
    have c : j ≠ kidOf r s₀ rid' := fun c => hj (c ▸ ⟨rfl, rfl, p⟩)
    simpa [update_of_ne c] using n.worlds j hj
  · simp only [low, lowOn, ord]
    rw [dif_neg e]
    have keys : (fun i => (m'.keys i kid).getD 0) = fun i => (m.keys i kid).getD 0 := by
      funext i
      by_cases c : d.1.2[k]? = some kid.1
      · have : m.keys i kid = none := by
          by_contra h
          obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h
          obtain ⟨y, κ, -, hκ, e', -⟩ := kept.keys i _ q hq
          obtain rfl := Option.some.inj (hκ.symm.trans (n.twin.plant _ c).1)
          exact e ⟨congrArg Prod.fst e', congrArg Prod.snd e', c⟩
        rw [this, (same i kid).1.2 this]
      · rw [(same i kid).2 c]
    simp only [Family.call, PMF.map_comp, keys, show w' kid = w kid from n.worlds kid e]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro r _ rfl
    refine ⟨rfl, trivial, rfl, n.tape, n.twin, fun j hj => ?_, n.seat.imp id fun ⟨rid, p, mt⟩ => ⟨rid, p, ?_⟩⟩
    · by_cases c : j = kid
      · subst c; simp
      · simpa [update_of_ne c] using n.worlds j hj
    · have c : kidOf rho s₀ rid ≠ kid := fun c => e (c ▸ ⟨rfl, rfl, p⟩)
      simpa [update_of_ne c] using mt
end ExactSeeds.SlotBatch.Joined.Proof.Keys
