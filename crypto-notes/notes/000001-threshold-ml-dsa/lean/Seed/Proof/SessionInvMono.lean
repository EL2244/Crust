import Seed.Proof.SessionPath
/-! # Facts of the invariant that later states keep -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

variable {π ρ : Pr} {i j : F}

/-- A function of a member that reads the join list, the held posts and the counted posts alone. -/
theorem congr5 {τ : Types} {β : Type} (f : Member p τ → β)
    (hf : ∀ m, f m = f { joins := m.joins, held := m.held, counted := m.counted }) {m m' : Member p τ}
    (h : m.Ext m') (h5 : 5 ≤ m.rank) : f m' = f m := by
  rw [hf m, hf m', h.joins (by omega), h.held (by omega), h.counted h5]
theorem congr6 {τ : Types} {β : Type} (f : Member p τ → β)
    (hf : ∀ m, f m = f { joins := m.joins, held := m.held, counted := m.counted, files := m.files })
    {m m' : Member p τ} (h : m.Ext m') (h6 : 6 ≤ m.rank) : f m' = f m := by
  rw [hf m, hf m', h.joins (by omega), h.held (by omega), h.counted (by omega), h.files h6]

theorem State.Le.run (h : σ.Le σ') (h2 : 2 ≤ (σ.mem π).rank) : σ'.run π = σ.run π := by
  rw [State.run, State.run, (h.mem π).joins h2]
theorem State.Le.C (h : σ.Le σ') (r : w.τ.Run) : σ.C r ⊆ σ'.C r := exposedIn_mono h.exposed
theorem At.mono (h : σ.Le σ') (a : At σ ρ r j) : At σ' ρ r j :=
  ⟨(h.run a.2.2).trans a.1, a.2.1, a.2.2.trans (h.mem ρ).rank⟩
theorem Peer.mono (h : σ.Le σ') (h6 : 6 ≤ (σ.mem π).rank) (a : Peer σ π ρ j) : Peer σ' π ρ j := by
  refine ⟨?_, a.2.1.trans (h.mem ρ).rank, ?_, ?_⟩
  · rw [h.run (by omega)]; exact a.1.mono h
  · rw [(h.mem ρ).counted (by have := a.2.1; omega), (h.mem π).counted (by omega), a.2.2.1]
  · rw [(h.mem ρ).files a.2.1, (h.mem π).files h6, a.2.2.2]
theorem rank_of_held (hi : Inv z σ) {x} (h : (σ.mem ρ).held i = some x) : 3 ≤ (σ.mem ρ).rank := by
  by_contra hn
  rw [(hi.good ρ).held0 (by omega)] at h
  cases h
theorem rank_of_coin (hi : Inv z σ) {g} (h : (σ.mem ρ).coin = some g) : 8 ≤ (σ.mem ρ).rank :=
  (hi.good ρ).coin0.1 (by simp [h])
theorem Goods.mono (hi : Inv z σ) (h : σ.Le σ') {d n} (a : Goods r σ i d n) : Goods r σ' i d n := by
  obtain ⟨J, h1, h2, h3⟩ := a
  refine ⟨J, h1, h2, fun j hj => (h3 j hj).imp (fun a => h.C r a) fun ⟨ρ, y, a, b⟩ => ⟨ρ, y, a.mono h, ?_⟩⟩
  rw [(h.mem ρ).held (rank_of_held hi b), b]
theorem Decoded.mono (h : σ.Le σ') (h6 : 6 ≤ (σ.mem π).rank) {W : F → F} {Q Q' : Pr → F → Prop}
    (hQ : ∀ ρ a, 6 ≤ (σ.mem ρ).rank → Q ρ a → Q' ρ a) (a : Decoded σ π W Q) : Decoded σ' π W Q' := by
  obtain ⟨h1, J, h2, h3⟩ := a
  refine ⟨h1, J, h2, fun j hj => (h3 j hj).imp (fun a => ?_) fun ⟨ρ, a, b⟩ => ⟨ρ, a.mono h h6, hQ ρ _ a.2.1 b⟩⟩
  rw [h.run (by omega)]
  exact h.C _ a

section Fixed
variable (h : σ.Le σ') (h5 : 5 ≤ (σ.mem ρ).rank)
include h h5
theorem whole_eq : Whole (w.env z ρ) (σ'.mem ρ) = Whole (w.env z ρ) (σ.mem ρ) :=
  congr5 (Whole (w.env z ρ)) (fun _ => rfl) (h.mem ρ) h5
theorem coinPoint_eq : coinPoint z σ' ρ = coinPoint z σ ρ :=
  congr5 (fun m => ∑ i ∈ dealers (w.env z ρ) m, ((share m i).getD 0).2) (fun _ => rfl) (h.mem ρ) h5
theorem dealers_later : dealers (w.env z ρ) (σ'.mem ρ) = dealers (w.env z ρ) (σ.mem ρ) :=
  congr5 (dealers (w.env z ρ)) (fun _ => rfl) (h.mem ρ) h5
theorem missing_later : missing (w.env z ρ) (σ'.mem ρ) = missing (w.env z ρ) (σ.mem ρ) :=
  congr5 (missing (w.env z ρ)) (fun _ => rfl) (h.mem ρ) h5
theorem fileOf_eq : fileOf w.plan (w.env z ρ) (σ'.mem ρ) = fileOf w.plan (w.env z ρ) (σ.mem ρ) :=
  congr5 (fileOf w.plan (w.env z ρ)) (fun _ => rfl) (h.mem ρ) h5
theorem countedCtx_eq : countedCtx w.plan (w.env z ρ) (σ'.mem ρ) = countedCtx w.plan (w.env z ρ) (σ.mem ρ) :=
  congr5 (countedCtx w.plan (w.env z ρ)) (fun _ => rfl) (h.mem ρ) h5
theorem slices_eq : slices w.plan (w.env z ρ) (σ'.mem ρ) = slices w.plan (w.env z ρ) (σ.mem ρ) :=
  congr5 (slices w.plan (w.env z ρ)) (fun _ => rfl) (h.mem ρ) h5
theorem shownOf_eq : shownOf w.plan (w.env z ρ) (σ'.mem ρ) = shownOf w.plan (w.env z ρ) (σ.mem ρ) :=
  congr5 (shownOf w.plan (w.env z ρ)) (fun _ => rfl) (h.mem ρ) h5
end Fixed
theorem echoCtx_eq (h : σ.Le σ') (h6 : 6 ≤ (σ.mem ρ).rank) :
    echoCtx w.plan (w.env z ρ) (σ'.mem ρ) = echoCtx w.plan (w.env z ρ) (σ.mem ρ) :=
  congr6 (echoCtx w.plan (w.env z ρ)) (fun _ => rfl) (h.mem ρ) h6

theorem Said.mono (hi : Inv z σ) (h : σ.Le σ') {c b} (a : Said z σ π c b) : Said z σ' π c b := by
  have hr := (h.mem π).rank
  cases b with
  | join ek vk => exact a
  | deal d =>
    obtain ⟨a1, a2, a3⟩ := a
    exact ⟨a1.trans hr, by rw [h.run a1]; exact a2, by rw [h.run a1]; exact a3⟩
  | state x =>
    obtain ⟨a1, a2, a3⟩ := a
    refine ⟨a1.trans hr, by rw [h.run (by omega)]; exact a2, ?_⟩
    rw [h.run (by omega), (h.mem π).held a1]
    exact a3
  | answer y =>
    obtain ⟨a1, a2, a3⟩ := a
    refine ⟨a1.trans hr, by rw [h.run (by omega)]; exact a2, ?_⟩
    rw [h.run (by omega)]
    exact fun j c o e => ⟨(a3 j c o e).1, h.C _ (a3 j c o e).2⟩
  | file y =>
    obtain ⟨a1, a2, a3⟩ := a
    exact ⟨a1.trans hr, by rw [countedCtx_eq h a1]; exact a2, by rw [fileOf_eq h a1]; exact a3⟩
  | echo => exact ⟨a.1.trans hr, by rw [echoCtx_eq h a.1]; exact a.2⟩
  | coin y =>
    obtain ⟨a1, a2, a3⟩ := a
    refine ⟨a1.trans hr, by rw [echoCtx_eq h (by omega)]; exact a2, ?_⟩
    rw [whole_eq h (by omega), coinPoint_eq h (by omega)]
    exact a3
  | spread y =>
    obtain ⟨a1, a2, g, a3, a4⟩ := a
    refine ⟨a1.trans hr, by rw [echoCtx_eq h (by omega)]; exact a2, g, ((h.mem π).coin a1).trans a3, ?_⟩
    rw [whole_eq h (by omega), slices_eq h (by omega), shownOf_eq h (by omega)]
    exact a4
  | gather y =>
    obtain ⟨a1, a2, a3⟩ := a
    refine ⟨a1.trans hr, by rw [echoCtx_eq h (by omega)]; exact a2, fun y' hy col => ?_⟩
    obtain ⟨W, b1, b2⟩ := a3 y' hy col
    refine ⟨W, b1, b2.mono h (by omega) fun ρ a h6 ⟨c1, g, sl, c2, c3, c4⟩ => ⟨?_, g, sl, ?_, ?_, c4⟩⟩
    · rwa [whole_eq h (by omega)]
    · exact ((h.mem ρ).coin (rank_of_coin hi c2)).trans c2
    · rwa [slices_eq h (by omega)]
  | «show» t => exact ⟨a.1.trans hr, a.2.1, ((h.mem π).table a.1).trans a.2.2⟩

/-! The parts of Good, each on its own. -/
variable (z σ π)
def GZero : Prop := ((σ.mem π).rank < 2 → (σ.mem π).joins = fun _ => none) ∧
  ((σ.mem π).rank < 3 → (σ.mem π).held = fun _ => none) ∧ ((σ.mem π).rank < 5 → (σ.mem π).counted = fun _ => none) ∧
  ((σ.mem π).rank < 6 → (σ.mem π).files = fun _ => none) ∧ ((σ.mem π).passed = true ↔ 7 ≤ (σ.mem π).rank) ∧
  ((σ.mem π).coin.isSome ↔ 8 ≤ (σ.mem π).rank) ∧ ((σ.mem π).table.isSome ↔ 10 ≤ (σ.mem π).rank)
def GJoins : Prop := (σ.mem π).joins (w.point π) = some (w.keys π) ∧ w.Live (σ.run π) (w.point π) ∧
  ∀ j x, (σ.mem π).joins j = some x → j ∈ p.committee (w.attempt π) ∧ (p.party (w.attempt π) j ∈ σ.book.corrupt ∨
    ∃ ρ, w.attempt ρ = w.attempt π ∧ w.point ρ = j ∧ x = w.keys ρ)
def GHeld : Prop := ∀ i d o, (σ.mem π).held i = some (d, o) → i ∈ w.membersOf (σ.run π) ∧
  (i ∈ σ.C (σ.run π) ∨ d = hdealing z (σ.run π) i) ∧
  (i = w.point π → d = hdealing z (σ.run π) i ∧ o = some (hshare z (σ.run π) i i).1) ∧
  (i ≠ w.point π → ∀ y ∈ o, accepted z (σ.run π) i (w.point π) d = some y)
def GTally : Prop := ∀ i d o, (σ.mem π).held i = some (d, o) → Goods (σ.run π) σ i d ((σ.mem π).tally i).1
def GCounted : Prop := (∀ i d, (σ.mem π).counted i = some d →
  (∃ o, (σ.mem π).held i = some (d, o)) ∧ Goods (σ.run π) σ i d (p.T (w.attempt π))) ∧
  p.T (w.attempt π) ≤ #(dealers (w.env z π) (σ.mem π))
def GFiles : Prop := (∀ h y, (σ.mem π).files h = some y → h ∈ w.membersOf (σ.run π) ∧
  missing (w.env z π) (σ.mem π) ≠ ∅ ∧
  dom (p := p) (w.attempt π) y = missing (w.env z π) (σ.mem π) ∧ (h ∈ σ.C (σ.run π) ∨ ∃ ρ, At σ ρ (σ.run π) h ∧
    5 ≤ (σ.mem ρ).rank ∧ (σ.mem ρ).counted = (σ.mem π).counted ∧ y = fileOf w.plan (w.env z ρ) (σ.mem ρ))) ∧
  (missing (w.env z π) (σ.mem π) ≠ ∅ → #(dom (p := p) (w.attempt π) (σ.mem π).files) = 2 * p.f (w.attempt π) + 1)
def GEchoes : Prop := ∃ J ⊆ w.membersOf (σ.run π), p.T (w.attempt π) ≤ #J ∧
  ∀ j ∈ J, j ∈ σ.C (σ.run π) ∨ ∃ ρ, Peer σ π ρ j
def GCoin : Prop := ∀ g ∈ (σ.mem π).coin, ∀ l, ∃ W, g l = W 0 ∧
  Decoded σ π W fun ρ a => Whole (w.env z ρ) (σ.mem ρ) ∧ coinPoint z σ ρ l = a ∧ 7 ≤ (σ.mem ρ).rank
def GShown : Prop := if missing (w.env z π) (σ.mem π) = ∅ then (σ.mem π).shown = 0 else ∀ y,
  Decoded σ π (fun x => (σ.mem π).shown x y) fun ρ a => Whole (w.env z ρ) (σ.mem ρ) ∧
    ∃ g, (σ.mem ρ).coin = some g ∧ shownOf w.plan (w.env z ρ) (σ.mem ρ) g y = a
def GTable : Prop := ∀ t ∈ (σ.mem π).table, ∃ g, ∃ W : F → Col → F, (σ.mem π).coin = some g ∧
  t = tableOf w.plan (w.env z π) (σ.mem π) g (w.base.unflat (w.attempt π) (Session.dealers (w.env z π) (σ.mem π))
    fun l => W (-((l.val : F) + 1))) ∧
  ∀ col, Decoded σ π (W · col) fun ρ a => ∃ c y, (ρ, c, .gather (some y)) ∈ σ.log ∧ y col = a
variable {z σ π}

/-- A later state of π is good if the parts that it has newly fixed are. -/
theorem good_extend (hi : Inv z σ) (h : σ.Le σ') (h0 : GZero σ' π)
    (h2 : (σ.mem π).rank < 2 → 2 ≤ (σ'.mem π).rank → GJoins σ' π)
    (h3 : (σ.mem π).rank < 3 → 3 ≤ (σ'.mem π).rank → GHeld z σ' π) (h4 : (σ'.mem π).rank = 4 → GTally σ' π)
    (h5 : (σ.mem π).rank < 5 → 5 ≤ (σ'.mem π).rank → GCounted z σ' π)
    (h6 : (σ.mem π).rank < 6 → 6 ≤ (σ'.mem π).rank → GFiles z σ' π)
    (h7 : (σ.mem π).rank < 7 → 7 ≤ (σ'.mem π).rank → GEchoes σ' π)
    (h8 : (σ.mem π).rank < 8 → 8 ≤ (σ'.mem π).rank → GCoin z σ' π)
    (h9 : (σ.mem π).rank < 9 → 9 ≤ (σ'.mem π).rank → GShown z σ' π)
    (h10 : (σ.mem π).rank < 10 → 10 ≤ (σ'.mem π).rank → GTable z σ' π) : Good z σ' π := by
  have g := hi.good π
  have e := h.mem π
  have hr := e.rank
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := h0
  have c5 : 5 ≤ (σ'.mem π).rank → GCounted z σ' π := fun a => by
    refine (lt_or_ge (σ.mem π).rank 5).elim (h5 · a) fun b => ?_
    unfold GCounted
    rw [h.run (by omega), e.counted b, e.held (by omega), dealers_later h b]
    exact ⟨fun i d x => ⟨(g.counted i d x).1, (g.counted i d x).2.mono hi h⟩, g.dealers b⟩
  have c6 : 6 ≤ (σ'.mem π).rank → GFiles z σ' π := fun a => by
    refine (lt_or_ge (σ.mem π).rank 6).elim (h6 · a) fun b => ?_
    unfold GFiles
    rw [h.run (by omega), e.counted (by omega), e.files b, missing_later h (by omega)]
    refine ⟨fun j y x => ?_, g.listed b⟩
    obtain ⟨x1, x2, x3, x4⟩ := g.files j y x
    refine ⟨x1, x2, x3, x4.imp (fun a => h.C _ a) fun ⟨ρ, y1, y2, y3, y4⟩ =>
      ⟨ρ, y1.mono h, y2.trans (h.mem ρ).rank, ((h.mem ρ).counted y2).trans y3, ?_⟩⟩
    rwa [fileOf_eq h y2]
  refine ⟨z1, z2, z3, z4, z5, z6, z7, fun a => ?_, ?_, h4, fun i d x => ?_, fun a => (c5 a).2, fun j y x => ?_,
    fun a => (c6 a).2, fun a => ?_, fun c x => ?_, fun a => ?_, fun t x => ?_⟩
  · refine (lt_or_ge (σ.mem π).rank 2).elim (h2 · a) fun b => ?_
    rw [h.run b, e.joins b]
    obtain ⟨x1, x2, x3⟩ := g.joins b
    exact ⟨x1, x2, fun j x y => ⟨(x3 j x y).1, (x3 j x y).2.imp_left fun a => h.corrupt a⟩⟩
  · intro i d o x
    have a : 3 ≤ (σ'.mem π).rank := by
      by_contra hn
      rw [z2 (by omega)] at x
      cases x
    refine (lt_or_ge (σ.mem π).rank 3).elim (fun b => h3 b a i d o x) fun b => ?_
    rw [e.held b] at x
    rw [h.run (by omega)]
    obtain ⟨x1, x2, x3, x4⟩ := g.held i d o x
    exact ⟨x1, x2.imp_left fun a => h.C _ a, x3, x4⟩
  · refine (c5 ?_).1 i d x
    by_contra hn
    rw [z3 (by omega)] at x
    cases x
  · refine (c6 ?_).1 j y x
    by_contra hn
    rw [z4 (by omega)] at x
    cases x
  · refine (lt_or_ge (σ.mem π).rank 7).elim (h7 · a) fun b => ?_
    obtain ⟨J, x1, x2, x3⟩ := g.echoes b
    rw [h.run (by omega)]
    exact ⟨J, x1, x2, fun j hj => (x3 j hj).imp (fun a => h.C _ a) fun ⟨ρ, y⟩ => ⟨ρ, y.mono h (by omega)⟩⟩
  · have a := z6.1 (by rw [Option.mem_def.1 x]; rfl)
    refine (lt_or_ge (σ.mem π).rank 8).elim (fun b => h8 b a c x) fun b l => ?_
    rw [e.coin b] at x
    obtain ⟨W, x1, x2⟩ := g.coin c x l
    refine ⟨W, x1, x2.mono h (by omega) fun ρ a h6 y => ?_⟩
    rw [whole_eq h (by omega), coinPoint_eq h (by omega)]
    exact ⟨y.1, y.2.1, y.2.2.trans (h.mem ρ).rank⟩
  · refine (lt_or_ge (σ.mem π).rank 9).elim (h9 · a) fun b => ?_
    have x := g.shown b
    rw [missing_later h (by omega), e.shown b]
    split_ifs at x ⊢ with hm
    · exact x
    · refine fun y => (x y).mono h (by omega) fun ρ a h6 ⟨y1, c, y2, y3⟩ => ⟨?_, c, ?_, ?_⟩
      · rwa [whole_eq h (by omega)]
      · exact ((h.mem ρ).coin (rank_of_coin hi y2)).trans y2
      · rwa [shownOf_eq h (by omega)]
  · have a := z7.1 (by rw [Option.mem_def.1 x]; rfl)
    refine (lt_or_ge (σ.mem π).rank 10).elim (fun b => h10 b a t x) fun b => ?_
    rw [e.table b] at x
    obtain ⟨c, W, x1, x2, x3⟩ := g.table t x
    refine ⟨c, W, (e.coin (by omega)).trans x1, ?_, fun col => (x3 col).mono h (by omega)
      fun ρ a _ ⟨c, y, y1, y2⟩ => ⟨c, y, h.log y1, y2⟩⟩
    have : ∀ m : Member p w.τ, tableOf w.plan (w.env z π) m c = tableOf w.plan (w.env z π)
        { joins := m.joins, counted := m.counted, files := m.files, shown := m.shown } c := fun _ => rfl
    rw [dealers_later h (by omega), this, e.joins (by omega), e.counted (by omega), e.files (by omega),
      e.shown (by omega), ← this]
    exact x2

theorem Good.zero (g : Good z σ π) : GZero σ π :=
  ⟨g.joins0, g.held0, g.counted0, g.files0, g.passed, g.coin0, g.table0⟩
/-- A process that did not move stays good. -/
theorem good_same (hi : Inv z σ) (h : σ.Le σ') (e : σ'.mem π = σ.mem π) : Good z σ' π := by
  refine good_extend hi h (by unfold GZero; rw [e]; exact (hi.good π).zero) ?_ ?_ (fun a i d o x => ?_)
    ?_ ?_ ?_ ?_ ?_ ?_
  case refine_3 =>
    rw [e] at a x ⊢
    rw [h.run (by omega)]
    exact ((hi.good π).tally a i d o x).mono hi h
  all_goals rw [e]; omega

/-! Runs and exposure. -/
theorem keys_inj {a b : Pr} (h : w.keys a = w.keys b) : a = b := Sum.inl.inj (Prod.ext_iff.1 h).2
theorem At.joins (hi : Inv z σ) (a : At σ ρ r j) :
    r.2 j = some (w.keys ρ) ∧ w.attempt ρ = r.1 ∧ j ∈ p.committee r.1 := by
  obtain ⟨rfl, rfl, a⟩ := a
  obtain ⟨x1, -, x3⟩ := (hi.good ρ).joins a
  exact ⟨x1, rfl, (x3 _ _ x1).1⟩
theorem At.mem_exposedIn (hi : Inv z σ) (a : At σ ρ r j) (X : Finset Pr) : j ∈ w.exposedIn X r ↔ ρ ∈ X := by
  obtain ⟨x1, x2, x3⟩ := a.joins hi
  unfold exposedIn
  rw [mem_filter]
  refine ⟨fun ⟨_, x, hx, hn⟩ => ?_, fun hX => ⟨x3, _, x1, fun ⟨π, y1, _, _, y4⟩ => y1 (keys_inj y4 ▸ hX)⟩⟩
  by_contra hX
  exact hn ⟨ρ, hX, x2, a.2.1, Option.some.inj ((Option.mem_def.1 hx).symm.trans x1)⟩
/-- A post that counts after the join comes from a member, which is exposed or signed it. -/
theorem counts_cases (hi : Inv z σ) (h2 : 2 ≤ (σ.mem π).rank) {b} (hc : Counts z σ π j b) :
    j ∈ w.membersOf (σ.run π) ∧ (j ∈ σ.C (σ.run π) ∨ ∃ ρ, w.point ρ = j ∧
      (ρ, context w.plan (w.env z π) (σ.mem π), b) ∈ σ.log) := by
  unfold Counts at hc
  rw [if_neg fun e => by simp [Member.rank, e, Step.rank] at h2] at hc
  obtain ⟨x, hx, hc⟩ := hc
  have hj := (((hi.good π).joins h2).2.2 j x hx).1
  refine ⟨mem_filter.2 ⟨hj, by rw [show (σ.run π).2 j = some x from hx]; rfl⟩, ?_⟩
  by_cases hC : j ∈ σ.C (σ.run π)
  · exact .inl hC
  · have : ∃ π' ∉ σ.book.exposed, w.attempt π' = (σ.run π).1 ∧ w.point π' = j ∧ x = w.keys π' := by
      by_contra hn
      exact hC (mem_filter.2 ⟨hj, x, hx, hn⟩)
    obtain ⟨π', y1, -, -, rfl⟩ := this
    exact .inr ⟨π', (hc π' rfl).resolve_left y1⟩
end Seed.Session.Frame
