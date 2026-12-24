import Seed.Proof.PhaseReplay
/-! # What a replay finds -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}
open Seed.Uq
variable {j : F} {m : Member F w.τ} {x : Step → F → Option (Got F w.τ)}

theorem memf {p : F → Prop} {_ : DecidablePred p} {s : Finset F} {a : F} (h : a ∈ s.filter p) : a ∈ s ∧ p a :=
  mem_filter.1 h
theorem emptyf {p : F → Prop} {_ : DecidablePred p} {s : Finset F} (h : s.filter p = ∅) {a : F} (ha : a ∈ s) : ¬ p a :=
  filter_eq_empty_iff.1 h ha
/-- The post of i on the board. -/
def bv (σ : w.State) (n : w.τ.Name) (s : Step) (i : F) : Option (Body F w.τ) := (σ.board n s).bind (· i)
def AllIn (r : w.τ.Run) (v : Step → F → Option (Body F w.τ)) : Prop :=
  ∀ i ∈ w.act r.1, ∃ d, v .deal i = some (.deal d) ∧
    ∀ l ∈ w.act r.1, ∃ y, v .state l = some (.state y) ∧ y i = some (true, (r, i, d))
def Joined (r : w.τ.Run) (v : F → Option (Body F w.τ)) : Prop :=
  (∀ i ∉ w.act r.1, r.2 i = none) ∧ ∀ i ∈ w.act r.1, v i = (r.2 i).map (Body.join (τ := w.τ))
def resOf (n : w.τ.Name) (v : F → Option (Body F w.τ)) (i : F) : Option (Slice F w.τ) :=
  if i ∈ w.act n then match v i with | some (.gather (some (_, y))) => y | _ => none else none
/-- Why a party signs void on a timely log. -/
def Why (σ : w.State) (n : w.τ.Name) : Prop := (σ.board n .join).isSome ∧ ((∃ i ∈ w.act n, ∀ ek, bv σ n .join i ≠ some
    (.join ek)) ∨
  ((σ.board n .deal).isSome ∧ (σ.board n .state).isSome ∧
    ∃ r : w.τ.Run, r.1 = n ∧ Joined r (bv σ n .join) ∧ ¬ AllIn r (bv σ n)) ∨
  ((σ.board n .gather).isSome ∧ w.base.decCol none (resOf n (bv σ n .gather)) = none))

structure FairM (z : w.Draws) (σ : w.State) (j : F) (m : Member F w.τ) : Prop where
  twice : m.twice ⊆ σ.exposed
  named : ∀ y ∈ m.found, y.1 ⊆ σ.exposed
  out : ¬ w.base.timely → m.out ⊆ w.first ∪ σ.exposed
  held : w.base.timely → ¬ σ.late → 3 ≤ m.rank → ∀ i d, m.body .deal i = some (.deal d) ↔ m.held i = some d
  joined : w.base.timely → ¬ σ.late → m.joins.isSome → ∀ i ∈ active w.plan m,
    m.body .join i = ((runOf w.plan m).2 i).map (Body.join (τ := w.τ))
  why0 : w.base.timely → ¬ σ.late → m.joins = none → 2 ≤ m.rank →
    ∃ i ∈ active w.plan m, ∀ ek, m.body .join i ≠ some (.join ek)
  back : w.base.timely → ¬ σ.late → ∀ i d, m.held i = some d → m.shares i = acc z (runOf w.plan m) i j d
  proc : w.base.timely → ¬ σ.late → ∀ s, Proc m s → (σ.board (nameOf w.plan m) s).isSome ∧
    ∀ i ∈ active w.plan m, m.body s i = bv σ (nameOf w.plan m) s i
  why : w.base.timely → ¬ σ.late → m.joins.isSome → 4 ≤ m.rank → m.values = none → ¬ AllIn (runOf w.plan m) m.body
  blamed : w.base.timely → ¬ σ.late → ∀ y ∈ m.found,
    (#(w.first ∪ σ.corrupt) ≤ f → y ≠ (∅, ∅)) ∧ y.2 ⊆ σ.corrupt
  among : m.twice ⊆ active w.plan m
  first : w.first ⊆ m.out
  left : w.base.timely → ¬ σ.late → m.out ⊆ w.first ∪ σ.corrupt ∧
    (#(w.first ∪ σ.corrupt) ≤ f → m.batch.val ≤ #(m.out \ w.first))
  cur : w.base.timely → ¬ σ.late → ∀ s, m.last = some s → s ≠ .decide → ∀ i b, m.body s i = some b →
    bv σ (nameOf w.plan m) s i = some b
  ctx : w.base.timely → ∀ s i c b, m.seen s i = some (c, b) → c = context w.plan m s
  allin : w.base.timely → ¬ σ.late → m.values.isSome → AllIn (runOf w.plan m) m.body
  bare : w.base.timely → ∀ s, s = .spread ∨ s = .gather → ∀ i, (m.seen s i).isSome → m.values.isSome
structure Fair (z : w.Draws) (σ : w.State) : Prop where
  mem : ∀ j, FairM z σ j (σ.mem j)
  full : ¬ σ.late → ∀ n s, s ≠ .decide → (σ.board n s).isSome → ∀ i ∈ w.act n, i ∉ σ.corrupt → (bv σ n s i).isSome
  voids : w.base.timely → ¬ σ.late → ∀ j n, (j, .name n, .decide none) ∈ σ.log → Why σ n
  states : ¬ σ.late → ∀ j r y, (j, .run r, .state y) ∈ σ.log → (σ.board r.1 .deal).isSome ∧
    ∀ i ∈ w.act r.1, ∀ d, bv σ r.1 .deal i = some (.deal d) → ∃ b, y i = some (b, (r, i, d))
  gathers : ¬ σ.late → ∀ j c y, (j, .counted c, .gather y) ∈ σ.log → (σ.board c.1.1 .spread).isSome ∧
    ∀ hs : F → Option (F → w.τ.SliceD), (∀ i ∉ w.act c.1.1, hs i = none) →
      (∀ i ∈ w.act c.1.1, ∃ u, hs i = some u ∧ bv σ c.1.1 .spread i = some (.spread u)) → ∃ u, y = some ((c, hs), u)

theorem Heard.seed (h : Inv z σ) (hx : Heard σ m x) {i : F} (hi : i ∉ σ.exposed) {s}
    (e : seedsIn w.plan m x i = some s) : s = w.seed (nameOf w.plan m) i := by
  unfold seedsIn at e
  split_ifs at e
  cases e' : x .reveal i with
  | none => rw [e'] at e; cases e
  | some u =>
    obtain ⟨u, v⟩ := u
    have k := hx _ _ _ e'
    have k2 := h.log _ _ _ (k.2.resolve_left hi)
    rw [e'] at e
    cases u <;> first | exact k2.elim | cases k.1
    cases e
    exact k2.1
theorem Good.said (h : Inv z σ) (hg : Good z σ j m) {s i c b} (hi : i ∉ σ.exposed) (e : m.seen s i = some (c, b)) :
    b.step = s ∧ (i, c, b) ∈ σ.log ∧ Said z σ i c b ∧ SeenIn w m s c :=
  let ⟨h1, _, _, h2, h3⟩ := hg.seen s i c b e
  ⟨h1, h2.resolve_left hi, h.log _ _ _ (h2.resolve_left hi), h3⟩
theorem SeenIn.name {s c} (h : SeenIn w m s c) : w.nameIn c = some (nameOf w.plan m) := by
  cases s <;> simp only [SeenIn] at h
  all_goals first
    | (rw [h]; rfl)
    | (rw [h.2]; rfl)
    | (obtain ⟨-, cc, rfl, e⟩ := h; exact congrArg (fun r : w.τ.Run => some r.1) e)
/-- A note marks exposed and active parties alone. -/
theorem twice_note (h : Inv z σ) (hg : Good z σ j m) {X : Inbox F w.τ} (hX : Signs σ X) {c s} (hc : SeenIn w m s c)
    (a : m.twice ⊆ σ.exposed ∧ m.twice ⊆ active w.plan m) :
    (note w.plan m X c s).twice ⊆ σ.exposed ∧ (note w.plan m X c s).twice ⊆ active w.plan (note w.plan m X c s) := by
  refine ⟨union_subset a.1 fun i hi => by_contra fun hx => ?_, union_subset a.2 fun _ a => (memf a).1⟩
  obtain ⟨-, u, hu, ⟨v, hv, ne⟩ | ⟨⟨c', v⟩, hv, ne⟩⟩ := memf hi <;> obtain ⟨k1, k2⟩ := hX.1 _ _ _ _ hu
  · obtain ⟨k3, k4⟩ := hX.2 _ _ _ _ hv
    exact ne (h.once i _ _ _ _ (k2.resolve_left hx) (k4.resolve_left hx) (k1.trans k3.symm) rfl).2
  · obtain ⟨k3, k4, -, k5⟩ := hg.said h hx hv
    have := h.once i _ _ _ _ (k2.resolve_left hx) k4 (k1.trans k3.symm) (by rw [hc.name, k5.name])
    exact ne (Prod.ext this.1 this.2)
theorem twice_catchUp (h : Inv z σ) (hg : Good z σ j m) {X : Inbox F w.τ} (hX : Signs σ X) (hl : m.last = some .reveal)
    (a : m.twice ⊆ σ.exposed ∧ m.twice ⊆ active w.plan m) : (catchUp w.plan m X).twice ⊆ σ.exposed ∧
      (catchUp w.plan m X).twice ⊆ active w.plan (catchUp w.plan m X) :=
  (hg.catchUp_ind hX hl (fun n => n.twice ⊆ σ.exposed ∧ n.twice ⊆ active w.plan n) a
    (fun _ _ _ g hc p => twice_note h g hX hc p) fun _ => id).2
/-- After a deadline a catch-up notes results, decisions and second posts, and does nothing else. -/
theorem catchUp_timely (ht : w.base.timely) (m : Member F w.τ) (X : Inbox F w.τ) :
    Amends m (catchUp w.plan m X) ∧ (∀ s ≠ .decide, s ≠ .gather → (catchUp w.plan m X).seen s = m.seen s) ∧
      ∀ i v, m.seen .gather i = some v → (catchUp w.plan m X).seen .gather i = some v := by
  obtain ⟨J, k, a⟩ := catchUp_keeps m X
  have l : ∀ {n : Member F w.τ} {c s}, (late w.plan n X c s).seen = n.seen := late_timely ht
  have l' : ∀ s ≠ .decide, ∀ c, (note w.plan (late w.plan m X c .join) X c .decide).seen s = m.seen s :=
    fun s hs c => (note_other hs).trans (congrFun l s)
  rcases catchUp_cases m X with ⟨c, e⟩ | ⟨c, e⟩
  · exact e ▸ ⟨late₁ m X _ _ _ _, fun s hs _ => l' s hs _, fun i v b => (congrFun (l' .gather nofun _) i).trans b⟩
  · cases k (Option.isSome_iff_ne_none.2 fun b => (c b).1 ht)
    refine ⟨a, fun s hs hs' => ?_, fun i v b => ?_⟩ <;> rw [e]
    · rw [note_other hs', l, l, l]; exact l' s hs _
    · refine note_keeps ?_
      rw [l, l, l]; exact (congrFun (l' .gather nofun _) i).trans b
theorem trueShare_eq {sd : F → Option A.Bs} {i l : F} {s} (hi : sd i = some s)
    (hl : sd l = some (w.seed (nameOf w.plan m) l)) :
    trueShare w.plan (raw z) m sd l i = acc z (runOf w.plan m) i l (tdeal z (runOf w.plan m) i s) := by
  unfold trueShare acc
  rw [hi, hl]
  by_cases e : i = l
  · subst e
    cases hi.symm.trans hl
    exact (if_pos rfl).trans (if_pos rfl).symm
  · exact (if_neg e).trans (if_neg e).symm
theorem first_of {sd two} (h0 : stage0 w.plan (raw z) m sd two = (∅, ∅, ∅)) :
    firstCmp w.plan (raw z) m sd = (∅, ∅, ∅) := Prod.ext (union_eq_empty.1 (congrArg (·.1) h0)).2 (congrArg (·.2) h0)
theorem seeds_of {sd two} (h0 : stage0 w.plan (raw z) m sd two = (∅, ∅, ∅)) {i : F} (hi : i ∈ active w.plan m) :
    ∃ s, sd i = some s ∧ m.body .join i = some (.join (w.pair (nameOf w.plan m) i s).1) := by
  obtain ⟨y, e1, e2⟩ := compare_empty (first_of h0) hi
  obtain ⟨s, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
  exact ⟨s, e3, by rw [Member.body, e1]; rfl⟩
theorem deals_of {sd} (h1 : stage1 w.plan (raw z) m sd = (∅, ∅, ∅)) {i : F} (hi : i ∈ active w.plan m) :
    ∃ s, sd i = some s ∧ m.body .deal i = some (.deal (tdeal z (runOf w.plan m) i s)) ∧
      (recorded w.plan m).2 i = some (runOf w.plan m, i, tdeal z (runOf w.plan m) i s) ∧
      trueId w.plan (raw z) m sd i = some (runOf w.plan m, i, tdeal z (runOf w.plan m) i s) := by
  obtain ⟨y, e1, e2⟩ := compare_empty h1 hi
  obtain ⟨d, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
  obtain ⟨s, e4, rfl⟩ := Option.map_eq_some_iff.1 e3
  refine ⟨s, e4, by rw [Member.body, e1]; rfl, ?_, by unfold trueId trueDeal; rw [e4]; rfl⟩
  change (if _ then _ else _) = _
  rw [if_pos hi, e1]
  rfl
theorem entry_eq {i l : F} {u} (h : entry m l i = some u) :
    ∃ c y, m.seen .state l = some (c, .state y) ∧ y i = some u := by
  unfold entry at h
  split at h
  · exact ⟨_, _, ‹_›, h⟩
  · cases h
theorem entry_of {sd} (h2 : statements w.plan (raw z) m sd = (∅, ∅, ∅)) {i l : F} (hi : i ∈ active w.plan m)
    (hl : l ∈ active w.plan m) {y} (id : trueId w.plan (raw z) m sd i = some y) : ∃ b, entry m l i = some (b, y) := by
  by_contra c
  exact emptyf (congrArg (·.2.1) h2) hl ⟨i, hi, fun b y' hy e => c ⟨b, by rw [e, Option.some.inj (id.symm.trans hy)]⟩⟩

/-- A replay names exposed parties alone. -/
theorem named_sub (h : Inv z σ) (hg : Good z σ j m) (ht : m.twice ⊆ σ.exposed) {sd two} (h2 : two ⊆ σ.exposed)
    (hsd : ∀ i ∉ σ.exposed, ∀ s, sd i = some s → s = w.seed (nameOf w.plan m) i) :
    (replay w.plan (raw z) m sd two).1 ⊆ σ.exposed := by
  intro l hl
  by_contra hx'
  have sd' := hsd l hx'
  rcases replay_cases w.plan (raw z) m sd two with
    ⟨e, -⟩ | ⟨-, e0, ⟨e, -⟩ | ⟨e1, ⟨e, -⟩ | ⟨e2, -, ⟨e, -⟩ | ⟨-, e⟩⟩⟩⟩ <;> rw [e] at hl
  · rcases mem_union.1 hl with a | a
    · rcases mem_union.1 a with a | a
      · exact hx' ((mem_union.1 a).elim (ht ·) (h2 ·))
      · obtain ⟨-, c, u, a⟩ := memf a
        have := (hg.said h hx' a).2.2.1
        cases c <;> exact this
    · obtain ⟨-, ⟨c, u⟩, hu, v, hv, ne⟩ := memf a
      obtain ⟨s, hv1, rfl⟩ := Option.map_eq_some_iff.1 hv
      obtain ⟨k1, -, k2, rfl⟩ := hg.said h hx' hu
      cases sd' s hv1
      cases u <;> first | exact k2.elim | cases k1
      exact ne (congrArg (fun u => (_, Body.join u)) k2)
  · obtain ⟨-, ⟨c, u⟩, hu, v, hv, ne⟩ := memf hl
    obtain ⟨d, hv1, rfl⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨s, hv2, rfl⟩ := Option.map_eq_some_iff.1 hv1
    obtain ⟨k1, -, k2, -, rfl⟩ := hg.said h hx' hu
    cases sd' s hv2
    cases u <;> first | exact k2.elim | cases k1
    exact ne (congrArg (fun u => (_, Body.deal u)) k2.2.2)
  · obtain ⟨hl, i, -, y, hy0, e2, e3⟩ := memf hl
    obtain ⟨d, hy1, rfl⟩ := Option.map_eq_some_iff.1 hy0
    obtain ⟨s, hy, rfl⟩ := Option.map_eq_some_iff.1 hy1
    obtain ⟨c, u, e4, e5⟩ := entry_eq e2
    obtain ⟨s', hs, -⟩ := seeds_of e0 hl
    cases sd' s' hs
    obtain ⟨-, -, k, -, rfl⟩ := hg.said h hx' e4
    obtain ⟨d, k1, -, k2, -⟩ := k.2.2 i _ _ e5
    cases k1
    rw [trueShare_eq hy hs] at e3
    exact Bool.false_ne_true (k2.trans e3)
  · obtain ⟨hl, ⟨c, u⟩, hu, v, hv, ne⟩ := memf hl
    cases hv
    obtain ⟨k1, -, k2, -, cc, rfl, k3⟩ := hg.said h hx' hu
    cases u <;> first | exact k2.elim | cases k1
    obtain ⟨r, cc⟩ := cc
    obtain rfl : r = runOf w.plan m := k3
    obtain rfl : cc = (recorded w.plan m).2 := funext fun i => by
      by_cases hi : i ∈ active w.plan m
      · obtain ⟨s, -, -, a1, a2⟩ := deals_of e1 hi
        obtain ⟨b, a3⟩ := entry_of e2 hi hl a2
        obtain ⟨c, y, a4, a5⟩ := entry_eq a3
        obtain ⟨-, a6, -, -, rfl⟩ := hg.said h hx' a4
        obtain ⟨d, b1, b2⟩ := k2.1.2.2 i hi
        obtain ⟨y', b3, b4⟩ := (b2 l hl).resolve_left hx'
        cases (h.once l _ _ _ _ a6 b3 rfl rfl).2
        exact b1.trans ((congrArg (fun u => some u.2) (Option.some.inj (b4.symm.trans a5))).trans a1.symm)
      · exact (k2.1.2.1 i hi).trans (if_neg hi).symm
    refine ne (congrArg (fun u => (_, Body.spread u)) (k2.2.2.2.trans
      (congrArg (slices (active w.plan m)) (maskedOf_congr fun i hi => ?_))))
    obtain ⟨s, a1, -, a2, -⟩ := deals_of e1 hi
    obtain ⟨s', hs, -⟩ := seeds_of e0 hl
    cases sd' s' hs
    rw [trueShare_eq a1 hs]
    change ((recorded w.plan m).2 i).bind _ = _
    rw [a2]
    rfl
  · obtain ⟨-, c, y, hy, ne⟩ := memf hl
    obtain ⟨-, -, k, -, cc, rfl, -⟩ := hg.said h hx' hy
    obtain ⟨k1, k2, -⟩ := k _ rfl
    subst k1
    refine ne (k2.trans (result_congr fun i hi => ?_))
    change (if i ∈ active w.plan m then _ else none : Option _).bind _ = _
    rw [if_pos (show i ∈ active w.plan m from hi)]
    rfl

/-- A replay finds active parties alone. -/
theorem replay_active (h : m.twice ⊆ active w.plan m) (sd) {two} (h2 : two ⊆ active w.plan m) :
    (replay w.plan (raw z) m sd two).1 ∪ (replay w.plan (raw z) m sd two).2.1 ⊆ active w.plan m := by
  rcases replay_cases w.plan (raw z) m sd two with
    ⟨e, -⟩ | ⟨-, -, ⟨e, -⟩ | ⟨-, ⟨e, -⟩ | ⟨-, -, ⟨e, -⟩ | ⟨-, e⟩⟩⟩⟩ <;> rw [e]
  · exact union_subset (union_subset (union_subset (union_subset h h2) fun _ a => (memf a).1) fun _ a => (memf a).1)
      fun _ a => (memf a).1
  iterate 3 exact union_subset (fun _ a => (memf a).1) fun _ a => (memf a).1
  exact union_subset (fun _ a => (mem_sdiff.1 (memf a).1).1)
    (union_subset (fun _ a => (memf a).1) fun _ a => (memf a).1)
theorem absent_sub (sd two) : (replay w.plan (raw z) m sd two).2.2 ⊆ (replay w.plan (raw z) m sd two).2.1 := by
  rcases replay_cases w.plan (raw z) m sd two with
    ⟨e, -⟩ | ⟨-, -, ⟨e, -⟩ | ⟨e1, ⟨e, -⟩ | ⟨-, -, ⟨e, -⟩ | ⟨-, e⟩⟩⟩⟩ <;> rw [e]
  · exact Subset.rfl
  · exact Subset.rfl
  · intro l hl
    obtain ⟨hl, a⟩ := memf hl
    exact mem_filter.2 ⟨hl, l, hl, fun b y _ c => by unfold entry at c; rw [a] at c; cases c⟩
  · exact Subset.rfl
  · exact subset_union_left

theorem whole_of (hw : w.Ok N B η) {sd : F → Option A.Bs}
    (ex : ∀ i i' s s', sd i = some s → sd i' = some s' → (runOf w.plan m).2 i = some (w.pair (runOf w.plan m).1 i s).1 →
      (runOf w.plan m).2 i' =
      some (w.pair (runOf w.plan m).1 i' s').1 → w.Opens (runOf w.plan m) i i' s s') (hr : RunOk σ (runOf w.plan m))
    (hj : ∀ i ∈ active w.plan m, m.body .join i = ((runOf w.plan m).2 i).map (Body.join (τ := w.τ)))
    {two} (h0 : stage0 w.plan (raw z) m sd two = (∅, ∅, ∅)) {i l : F} (hi : i ∈ active w.plan m) (hl : l ∈ active
        w.plan m) :
    trueShare w.plan (raw z) m sd l i =
      some fun κ => tshare z (runOf w.plan m) i ((sd i).getD (w.seed (nameOf w.plan m) i)) κ l := by
  have key : ∀ i ∈ active w.plan m, ∃ s, sd i = some s ∧
      (runOf w.plan m).2 i = some (w.pair (runOf w.plan m).1 i s).1 := fun i hi => by
    obtain ⟨s, a, c1⟩ := seeds_of h0 hi
    obtain ⟨ek, c3, c4⟩ := Option.map_eq_some_iff.1 ((hj i hi).symm.trans c1)
    exact ⟨s, a, c3.trans (congrArg some (Body.join.inj c4))⟩
  obtain ⟨s, a, k⟩ := key i hi
  obtain ⟨s', b, k'⟩ := key l hl
  unfold trueShare
  rw [a, b]
  by_cases e : i = l
  · subst e; exact if_pos rfl
  · exact (if_neg e).trans (checked_true hw hr hi hl e k' (ex i l s s' a b k k'))
theorem allIn_of {sd} (h0 : WholeTrue w.plan (raw z) m sd)
    (h1 : stage1 w.plan (raw z) m sd = (∅, ∅, ∅)) (h2 : statements w.plan (raw z) m sd = (∅, ∅, ∅)) :
    AllIn (runOf w.plan m) m.body := fun i hi => by
  obtain ⟨s, -, a2, -, id⟩ := deals_of h1 hi
  refine ⟨_, a2, fun l hl => ?_⟩
  obtain ⟨b, e⟩ := entry_of h2 hi hl id
  cases b
  · exact absurd ⟨i, hi, _, id, e, h0 l hl i hi⟩ (emptyf (congrArg (·.1) h2) hl)
  · obtain ⟨c, y, e1, e2⟩ := entry_eq e
    exact ⟨y, by rw [Member.body, e1]; rfl, e2⟩

/-- On a timely log on which all ciphertexts decapsulate, a replay finds a party, and only corrupted parties silent. -/
theorem blamed_ok (hw : w.Ok N B η) (h : Inv z σ) (hF : Fair z σ) (ht : w.base.timely) (hl : ¬ σ.late)
    {m₀ : Member F w.τ} (hg : Good z σ j m) (hf : FairM z σ j m₀) (am : Amends m₀ m)
    (sm : ∀ s ≠ .decide, s ≠ .gather → m.seen s = m₀.seen s)
    (sg : ∀ i v, m₀.seen .gather i = some v → m.seen .gather i = some v) (hr : m.last = some .reveal) {sd} (two)
    (hs : ∀ i ∈ active w.plan m \ σ.corrupt, (sd i).isSome)
    (ex : ∀ i i' s s', sd i = some s → sd i' = some s' → (runOf w.plan m).2 i = some (w.pair (runOf w.plan m).1 i s).1 →
      (runOf w.plan m).2 i' =
      some (w.pair (runOf w.plan m).1 i' s').1 → w.Opens (runOf w.plan m) i i' s s') :
    (#(w.first ∪ σ.corrupt) ≤ f → replay w.plan (raw z) m sd two ≠ (∅, ∅, ∅)) ∧
      (replay w.plan (raw z) m sd two).2.1 ⊆ σ.corrupt := by
  have rk : m.rank = 11 := by rw [Member.rank, hr]; rfl
  have bd : ∀ s ≠ .decide, s ≠ .gather → m.body s = m₀.body s := fun s a b => funext fun i => by
    rw [Member.body, sm s a b]; rfl
  have f1 : m.joins = none → 2 ≤ m.rank → ∃ i ∈ active w.plan m, ∀ ek, m.body .join i ≠ some (.join ek) := by
    rw [bd .join nofun nofun, am]; exact hf.why0 ht hl
  have f2 : m.joins.isSome → ∀ i ∈ active w.plan m,
      m.body .join i = ((runOf w.plan m).2 i).map (Body.join (τ := w.τ)) := by
    rw [bd .join nofun nofun, am]; exact hf.joined ht hl
  have f3 : m.joins.isSome → 4 ≤ m.rank → m.values = none → ¬ AllIn (runOf w.plan m) m.body := by
    unfold AllIn
    rw [bd .deal nofun nofun, bd .state nofun nofun, am]; exact hf.why ht hl
  have f4 : 3 ≤ m.rank → ∀ i d, m.body .deal i = some (.deal d) ↔ m.held i = some d := by
    rw [bd .deal nofun nofun, am]; exact hf.held ht hl
  have f5 : m.out ⊆ w.first ∪ σ.corrupt := by rw [am]; exact (hf.left ht hl).1
  have pr0 : ∀ s : Step, s.rank ≤ 5 → (s = .deal ∨ s = .state → m.joins.isSome) →
      (s = .spread ∨ s = .gather → m.values.isSome) →
      (σ.board (nameOf w.plan m) s).isSome ∧ ∀ i ∈ active w.plan m, m₀.body s i = bv σ (nameOf w.plan m) s i := by
    rw [am] at rk ⊢
    exact fun s a b c => hf.proc ht hl s ⟨a, by change m₀.rank = 11 at rk; omega, b, c⟩
  have pr : ∀ s : Step, s.rank ≤ 4 → (s = .deal ∨ s = .state → m.joins.isSome) →
      (s = .spread ∨ s = .gather → m.values.isSome) →
      (σ.board (nameOf w.plan m) s).isSome ∧ ∀ i ∈ active w.plan m, m.body s i = bv σ (nameOf w.plan m) s i :=
    fun s a b c => by
      rw [bd s (by rintro rfl; exact absurd a (by decide)) (by rintro rfl; exact absurd a (by decide))]
      exact pr0 s (by omega) b c
  have kept : ∀ s : Step, s.rank ≤ 5 → (s = .deal ∨ s = .state → m.joins.isSome) →
      (s = .spread ∨ s = .gather → m.values.isSome) → ∀ i ∈ active w.plan m, ∀ u,
        bv σ (nameOf w.plan m) s i = some u → m.seen s i = some (context w.plan m s, u) := fun s a b c i hi u hu => by
    obtain ⟨⟨c', u'⟩, e, rfl⟩ := Option.map_eq_some_iff.1 (((pr0 s a b c).2 i hi).trans hu)
    cases hf.ctx ht _ _ _ _ e
    rw [show context w.plan m s = context w.plan m₀ s by rw [am]; cases s <;> rfl]
    by_cases d : s = .gather
    · subst d; exact sg i _ e
    · exact (congrFun (sm s (by rintro rfl; exact absurd a (by decide)) d) i).trans e
  have got : ∀ s : Step, s.rank ≤ 5 → (s = .deal ∨ s = .state → m.joins.isSome) →
      (s = .spread ∨ s = .gather → m.values.isSome) → ∀ i ∈ active w.plan m, i ∉ σ.corrupt →
        ∃ b, m.seen s i = some (context w.plan m s, b) ∧ b.step = s ∧ (i, context w.plan m s, b) ∈ σ.log ∧
          Said z σ i (context w.plan m s) b :=
    fun s a b c i hi hc => by
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hF.full hl _ s (by rintro rfl; exact absurd a (by decide))
        (pr0 s a b c).1 i hi hc)
      have e := kept s a b c i hi u hu
      obtain ⟨k1, k2, k3, -⟩ := hg.said h (fun a => hc (h.exposed.2.1 a)) e
      exact ⟨u, e, k1, k2, k3⟩
  have pj := pr .join (by decide) nofun nofun
  obtain ⟨v, -, -, hv⟩ := (hg.revealed hr).signer hw h
  obtain ⟨-, why⟩ := hF.voids ht hl _ _ hv
  rcases replay_cases w.plan (raw z) m sd two with ⟨e, c⟩ | ⟨hj, e0, c⟩
  · rw [e]
    refine ⟨fun _ => c.elim id fun c e0 => ?_, fun i hi => by_contra fun hc => ?_⟩
    · obtain ⟨i, hi, a⟩ := f1 c (by omega)
      obtain ⟨s, -, b⟩ := seeds_of e0 hi
      exact a _ b
    · obtain ⟨hi, a | a⟩ := memf hi
      · obtain ⟨b, e, -⟩ := got .join (by decide) nofun nofun i hi hc
        cases a.symm.trans e
      · have := hs i (mem_sdiff.2 ⟨hi, hc⟩)
        rw [Option.map_eq_none_iff.1 a] at this
        cases this
  have hj := Option.isSome_iff_ne_none.2 hj
  have run := (hg.joins hj).1
  have pd := pr .deal (by decide) (fun _ => hj) nofun
  have ps := pr .state (by decide) (fun _ => hj) nofun
  rcases c with ⟨e, c⟩ | ⟨e1, c⟩
  · rw [e]
    refine ⟨fun _ => c, fun i hi => by_contra fun hc => ?_⟩
    obtain ⟨hi, a | a⟩ := memf hi
    · obtain ⟨b, e, -⟩ := got .deal (by decide) (fun _ => hj) nofun i hi hc
      cases a.symm.trans e
    · obtain ⟨s, b, -⟩ := seeds_of e0 hi
      unfold trueDeal at a
      beta_reduce at a
      rw [b] at a
      cases a
  rcases c with ⟨e, c⟩ | ⟨e2, wh, c⟩
  · rw [e]
    refine ⟨fun _ => c.resolve_right (not_not.2 fun l hl' i hi => by
        rw [whole_of hw ex run (f2 hj) e0 hi hl']; rfl), fun l hl' => by_contra fun hc => ?_⟩
    obtain ⟨hl', i, hi, a⟩ := memf hl'
    obtain ⟨b, k1, k2, k3, k5⟩ := got .state (by decide) (fun _ => hj) nofun l hl' hc
    cases b <;> first | exact k5.elim | cases k2
    obtain ⟨s, -, a2, -, a3⟩ := deals_of e1 hi
    obtain ⟨b, k4⟩ := (hF.states hl _ _ _ k3).2 i hi _ ((pd.2 i hi).symm.trans a2)
    exact a b _ a3 (by unfold entry; rw [k1]; exact k4)
  have all := allIn_of wh e1 e2
  have hv : m.values.isSome := Option.isSome_iff_ne_none.2 fun a => f3 hj (by omega) a all
  have pS := pr .spread (by decide) nofun fun _ => hv
  rcases c with ⟨e, c⟩ | ⟨e3, e⟩ <;> rw [e]
  · refine ⟨fun _ => c, fun i hi => by_contra fun hc => ?_⟩
    obtain ⟨hi, a | a⟩ := memf hi
    · obtain ⟨b, e, -⟩ := got .spread (by decide) nofun (fun _ => hv) i hi hc
      cases a.symm.trans e
    · cases a
  let M (u : F) := maskedOf w.plan (active w.plan m) fun i => some fun κ =>
    tshare z (runOf w.plan m) i ((sd i).getD (w.seed (nameOf w.plan m) i)) κ u
  have hM : Poly (2 * f + 1) M := poly_masked hw run _
  let W (l u : F) : Slice F w.τ := fun c => ∑ t, (Dealing.basis f t).eval l * M u (t, c)
  have res : ∀ l ∈ active w.plan m, result (active w.plan m) (trueSlices w.plan (raw z) m sd · l) = some (W l 0) :=
    fun l hl' => result_poly (card_act hw run.2.1) (W := W l) (poly_slices hM l) fun i hi => by
      unfold trueSlices
      rw [maskedOf_congr fun u hu => whole_of hw ex run (f2 hj) e0 hu hi]
      exact if_pos hl'
  refine ⟨fun few e4 => ?_, fun l hl' => by_contra fun hc => ?_⟩
  · rcases why with ⟨i, hi, a⟩ | ⟨-, -, r, a1, a2, a3⟩ | ⟨a0, a⟩
    · obtain ⟨s, -, b⟩ := seeds_of e0 hi
      exact a _ ((pj.2 i hi).symm.trans b)
    · obtain rfl : r = runOf w.plan m := Prod.ext a1 (funext fun i => by
        by_cases hi : i ∈ active w.plan m
        · exact Option.map_injective (fun _ _ => Body.join.inj)
            ((a2.2 i (a1 ▸ hi)).symm.trans ((pj.2 i hi).symm.trans (f2 hj i hi)))
        · rw [a2.1 i (a1 ▸ hi), run.2.2.1 i hi])
      refine a3 fun i hi => ?_
      obtain ⟨d, b1, b2⟩ := all i hi
      exact ⟨d, (pd.2 i hi).symm.trans b1, fun l hl => let ⟨y, c1, c2⟩ := b2 l hl; ⟨y, (ps.2 l hl).symm.trans c1, c2⟩⟩
    · let J := {l ∈ active w.plan m | (bv σ (nameOf w.plan m) .gather l).isSome}
      have hJ : 2 * f < #J := by
        have a1 : w.base.committee \ (w.first ∪ σ.corrupt) ⊆ J := fun l hl' => by
          obtain ⟨b1, b2⟩ := mem_sdiff.1 hl'
          have b3 : l ∈ active w.plan m := mem_sdiff.2 ⟨b1, fun c => b2 (f5 c)⟩
          exact mem_filter.2 ⟨b3, hF.full hl _ .gather nofun a0 l b3 fun c => b2 (mem_union_right _ c)⟩
        have a2 := card_le_card a1
        have a3 := le_card_sdiff (w.first ∪ σ.corrupt) w.base.committee
        have a4 := hw.sizes.1
        omega
      have fin := hw.finds (W · 0) J (poly_columns (M 0)) hJ
      refine absurd (Option.isSome_iff_ne_none.1 fin) (not_not.2 ((congrArg _ (funext fun l => Eq.symm ?_)).trans a))
      unfold resOf
      by_cases hl' : l ∈ active w.plan m
      · rw [if_pos (show l ∈ w.act (nameOf w.plan m) from hl')]
        cases e5 : bv σ (nameOf w.plan m) .gather l with
        | none => exact (if_neg fun c => by have := (mem_filter.1 c).2; rw [e5] at this; cases this).symm
        | some u =>
          rw [if_pos (mem_filter.2 ⟨hl', by rw [e5]; rfl⟩)]
          have b0 := union_eq_empty.1 (congrArg (·.2.1) e4)
          have b1 := emptyf (congrArg (·.1) e4) (mem_sdiff.2 ⟨hl', by rw [b0.1]; exact notMem_empty _⟩)
          obtain ⟨c, b2⟩ := Classical.not_forall.1 (emptyf b0.2 hl')
          obtain ⟨y, hy⟩ := Classical.not_forall_not.1 b2
          cases hy.symm.trans (kept .gather (by decide) nofun (fun _ => hv) l hl' u e5)
          exact (by_contra fun d => b1 ⟨_, y, hy, d⟩ : y = _).trans (res l hl')
      · rw [if_neg (show l ∉ w.act (nameOf w.plan m) from hl'), if_neg fun c => hl' (mem_filter.1 c).1]
  · have hA : l ∈ active w.plan m := (mem_union.1 hl').elim (fun a => (memf a).1) fun a => (memf a).1
    obtain ⟨b, k1, k2, k3, k5⟩ := got .gather (by decide) nofun (fun _ => hv) l hA hc
    rcases mem_union.1 hl' with a | a
    · rcases (memf a).2 with a | a
      · cases a.symm.trans k1
      · cases a.symm.trans (res l hA)
    cases b <;> first | exact k5.elim | cases k2
    have rc : recorded w.plan m = countedOf w.plan m := Prod.ext rfl (funext fun i => by
      change _ = (m.held i).map _
      by_cases hi : i ∈ active w.plan m
      · obtain ⟨s, -, a1, a2, -⟩ := deals_of e1 hi
        rw [a2, (f4 (by omega) i _).1 a1]
        rfl
      · cases e' : m.held i with
        | none => exact if_neg hi
        | some d => exact absurd (hg.held i d e').1 hi)
    obtain ⟨u, rfl⟩ := (hF.gathers hl _ _ _ k3).2 (trueRead w.plan (raw z) m sd).2 (fun i hi => if_neg hi)
      fun i hi => by
        obtain ⟨y, c1, c2⟩ := compare_empty e3 hi
        cases c2
        exact ⟨_, if_pos hi, (pS.2 i hi).symm.trans (by rw [Member.body, c1]; rfl)⟩
    exact (memf a).2 _ u (k1.trans (by rw [← rc]; rfl))
end Seed.Phase.Game
