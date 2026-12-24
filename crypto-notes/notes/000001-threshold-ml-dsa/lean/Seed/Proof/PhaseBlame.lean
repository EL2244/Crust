import Seed.Proof.PhaseFairly
/-! # Blame: honest parties leave out the same set, and all claims on order -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase
open Classical Finset
variable {F : Type} [Field F] {τ : Types} {q : Plan F τ} {H : Tables F τ} {m n : Member F τ} {X : Inbox F τ}
/-- m and n agree on all that a replay reads. -/
structure Like (m n : Member F τ) : Prop where
  batch : m.batch = n.batch
  out : m.out = n.out
  joins : m.joins = n.joins
  twice : m.twice = n.twice
  seen : ∀ s ≠ .decide, m.seen s = n.seen s
def gist (m : Member F τ) : Member F τ :=
  { batch := m.batch, out := m.out, joins := m.joins, twice := m.twice
    seen := fun s => match s with | .decide => fun _ => none | s => m.seen s }
theorem Like.gist (h : Like m n) : gist m = gist n := by
  unfold Phase.gist
  rw [h.batch, h.out, h.joins, h.twice]
  congr 1
  funext s
  cases s <;> first | rfl | exact h.seen _ nofun
theorem Like.replay (h : Like m n) (sd two) : replay q H m sd two = replay q H n sd two :=
  show Phase.replay q H (Phase.gist m) sd two = Phase.replay q H (Phase.gist n) sd two by rw [h.gist]
theorem Like.name (h : Like m n) : nameOf q m = nameOf q n := (congrArg (nameOf q) h.gist :)
theorem Like.active (h : Like m n) : active q m = active q n := (congrArg (Phase.active q) h.gist :)
theorem Like.recorded (h : Like m n) : recorded q m = recorded q n := (congrArg (Phase.recorded q) h.gist :)
theorem Like.note (h : Like m n) (c) {s} (hs : s ≠ .decide) : Like (note q m X c s) (note q n X c s) := by
  refine ⟨h.batch, h.out, h.joins, by simp only [Phase.note, h.twice, h.active, h.seen s hs], fun t ht => ?_⟩
  by_cases e : t = s
  · subst e
    simp only [Phase.note, Function.update_self, h.active, h.seen t hs]
  · rw [note_other e, note_other e, h.seen t ht]
theorem Like.late (h : Like m n) (c) {s} (hs : s ≠ .decide) : Like (late q m X c s) (late q n X c s) := by
  unfold Phase.late
  rw [h.active, h.seen s hs]
  split_ifs
  exacts [h.note c hs, h]
def early (q : Plan F τ) (m : Member F τ) (X : Inbox F τ) : Member F τ :=
  note q (late q m X (.name (nameOf q m)) .join) X (.name (nameOf q m)) .decide
def rest (q : Plan F τ) (m : Member F τ) (X : Inbox F τ) : Member F τ :=
  let m := late q (late q m X (.run (runOf q m)) .deal) X (.run (runOf q m)) .state
  note q (late q m X (.counted (recorded q m)) .spread) X (.counted (recorded q m)) .gather
theorem Like.rest (h : Like m n) : Like (rest q m X) (rest q n X) := by
  have h3 := (h.late (q := q) (X := X) (.run (runOf q n)) (s := .deal) nofun).late (q := q) (X := X)
    (.run (runOf q n)) (s := .state) nofun
  unfold Phase.rest
  rw [show runOf q m = runOf q n from (congrArg (runOf q) h.gist :)]
  dsimp only
  rw [h3.recorded]
  exact (h3.late _ (s := .spread) nofun).note _ (s := .gather) nofun
theorem catchUp_is (m : Member F τ) : catchUp q m X = let k := early q m X; let J := joinsIn q k (under X (.name
    (nameOf q k))).1
    if k.joins = none ∧ (q.timely ∨ ∃ j ∈ active q k, J j = none) then k else
      rest q { k with joins := k.joins <|> some J } X := rfl
theorem Like.catchUp (h : Like (early q m X) (early q n X)) : Like (catchUp q m X) (catchUp q n X) := by
  rw [catchUp_is, catchUp_is]
  generalize early q m X = m₁, early q n X = n₁ at h ⊢
  have hJ : joinsIn q m₁ = joinsIn q n₁ := (congrArg (joinsIn q) h.gist :)
  dsimp only
  rw [h.name, hJ, h.active, h.joins]
  split_ifs
  · exact h
  · exact Like.rest ⟨h.batch, h.out, rfl, h.twice, h.seen⟩
/-- X and X' hold the same signed posts. -/
def Twin (X X' : Inbox F τ) : Prop :=
  (∀ c s i, ((under X c).1 s i).map (·.1) = ((under X' c).1 s i).map (·.1)) ∧ ∀ c, (under X c).2 = (under X' c).2
theorem ex_map {α β : Type} {o o' : Option (α × β)} (h : o.map (·.1) = o'.map (·.1)) (P : α → Prop) :
    (∃ a ∈ o, P a.1) ↔ ∃ a ∈ o', P a.1 := by
  cases o <;> cases o' <;> simp_all
theorem Twin.note {X'} (h : Twin X X') (m : Member F τ) (c s) : note q m X c s = note q m X' c s := by
  unfold Phase.note
  congr 1
  · congr 1
    funext j
    rw [show ((under X c).1 s j).map (c, ·.1) = ((under X' c).1 s j).map (c, ·.1) by
      simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map (c, ·)) (h.1 c s j)]
  · congr 1
    refine filter_congr fun j _ => ?_
    rw [h.2]
    exact ex_map (h.1 c s j) fun a => (∃ b ∈ (under X' c).2 s j, a ≠ b) ∨ ∃ b ∈ m.seen s j, (c, a) ≠ b
theorem Twin.late {X'} (h : Twin X X') (m : Member F τ) (c s) : late q m X c s = late q m X' c s := by
  have : ∀ j, ((under X c).1 s j).isSome = ((under X' c).1 s j).isSome := fun j => by
    simpa using congrArg Option.isSome (h.1 c s j)
  simp only [Phase.late, this, h.note]
theorem Twin.verdict {X'} (h : Twin X X') (m : Member F τ) : verdictOf q H m X = verdictOf q H m X' := by
  have e1 : ∀ (k : Member F τ) c, joinsIn q k (under X c).1 = joinsIn q k (under X' c).1 := fun k c => funext fun j =>
      by
    have := h.1 c .join j
    unfold joinsIn
    rcases e : (under X c).1 .join j with _ | ⟨u, v⟩ <;> rcases e' : (under X' c).1 .join j with _ | ⟨u', v'⟩ <;>
      rw [e, e'] at this <;> cases this <;> first | rfl | (cases u <;> rfl)
  have e2 : seedsIn q m (view q m X).1 = seedsIn q m (view q m X').1 := funext fun j => by
    have : ((view q m X).1 .reveal j).map (·.1) = ((view q m X').1 .reveal j).map (·.1) := h.1 _ .reveal j
    unfold seedsIn
    rcases e : (view q m X).1 .reveal j with _ | ⟨u, v⟩ <;> rcases e' : (view q m X').1 .reveal j with _ | ⟨u', v'⟩ <;>
      rw [e, e'] at this <;> cases this <;> first | rfl | (cases u <;> rfl)
  have e3 : catchUp q m X = catchUp q m X' := by
    have e4 : early q m X = early q m X' := by rw [early, early, h.late, h.note]
    have e5 : ∀ k, rest q k X = rest q k X' := fun k => by
      unfold rest
      dsimp only
      rw [h.late, h.late, h.late, h.note]
    rw [catchUp_is, catchUp_is, e4]
    dsimp only
    rw [e1, e5]
  unfold verdictOf
  rw [e2, e3]
  congr 1
  refine filter_congr fun j _ => ?_
  rw [show (view q m X).2 .reveal = (view q m X').2 .reveal from congrFun (h.2 _) _]
  exact ex_map (h.1 _ .reveal j) fun a => ∃ b ∈ (view q m X').2 .reveal j, a ≠ b
/-- Members that differ in the decisions that they read are alike once they have noted the delivery's decisions. -/
theorem like_early {D : F → Prop} (h1 : m.batch = n.batch) (h2 : m.out = n.out) (h3 : m.joins = n.joins)
    (h4 : ∀ s ≠ .decide, m.seen s = n.seen s) (hD : ∀ i, D i ↔ ∃ a ∈ (under X (.name (nameOf q m))).1 .decide i,
      ∃ b ∈ (under X (.name (nameOf q m))).2 .decide i, a.1 ≠ b)
    (h5 : ∀ k : Member F τ, k = m ∨ k = n → k.twice ⊆ active q m ∧ (∀ i, ∀ y ∈ k.seen .decide i,
      y.1 = .name (nameOf q m) ∧ (((under X (.name (nameOf q m))).1 .decide i).map (·.1) = some y.2 ∨ D i)) ∧
      ∀ i ∈ k.twice, D i ∨ i ∈ m.twice ∧ i ∈ n.twice) : Like (early q m X) (early q n X) := by
  have en : nameOf q n = nameOf q m := by unfold nameOf; rw [h1, h2]
  have ea : active q n = active q m := by unfold active; rw [h2]
  have h0 : Like { m with twice := ∅ } { n with twice := ∅ } := ⟨h1, h2, h3, rfl, h4⟩
  have l0 := h0.late (q := q) (X := X) (.name (nameOf q m)) (s := .join) nofun
  have key : ∀ k : Member F τ, k = m ∨ k = n → nameOf q k = nameOf q m → active q k = active q m → ∀ i,
      i ∈ (early q k X).twice ↔ i ∈ m.twice ∩ n.twice ∨
        i ∈ (late q { k with twice := ∅ } X (.name (nameOf q m)) .join).twice ∨ i ∈ active q m ∧ D i := by
    intro k hk e1 e2 i
    obtain ⟨a1, a2, a3⟩ := h5 k hk
    have s1 : (late q k X (.name (nameOf q m)) .join).seen .decide = k.seen .decide := by
      unfold late; split_ifs; exacts [note_other nofun, rfl]
    have s2 : active q (late q k X (.name (nameOf q m)) .join) = active q m := by rw [late_amends X _ _]; exact e2
    have s3 : (late q k X (.name (nameOf q m)) .join).twice =
        k.twice ∪ (late q { k with twice := ∅ } X (.name (nameOf q m)) .join).twice := by
      unfold late
      by_cases c : ¬ q.timely ∨ ∀ j ∈ active q k, ((under X (.name (nameOf q m))).1 .join j).isSome →
        (k.seen .join j).isSome
      · rw [if_pos c, if_pos (by exact c)]
        exact congrArg (k.twice ∪ ·) (empty_union _).symm
      · rw [if_neg c, if_neg (by exact c)]
        exact (union_empty _).symm
    have km : i ∈ m.twice ∩ n.twice → i ∈ k.twice := fun a => by
      rcases hk with rfl | rfl
      exacts [(mem_inter.1 a).1, (mem_inter.1 a).2]
    simp only [early, e1, note, s1, s2, s3, mem_union, mem_filter]
    constructor
    · rintro ((a | a) | ⟨hi, u, hu, ⟨b, hb, ne⟩ | ⟨y, hy, ne⟩⟩)
      · exact (a3 i a).elim (fun d => .inr (.inr ⟨a1 a, d⟩)) fun d => .inl (mem_inter.2 d)
      · exact .inr (.inl a)
      · exact .inr (.inr ⟨hi, (hD i).2 ⟨u, hu, b, hb, ne⟩⟩)
      · refine .inr (.inr ⟨hi, (a2 i y hy).2.resolve_left fun e => ne (Prod.ext (a2 i y hy).1.symm ?_)⟩)
        rw [Option.mem_def.1 hu] at e
        exact Option.some.inj e
    · rintro (a | a | ⟨hi, d⟩)
      · exact .inl (.inl (km a))
      · exact .inl (.inr a)
      · obtain ⟨u, hu, b⟩ := (hD i).1 d
        exact .inr ⟨hi, u, hu, .inl b⟩
  have am : ∀ k : Member F τ, Amends k (early q k X) := fun k => (late_amends X _ _).trans (note_amends X _ _)
  have sn : ∀ k : Member F τ, nameOf q k = nameOf q m → ∀ s ≠ .decide, (early q k X).seen s =
      (late q { k with twice := ∅ } X (.name (nameOf q m)) .join).seen s := fun k e s hs => by
    rw [early, note_other hs, e]
    unfold late
    by_cases c : ¬ q.timely ∨ ∀ j ∈ active q k, ((under X (.name (nameOf q m))).1 .join j).isSome →
      (k.seen .join j).isSome
    · rw [if_pos c, if_pos (by exact c)]; rfl
    · rw [if_neg c, if_neg (by exact c)]
  refine ⟨by rw [am m, am n]; exact h1, by rw [am m, am n]; exact h2, by rw [am m, am n]; exact h3,
    Finset.ext fun i => ?_, fun s hs => by rw [sn m rfl s hs, sn n en s hs, l0.seen s hs]⟩
  rw [key m (.inl rfl) rfl rfl, key n (.inr rfl) en ea, l0.twice]
end Seed.Phase

namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}

variable {j l : F} {m n : Member F w.τ}

/-- On a timely log, two members that show their seeds in one batch have read the same, but for decisions. -/
theorem read_same (ht : w.base.timely) (hl : ¬ σ.late) (gm : Good z σ j m) (fm : FairM z σ j m) (gn : Good z σ l n)
    (fn : FairM z σ l n) (lm : m.last = some .reveal) (ln : n.last = some .reveal)
    (e : nameOf w.plan m = nameOf w.plan n) : m.joins = n.joins ∧ ∀ s ≠ .decide, m.seen s = n.seen s := by
  have half : ∀ {j l m n}, Good z σ j m → FairM z σ j m → Good z σ l n → FairM z σ l n → m.last = some .reveal →
      n.last = some .reveal → nameOf w.plan m = nameOf w.plan n → (∀ s : Step, s.rank ≤ 5 →
        (s = .deal ∨ s = .state → m.joins.isSome ∧ n.joins.isSome) →
        (s = .spread ∨ s = .gather → m.values.isSome ∧ n.values.isSome) → m.body s = n.body s) ∧
      (m.joins.isSome → n.joins.isSome) := by
    intro j l m n gm fm gn fn lm ln e
    have rm : m.rank = 11 := by rw [Member.rank, lm]; rfl
    have rn : n.rank = 11 := by rw [Member.rank, ln]; rfl
    have ea : active w.plan m = active w.plan n := congrArg w.act e
    have bd : ∀ s : Step, s.rank ≤ 5 → (s = .deal ∨ s = .state → m.joins.isSome ∧ n.joins.isSome) →
        (s = .spread ∨ s = .gather → m.values.isSome ∧ n.values.isSome) → m.body s = n.body s :=
      fun s a b c => funext fun i => by
        by_cases hi : i ∈ active w.plan m
        · rw [(fm.proc ht hl s ⟨a, by omega, fun d => (b d).1, fun d => (c d).1⟩).2 i hi,
            (fn.proc ht hl s ⟨a, by omega, fun d => (b d).2, fun d => (c d).2⟩).2 i (ea ▸ hi), e]
        · unfold Member.body
          cases e1 : m.seen s i with
          | some u => exact absurd (gm.seen _ _ _ _ e1).2.2.1 hi
          | none =>
            cases e2 : n.seen s i with
            | some u => exact absurd (ea ▸ (gn.seen _ _ _ _ e2).2.2.1) hi
            | none => rfl
    refine ⟨bd, fun a => Option.isSome_iff_ne_none.2 fun b => ?_⟩
    obtain ⟨i, hi, c⟩ := fn.why0 ht hl b (by omega)
    obtain ⟨ek, k, -⟩ := (gm.joins a).1.2.2.2 i (ea ▸ hi :)
    exact c ek (bd .join (by decide) nofun nofun ▸ (fm.joined ht hl a i (ea ▸ hi)).trans (by rw [k]; rfl))
  obtain ⟨bd, j1⟩ := half gm fm gn fn lm ln e
  obtain ⟨-, j2⟩ := half gn fn gm fm ln lm e.symm
  have rm : m.rank = 11 := by rw [Member.rank, lm]; rfl
  have rn : n.rank = 11 := by rw [Member.rank, ln]; rfl
  have ea : active w.plan m = active w.plan n := congrArg w.act e
  have ej : m.joins = n.joins := by
    cases e1 : m.joins with
    | none => exact (Option.not_isSome_iff_eq_none.1 fun a => by have := j2 a; rw [e1] at this; cases this).symm
    | some J =>
      have a : m.joins.isSome := by rw [e1]; rfl
      obtain ⟨J', e2⟩ := Option.isSome_iff_exists.1 (j1 a)
      have r1 : (runOf w.plan m).2 = J := congrArg (·.getD fun _ => none) e1
      have r2 : (runOf w.plan n).2 = J' := congrArg (·.getD fun _ => none) e2
      rw [e2, ← r1, ← r2]
      refine congrArg some (funext fun i => ?_)
      by_cases hi : i ∈ active w.plan m
      · exact Option.map_injective (fun _ _ => Body.join.inj) ((fm.joined ht hl a i hi).symm.trans
          ((congrFun (bd .join (by decide) nofun nofun) i).trans (fn.joined ht hl (j1 a) i (ea ▸ hi))))
      · rw [(gm.joins a).1.2.2.1 i hi, (gn.joins (j1 a)).1.2.2.1 i (ea ▸ hi :)]
  have er : runOf w.plan m = runOf w.plan n := Prod.ext e (congrArg (·.getD fun _ => none) ej)
  have b2 : m.body .deal = n.body .deal ∧ m.body .state = n.body .state := by
    by_cases a : m.joins.isSome
    · exact ⟨bd _ (by decide) (fun _ => ⟨a, j1 a⟩) nofun, bd _ (by decide) (fun _ => ⟨a, j1 a⟩) nofun⟩
    · have no : ∀ {j} {k : Member F w.τ}, Good z σ j k → ¬ k.joins.isSome → ∀ s, s = .deal ∨ s = .state →
          k.body s = fun _ => none := fun g a s hs => funext fun i => by
        unfold Member.body
        cases e1 : Member.seen _ s i with
        | none => rfl
        | some u => rcases hs with rfl | rfl <;> exact absurd (g.seen _ _ _ _ e1).2.2.2.2.1 a
      exact ⟨(no gm a _ (.inl rfl)).trans (no gn (ej ▸ a) _ (.inl rfl)).symm,
        (no gm a _ (.inr rfl)).trans (no gn (ej ▸ a) _ (.inr rfl)).symm⟩
  have v1 : m.values.isSome → n.values.isSome := fun a => Option.isSome_iff_ne_none.2 fun b =>
    fn.why ht hl (ej ▸ (gm.spread a).2) (by omega) b (by
      have := fm.allin ht hl a
      unfold AllIn at this ⊢
      rwa [← er, ← b2.1, ← b2.2])
  have v2 : n.values.isSome → m.values.isSome := fun a => Option.isSome_iff_ne_none.2 fun b =>
    fm.why ht hl (ej ▸ (gn.spread a).2) (by omega) b (by
      have := fn.allin ht hl a
      unfold AllIn at this ⊢
      rwa [er, b2.1, b2.2])
  have eh : m.held = n.held := funext fun i => Option.ext fun d => by
    rw [← fm.held ht hl (by omega), ← fn.held ht hl (by omega), b2.1]
  have ec : countedOf w.plan m = countedOf w.plan n := by unfold countedOf; rw [er, eh]
  have fin : ∀ s, m.body s = n.body s → context w.plan m s = context w.plan n s → m.seen s = n.seen s :=
    fun s a b => funext fun i => by
      have a := congrFun a i
      unfold Member.body at a
      cases e1 : m.seen s i <;> cases e2 : n.seen s i <;> rw [e1, e2] at a
      · cases a
      · cases a
      · exact congrArg some (Prod.ext ((fm.ctx ht _ _ _ _ e1).trans (b.trans (fn.ctx ht _ _ _ _ e2).symm))
          (Option.some.inj a))
  have b4 : ∀ s, s = .spread ∨ s = .gather → m.seen s = n.seen s := fun s hs => by
    by_cases a : m.values.isSome
    · rcases hs with rfl | rfl <;> exact fin _ (bd _ (by decide) nofun fun _ => ⟨a, v1 a⟩) (congrArg Ctx.counted ec)
    · funext i
      rw [Option.not_isSome_iff_eq_none.1 fun b => a (fm.bare ht s hs i b),
        Option.not_isSome_iff_eq_none.1 fun b => a (v2 (fn.bare ht s hs i b))]
  have no : ∀ {j} {k : Member F w.τ}, Good z σ j k → ∀ s, (∀ c, ¬ SeenIn w k s c) → k.seen s = fun _ => none :=
    fun g s a => funext fun i => by
      cases e1 : Member.seen _ s i with
      | none => rfl
      | some u => exact absurd (g.seen _ _ _ _ e1).2.2.2.2 (a _)
  refine ⟨ej, fun s hs => ?_⟩
  cases s
  case join => exact fin _ (bd _ (by decide) nofun nofun) (congrArg Ctx.name e)
  case deal => exact fin _ b2.1 (congrArg Ctx.run er)
  case state => exact fin _ b2.2 (congrArg Ctx.run er)
  case spread => exact b4 _ (.inl rfl)
  case gather => exact b4 _ (.inr rfl)
  case decide => exact absurd rfl hs
  all_goals exact (no gm _ fun _ => id).trans (no gn _ fun _ => id).symm

/-- The set that a member leaves out after a replay on the delivery X. -/
def outAfter (z : w.Draws) (m : Member F w.τ) (X : Inbox F w.τ) : Finset F :=
  (Phase.next w.plan m (verdictOf w.plan (raw z) m X)).out
theorem outAfter_bare (m : Member F w.τ) (X : Inbox F w.τ) : outAfter z m (bare X) = outAfter z m X := by
  have : Twin (bare X) X := ⟨fun c s i => by
    simp only [under, bare]
    rcases X.1 s i with _ | ⟨c', u, v⟩
    · rfl
    · by_cases e : c' = c <;> simp [Option.filter, e], fun _ => rfl⟩
  unfold outAfter
  rw [this.verdict]
theorem after_same' (h : Inv z σ) (hF : Fair z σ) (ht : w.base.timely) (hl : ¬ σ.late) {X : Inbox F w.τ}
    (hj : Honest σ j) (hk : Honest σ l) (lm : (σ.mem j).last = some .reveal) (ln : (σ.mem l).last = some .reveal)
    (e : nameOf w.plan (σ.mem j) = nameOf w.plan (σ.mem l)) (hX : Extends σ (nameOf w.plan (σ.mem j)) X) :
    outAfter z (σ.mem j) X = outAfter z (σ.mem l) X := by
  obtain ⟨e1, e2⟩ := read_same ht hl (h.good j) (hF.mem j) (h.good l) (hF.mem l) lm ln e
  have eb : (σ.mem j).batch = (σ.mem l).batch := congrArg Prod.fst e
  have eo : (σ.mem j).out = (σ.mem l).out := congrArg Prod.snd e
  have ea : active w.plan (σ.mem j) = active w.plan (σ.mem l) := congrArg w.act e
  have lk := (like_early (q := w.plan) (X := X) eb eo e1 e2 (fun _ => Iff.rfl) fun k hk' => by
    rcases hk' with rfl | rfl
    · exact ⟨(hF.mem j).among, fun i y hy => ⟨((h.good j).seen _ _ _ _ hy).2.2.2.2, (hX j hj rfl).1 i y hy⟩,
        fun i a => ((hX j hj rfl).2 l hk e.symm i a).symm.imp_right fun b => ⟨a, b⟩⟩
    · exact ⟨ea ▸ (hF.mem l).among, fun i y hy => ⟨((h.good l).seen _ _ _ _ hy).2.2.2.2.trans (congrArg _ e.symm),
        (hX l hk e.symm).1 i y hy⟩, fun i a => ((hX l hk e.symm).2 j hj rfl i a).symm.imp_right fun b => ⟨b,
            a⟩⟩).catchUp
  have ev : ∀ b : Bool, (view w.plan (σ.mem j) X).1 .reveal = (view w.plan (σ.mem l) X).1 .reveal ∧
      (view w.plan (σ.mem j) X).2 .reveal = (view w.plan (σ.mem l) X).2 .reveal := fun _ =>
    ⟨congrArg (fun n => (under X (.name n)).1 .reveal) e, congrArg (fun n => (under X (.name n)).2 .reveal) e⟩
  have es : seedsIn w.plan (σ.mem j) (view w.plan (σ.mem j) X).1 =
      seedsIn w.plan (σ.mem l) (view w.plan (σ.mem l) X).1 := by
    funext i; unfold seedsIn; rw [ea, (ev true).1]
  unfold outAfter Phase.next verdictOf
  rw [lk.replay, es, ea, (ev true).1, (ev true).2, eo]

structure Close (z : w.Draws) (σ : w.State) : Prop where
  same : ∀ i j, Honest σ i → Honest σ j → (σ.mem i).batch = (σ.mem j).batch → (σ.mem i).out = (σ.mem j).out
  last : ∀ i n s, Honest σ i → (i, .name n, .reveal s) ∈ σ.log → (σ.mem i).batch.val = n.1.val + 1 →
    ∃ Y, σ.final n = some Y ∧ ∀ k, Honest σ k → (∃ s, (k, .name n, .reveal s) ∈ σ.log) ∧
      ((σ.mem k).batch = n.1 → outAfter z (σ.mem k) Y = (σ.mem i).out)
theorem Inv.shownAt (h : Inv z σ) {nm : w.τ.Name} {s} (a : (j, .name nm, .reveal s) ∈ σ.log) :
    nm.1 < (σ.mem j).batch ∨ (nm = nameOf w.plan (σ.mem j) ∧ (σ.mem j).last = some .reveal) := by
  refine (h.place j _ _ a nm rfl).imp_right fun ⟨_, p2, p3, _⟩ => ⟨Ctx.name.inj p2, ?_⟩
  change 11 ≤ _ at p3
  unfold Member.rank at p3
  cases e : (σ.mem j).last with
  | none => rw [e] at p3; cases p3
  | some t => rw [e] at p3; cases t <;> first | rfl | exact absurd p3 (by decide)
theorem Close.record (h : Inv z σ) (hF : Fair z σ) (ht : w.base.timely) (j : F) (x : Inbox F w.τ)
    (hl : ¬ (record z σ j x).late) (hC : ¬ σ.late → Close z σ) : Close z (record z σ j x) := by
  unfold Game.record at hl ⊢
  split at hl
  · exact hC hl
  rename_i m' o ho
  obtain ⟨l1, l2⟩ : ¬ σ.late ∧ Timely σ j x := by revert hl; simp +contextual
  replace hC := hC l1
  obtain ⟨c1, c2, c3, hr⟩ := out_cases h.shift ho
  have hj : Honest σ j := ⟨mem_sdiff.2 ⟨c1, c2⟩, c3⟩
  have fk : ∀ n Y, σ.final n = some Y → (if n = nameOf w.plan (σ.mem j) ∧ (σ.mem j).last = some .reveal then
      σ.final n <|> some (bare (filtered σ x)) else σ.final n) = some Y := fun n Y e => by rw [e]; split_ifs <;> rfl
  have up : ∀ i, i ≠ j → Function.update σ.mem j m' i = σ.mem i := fun i a => Function.update_of_ne a _ _
  have me : Function.update σ.mem j m' j = m' := Function.update_self ..
  by_cases hb : (σ.mem j).last = some .reveal
  · obtain ⟨rfl, rfl⟩ : m' = Phase.next w.plan (σ.mem j) (verdictOf w.plan (raw z) (σ.mem j) (filtered σ x)) ∧
        o = none := by
      rcases round_cases hr with ⟨-, a, b, -⟩ | ⟨-, ⟨-, a, -⟩ | ⟨t, a, b, -⟩⟩ | ⟨n, s, b, ps, sl, hm, -⟩
      · exact ⟨a, b⟩
      · exact absurd ht a
      · cases hb.symm.trans a; cases b
      · have := hm.basic.2.2.2.1
        rw [noted_amends (filtered σ x), Member.rank] at this
        rw [show Member.last _ = _ from hb] at this
        cases s <;> exact absurd this (by decide)
    obtain ⟨-, t2, -, t4⟩ := l2 _ hb nofun
    obtain ⟨t4, t5⟩ := t4 rfl
    have bf := ((h.good j).act (by rw [Member.rank, hb]; decide)).1
    have bv : ((σ.mem j).batch + 1).val = (σ.mem j).batch.val + 1 :=
      Fin.val_add_one_of_lt (Fin.lt_def.2 (by rw [Fin.val_last]; exact Nat.lt_succ_of_le bf))
    have all : ∀ k, Honest σ k → ∃ s, (k, Ctx.name (nameOf w.plan (σ.mem j)), Body.reveal s) ∈ σ.log := fun k hk => by
      have : k ∈ active w.plan (σ.mem j) := mem_sdiff.2 ⟨(mem_sdiff.1 hk.1).1, fun a =>
        (mem_union.1 (((hF.mem j).left ht l1).1 a)).elim (mem_sdiff.1 hk.1).2 hk.2⟩
      obtain ⟨⟨u, v⟩, hu⟩ := Option.isSome_iff_exists.1 (t2 k (mem_sdiff.2 ⟨this, hk.2⟩))
      obtain ⟨k1, k2⟩ := heard_sig hu
      have k2 := k2.resolve_left fun a => hk.2 (h.exposed.2.1 a)
      have k3 := h.log _ _ _ k2
      cases u <;> first | exact k3.elim | cases k1
      exact ⟨_, k2⟩
    have ahead : ∀ i, Honest σ i → (σ.mem i).batch = (σ.mem j).batch + 1 →
        outAfter z (σ.mem j) (filtered σ x) = (σ.mem i).out := fun i hi e => by
      obtain ⟨X, a⟩ := (h.good i).left (σ.mem j).batch (by rw [e, Fin.lt_def, bv]; exact Nat.lt_succ_self _)
      obtain ⟨Y, y1, y2⟩ := hC.last i _ _ hi a (by rw [e, bv])
      obtain ⟨⟨s, y3⟩, y4⟩ := y2 j hj
      rw [((h.shownAt y3).resolve_left (lt_irrefl _)).1] at y1
      cases t4 Y y1
      exact (outAfter_bare _ _).symm.trans (y4 rfl)
    refine ⟨fun i k hi hk e => ?_, fun i n s hi a e => ?_⟩
    · change (Function.update σ.mem j _ i).batch = (Function.update σ.mem j _ k).batch at e
      change (Function.update σ.mem j _ i).out = (Function.update σ.mem j _ k).out
      by_cases a : i = j <;> by_cases b : k = j
      · rw [a, b]
      · rw [a, me, up k b] at e ⊢; exact ahead k hk e.symm
      · rw [b, me, up i a] at e ⊢; exact (ahead i hi e).symm
      · rw [up i a, up k b] at e ⊢; exact hC.same i k hi hk e
    · change (Function.update σ.mem j _ i).batch.val = _ at e
      change ∃ Y, ite _ _ _ = some Y ∧ ∀ k, Honest σ k → (∃ s, _ ∈ σ.log) ∧ ((Function.update σ.mem j _ k).batch = _ →
        outAfter z (Function.update σ.mem j _ k) Y = (Function.update σ.mem j _ i).out)
      replace a : (i, Ctx.name n, Body.reveal s) ∈ σ.log := a
      have gone : ∀ {s}, (j, Ctx.name n, Body.reveal s) ∈ σ.log → (σ.mem j).batch + 1 ≠ n.1 := fun a e => by
        have := ((h.shownAt a).elim le_of_lt fun p => (congrArg Prod.fst p.1).le)
        rw [← e, Fin.le_def, bv] at this
        omega
      by_cases c : i = j
      · subst c
        rw [me] at e ⊢
        obtain rfl : n = nameOf w.plan (σ.mem i) := ((h.shownAt a).resolve_left fun p => by
          have := bv.symm.trans e; rw [Fin.lt_def] at p; omega).1
        refine ⟨bare (filtered σ x), ?_, fun k hk => ⟨all k hk, fun b => ?_⟩⟩
        · rw [if_pos ⟨rfl, hb⟩]
          cases e' : σ.final (nameOf w.plan (σ.mem i)) with
          | none => rfl
          | some Y => exact congrArg some (t4 Y e')
        · by_cases d : k = i
          · rw [d, me] at b; exact absurd b (gone a)
          · rw [up k d] at b ⊢
            obtain ⟨s', a'⟩ := all k hk
            obtain ⟨p1, p2⟩ := (h.shownAt a').resolve_left (b ▸ lt_irrefl _)
            exact (outAfter_bare _ _).trans (after_same' h hF ht l1 hj hk hb p2 p1 t5).symm
      · rw [up i c] at e ⊢
        obtain ⟨Y, y1, y2⟩ := hC.last i n s hi a e
        refine ⟨Y, fk n Y y1, fun k hk => ⟨(y2 k hk).1, fun b => ?_⟩⟩
        by_cases d : k = j
        · rw [d, me] at b
          obtain ⟨s', a'⟩ := (y2 j hj).1
          exact absurd b (gone a')
        · rw [up k d] at b ⊢; exact (y2 k hk).2 b
  · have kp : m'.batch = (σ.mem j).batch ∧ m'.out = (σ.mem j).out ∧ ∀ (n : w.τ.Name) s, (j, Ctx.name n, Body.reveal s) ∈
        (o.map fun y => (j, y.1, y.2.1)).toList → n.1 = (σ.mem j).batch := by
      rcases round_cases hr with ⟨a, -⟩ | ⟨rfl, hW⟩ | ⟨n, s, b, ps, sl, hm, rfl, rfl⟩
      · exact absurd a hb
      · obtain ⟨J, u, -, -, -, am⟩ := Waits.keeps hW
        rw [am]
        exact ⟨rfl, rfl, nofun⟩
      · obtain ⟨b1, b2, b3, -⟩ := hm.basic
        rw [noted_amends (filtered σ x)] at b1 b2
        refine ⟨b1, b2, fun n' s' a => ?_⟩
        obtain ⟨e1, e2⟩ : Ctx.name n' = context w.plan n s ∧ Body.reveal s' = b := by simpa using a
        subst e2
        cases b3
        exact (congrArg Prod.fst (Ctx.name.inj e1)).trans b1
    have bo : ∀ i, (Function.update σ.mem j m' i).batch = (σ.mem i).batch ∧
        (Function.update σ.mem j m' i).out = (σ.mem i).out := fun i => by
      by_cases c : i = j
      · rw [c, me]; exact ⟨kp.1, kp.2.1⟩
      · rw [up i c]; exact ⟨rfl, rfl⟩
    refine ⟨fun i k hi hk e => (bo i).2.trans ((hC.same i k hi hk ((bo i).1.symm.trans (e.trans (bo k).1))).trans
      (bo k).2.symm), fun i n s hi a e => ?_⟩
    replace e : (σ.mem i).batch.val = _ := (congrArg Fin.val (bo i).1).symm.trans e
    have a : (i, Ctx.name n, Body.reveal s) ∈ σ.log := (List.mem_append.1 a).resolve_left fun a => by
      obtain rfl : i = j := by
        cases o with
        | none => cases a
        | some y => exact congrArg Prod.fst (List.mem_singleton.1 a)
      rw [kp.2.2 n s a] at e
      omega
    obtain ⟨Y, y1, y2⟩ := hC.last i n s hi a e
    refine ⟨Y, fk n Y y1, fun k hk => ⟨(y2 k hk).1.imp fun _ => List.mem_append_right _, fun b => ?_⟩⟩
    replace b : (σ.mem k).batch = n.1 := (bo k).1.symm.trans b
    by_cases d : k = j
    · subst d
      obtain ⟨s', a'⟩ := (y2 k hk).1
      exact absurd ((h.shownAt a').resolve_left (b ▸ lt_irrefl _)).2 hb
    · exact (congrArg (outAfter z · Y) (up k d)).trans (((y2 k hk).2 b).trans (bo i).2.symm)
theorem close_after (hw : w.Ok N B η) (ht : w.base.timely) (hl : ¬ (after true z xs).late) :
    Close z (after true z xs) := by
  induction xs with
  | nil => exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ a => absurd a List.not_mem_nil⟩
  | cons x xs ih =>
    have h : Inv z (after true z xs) := inv_after hw
    have hF : Fair z (after true z xs) := fair_after hw
    have hle := le_step (z := z) (σ := after true z xs) true x
    rw [after_cons] at hl ⊢
    generalize after true z xs = σ at ih h hF hle hl
    have same : ∀ σ' : w.State, σ.Le σ' → σ'.mem = σ.mem → σ'.log = σ.log → σ'.final = σ.final → σ'.late = σ.late →
        ¬ σ'.late → Close z σ' := fun σ' a e1 e2 e3 e4 l => by
      have hh : ∀ i, Honest σ' i → Honest σ i := fun i b => ⟨b.1, fun c => b.2 (a.corrupt c)⟩
      obtain ⟨c1, c2⟩ := ih (e4 ▸ l)
      refine ⟨fun i k a b => e1 ▸ c1 i k (hh i a) (hh k b), fun i n s a => ?_⟩
      rw [e1, e2, e3]
      exact fun b c => (c2 i n s (hh i a) b c).imp fun Y d => ⟨d.1, fun k hk => d.2 k (hh k hk)⟩
    cases x
    case round j x =>
      simp only [step] at hl ⊢
      obtain ⟨s, e⟩ := before_real (z := z) (σ := σ) j x
      rw [e] at hl ⊢
      have er : record z { σ with secret := s } j x = { record z σ j x with secret := s } := by
        unfold record
        rw [show out z { σ with secret := s } j x = out z σ j x from rfl]
        cases out z σ j x <;> rfl
      rw [er] at hl ⊢
      have := Close.record h hF ht j x hl ih
      exact ⟨this.1, this.2⟩
    all_goals
      refine same _ hle ?_ ?_ ?_ ?_ hl <;> simp only [step, clean_none h.shift.2] <;> (try split_ifs) <;> rfl

theorem orderly (hw : w.Ok N B η) : w.Orderly := fun 𝒜 => by
  rw [play_eq]
  have : (fun (_ : Unit) (z : w.Draws) xs => TwoUses (after true z xs) ∨ Framed (after true z xs) ∨
      Misblamed (after true z xs) ∨ RanOut (after true z xs) ∨ Apart (after true z xs)) = fun _ _ _ => False := by
    funext _ z xs
    have hF : Fair z (after true z xs) := fair_after hw
    refine propext ⟨?_, False.elim⟩
    rintro (a | ⟨j, ⟨y, hy, a⟩ | ⟨t, a⟩⟩ | ⟨t, l, j, y, hy, a⟩ | ⟨t, l, c, j, a⟩ |
      ⟨t, l, i, j, hi, hj, e, a⟩)
    · exact not_twoUses hw (inv_after hw) a
    · exact a ((hF.mem j).named y hy)
    · exact a ((hF.mem j).out t)
    · exact a.elim (· ((hF.mem j).blamed t l y hy).2) fun a => ((hF.mem j).blamed t l y hy).1 a.2 a.1
    · obtain ⟨b1, b2⟩ := (hF.mem j).left t l
      exact absurd (((b2 c).trans (card_le_card (sdiff_subset.trans b1))).trans c) (not_le.2 a)
    · exact a ((close_after hw t l).same i j hi hj e)
  rw [this]
  simp [Tree.prob, Tree.val_const]
end Seed.Phase.Game
