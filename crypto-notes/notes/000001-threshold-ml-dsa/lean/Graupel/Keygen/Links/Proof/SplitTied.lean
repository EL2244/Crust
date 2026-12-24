import Graupel.Keygen.Links.Proof.SplitTables
/-! # The tables on both sides agree, call by call -/
noncomputable section
namespace Graupel.Keygen.Links.Split
open Classical Function Common Common.Channels
open MoulinUnaided MoulinUnaided.EngineWire
open Cut (session Session)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)}

theorem side_inj {ι : Type} [DecidableEq ι] {a b : ι} (ne : a ≠ b) {o o' : Option ι} (h : ∀ i ∈ o, i = a ∨ i = b) (h' : ∀ i ∈ o', i = a ∨ i = b)
    (e : o.map (fun i => decide (i = b)) = o'.map fun i => decide (i = b)) : o = o' := by
  rcases o with _ | i <;> rcases o' with _ | i' <;> first | rfl | cases e | skip
  rcases h i rfl with rfl | rfl <;> rcases h' i' rfl with rfl | rfl <;> simp_all [eq_comm]
theorem pairIn_sorted {G : Moulin.Engine.Setup} (s : Name G) (i j : Party) : pairIn s (min i j) (max i j) = pairIn s i j := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; unfold pairIn
    by_cases q : i.val < G.n ∧ j.val < G.n
    · rw [dif_pos q, dif_pos q.symm, min_comm, max_comm]
    · rw [dif_neg q, dif_neg fun e => q e.symm]
theorem greater {i j : Party} (ne : j ≠ i) : decide (some i = some (max i j)) = decide (j < i) := by
  rcases lt_or_gt_of_ne ne with h | h
  · simp [max_eq_left h.le, h]
  · simp [h.ne, h.le]

def fitE {G : Moulin.Engine.Setup} (y : Read G) : Prop :=
  (session y.2).2.1 ≠ (session y.2).2.2 ∧ ∀ i ∈ y.1, i = (session y.2).2.1 ∨ i = (session y.2).2.2
def fitL (y : J.late.Paired J.late.Name J.late.Hist) : Prop :=
  y.1.2 = (min y.2.1 y.2.2.1, max y.2.1 y.2.2.1) ∧ y.1.2.1 ≠ y.1.2.2 ∧ ∀ i ∈ y.1.1, i = y.1.2.1 ∨ i = y.1.2.2
def atE (y : Read (Program.setup T N C R)) : Option Bool × J.Plain := (y.1.map (· = (session y.2).2.2), .inl y.2)
def atL (y : J.late.Paired J.late.Name J.late.Hist) : Option Bool × J.Plain := (y.1.1.map (· = y.1.2.2), .inr y.2)
theorem atE_inj {y y' : Read (Program.setup T N C R)} (f : fitE y) (f' : fitE y') (e : atE (J := J) y = atE y') : y = y' := by
  obtain ⟨i, x⟩ := y; obtain ⟨i', x'⟩ := y'
  obtain ⟨e, ⟨⟩⟩ := Prod.mk.inj e
  exact Prod.ext (side_inj f.1 f.2 f'.2 e) rfl
theorem atL_inj {y y' : J.late.Paired J.late.Name J.late.Hist} (f : fitL y) (f' : fitL y') (e : atL y = atL y') : y = y' := by
  obtain ⟨⟨i, h⟩, x⟩ := y; obtain ⟨⟨i', h'⟩, x'⟩ := y'
  obtain ⟨e, ⟨⟩⟩ := Prod.mk.inj e
  obtain rfl : h = h' := f.1.trans f'.1.symm
  exact Prod.ext (Prod.ext (side_inj f.2.1 f.2.2 f'.2.2 e) rfl) rfl

/-- The sides in c are cut, and those in rd have read on the left. -/
structure Tied (c rd : Side J → Prop) (u : Left J) (v : Right J) : Prop where
  cut : u.1.cut = c
  grows : ∀ s, rd s → u.1.read s
  cutE : ∀ i h, v.1.cut i h ↔ c (h, decide (i = h.2.2))
  read : ∀ i h, v.1.read i h → u.1.read (h, decide (i = h.2.2))
  late : v.1.late → u.1.late
  pub : ∀ z, u.2.2 (.inl z) = v.2.2 (.inl z)
  coin : ∀ y, u.2.2 (.inr y) = v.2.2 (.inr (.inr y))
  tabE : ∀ y, fitE y → (u.2.1 (atE y)).map (·.1) = v.2.1 y
  tabL : ∀ y, fitL y → (u.2.1 (atL y)).map (·.2) = v.2.2 (.inr (.inl y))
theorem tied_init : Tied (fun _ => False) (fun _ => False) (Left.init (J := J)) .init :=
  ⟨rfl, fun _ => id, fun _ _ => .rfl, fun _ _ => id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
variable {c rd : Side J → Prop}
/-- The name of the key that i holds with j in the session s. -/
def mark (c : Side J → Prop) (s : J.late.Name) (i j : Party) : Option Party :=
  if ∃ h ∈ pairIn (G := Program.setup T N C R) s i j, c (h, decide (j < i)) then some i else none
abbrev low (z : Z J) := left (J := J) (.inl z)
abbrev low' (z : Z J) := right (J := J) (.inl z)
/-- Programs of the later rounds, side by side. -/
abbrev Low (c rd : Side J → Prop) {α β : Type} (P : α → β → Prop) (p : Prog (Z J) Z.Ans α) (p' : Prog (Z J) Z.Ans β) :=
  Along (R₁ := Z.Ans) (R₂ := Z.Ans) low low' (Tied c rd) P p p'
/-- Programs of all rounds, side by side. -/
abbrev High (c rd : Side J → Prop) {α β : Type} (P : α → β → Prop) (p : Prog (Asks J (Side J)) Asks.Ans α)
  (p' : Prog (Asks J (Cut.Sides (Program.setup T N C R))) Asks.Ans β) := Along left right (Tied c rd) P p p'
theorem law_left {α : Type} (p : Prog (Z J) Z.Ans α) (u) :
    lawWith left (p.via fun y => .ask (.inl y) .ret) u = lawWith (R := Z.Ans) low p u :=
  (lawWith_via ..).trans (congrArg (lawWith · p u) (funext₂ fun _ _ => lawWith_call ..))
theorem law_right {α : Type} (p : Prog (Z J) Z.Ans α) (v) :
    lawWith right (p.via fun y => .ask (.inl y) .ret) v = lawWith (R := Z.Ans) low' p v :=
  (lawWith_via ..).trans (congrArg (lawWith · p v) (funext₂ fun _ _ => lawWith_call ..))
theorem Low.high {α β : Type} {P : α → β → Prop} {p p'} (h : Low c rd P p p') :
    High c rd P (p.via fun y => .ask (.inl y) .ret) (p'.via fun y => .ask (.inl y) .ret) := fun u v i => by
  rw [law_left, law_right]; exact h u v i

theorem pub_step (z : Public) : Low c rd Eq (.ask (.inl z) .ret) (.ask (.inl z) .ret) := fun u v t => by
  refine (lawWith_call ..).symm ▸ (lawWith_call ..).symm ▸ Coupled.map ((cp_ro (ν := Outer.dist) (ν' := Z.dist) (a := .inl z) (b := .inl z) id
    (PMF.map_id _) ((Option.map_id_apply ..).trans (t.pub z))).imp ?_)
  rintro r r' ⟨e, same, a, b⟩
  refine ⟨e, t.cut, t.grows, t.cutE, t.read, t.late, fun y => ?_, fun y => (a _ (by exact nofun)).trans ((t.coin y).trans (b _ (by exact nofun)).symm), t.tabE,
    fun y f => (t.tabL y f).trans (b _ (by exact nofun)).symm⟩
  by_cases q : y = z
  · subst q; exact (Option.map_id_apply ..).symm.trans same
  · exact (a _ fun e => q (Sum.inl.inj e)).trans ((t.pub y).trans (b _ fun e => q (Sum.inl.inj e)).symm)
theorem coin_step (z : J.late.Drawn J.late.Hist) : Low c rd Eq (.ask (.inr (.inr z)) .ret) (.ask (.inr (.inr z)) .ret) := fun u v t => by
  refine (lawWith_call ..).symm ▸ (lawWith_call ..).symm ▸ Coupled.map ((cp_ro (ν := Outer.dist) (ν' := Z.dist) (a := .inr z) (b := .inr (.inr z)) id
    (PMF.map_id _) ((Option.map_id_apply ..).trans (t.coin z))).imp ?_)
  rintro r r' ⟨e, same, a, b⟩
  refine ⟨e, t.cut, t.grows, t.cutE, t.read, t.late, fun y => (a _ (by exact nofun)).trans ((t.pub y).trans (b _ (by exact nofun)).symm), fun y => ?_, t.tabE,
    fun y f => (t.tabL y f).trans (b _ (by exact nofun)).symm⟩
  by_cases q : y = z
  · subst q; exact (Option.map_id_apply ..).symm.trans same
  · exact (a _ fun e => q (Sum.inr.inj e)).trans ((t.coin y).trans (b _ fun e => q (Sum.inr.inj (Sum.inr.inj e))).symm)
theorem root_late {s : J.late.Name} {i j : Party} {x : Input J.late.Name J.late.Hist} (hs : x.2.2.name = s)
    (hx : (min i j, max i j) = (min x.1 x.2.1, max x.1 x.2.1)) : J.plan.root (.inr x) = (·, false) <$> pairIn s i j := by
  obtain ⟨a, b⟩ := Prod.mk.inj hx
  rw [← pairIn_sorted, a, b, pairIn_sorted, ← hs]; rfl
theorem pair_step {s : J.late.Name} {i j : Party} (ne : j ≠ i) {x : Input J.late.Name J.late.Hist} (hs : x.2.2.name = s)
    (hx : (min i j, max i j) = (min x.1 x.2.1, max x.1 x.2.1)) :
    Low c rd Eq (.ask (.inr (.inl ((some i, min i j, max i j), x))) .ret) (.ask (.inr (.inl ((mark c s i j, min i j, max i j), x))) .ret) := by
  intro u v t
  have fit : fitL (J := J) ((mark c s i j, min i j, max i j), x) := ⟨hx, fun e => ne (by rcases le_total i j with q | q <;> simp_all), fun k hk => by
    obtain rfl : i = k := by simp only [mark, Option.mem_def] at hk; split_ifs at hk; exact Option.some.inj hk
    exact (le_total i j).imp (min_eq_left · |>.symm) (max_eq_left · |>.symm)⟩
  have e : atL ((mark c s i j, min i j, max i j), x) = (if ∃ k ∈ J.plan.root (.inr x), u.1.cut (k.1, decide (some i = some (max i j))) then
      some (decide (some i = some (max i j))) else none, .inr x) := by
    rw [root_late hs hx, t.cut, greater ne, atL, mark]
    refine Prod.ext ?_ rfl
    by_cases q : ∃ h ∈ pairIn (G := Program.setup T N C R) s i j, c (h, decide (j < i))
    · rw [if_pos q, if_pos (let ⟨h, a, b⟩ := q; ⟨(h, false), by rw [show pairIn s i j = some h from a]; rfl, b⟩), ← greater ne]; simp
    · rw [if_neg q, if_neg fun ⟨k, a, b⟩ => let ⟨h, a, e⟩ := Option.map_eq_some_iff.1 a; q ⟨h, a, by subst e; exact b⟩]; rfl
  refine (lawWith_call ..).symm ▸ (lawWith_call ..).symm ▸ ?_
  simp only [low, low', left, right, look, PMF.map_comp, ← e]
  refine Coupled.map ((cp_ro (ν := fun _ => unif Broad) (ν' := Z.dist) (b := .inr (.inl _)) (·.2) (map_snd ..) (t.tabL _ fit)).imp ?_)
  rintro r r' ⟨e, same, a, b⟩
  refine ⟨e, t.cut, fun s h => .inl (t.grows s h), t.cutE, fun i h q => .inl (t.read i h q), t.late, fun y => (t.pub y).trans (b _ (by exact nofun)).symm,
    fun y => (t.coin y).trans (b _ (by exact nofun)).symm, fun y f => (congrArg _ (a _ (by exact fun q => nomatch (Prod.mk.inj q).2))).trans (t.tabE y f), fun y f => ?_⟩
  by_cases q : y = ((mark c s i j, min i j, max i j), x)
  · subst q; exact same
  · exact (congrArg _ (a _ fun e => q (atL_inj f fit e))).trans ((t.tabL y f).trans (b _ fun e => q (Sum.inl.inj (Sum.inr.inj e))).symm)
theorem pair_reads {s : J.late.Name} {i j : Party} (ne : j ≠ i) {x : Input J.late.Name J.late.Hist} (hs : x.2.2.name = s)
    (hx : (min i j, max i j) = (min x.1 x.2.1, max x.1 x.2.1)) (u : Left J) :
    ∀ r ∈ (low (.inr (.inl ((some i, min i j, max i j), x))) u).support, ∀ h ∈ pairIn s i j, r.2.1.read (h, decide (j < i)) := by
  simp only [low, left, look, PMF.map_comp, PMF.mem_support_map_iff]
  rintro _ ⟨r, -, rfl⟩ h hh
  exact .inr ⟨(h, false), (root_late hs hx).trans (by rw [show pairIn s i j = some h from hh]; rfl), by rw [greater ne]⟩
theorem read_step {i} {x : Plain (Program.setup T N C R)} (f : fitE (some i, x)) :
    High c rd Eq (.ask (.inr (.inr (some i, x))) .ret) (.ask (.inr (.inr (some i, x))) .ret) := by
  intro u v t
  have fit : fitE ((some i).filter (v.1.cut · (session x)), x) := ⟨f.1, fun j hj => f.2 j (by
    dsimp only at hj; exact (Option.mem_filter_iff.1 hj).1)⟩
  have e : atE (J := J) ((some i).filter (v.1.cut · (session x)), x) = (if ∃ k ∈ J.plan.root (.inl x), u.1.cut (k.1, decide (some i = some (session x).2.2))
      then some (decide (some i = some (session x).2.2)) else none, .inl x) := by
    simp only [atE, Option.filter, t.cutE, t.cut, Option.some.injEq, decide_eq_true_eq]
    refine Prod.ext ?_ rfl
    by_cases q : c (session x, decide (i = (session x).2.2))
    · rw [if_pos q, if_pos ⟨(session x, false), rfl, q⟩]; rfl
    · rw [if_neg q, if_neg fun ⟨k, a, b⟩ => q (by cases a; exact b)]; rfl
  refine (lawWith_call ..).symm ▸ (lawWith_call ..).symm ▸ ?_
  simp only [left, right, look, PMF.map_comp, ← e]
  refine Coupled.map ((cp_ro (ν := fun _ => unif Broad) (ν' := fun _ => unif (Wide.Ans J.engine)) (·.1) (map_fst ..) (t.tabE _ fit)).imp ?_)
  rintro r r' ⟨e, same, a, b⟩
  refine ⟨e, t.cut, fun s h => .inl (t.grows s h), t.cutE, fun j h q => q.imp (t.read j h) ?_, t.late, t.pub, t.coin, fun y f => ?_,
    fun y f => (congrArg _ (a _ (by exact fun q => nomatch (Prod.mk.inj q).2))).trans (t.tabL y f)⟩
  · rintro ⟨⟨⟩, rfl⟩; exact ⟨_, rfl, by simp⟩
  · by_cases q : y = ((some i).filter (v.1.cut · (session x)), x)
    · subst q; exact same
    · exact (congrArg _ (a _ fun e => q (atE_inj f fit e))).trans ((t.tabE y f).trans (b _ q).symm)
theorem Tied.cuts {u v} (t : Tied c rd u v) (s : Side J) : Tied (fun x => c x ∨ x = s) rd
    (⟨fun x => u.1.cut x ∨ x = s, u.1.read, u.1.late ∨ u.1.read s⟩, u.2)
    (⟨v.1.cut ⊔ fun i h => (h, decide (i = h.2.2)) = s, v.1.read, v.1.late ∨ ∃ i h, (h, decide (i = h.2.2)) = s ∧ v.1.read i h⟩, v.2) :=
  ⟨by rw [t.cut], t.grows, fun i h => or_congr_left (t.cutE i h), t.read, fun q => q.imp t.late fun ⟨i, h, a, b⟩ => a ▸ t.read i h b,
    t.pub, t.coin, t.tabE, t.tabL⟩
end Graupel.Keygen.Links.Split
