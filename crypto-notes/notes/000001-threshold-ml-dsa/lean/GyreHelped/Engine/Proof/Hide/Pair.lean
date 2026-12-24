import GyreHelped.Engine.Statement.Hides
import GyreHelped.Engine.Proof.Check.Natural
import GyreHelped.Engine.Proof.Check.Rules
/-! # Two helpers' plans as one plan of pairs

The check before and after a change is one plan on pairs of values: its first components are the plan before, its second the
plan after (`Check.natural` with the two projections). So the two stand at the same kind of node, and what they send differs
only where a value of the plan of pairs has two different components. `Good` says, along a view, that at each round of shows
the two components of each value differ by the covers' change, and that each listed value has equal components. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
set_option linter.constructorNameAsVariable false

namespace Hide
variable {κ : ℕ} {α β : Type}

/-- Two shows of one shape as one show of pairs. -/
def pairShow (x y : Show Fq) : Show (Fq × Fq) :=
  ⟨List.zipWith (fun p q => ((p.1, q.1), (p.2, q.2))) x.pairs y.pairs, (x.lin, y.lin)⟩
/-- Two logs of one shape as one log of pairs, with the lanes of the first. -/
def pairLog (l₁ l₂ : List (Show Fq × (Fin κ → Fq))) : List (Show (Fq × Fq) × (Fin κ → Fq)) :=
  List.zipWith (fun x y => (pairShow x.1 y.1, x.2)) l₁ l₂

theorem zipWith_fst {A B C D : Type} (f : A → C) (g : B → D) :
    ∀ (l₁ : List A) (l₂ : List B), l₁.length = l₂.length → (List.zipWith (fun p q => (f p, g q)) l₁ l₂).map Prod.fst = l₁.map f
  | [], [], _ => rfl
  | x :: l₁, y :: l₂, h => by simp only [List.zipWith_cons_cons, List.map_cons, zipWith_fst f g l₁ l₂ (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
theorem zipWith_snd {A B C D : Type} (f : A → C) (g : B → D) :
    ∀ (l₁ : List A) (l₂ : List B), l₁.length = l₂.length → (List.zipWith (fun p q => (f p, g q)) l₁ l₂).map Prod.snd = l₂.map g
  | [], [], _ => rfl
  | x :: l₁, y :: l₂, h => by simp only [List.zipWith_cons_cons, List.map_cons, zipWith_snd f g l₁ l₂ (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem map_fst_pairShow {x y : Show Fq} (h : x.pairs.length = y.pairs.length) : (pairShow x y).map Prod.fst = x := by
  have e := zipWith_fst (fun p : Fq × Fq => (p.1, p.2)) (fun q : Fq × Fq => (q.1, q.2)) x.pairs y.pairs h
  simp only [Show.map, pairShow]
  congr 1
  rw [show (List.zipWith (fun p q => ((p.1, q.1), (p.2, q.2))) x.pairs y.pairs).map (Prod.map Prod.fst Prod.fst) =
    (List.zipWith (fun p q => ((p.1, p.2), (q.1, q.2))) x.pairs y.pairs).map Prod.fst from ?_]
  · rw [e]; simp
  · rw [List.map_zipWith, List.map_zipWith]; rfl
theorem map_snd_pairShow {x y : Show Fq} (h : x.pairs.length = y.pairs.length) : (pairShow x y).map Prod.snd = y := by
  have e := zipWith_snd (fun p : Fq × Fq => (p.1, p.2)) (fun q : Fq × Fq => (q.1, q.2)) x.pairs y.pairs h
  simp only [Show.map, pairShow]
  congr 1
  rw [show (List.zipWith (fun p q => ((p.1, q.1), (p.2, q.2))) x.pairs y.pairs).map (Prod.map Prod.snd Prod.snd) =
    (List.zipWith (fun p q => ((p.1, p.2), (q.1, q.2))) x.pairs y.pairs).map Prod.snd from ?_]
  · rw [e]; simp
  · rw [List.map_zipWith, List.map_zipWith]; rfl

/-- The value of a show read through a ring map. -/
theorem value_map_ringHom {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (x : Show S) :
    (x.map f).value = f x.value := by
  simp only [Show.map, Show.value, List.map_map, map_add, map_list_sum]
  congr 2
  exact List.map_congr_left fun p _ => by simp

/-- At a node of a plan of pairs: at a round of shows the two components of each value differ by the change `cd` of the covers
from place `k`, and at a list or a sealed list each value has equal components. -/
def NodeGood (cd : ℕ → Fq) (k : ℕ) : Plan κ (Fq × Fq) α → Prop
  | .show v _ => ∀ i < v.length, ((v.getD i ⟨[], 0⟩).value).2 - ((v.getD i ⟨[], 0⟩).value).1 = cd (k + i)
  | .list v _ => ∀ x ∈ v, x.1.1 = x.1.2
  | .sealed v _ => ∀ x ∈ v, x.1.1 = x.1.2
  | _ => True

/-- Along the view `V`, after the inputs `pre`, every node is good, with covers counted as `sends` counts them. -/
def Good (cd : ℕ → Fq) (pre : List (Input κ)) (c : Plan κ (Fq × Fq) α) (V : List (Input κ)) : Prop :=
  ∀ W, W <+: V → NodeGood cd (coversUsed (pre ++ W)) (c.run W)

theorem good_of {cd : ℕ → Fq} {pre : List (Input κ)} {c : Plan κ (Fq × Fq) α} {V : List (Input κ)}
    (hnode : NodeGood cd (coversUsed pre) c) (htail : ∀ e V', V = e :: V' → Good cd (pre ++ [e]) (c.after e) V') :
    Good cd pre c V := by
  intro W hW
  rcases W with _ | ⟨e, W'⟩
  · simpa using hnode
  · obtain ⟨t, ht⟩ := hW
    rcases V with _ | ⟨e', V'⟩
    · simp at ht
    · simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      have := htail e (W' ++ t) rfl W' ⟨t, rfl⟩
      simpa using this

theorem good_stop (cd : ℕ → Fq) (pre V : List (Input κ)) : Good cd pre (Plan.stop : Plan κ (Fq × Fq) α) V := by
  intro W _; rw [Plan.run_stop]; trivial

theorem good_step {cd : ℕ → Fq} {pre : List (Input κ)} {c k : Plan κ (Fq × Fq) α} {V : List (Input κ)} (e₀ : Input κ)
    (hnode : NodeGood cd (coversUsed pre) c) (he : c.after e₀ = k) (hoth : ∀ e, e ≠ e₀ → c.after e = .stop)
    (h : ∀ V', V = e₀ :: V' → Good cd (pre ++ [e₀]) k V') : Good cd pre c V :=
  good_of hnode fun e V' hV => by
    by_cases he' : e = e₀
    · subst he'; rw [he]; exact h V' hV
    · rw [hoth e he']; exact good_stop _ _ _

theorem same_map {S S' S'' : Type} {α' α'' : Type} (f : S → S') (f' : S → S'') (gα : α → α') (gα' : α → α'') :
    ∀ c : Plan κ S α, Same (c.map f gα) (c.map f' gα')
  | .deal r k _ => ⟨rfl, rfl⟩
  | .show v _ => by simp [Plan.map, Same]
  | .echo _ => trivial
  | .take _ => trivial
  | .list v _ => by simp [Plan.map, Same, List.map_map]
  | .coin t _ => rfl
  | .sealed v _ => by simp [Plan.map, Same, List.map_map]
  | .pass _ => trivial
  | .stop => trivial

theorem mapLog_fst_pairLog : ∀ (l₁ l₂ : List (Show Fq × (Fin κ → Fq))), l₁.length = l₂.length →
    (∀ i < l₁.length, ((l₁.getD i (⟨[], 0⟩, 0)).1.pairs.length = (l₂.getD i (⟨[], 0⟩, 0)).1.pairs.length)) →
    mapLog Prod.fst (pairLog l₁ l₂) = l₁
  | [], [], _, _ => rfl
  | x :: l₁, y :: l₂, h, hp => by
    simp only [pairLog, List.zipWith_cons_cons, mapLog, List.map_cons, Prod.map, id] at *
    rw [map_fst_pairShow (by simpa using hp 0 (by simp))]
    congr 1
    exact mapLog_fst_pairLog l₁ l₂ (by simpa using h) fun i hi => by simpa using hp (i + 1) (by simp; omega)
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem mapLog_snd_pairLog : ∀ (l₁ l₂ : List (Show Fq × (Fin κ → Fq))), l₁.length = l₂.length →
    (∀ i < l₁.length, ((l₁.getD i (⟨[], 0⟩, 0)).1.pairs.length = (l₂.getD i (⟨[], 0⟩, 0)).1.pairs.length)) →
    (∀ i < l₁.length, (l₁.getD i (⟨[], 0⟩, 0)).2 = (l₂.getD i (⟨[], 0⟩, 0)).2) →
    mapLog Prod.snd (pairLog l₁ l₂) = l₂
  | [], [], _, _, _ => rfl
  | x :: l₁, y :: l₂, h, hp, hl => by
    simp only [pairLog, List.zipWith_cons_cons, mapLog, List.map_cons, Prod.map, id] at *
    rw [map_snd_pairShow (by simpa using hp 0 (by simp)), show x.2 = y.2 by simpa using hl 0 (by simp)]
    congr 1
    exact mapLog_snd_pairLog l₁ l₂ (by simpa using h) (fun i hi => by simpa using hp (i + 1) (by simp; omega))
      fun i hi => by simpa using hl (i + 1) (by simp; omega)
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

/-- The check of pairs at a helper's point, on pairs of tapes and the log of pairs. -/
def checkPair (g : Geometry) (x : Fq) (n : ℕ) (τ₁ τ₂ τ'₁ τ'₂ : ℕ → Fq) (log₁ log₂ : List (Show Fq × (Fin g.κ → Fq)))
    (a : α) (a₁ : β) : Plan g.κ (Fq × Fq) (α × β) :=
  check g ((At g.κ x).prod (At g.κ x)) n (fun u => (τ₁ u, τ₂ u)) (fun u => (τ'₁ u, τ'₂ u)) (pairLog log₁ log₂) (.pass (a, a₁))

theorem checkPair_fst (g : Geometry) (x : Fq) (n : ℕ) (τ₁ τ₂ τ'₁ τ'₂ : ℕ → Fq) (log₁ log₂ : List (Show Fq × (Fin g.κ → Fq)))
    (a : α) (a₁ : β) (hl : log₁.length = log₂.length)
    (hp : ∀ i < log₁.length, ((log₁.getD i (⟨[], 0⟩, 0)).1.pairs.length = (log₂.getD i (⟨[], 0⟩, 0)).1.pairs.length)) :
    (checkPair g x n τ₁ τ₂ τ'₁ τ'₂ log₁ log₂ a a₁).map Prod.fst Prod.fst = check g (At g.κ x) n τ₁ τ'₁ log₁ (.pass a) := by
  rw [checkPair, show (Prod.fst : Fq × Fq → Fq) = ⇑(LinearMap.fst Fq Fq Fq) from rfl, check_map (LinearMap.fst Fq Fq Fq) g,
    LinearMap.fst_prod]
  simp only [LinearMap.coe_fst]
  rw [mapLog_fst_pairLog log₁ log₂ hl hp]
  rfl

theorem checkPair_snd (g : Geometry) (x : Fq) (n : ℕ) (τ₁ τ₂ τ'₁ τ'₂ : ℕ → Fq) (log₁ log₂ : List (Show Fq × (Fin g.κ → Fq)))
    (a : α) (a₁ : β) (hl : log₁.length = log₂.length)
    (hp : ∀ i < log₁.length, ((log₁.getD i (⟨[], 0⟩, 0)).1.pairs.length = (log₂.getD i (⟨[], 0⟩, 0)).1.pairs.length))
    (hlanes : ∀ i < log₁.length, (log₁.getD i (⟨[], 0⟩, 0)).2 = (log₂.getD i (⟨[], 0⟩, 0)).2) :
    (checkPair g x n τ₁ τ₂ τ'₁ τ'₂ log₁ log₂ a a₁).map Prod.snd Prod.snd = check g (At g.κ x) n τ₂ τ'₂ log₂ (.pass a₁) := by
  rw [checkPair, show (Prod.snd : Fq × Fq → Fq) = ⇑(LinearMap.snd Fq Fq Fq) from rfl, check_map (LinearMap.snd Fq Fq Fq) g,
    LinearMap.snd_prod]
  simp only [LinearMap.coe_snd]
  rw [mapLog_snd_pairLog log₁ log₂ hl hp hlanes]
  rfl

/-- Good nodes of the plan of pairs give the same kind of node and the same sends for the two plans. -/
theorem same_sends_of_good {c : Plan κ (Fq × Fq) (α × β)} {cv₁ cv₂ : ℕ → Fq} {V : List (Input κ)}
    (hG : Good (fun p => cv₂ p - cv₁ p) [] c V) (W : List (Input κ)) (hW : W <+: V) :
    Same ((c.map Prod.fst Prod.fst).run W) ((c.map Prod.snd Prod.snd).run W) ∧
      sends (c.map Prod.fst Prod.fst) (fun _ p => cv₁ p) W = sends (c.map Prod.snd Prod.snd) (fun _ p => cv₂ p) W := by
  have hn := hG W hW
  simp only [List.nil_append] at hn
  refine ⟨by rw [Plan.run_map, Plan.run_map]; exact same_map _ _ _ _ _, ?_⟩
  unfold sends
  rw [Plan.run_map, Plan.run_map]
  rcases hc : c.run W with _ | ⟨v, k⟩ | _ | _ | ⟨v, k⟩ | _ | ⟨v, k⟩ | _ | _ <;> rw [hc] at hn <;> simp only [Plan.map]
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_mapIdx, List.getElem_map]
    have := hn i (by simpa using h1)
    rw [List.getD_eq_getElem _ _ (by simpa using h1)] at this
    have hi : i < v.length := by simpa using h1
    have e1 : (Show.map Prod.fst (v[i]'hi)).value = ((v[i]'hi).value).1 := value_map_ringHom (RingHom.fst Fq Fq) _
    have e2 : (Show.map Prod.snd (v[i]'hi)).value = ((v[i]'hi).value).2 := value_map_ringHom (RingHom.snd Fq Fq) _
    rw [e1, e2]
    linear_combination -this
  · simp only [List.map_map]
    exact List.map_congr_left fun x hx => hn x hx
  · simp only [List.map_map]
    exact List.map_congr_left fun x hx => hn x hx
end Hide
end GyreHelped.Engine
