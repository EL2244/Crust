import Pingo.Game.Inner.Base

/-! # Pingo: the layout under which a cell is read

Each cell has a name, and the ledger gives the layout of that name once it is registered. An allowed call keeps it. -/
noncomputable section
namespace Pingo.Game.Splitting
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family}

/-- The layout of the name of a cell. -/
def home (l : Ledger Γ) : Cell Γ → Option (Layout Γ)
  | .bit pid .. | .piece (.kappa pid ..) | .piece (.leaf pid ..) => l.layout pid
  | .piece (.later ct ..) | .elem (.fold ct ..) | .gate ct .. => (l.place ct).map (·.2.2)
  | .elem (.toss lst) => (l.listed lst).bind l.layout
  | .elem (.key vw _) | .elem (.blind vw _) | .elem (.pad vw _) | .mask vw => ((l.scene vw).bind (l.place ·.ct)).map (·.2.2)
/-- The items of each view are named by the pool and the content of the view. -/
def Named (l : Ledger Γ) : Prop := ∀ vw s, l.scene vw = some s →
  ∃ y ∈ l.place s.ct, ∀ p, (s.item p).name.pid = y.1 ∧ (s.item p).name.ct = s.ct

theorem layout_of_place {l : Ledger Γ} {ct y} (h : l.place ct = some y) : l.layout y.1 = some y.2.2 := by
  obtain ⟨z, -, hz⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hz
  exact hL

variable {C : Finset (Party Γ)} {T : Tapes Γ} {pick} {l : Ledger Γ} {x : Inner Γ} (hx : l.Allows C T pick x) (a : x.Ans)
include hx
theorem layout_stays {pid L} (h : l.layout pid = some L) : Ledger.layout (⟨x, a⟩ :: l) pid = some L := by
  cases x
  case pool p M =>
    have : p ≠ pid := fun e => by subst e; cases h.symm.trans hx
    simpa only [Ledger.layout, List.findSome?_cons, if_neg this] using h
  all_goals exact h
theorem listed_stays {lst pid} (h : l.listed lst = some pid) : Ledger.listed (⟨x, a⟩ :: l) lst = some pid := by
  cases x
  case list p M =>
    have : p ≠ lst := fun e => by subst e; cases h.symm.trans hx.1
    simpa only [Ledger.listed, List.findSome?_cons, if_neg this] using h
  all_goals exact h
theorem scene_stays {vw s} (h : l.scene vw = some s) : Ledger.scene (⟨x, a⟩ :: l) vw = some s := by
  cases x
  case view p M =>
    have : p ≠ vw := fun e => by subst e; cases h.symm.trans hx.1
    simpa only [Ledger.scene, List.findSome?_cons, if_neg this] using h
  all_goals exact h
theorem place_stays {ct y} (h : l.place ct = some y) : Ledger.place (⟨x, a⟩ :: l) ct = some y := by
  obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hy
  refine Option.bind_eq_some_iff.2 ⟨z, ?_, by rw [layout_stays hx a hL]; rfl⟩
  cases x
  case content p M b =>
    have : p ≠ ct := fun e => by subst e; cases h.symm.trans hx.1
    simpa only [List.findSome?_cons, if_neg this] using hz
  all_goals exact hz
theorem home_stays {c L} (h : home l c = some L) : home (⟨x, a⟩ :: l) c = some L := by
  have one {ct} (h : (l.place ct).map (·.2.2) = some L) : (Ledger.place (⟨x, a⟩ :: l) ct).map (·.2.2) = some L := by
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 h
    rw [place_stays hx a hy]; exact congrArg some e
  have two {vw} (h : ((l.scene vw).bind (l.place ·.ct)).map (·.2.2) = some L) :
      ((Ledger.scene (⟨x, a⟩ :: l) vw).bind (Ledger.place (⟨x, a⟩ :: l) ·.ct)).map (·.2.2) = some L := by
    cases hs : l.scene vw with
    | none => rw [hs] at h; cases h
    | some s => rw [hs] at h; rw [scene_stays hx a hs]; exact one h
  rcases c with _ | (_ | _ | _) | (_ | _ | _ | _ | _) | _ | _
  any_goals first | exact layout_stays hx a h | exact one h | exact two h
  obtain ⟨p, hp, e⟩ := Option.bind_eq_some_iff.1 h
  exact Option.bind_eq_some_iff.2 ⟨p, listed_stays hx a hp, layout_stays hx a e⟩
theorem Named.stays (h : Named l) : Named (⟨x, a⟩ :: l) := fun vw s hs => by
  suffices ∃ y ∈ l.place s.ct, ∀ p, (s.item p).name.pid = y.1 ∧ (s.item p).name.ct = s.ct from
    this.imp fun y hy => ⟨place_stays hx a hy.1, hy.2⟩
  cases x
  case view p M =>
    by_cases e : p = vw
    · simp only [Ledger.scene, List.findSome?_cons, if_pos e, Option.some.injEq] at hs
      subst hs
      obtain ⟨y, hy, -, n⟩ := hx.2
      exact ⟨y, hy, fun q => by obtain ⟨-, c, e⟩ := n q; rw [e]; exact ⟨rfl, rfl⟩⟩
    · exact h vw s (by simpa only [Ledger.scene, List.findSome?_cons, if_neg e] using hs)
  all_goals exact h vw s hs
end Pingo.Game.Splitting
