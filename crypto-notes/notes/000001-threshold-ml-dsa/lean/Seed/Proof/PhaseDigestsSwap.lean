import Seed.Proof.PhaseDigestsHost
/-! # The tables at hashed runs change places with those at their digests -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  {c : Code w.toCore Hs} {L L' : Finset (In w.toCore Hs)} {ω : Om Sd Cn Hs w}

/-- The oracles on digests that follow those on objects at the runs of L. -/
def tw (c : Code w.toCore Hs) (L : Finset (In w.toCore Hs)) (ω : Om Sd Cn Hs w) : Hashes w.toCore Hs :=
  (ω.2.1, fun δ => ((pick ω.2.1 L .run δ).map ω.1.2.2.1).getD (ω.2.2.1 δ),
    fun δ κ i d => ((upWeigh ω.2.1 c L δ d).map fun r => ω.1.2.2.2 r.1 κ i r.2).getD (ω.2.2.2 δ κ i d))
def swap (c : Code w.toCore Hs) (L : Finset (In w.toCore Hs)) (ω : Om Sd Cn Hs w) : Om Sd Cn Hs w :=
  ((ω.1.1, ω.1.2.1, fun r => if .run r ∈ L then ω.2.2.1 (ω.2.1 (.run r)) else ω.1.2.2.1 r,
    fun r κ i d => if .run r ∈ L ∧ BackP ω.2.1 c L d then
      ω.2.2.2 (ω.2.1 (.run r)) κ i (cut (w := w.toCore) (dgList ω.2.1 c .part c.read d)) else ω.1.2.2.2 r κ i d), tw c L ω)

theorem upWeigh_cut {h : In w.toCore Hs → Hs} (hc : Set.InjOn h L) {r} (hr : .run r ∈ L) {d} (hd : BackP h c L d) :
    upWeigh h c L (h (.run r)) (cut (w := w.toCore) (dgList h c .part c.read d)) = some (r, d) := by
  rw [upWeigh, if_pos fun j => by unfold cut; split_ifs <;> simp [*], pick_eq hc (fun _ _ => In.run.inj) hr]
  refine congrArg (fun t => some (r, t)) (Eq.trans (upList_congr fun j hj => ⟨?_, rfl⟩) hd)
  simp [cut, hj]
theorem agrees_tw (hc : Set.InjOn ω.2.1 L) : Agrees c L ω.1.2 (tw c L ω) :=
  ⟨fun r hr => by simp only [tw, pick_eq hc (fun _ _ => In.run.inj) hr, Option.map_some, Option.getD_some],
    fun r hr κ i d hd => by
      have := upWeigh_cut hc hr hd
      simp only [tw] at this ⊢
      rw [this]; rfl⟩
theorem swap_swap (hc : Set.InjOn ω.2.1 L) : swap c L (swap c L ω) = ω := by
  obtain ⟨⟨x, d, a1, a2⟩, h, b1, b2⟩ := ω
  simp only [swap, tw, Prod.mk.injEq, true_and]
  refine ⟨⟨funext fun r => ?_, ?_⟩, funext fun δ => ?_, ?_⟩
  · split_ifs with a
    · rw [pick_eq hc (fun _ _ => In.run.inj) a]; rfl
    · rfl
  · funext r κ i d
    split_ifs with a
    · rw [upWeigh_cut hc a.1 a.2]; rfl
    · rfl
  · rcases e : pick h L .run δ with _ | r
    · rfl
    · simp [(pick_some e).1, (pick_some e).2]
  · funext δ κ i d
    rcases e : upWeigh h c L δ d with _ | r
    · rfl
    obtain ⟨a, e'⟩ := Option.ite_none_right_eq_some.1 e
    clear e
    obtain ⟨r, e, e''⟩ := Option.map_eq_some_iff.1 e'
    subst e''
    simp only [Option.map_some, Option.getD_some]
    rw [if_pos ⟨(pick_some e).1, back_up c.read_label⟩, (pick_some e).2]
    congr 1
    funext j
    unfold cut
    split_ifs with hj
    · rw [dg_upList c.read_label hj]
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((a j).2 hj)
      rw [ht]; rfl
    · exact (Option.not_isSome_iff_eq_none.1 (mt (a j).1 hj)).symm
def Low : In w.toCore Hs → Prop | .run _ => True | .part _ => True | _ => False
theorem swap_congr (a : ∀ t, Low t → (t ∈ L ↔ t ∈ L')) : swap c L ω = swap c L' ω := by
  have e1 : pick ω.2.1 L .run = pick ω.2.1 L' .run :=
    funext fun _ => pick_congr fun r => and_congr_left fun _ => a _ trivial
  have e2 : upList ω.2.1 c L .part c.label = upList ω.2.1 c L' .part c.label := funext fun _ =>
    upList_congr fun j _ => ⟨rfl, pick_congr fun y => and_congr_left fun _ => a _ trivial⟩
  have e3 : ∀ r, In.run r ∈ L ↔ In.run r ∈ L' := fun r => a _ trivial
  simp only [swap, tw, upWeigh, BackL, e1, e2, e3]
end Seed.Phase.Real
