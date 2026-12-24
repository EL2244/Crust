import MoulinCores.Proof.Lift.Range
import MoulinCores.Proof.Lift.Pick
import MoulinCores.Proof.Late.BlindFacts
import Common.Tools.Mean
import Common.Ladder.Proof.Convolve

/-! # New blocks: uniform residues, and coins drawn from them -/
noncomputable section
namespace MoulinCores
open Common Finset Function Classical Matrix
namespace Lift
variable {e : Engine} {r r₂ : ℕ}

theorem solve_bad (bad : Finset (Fin e.dealers)) (y) {p} (hp : p ∈ bad) : e.solve bad y p = 0 := by
  unfold Engine.solve
  split_ifs with h
  · exact extend_apply' _ _ _ fun ⟨l, hl⟩ => (pick_spans h).1 l (hl.symm ▸ hp :)
  · rfl
theorem spans_injective {bad c} (h : e.Spans bad c) : Injective c := fun l l' hl => by
  by_contra ne
  exact h.2.ne_zero (det_zero_of_column_eq ne fun k => by simp [hl])
theorem mulVec_solve {bad : Finset (Fin e.dealers)} (h : ∃ c, e.Spans bad c) (y) : e.modQ *ᵥ e.solve bad y = y := by
  rw [Engine.solve, dif_pos (pick_length h)]
  have s := pick_spans (pick_length h)
  simp only
  generalize (fun l : Fin e.lines => (e.pick bad).get (l.cast (pick_length h).symm)) = c at s
  have inj := spans_injective s
  have (w : Fin e.lines → Fq) : e.modQ *ᵥ extend c w 0 = e.modQ.submatrix id c *ᵥ w := by
    funext l
    simp only [mulVec, dotProduct, submatrix_apply, id]
    symm
    refine sum_of_injOn c inj.injOn (fun _ _ => mem_univ _) (fun p _ hp => ?_) fun k _ => by rw [inj.extend_apply]
    rw [extend_apply' _ _ _ fun ⟨k, hk⟩ => hp ⟨k, mem_univ _, hk⟩]; simp
  rw [this, mulVec_mulVec, mul_nonsing_inv _ s.2, one_mulVec]

variable (v : e.Dealt)
/-- The values of all lines. -/
def allLines (z : Fin e.groups → Fin e.dealers → Fq) (x : Fin e.groups × Fin e.lines) : Fq := e.residue (v.enter z x.1) x.2
/-- The move toward the target `τ`. -/
def toward (τ : Fin e.groups × Fin e.lines → Fq) (z : Fin e.groups → Fin e.dealers → Fq) : Fin e.groups → Fin e.dealers → Fq :=
  fun g => z g + e.solve (v.bad g) fun l => τ (g, l) - e.residue (v.enter z g) l
theorem tie_enter (z g) (w : Fin e.dealers → Fq) (hw : ∀ p ∈ v.bad g, w p = 0) (z' : Fin e.groups → Fin e.dealers → Fq) (h : z' g = z g + w) :
    (fun p => (tie (v.enter z' g p) : Fq)) = (fun p => (tie (v.enter z g p) : Fq)) + w := by
  funext p
  by_cases hp : p ∈ v.bad g
  · simp [Engine.Dealt.enter, hp, hw p hp]
  · simp [Engine.Dealt.enter, hp, (encodes.1 _).1, h]
theorem allLines_toward (ok : e.Ok r r₂) (τ z) : allLines v (toward v τ z) = τ := by
  funext ⟨g, l⟩
  simp only [allLines, Engine.residue]
  rw [tie_enter v z g _ (fun p hp => solve_bad _ _ hp) _ rfl, mulVec_add, mulVec_solve (ok.rank _ (v.few g))]
  simp [Engine.residue]
theorem solve_neg (bad : Finset (Fin e.dealers)) (y) : e.solve bad (-y) = -e.solve bad y := by
  unfold Engine.solve
  split_ifs with h
  · funext p
    by_cases hp : ∃ l : Fin e.lines, (e.pick bad).get (l.cast h.symm) = p
    · obtain ⟨l, rfl⟩ := hp
      simp only [(spans_injective (pick_spans h)).extend_apply, Pi.neg_apply, mulVec_neg]
    · simp only [extend_apply' _ _ _ hp, Pi.neg_apply, Pi.zero_apply, neg_zero]
  · simp
theorem toward_back (ok : e.Ok r r₂) (τ z) : toward v (allLines v z) (toward v τ z) = z := by
  funext g
  have a (l) : e.residue (v.enter (toward v τ z) g) l = τ (g, l) := congrFun (allLines_toward v ok τ z) (g, l)
  have : (fun l => allLines v z (g, l) - e.residue (v.enter (toward v τ z) g) l) = -fun l => τ (g, l) - e.residue (v.enter z g) l := by
    funext l; rw [a]; simp [allLines]
  rw [toward, this, solve_neg, toward, add_neg_cancel_right]
/-- Target and values trade places with the moved values and the old lines. -/
def trade (ok : e.Ok r r₂) : Equiv.Perm ((Fin e.groups × Fin e.lines → Fq) × (Fin e.groups → Fin e.dealers → Fq)) :=
  Involutive.toPerm (fun x => (allLines v x.2, toward v x.1 x.2)) fun x => Prod.ext (allLines_toward v ok _ _) (toward_back v ok _ _)
/-- The same for the places that are read and the others. -/
def spread {α β γ : Type} (s : α ↪ β) : Equiv.Perm ((α → γ) × (β → γ)) :=
  Involutive.toPerm (fun x => (x.2 ∘ s, extend s x.1 x.2)) fun x => Prod.ext (funext fun a => s.injective.extend_apply _ _ a) (funext fun b => by
    by_cases h : ∃ a, s a = b
    · obtain ⟨a, rfl⟩ := h; exact s.injective.extend_apply _ _ a
    · simp only [extend_apply' _ _ _ h])

theorem pair_perm {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (π : Equiv.Perm (α × β)) (f : β → PMF γ) :
    ((unif α).bind fun a => (unif β).bind fun b => f (π (a, b)).2) = (unif β).bind f := by
  have prod (g : α × β → PMF γ) : (unif (α × β)).bind g = (unif α).bind fun a => (unif β).bind fun b => g (a, b) := by
    rw [unif_prod]; simp only [bind, pure, PMF.bind_bind, PMF.pure_bind, PMF.map, comp_def]
  rw [← prod fun x => f (π x).2]
  have : ((unif (α × β)).bind fun x => f (π x).2) = ((unif (α × β)).map π).bind fun x => f x.2 := by rw [PMF.bind_map]; rfl
  rw [this, unif_map_equiv, prod]
  exact PMF.bind_const (unif α) ((unif β).bind f)
end Lift
open Lift

theorem newBlock : NewBlock := by
  intro e r r₂ v ok
  let out (z : Fin e.groups → Fin e.dealers → Fq) : PMF (Vec 6 Fq × e.Words) := .pure (e.residues (v.enter z), v.enter z)
  let mid (τ : Fin e.groups × Fin e.lines → Fq) := (unif (Fin e.groups → Fin e.dealers → Fq)).bind fun z => out (toward v τ z)
  have a : e.block v = (unif _).bind mid := (pair_perm (trade v ok) out).symm
  rw [a, ← pair_perm (spread e.seat) mid]
  simp only [Engine.coins, bind, pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun ξ' => congrArg _ (funext fun fill => congrArg (PMF.bind _) (funext fun z => ?_)))
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) rfl)
  exact (congrFun (allLines_toward v ok _ z) (e.seat i)).trans (e.seat.injective.extend_apply _ _ i)

theorem Lift.onto_ok {e : Engine} {p : Profile} (ok : e.Ok p.r p.r₂) (h : p.Ok) : (e.onto p).Ok :=
  { h with
    range := fun v v' J ξ' ω i hJ => by
      by_cases t : ξ' i = e.residues ω i
      · have := inRange e p.r p.r₂ (ω (e.seat i).1) (e.seat i).2 (J i) ok (hJ i).1 (hJ i).2
        simp only [Engine.onto, if_pos t]
        rw [t]
        exact ⟨this.1, this.2.1, this.2.2.1⟩
      · simp only [Engine.onto, if_neg t]
        have := ZMod.val_lt (ξ' i + 16 * p.moved J i)
        exact ⟨by rw [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl, by omega, by omega⟩ }

theorem Lift.each_block (e : Engine) (v : e.Dealt) (n : ℕ) : (each n fun _ => e.block v) =
    (unif (Fin n → Fin e.groups → Fin e.dealers → Fq)).map fun ξ s => (e.residues (v.enter (ξ s)), v.enter (ξ s)) := by
  rw [unif_pi]
  exact Ladder.each_map n (fun _ => unif _) fun _ ξ => (e.residues (v.enter ξ), v.enter ξ)

theorem engineFits : EngineFits := by
  intro e p ok serves
  refine ⟨onto_ok ok, fun v v' J ξ' i ω hω => ?_, Embedding.nonempty_of_card_le (by simpa using serves.2.1), fun dealer C bits hC => ?_, fun v => ?_⟩
  · simp only [Engine.coins, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hω
    obtain ⟨fill, -, z, -, rfl⟩ := hω
    exact if_pos ((congrFun (allLines_toward v ok _ z) (e.seat i)).trans (e.seat.injective.extend_apply _ _ i)).symm
  · refine ⟨⟨fun g => {d | dealer g d ∈ C}, fun g => le_trans ?_ (hC.trans serves.1), bits⟩, rfl, fun g d => by simp⟩
    exact card_le_card_of_injOn (dealer g) (fun d hd => by simpa using hd) (dealer g).injective.injOn
  · let home (g : Fin e.groups) : p.Slot := if h : ∃ i, (e.seat i).1 = g then p.slot h.choose else p.slot 0
    have hh (i) : home (e.seat i).1 = p.slot i := by
      have h : ∃ j, (e.seat j).1 = (e.seat i).1 := ⟨i, rfl⟩
      exact (dif_pos h).trans (serves.2.2 _ _ h.choose_spec)
    let φ : (p.Slot → Fin e.groups → Fin e.dealers → Fq) →+ (Fin e.groups → Fin e.dealers → Fq) :=
      ⟨⟨fun ξ g => ξ (home g) g, rfl⟩, fun _ _ => rfl⟩
    rw [each_block, Engine.block, ← Late.unif_map_onto φ fun ξ => ⟨fun _ => ξ, rfl⟩]
    change _ = PMF.map _ (PMF.map _ (PMF.map _ _))
    simp only [PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun ξ => funext fun i => ?_)
    have : v.enter (ξ (p.slot i)) (e.seat i).1 = v.enter (φ ξ) (e.seat i).1 := by
      funext d; simp only [Engine.Dealt.enter, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hh]
    simp only [Function.comp_apply, Engine.seen, Engine.residues, this]

end MoulinCores
