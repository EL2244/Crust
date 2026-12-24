import LargeTables.Proof.Engine.Swap.Map
import LargeTables.Proof.Engine.Swap.Rows
import LargeTables.Proof.Engine.Move.Reach

/-! Values on both sides of the map: rows, Y, the ideal of rows and slips, δ and γ agree. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common LargeTables.Setting Program Tests
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {η : ℝ} {z : Pub G} {τ : Log G}

section Congr
variable {P : G.Program} (g : P.Good) {w w' : G.Slotted} (h : ∀ s, P.Same (w s) (w' s)) {ρ : G.Rg}
include g h
theorem rowValue_same (y : G.Row ρ) : P.rowValue w y = P.rowValue w' y := by simp only [rowValue, fun s => row_congr g (h s).checked y]
variable (hρ : ρ ∈ P.rings) (v : G.Seen) (o : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide) (r : G.Ver)
include hρ
theorem offset_same : P.widened w v o r ρ = P.widened w' v o r ρ := by
  simp only [widened, (alike_reach g hρ h).1, (alike_reach g hρ h).2.2, alike_star g hρ h]
end Congr

namespace Ctx
variable (c : Ctx C C' X η z τ) (r : G.Dg → G.Vals) (t : G.Table) {rid : G.Dg} {j : G.H} {p : Past G} (hp : z.past rid j = some p)
include c hp
/-- All that have sent Open hold one view of the levels. -/
theorem open_view {l q} (hq : z.past rid l = some q) (k : p.L.levels + 1 ≤ p.L.taken) (k' : p.L.levels + 1 ≤ q.L.taken) :
    p.L.seen.take (p.L.prog.height + 1) = q.L.seen.take (p.L.prog.height + 1) := by
  by_cases e : l = j
  · subst e; cases hp.symm.trans hq; rfl
  obtain ⟨n, a, -, run, ok, rp⟩ := past_ok c.F hp
  obtain ⟨_, _, -, -, ok', -⟩ := past_ok c.F hq
  obtain ⟨m, hm⟩ : ∃ m, (z.said j n)[p.L.levels + 1]? = some m := ⟨_, List.getElem?_eq_getElem (by rw [ok.said]; omega)⟩
  obtain ⟨S, he⟩ := c.F.sends j n p a _ m run hm
  obtain ⟨own, B, -⟩ := c.F.peeks _ he j _ S rfl
  obtain ⟨q', hq', le, d⟩ := (c.K.tight _ he j _ own).1 (Nat.lt_succ_self _) l ok'.honest e
  obtain ⟨q₀, h₀, -, e₀, -⟩ := B l q' hq'
  have one := c.F.one rid j l p q hp hq
  cases hq.symm.trans (show z.past rid l = some q₀ from rp ▸ h₀)
  rw [e₀, upto_digest, upto_digest] at d
  · exact (same_view c.F hp hq k k' (pubs_one _).ge one d).1
  · exact (pubs_one _).ge
  · rw [← one]; exact (pubs_levels _).ge.trans (pubs_mono _ le)
theorem final_view {l q} (hq : z.past rid l = some q) (k : p.L.levels + 1 ≤ p.L.taken) (k' : p.L.levels + 1 ≤ q.L.taken) {ρ} (hρ : ρ ∈ p.L.prog.rings)
    (a : G.Pts) : p.L.prog.final ρ a p.L.seen = p.L.prog.final ρ a q.L.seen := by
  have := Nat.lt_succ_of_le (length_le_height hρ)
  rw [final, final, ← folded_take _ _ _ _ _ this, c.open_view hp hq k k', folded_take _ _ _ _ _ this]
/-- Y stays at each party that has sent Open. -/
theorem open_stays (k : p.L.levels + 1 ≤ p.L.taken) {ρ} (hρ : ρ ∈ p.L.prog.rings) (l : G.H) (a : G.Pts) :
    (p.L.prog.final ρ (a + p.L.prog.moved (baseAt C C' z r t rid p.L.prog l) (gap C' z p.L.prog l)) p.L.seen).Y 0 = (p.L.prog.final ρ a p.L.seen).Y 0 := by
  obtain ⟨w, hw⟩ : ∃ w, viewOf z rid p.L.prog = some w := ⟨_, if_pos ⟨p, ⟨j, hp⟩, k⟩⟩
  obtain ⟨l', q, hq, k', rfl⟩ := c.view_run hp hw
  rw [c.final_view hp hq k k' hρ, c.final_view hp hq k k' hρ]
  exact base_open (c.data r hp) hw hρ l a
theorem beside : Beside C' p.L.prog (gap C' z p.L.prog) (baseAt C C' z r t rid p.L.prog)
    (full C C' z rid p.L.prog ((z.last rid p.L.prog).points C C' false t) (baseAt C C' z r t rid p.L.prog) (gap C' z p.L.prog)) :=
  ⟨fun l ρ x a b => by cases x <;> first | rfl | exact absurd rfl (a _ _ _) | exact absurd rfl (b _), (c.shifted r t hp).fit.1, (c.shifted r t hp).fit.2⟩
variable (all : ∀ l ∉ C, (z.past rid l).isSome)
  (fits : Fit p.L.prog.Checked Cᶜ ((z.last rid p.L.prog).points C C' false t) ((z.last rid p.L.prog).values C C' false t))
include all fits
theorem rows_eq {ρ} (hρ : ρ ∈ p.L.prog.rings) (y : G.Row ρ) (nf : ∀ e, y ≠ .further e) : p.L.prog.rowValue ((z.last rid p.L.prog).values C C' true (t + ∑ rid, c.part r t rid)) y =
    p.L.prog.rowValue ((z.last rid p.L.prog).values C C' false t) y :=
  (rowValue_same (good_of c.g c.F hp) ((c.shifted r t hp).values all) y).trans (rows_keep (c.data r hp) (c.beside r t hp) fits hρ y nf)
omit all in
/-- The sum of all changes in Blind and the change of the offset cancel. -/
theorem offset_eq (full' : z.Full C rid (p.L.levels + 2) (p.L.prog.height + 2)) (k : p.L.levels + 2 ≤ p.L.taken) (u : G.Ver) {ρ} (hρ : ρ ∈ p.L.prog.rings) :
    let y := (z.last rid p.L.prog).points C C' false t; let D := full C C' z rid p.L.prog y (baseAt C C' z r t rid p.L.prog) (gap C' z p.L.prog)
    ∑ l ∈ Cᶜ, blindGap z rid p.L.prog y (gap C' z p.L.prog) D l ρ + p.L.prog.widened ((z.last rid p.L.prog).values C C' false t + slid p.L.prog (gap C' z p.L.prog) D) p.L.seen p.L.opened u ρ =
      p.L.prog.widened ((z.last rid p.L.prog).values C C' false t) p.L.seen p.L.opened u ρ := by
  intro y D
  have g := good_of c.g c.F hp
  have sh := c.shifted r t hp
  set w := (z.last rid p.L.prog).values C C' false t
  set m := slid p.L.prog (gap C' z p.L.prog) D
  have rest := fun l => base_rest (C := C) (C' := C') (Pr := p.L.prog) (y := y) (e := gap C' z p.L.prog) (δ := drop C' z rid) (h := pick p.L.prog (r rid)) (v := viewOf z rid p.L.prog) l ρ
  have mb (s u) : m s ρ (.blind u) = 0 := by
    have this (l) : p.L.prog.moved (D l) (gap C' z p.L.prog l) ρ (.blind u) = 0 := (rest l).2.1 u
    simp only [m, slid, through, this, Ring.extend_zero]
  have ml (s u) : m s ρ (.last u) = 0 := by
    have this (l) : p.L.prog.moved (D l) (gap C' z p.L.prog l) ρ (.last u) = 0 := (rest l).2.2 u
    simp only [m, slid, through, this, Ring.extend_zero]
  have fits' : Fit p.L.prog.Checked Cᶜ (fun l => y l + p.L.prog.moved (D l) (gap C' z p.L.prog l)) (w + m) := fun ρ x u =>
    (fits ρ x u).add ((sh.fit.1 ρ x u.1).subset (subset_univ _))
  have eY (s) : (p.L.prog.final ρ ((w + m) s) p.L.seen).Y 0 = (p.L.prog.final ρ (w s) p.L.seen).Y 0 := by
    refine congrFun (Ring.Has.unique (((folded_has g hρ fits' p.L.seen le_rfl).2.1 0).congr (fun l _ => ?_) fun _ => rfl)
      ((folded_has g hρ fits p.L.seen le_rfl).2.1 0) (honest_lt c.g)) s
    have aside : Aside (p.L.prog.moved (D l) (gap C' z p.L.prog l) - p.L.prog.moved (baseAt C C' z r t rid p.L.prog l) (gap C' z p.L.prog l)) :=
      ⟨fun _ _ => sub_self _, fun _ _ => sub_self _, fun _ _ => sub_self _, fun _ _ => sub_self _⟩
    have := p.L.prog.folded_Y_aside p.L.seen aside (y l + p.L.prog.moved (baseAt C C' z r t rid p.L.prog l) (gap C' z p.L.prog l)) (ρ := ρ) (p.L.prog.blocks ρ).length 0
    rw [add_assoc, add_sub_cancel] at this
    have y0 (u) : (p.L.prog.moved (D l) (gap C' z p.L.prog l) - p.L.prog.moved (baseAt C C' z r t rid p.L.prog l) (gap C' z p.L.prog l)) ρ (.y₀ u) = 0 := sub_self _
    simp only [y0, Kind.join_zero, smul_zero, add_zero] at this
    exact this.trans (c.open_stays r t hp (by omega) hρ l _)
  have eD : p.L.prog.reach (w + m) p.L.seen ρ = p.L.prog.reach w p.L.seen ρ := by
    refine reach_keep g hρ (rows_keep (c.data r hp) (c.beside r t hp) fits hρ) fun i hi n hn => sh.level hp ?_ ?_ fits hρ hn
    · have := length_le_height hρ; have : p.L.levels = p.L.prog.depth + 1 + p.L.prog.height := rfl; omega
    · obtain ⟨d, hd⟩ := full'
      obtain ⟨_, _, -, -, ok, -⟩ := past_ok c.F hp
      obtain ⟨p₀, h₀, -, d₀⟩ := hd j ok.honest
      cases hp.symm.trans h₀
      have := length_le_height hρ; have lv : p.L.levels = p.L.prog.depth + 1 + p.L.prog.height := rfl
      refine ⟨p.digest (i + 1), fun l hl => ?_⟩
      obtain ⟨q, hq, kq, dq⟩ := hd l hl
      exact ⟨q, hq, by omega, ((same_view c.F hp hq k kq (pubs_two _).ge (c.F.one rid j l p q hp hq) (dq.trans d₀.symm)).2 _ (by omega)).symm⟩
  have a : blindAt (w + m) ρ = blindAt w ρ := by funext s; simp only [blindAt, Pi.add_apply, mb, add_zero]
  have e : blindValue (w + m) ρ = blindValue w ρ := by simp only [blindValue, Pi.add_apply, mb, add_zero]
  have st : p.L.prog.star (w + m) p.L.seen p.L.opened ρ = p.L.prog.star w p.L.seen p.L.opened ρ := by
    have d : p.L.prog.delta (w + m) p.L.seen p.L.opened ρ = p.L.prog.delta w p.L.seen p.L.opened ρ := by funext s; simp only [delta, eY]
    have c : gamma (w + m) ρ = gamma w ρ := by funext s; simp only [gamma, a, e]
    simp only [Program.star, d, c]
  have sum := sh.closing_sum hp full' fits hρ
  simp only [] at sum
  rw [sum]
  simp only [widened, eD, st]
  have : (G.kind ρ).glue (m G.base ρ <| .last ·) = 0 := by simp only [ml, Kind.glue_zero]
  rw [this]; ring
end Ctx
end LargeTables.Engine.Swap
