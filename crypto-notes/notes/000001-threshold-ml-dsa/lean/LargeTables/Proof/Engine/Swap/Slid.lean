import LargeTables.Proof.Engine.Swap.Steps
import LargeTables.Proof.Rings.Claim

/-! The values of the change on the wires of the program. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common SeedEngine Setting Program
variable {G : Setting} {C C' : Finset G.H} {Pr : G.Program} {y y' : G.H → G.Pts} {e : G.H → Givens G} {δ : G.H → G.Priv} {h : G.Vals} {v : Option G.Seen}
variable {D : G.H → G.Drafts} {ρ : G.Rg}

theorem Data.lt (d : Data C C' Pr e δ h v) : G.f' < #Cᶜ := by
  have := d.ok.holders; have := card_le_card d.sub; have := d.card; have : G.f ≤ G.f' := f_le
  rw [card_compl]; omega
/-- The wires that terms read. -/
def Plain : G.Among := fun _ => fun | .prog _ | .seed _ | .root _ | .iota _ => True | _ => False
theorem in_plain (t : G.Term ρ) : t.In Plain := by cases t <;> simp [Term.In, Plain]
/-- The points of all holders on the polynomials through the honest points. -/
def whole (C : Finset G.H) (y : G.H → G.Pts) (j : G.H) : G.Pts := fun ρ x => (G.kind ρ).extend Cᶜ (y · ρ x) ((G.kind ρ).pts.x j)
theorem whole_eq {j : G.H} (hj : j ∉ C) : whole C y j = y j := funext fun _ => funext fun _ => Ring.extend_mem _ (mem_compl.2 hj)
theorem fill_slot (d : Data C C' Pr e δ h v) {U : Finset G.σ} (m : G.σ → G.P ρ) {s} (hs : s ∈ U) :
    (G.kind ρ).extend univ ((G.kind ρ).fill U C' m 0) ((G.kind ρ).slots.a s) = m s := by
  obtain ⟨m', a, b⟩ := (G.kind ρ).has_fill U C' m 0 univ
  have := d.ok.holders; have := d.card; have := card_le_univ U
  rw [b.extend subset_rfl (by rw [card_univ]; unfold f' at *; omega), a s hs]

section
variable (d : Data C C' Pr e δ h v) (side : Beside C' Pr e (base C C' Pr y e δ h v) D)
include side
theorem Beside.prog (j : G.H) (x : G.Wire ρ) : (D j).1 ρ (.prog x) = (early C C' Pr y e δ h j).1 ρ (.prog x) := side.eq j ρ _ nofun nofun
theorem Beside.seed (j : G.H) (l : G.Lift ρ) : (D j).1 ρ (.seed l) = (early C C' Pr y e δ h j).1 ρ (.seed l) := side.eq j ρ _ nofun nofun
theorem Beside.plain (j : G.H) (ρ : G.Rg) (x : G.Held ρ) (hx : Plain ρ x) :
    Pr.moved (D j) (e j) ρ x = Pr.moved (early C C' Pr y e δ h j) (e j) ρ x := by
  cases x <;> first | exact hx.elim | rfl | skip
  · simp only [moved]; split
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [side.seed]
    · exact side.prog ..
  · exact side.seed ..
theorem Beside.after {j : G.H} (φ : G.Form ρ) : Form.at φ (after Pr y e (early C C' Pr y e δ h) j) = Form.at φ (y j + Pr.moved (D j) (e j)) :=
  Form.at_congr (fun t _ => in_plain t) fun ρ x hx => by simp only [Swap.after, Pi.add_apply, side.plain j ρ x hx]
theorem slid_root (s) (l : G.Lift ρ) : slid Pr e D s ρ (.root l) = 0 := Ring.extend_zero ..
theorem slid_iota (s) (l : G.Lift ρ) : slid Pr e D s ρ (.iota l) = 0 := Ring.extend_zero ..
theorem slid_blind (s) (t) : slid Pr e D s ρ (.blind t) = 0 := by
  have : ∀ j, Pr.moved (D j) (e j) ρ (.blind t) = 0 := fun j => (side.eq j ρ (.blind t) nofun nofun).trans (by simp only [base, early, iterate_succ_apply', next])
  simp only [slid, through, this, Ring.extend_zero]
include d
theorem slid_prog {x : G.Wire ρ} (hx : Pr.slice (.prog x) ≠ 0) {s} (hs : s ∈ (Pr.shape ρ x).used) :
    slid Pr e D s ρ (.prog x) = slots C C' Pr y e δ h (early C C' Pr y e δ h) ρ x s := by
  refine (Ring.extend_congr (fun j _ => ?_) _).trans (fill_slot d _ hs)
  have a : Pr.moved (D j) (e j) ρ (.prog x) = (D j).1 ρ (.prog x) := by
    simp only [Program.slice] at hx; simp only [moved]; split <;> simp_all
  refine a.trans ((side.prog j x).trans ?_)
  conv_lhs => rw [← early_fix' d.good d.sub]
  rfl
/-- The change of ϱ has lanes that meet Roots. -/
theorem slid_seed {l : G.Lift ρ} (hl : Pr.liftRound l ≠ 0) : ∃ p, Roots C' Pr y ρ l (parity C' Pr y e h (early C C' Pr y e δ h) ρ l) p ∧
    (∀ j, Pr.moved (D j) (e j) ρ (.seed l) = laned C' ρ p j) ∧ ∀ s, slid Pr e D s ρ (.seed l) = (G.kind ρ).inn (p s) := by
  have a (j : G.H) : Pr.moved (D j) (e j) ρ (.seed l) = laned C' ρ (epsilon (Roots C' Pr y ρ l (parity C' Pr y e h (early C C' Pr y e δ h) ρ l))) j := by
    refine (side.seed j l).trans ?_
    conv_lhs => rw [← early_fix' d.good d.sub]
    simp only [next, Swap.seed, hl, if_false]
  refine ⟨_, epsilon_spec (roots_exist' d.ok d.good d.card hl _), a, fun s => ?_⟩
  simp only [slid, through, a]
  exact fill_slot d _ (mem_univ s)
variable (fits : Fit Pr.Checked Cᶜ y (through Cᶜ y))
include fits
omit side in
theorem fit_whole : Fit Pr.Checked univ (whole C y) (through Cᶜ y) := fun ρ x hx => (fits ρ x hx).extended d.lt univ
theorem fit_new : Fit Pr.Checked univ (fun j => whole C y j + Pr.moved (D j) (e j)) (through Cᶜ y + slid Pr e D) :=
  fun ρ x hx => (fit_whole d fits ρ x hx).add (side.fit ρ x hx.1)
/-- The change of a function of degree 2f' of the points, summed over all holders. -/
theorem slots_gap {F : G.Pts → G.P ρ} (hF : ∀ {a m}, Fit Pr.Checked univ a m → (G.kind ρ).Has (.id _) univ (2 * G.f') (fun j => F (a j)) fun s => F (m s))
    {q : G.H → G.P ρ} (hq : ∀ j, q j = if j ∈ C' then 0 else F (y j + Pr.moved (D j) (e j)) - F (y j)) (s : G.σ) :
    slotsOf ρ q s = F ((through Cᶜ y + slid Pr e D) s) - F (through Cᶜ y s) := by
  refine (((hF (fit_new d side fits)).sub (hF (fit_whole d fits))).congr (fun j _ => ?_) fun _ => rfl).extend subset_rfl d.ok.two_lt s
  rw [hq]; split_ifs with c
  · rw [side.zero j c, add_zero, sub_self]
  · rw [whole_eq fun a => c (d.sub a)]
/-- The values of the new honest points. -/
theorem through_new {a : G.H → G.Pts} (ha : ∀ j ∉ C, Pr.Same (a j) (y j + Pr.moved (D j) (e j))) (s : G.σ) {x : G.Held ρ} (hx : Pr.Checked ρ x) :
    through Cᶜ a s ρ x = (through Cᶜ y + slid Pr e D) s ρ x := by
  have u : Pr.Used x := by cases x <;> first | trivial | exact hx.1.1
  refine (((fit_new d side fits ρ x hx).subset (subset_univ Cᶜ)).congr (fun j hj => ?_) fun _ => rfl).extend subset_rfl d.lt s
  simp only [ha j (mem_compl.1 hj) ρ x u, whole_eq (mem_compl.1 hj)]
end
end LargeTables.Engine.Swap
