import Block.Joined.Proof.Names.Play
import Block.Joined.Proof.Join.Defs
import MoulinUnaided.Proof.Names.Share
/-! # The shares of a formula on an account, and the view that an account gives -/
open Moulin
noncomputable section
namespace Block.Joined.Names
open Classical Finset Function MoulinUnaided.Box Block.Joined.Layout Block.Joined.Join Shared.Games
open MoulinBlock.Engine (Form one Account Secrets Results)
open Moulin.Engine (OnePolynomial)
open MoulinUnaided.Join (eng upCoin)
open MoulinUnaided.Proof.Names (Parts part parts total parts_one part_parts total_parts unlisted_listed holding_mk part_none share_apply share_eq4
  listed_map)
variable {G : MoulinUnaided.Box.Setup} (P : Placing) (k : Layout.Kind) (a : Account (eng G)) (u : Secrets)

theorem on_one (v) (σ) : (one v).on σ = σ v := by
  simp [Form.on, one, Pi.single_apply]
theorem on_add (f f' : Form) (σ) : (f + f').on σ = f.on σ + f'.on σ := by
  rw [Form.on, Form.on, Form.on, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => add_mul ..
theorem on_smul (c : Fp) (f : Form) (σ) : (c • f).on σ = c * f.on σ := by
  rw [Form.on, Form.on, mul_sum]; exact sum_congr rfl fun _ _ => mul_assoc ..
theorem on_unit (σ) : (1 : Form).on σ = 0 := by rw [Form.on]; exact sum_eq_zero fun _ _ => zero_mul _
theorem on_sum {ι : Type} (f : Form) (s : Finset ι) (τ : ι → _) (σ) : f.on (∑ j ∈ s, τ j + σ) = ∑ j ∈ s, f.on (τ j) + f.on σ := by
  simp only [Form.on, Pi.add_apply, Finset.sum_apply, mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm]
attribute [local irreducible] Form.on
def cut {E : Engine.Setup} (a : Account E) (u : Secrets) (o : Option (Engine.Party E)) :=
  if o = some a.h then a.L.exact u.1 - ∑ o' with o' ≠ some a.h, a.σ o' else a.σ o
theorem name_eq {E : Engine.Setup} (a : Account E) (u : Secrets) (f : Form) :
    a.name u f = (fun o => f.on (cut a u o), f.2) := by unfold Account.name cut; rfl
theorem name_add (u : Secrets) (f f' : Form) :
    (a.name u (f + f') : MoulinUnaided.Box.Sh G) = HAdd.hAdd (α := MoulinUnaided.Box.Sh G) (β := MoulinUnaided.Box.Sh G) (a.name u f) (a.name u f') := by
  rw [name_eq, name_eq, name_eq]
  exact congrArg₂ Prod.mk (funext fun _ => on_add f f' _) rfl
theorem name_smul (u : Secrets) (c : Fp) (f : Form) :
    (a.name u (c • f) : MoulinUnaided.Box.Sh G) = HSMul.hSMul (β := MoulinUnaided.Box.Sh G) c (a.name u f) := by
  rw [name_eq, name_eq]
  exact congrArg₂ Prod.mk (funext fun _ => on_smul c f _) rfl
def nameL (u : Secrets) : Form →ₗ[Fp] MoulinUnaided.Box.Sh G where
  toFun f := a.name u f
  map_add' := name_add a u
  map_smul' := name_smul a u
theorem nameL_apply (u : Secrets) (f : Form) : nameL a u f = a.name u f := rfl
theorem holding_name (u : Secrets) (f : Form) (o) : holding o (nameL a u f) = f.on (cut a u o) := by
  rw [nameL_apply, name_eq]; exact holding_mk _ _ o
theorem constant_name (u : Secrets) (f : Form) : MoulinUnaided.Box.constant (nameL a u f) = f.2 := rfl
def looseL (u : Secrets) : Lin →ₗ[Fp] Parts (G := G) a.t.old :=
  Lin.lift (fun | .loose e p => fun o => (a.loose u o).1 e (p.map spotNo id) | _ => 0) 0
def shares (ω : Join.ModP) : Lin →ₗ[Fp] Parts (G := G) a.t.old :=
  parts a.t.old ∘ₗ nameL a (put u ω) ∘ₗ P.form k + looseL a (put u ω)
def others (e : Fin 127) (p : MoulinUnaided.Box.Place) : Fp := ∑ j ∈ a.t.old.erase a.h, (a.lo (some j)).1 e (p.map spotNo id) + (a.lo none).1 e (p.map spotNo id)
theorem nameL_one (u : Secrets) : nameL a u 1 = 1 := by
  rw [nameL_apply, name_eq, funext fun o => on_unit (cut a u o)]
  rfl
theorem form_one : P.form k 1 = 1 := lift_one _ _
theorem looseL_one (u : Secrets) : looseL a u 1 = 0 := lift_one _ _
theorem shares_one (ω) : shares P k a u ω 1 = 1 := by
  rw [shares, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, form_one, nameL_one, looseL_one, add_zero, parts_one]
theorem shares_off (ω ω' : Join.ModP) (s : Lin) : ∀ o ≠ some a.h, part _ o (shares P k a u ω s) = part _ o (shares P k a u ω' s) := by
  intro o ho
  have e1 (f : Form) : part _ o (parts a.t.old (nameL a (put u ω) f)) = part _ o (parts a.t.old (nameL a (put u ω') f)) := by
    have e : holding o (nameL a (put u ω) f) = holding o (nameL a (put u ω') f) := by
      rw [holding_name, holding_name, cut, cut, if_neg ho, if_neg ho]
    cases o with
    | none => rw [part_none, part_none, e]
    | some j => rw [part_parts, part_parts, share_apply, share_apply, e, constant_name, constant_name]
  have e2 : part _ o ∘ₗ looseL a (put u ω) = part _ o ∘ₗ looseL a (put u ω') := lin_ext (fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, looseL, looseL, lift_atom, lift_atom]
    cases x <;> first | rfl | (show (a.loose _ o).1 _ _ = (a.loose _ o).1 _ _; unfold Account.loose; rw [if_neg ho, if_neg ho]))
    (by rw [LinearMap.comp_apply, LinearMap.comp_apply, looseL, looseL, lift_one, lift_one])
  simp only [shares, LinearMap.add_apply, LinearMap.comp_apply, map_add, e1]
  exact congrArg _ (LinearMap.congr_fun e2 s)
theorem value_name (hh : a.h ∈ a.t.old) (h0 : ∀ j ∉ a.t.old, a.σ (some j) = 0) (u : Secrets) (f : Form) :
    value a.t.old (nameL a u f) = f.on (a.L.exact u.1) + f.2 := by
  let τ := cut a u
  have e : ∑ j ∈ a.t.old, τ (some j) + τ none = a.L.exact u.1 := by
    have e1 : ∑ o, τ o = a.L.exact u.1 := by
      rw [← add_sum_erase _ _ (mem_univ (some a.h)), ← filter_ne', sum_congr rfl fun o ho => show τ o = a.σ o from if_neg (mem_filter.1 ho).2]
      exact (congrArg (· + _) (if_pos rfl)).trans (sub_add_cancel _ _)
    rw [← e1, Fintype.sum_option, add_comm, sum_subset (subset_univ a.t.old) fun j _ hj => ?_]
    exact (if_neg fun e => hj (by cases e; exact hh)).trans (h0 j hj)
  rw [value, LinearMap.add_apply, LinearMap.add_apply, LinearMap.sum_apply, ← e, on_sum, constant_name]
  simp only [holding_name, τ]
variable {P k a} (hP : P.Ok k) {r dst} (hL : a.L = P.layout k r dst) {out : Results} (ha : a.Ok out)
include hP hL ha
theorem total_shares (ω : Join.ModP) (s : Lin) : (cellStates P (others a)).φ k ω s = total _ (shares P k a u ω s) := by
  have hh : a.h ∈ a.t.old := (mem_sdiff.1 ha.2.2.2.1).1
  have e1 (f) : total _ (parts a.t.old (nameL a (put u ω) (P.form k f))) = ev k (ω.1 ∘ P.spot) 0 f := by
    rw [total_parts hh, value_name a hh (fun j hj => (ha.2.2.2.2.1 j hj).1), hL, layout_exact, form_ev P hP]; rfl
  have e2 : (cellStates P (others a)).φ k ω = ev k (ω.1 ∘ P.spot) 0 + total _ ∘ₗ looseL a (put u ω) := lin_ext (fun x => by
    rw [LinearMap.add_apply, LinearMap.comp_apply, looseL, States.φ, ev, ev, lift_atom, lift_atom, lift_atom]
    cases x with
    | loose e p =>
      show others a e p + ω.2 e _ = 0 + total _ _
      rw [zero_add, total, LinearMap.add_apply, LinearMap.sum_apply, ← add_sum_erase _ _ hh, others, add_comm, add_assoc]
      refine congrArg₂ _ ?_ (congrArg₂ _ (sum_congr rfl fun j hj => ?_) rfl)
      · show _ = (a.loose _ (some a.h)).1 _ _; rw [Account.loose, if_pos rfl]; rfl
      · show _ = (a.loose _ (some j)).1 _ _; rw [Account.loose, if_neg (by simpa using ne_of_mem_erase hj)]
    | _ => exact (add_zero _).symm.trans (congrArg _ (map_zero _).symm))
    (by rw [LinearMap.add_apply, LinearMap.comp_apply, looseL, φ_one, ev, lift_one, lift_one, map_zero, add_zero])
  rw [e2, shares, LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, e1]
theorem view_of : ∃ V : View, V.k = k ∧ V.r = r ∧ (V.g = upCoin a.last.g ∧ V.pub = signsOf a.signs) ∧ V.Squares ∧ (k ≠ .reshare → V.Goods ∧ V.Cubes) ∧ out = V.outs P ∧
    (∀ ρ ∈ dst, OnePolynomial ρ (fun l => V.sh (.Y l)) a.last.y) ∧
    ∀ ω : Join.ModP, ω ∈ Aux (cellStates P (others a)) V ∩ Tr (cellStates P (others a)) V (Open V) ↔
      (∀ p c, a.L.Shown a.t p c → a.cells p c = a.L.exact ω.1 (.inr (p, c))) ∧
        ∀ y ∈ a.seen, y.2 = y.1.on (a.L.exact ω.1) + y.1.2 := by
  obtain ⟨V, rfl, h2, h3, h4, hy, h5, h6, h7, h8, h9, h10⟩ := ran_view P hP r dst a.cells a.g₀ a.signs (hL ▸ ha.2.2.2.2.2)
  refine ⟨V, rfl, h2, ⟨h8 ▸ h4, hy⟩, h5, h6, h7, h9, fun ω => ?_⟩
  have sq (s) (hs : s.Uses V.k) : Holds (cellStates P (others a)) V ω (.inl s) ↔
      uncurry a.cells (P.at V.k (.sign s)) = a.L.exact ω.1 (.inr (P.at V.k (.sign s))) := by
    have e := form_ev P hP ω.1 (prod (.sign s))
    rw [prod, Placing.form, lift_atom, ← layout_exact (G := eng G) P r dst, ← hL, ev, lift_atom] at e
    have hu : (Pr.sign s).Uses V.k := ⟨hs, hs⟩
    simp only [if_pos hu, on_one] at e
    rw [Holds, h3, prod, States.φ, ev, lift_atom]
    simp only [if_pos hu]
    exact Eq.congr_right (e.symm.trans (add_zero _))
  rw [hL, and_comm (a := ∀ p c, _)]
  refine Iff.trans ?_ (and_congr (h10 ω.1 ((cellStates P (others a)).lo ω)).symm Iff.rfl)
  refine ⟨fun ⟨hA, hT⟩ => ⟨fun x hx => ?_, fun p c ⟨s, hs, e⟩ => ?_⟩, fun ⟨h, h'⟩ => ⟨fun m hm => h _ hm, fun y hy => ?_⟩⟩
  · by_cases hm : ∃ m, x = .tie m
    · obtain ⟨m, rfl⟩ := hm; exact hA m hx
    · exact hT (.inr x) ⟨hx, not_exists.1 hm⟩
  · have := (sq s hs).1 (hT (.inl s) hs)
    rwa [e, hL] at this
  · rcases y with s | x
    · exact (sq s hy).2 (hL ▸ h' _ _ ⟨s, hy, rfl⟩)
    · exact h x hy.1
omit hP hL ha
theorem loose_held (V : View) (u : Secrets) (x : Out) : looseL a u (V.held x) = 0 := by
  cases x <;> simp only [View.held, View.rowProd, alpha, Layout.cell, Layout.plain, prod] <;> (try split_ifs) <;>
    simp only [looseL, map_add, map_smul, map_zero, lift_atom, smul_zero, add_zero]
attribute [local irreducible] MoulinUnaided.Layout.listed MoulinUnaided.Layout.unlisted
theorem entry_eq (V : View) (ω : Join.ModP) (j : MoulinUnaided.Box.Party G) : opened (a.entry (put u ω) (V.outs P)).told = V.sh ∧
    unlisted ((a.entry (put u ω) (V.outs P)).shares j) = part _ (some j) ∘ shares P V.k a u ω ∘ V.held := by
  have e1 (u out) : (a.entry u out).told = out.told := rfl
  have e2 (u out) : (a.entry u out).shares j = out.held.map fun f => Engine.share a.t.old j (a.name u f) := rfl
  have e4 : (V.outs P).held = MoulinUnaided.Layout.listed (P.form V.k ∘ V.held) := rfl
  rw [e1, e2, e4, opened_outs, listed_map, unlisted_listed]
  refine ⟨rfl, ?_⟩
  funext i
  rw [comp_apply, comp_apply, comp_apply, comp_apply, shares, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    loose_held, add_zero, part_parts, nameL_apply]
  generalize a.name _ _ = v
  exact share_eq4 _ _ v
end Block.Joined.Names
