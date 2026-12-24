import MoulinUnaided.Proof.Names.Play
import MoulinUnaided.Statement.OnEngine
open Moulin Moulin.Engine MoulinUnaided.Join MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Proof.Names
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Join Shared.Games
open Moulin.Engine (Form one)
variable {G : Box.Setup} (P : Placing) (k : Layout.Kind) (a : Account (eng G)) (u : Secrets)

theorem spotNo_bij : Bijective spotNo :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨LeftInverse.injective spotAt_no, by simp⟩
theorem unlisted_listed {ι : Type} [Fintype ι] (f : ι → Fp) : unlisted (Layout.listed f) = f := funext fun i => by
  rw [unlisted, Layout.listed, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp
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
    (a.name u (f + f') : Box.Sh G) = HAdd.hAdd (α := Box.Sh G) (β := Box.Sh G) (a.name u f) (a.name u f') := by
  rw [name_eq, name_eq, name_eq]
  exact congrArg₂ Prod.mk (funext fun _ => on_add f f' _) rfl
theorem name_smul (u : Secrets) (c : Fp) (f : Form) :
    (a.name u (c • f) : Box.Sh G) = HSMul.hSMul (β := Box.Sh G) c (a.name u f) := by
  rw [name_eq, name_eq]
  exact congrArg₂ Prod.mk (funext fun _ => on_smul c f _) rfl
def nameL (u : Secrets) : Form →ₗ[Fp] Box.Sh G where
  toFun f := a.name u f
  map_add' := name_add a u
  map_smul' := name_smul a u
theorem holding_mk (g : Option (Box.Party G) → Fp) (c : Fp) (o) : holding o (show Box.Sh G from (g, c)) = g o := rfl
theorem part_none (S : Finset (Box.Party G)) (v : Box.Sh G) : part S none (parts S v) = holding none v := rfl
theorem nameL_apply (u : Secrets) (f : Form) : nameL a u f = a.name u f := rfl
theorem holding_name (u : Secrets) (f : Form) (o) : holding o (nameL a u f) = f.on (cut a u o) := by
  rw [nameL_apply, name_eq]; exact holding_mk _ _ o
theorem constant_name (u : Secrets) (f : Form) : Box.constant (nameL a u f) = f.2 := rfl
theorem share_apply (S : Finset (Box.Party G)) (j) (v : Box.Sh G) : Box.share S j v = holding (some j) v + if Least S j then Box.constant v else 0 := by
  unfold Box.share; split_ifs <;> rfl
def looseL (u : Secrets) : Lin →ₗ[Fp] Parts (G := G) a.t.old :=
  Lin.lift (fun | .loose e p => fun o => (a.loose u o).1 e (p.map spotNo id) | _ => 0) 0
def shares (ω : Join.ModP) : Lin →ₗ[Fp] Parts (G := G) a.t.old :=
  parts a.t.old ∘ₗ nameL a (put u ω) ∘ₗ P.form k + looseL a (put u ω)
def others (e : Fin 127) (p : Box.Place) : Fp := ∑ j ∈ a.t.old.erase a.h, (a.lo (some j)).1 e (p.map spotNo id) + (a.lo none).1 e (p.map spotNo id)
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
theorem view_of : ∃ V : View, V.k = k ∧ V.r = r ∧ (V.g = upCoin a.last.g ∧ V.sq = fun s => uncurry a.cells (P.at k (.sign s))) ∧ V.Squares ∧ (k ≠ .reshare → V.Goods ∧ V.Cubes) ∧ out = V.outs P ∧
    (∀ ρ ∈ dst, OnePolynomial ρ (fun l => V.sh (.Y l)) a.last.y) ∧
    ∀ ω : Join.ModP, ω ∈ Aux (cellStates P (others a)) V ∩ Tr (cellStates P (others a)) V (Open V) ↔
      (∀ p c, a.L.Shown a.t p c → a.cells p c = a.L.exact ω.1 (.inr (p, c))) ∧
        ∀ y ∈ a.seen, y.2 = y.1.on (a.L.exact ω.1) + y.1.2 := by
  obtain ⟨V, rfl, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ran_view P hP r dst a.cells a.g₀ (hL ▸ ha.2.2.2.2.2)
  refine ⟨V, rfl, h2, ⟨h8 ▸ h4, h3⟩, h5, h6, h7, h9, fun ω => ?_⟩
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
theorem share_eq4 (S : Finset (Box.Party G)) (j) (v : Box.Sh G) : Engine.share (G := eng G) S j v = Box.share S j v := by
  unfold Box.share Engine.share Least
  split_ifs <;> rfl
theorem elim_part (S : Finset (Box.Party G)) (g : Option (Box.Party G) → Fp) (c : Fp) (o : Option (Box.Party G)) :
    o.elim (g none) (Engine.share (G := eng G) S · (g, c)) = part S o (parts S (show Box.Sh G from (g, c))) := by
  cases o with
  | none => rw [part_none, holding_mk, Option.elim_none]
  | some j => rw [part_parts, Option.elim_some]; exact share_eq4 S j (g, c)
theorem portion_eq (f : Lin) (o) : portion a u P f o = part _ o (shares P (kindOf a.t) a u (u.1, u.2.1) f) := by
  rw [portion, shares, LinearMap.add_apply, map_add, LinearMap.comp_apply, LinearMap.comp_apply,
    show put u (u.1, u.2.1) = u from rfl, nameL_apply]
  generalize a.name u _ = v
  refine congrArg₂ _ (elim_part _ v.1 v.2 o) (LinearMap.congr_fun (g := part _ o ∘ₗ looseL a u) (lin_ext (fun x => ?_) ?_) f)
  · rw [LinearMap.comp_apply, looseL, lift_atom, lift_atom]; cases x <;> rfl
  · rw [LinearMap.comp_apply, looseL, lift_one, lift_one, map_zero]
attribute [local irreducible] Layout.listed unlisted in
theorem script_eq {V : View} (h1 : V.k = kindOf a.t) (h2 : V.r = (G.cls (homeOf a.t)).row)
    (h3 : V.g = upCoin a.last.g ∧ V.sq = fun s => uncurry a.cells (P.at (kindOf a.t) (.sign s))) {t}
    (ht : Trail.of V (G.t (homeOf a.t)) = t) : script a u (V.outs P) P =
      ⟨fun o k => part _ o (shares P V.k a u (u.1, u.2.1) (t.took.getD k 0)), (t.shown.getD · 0)⟩ := by
  have e3 : (V.outs P).told = Layout.listed V.sh := rfl
  have e : seen a (V.outs P) P = V := by rw [seen, ← h3.2, ← h1, ← h2, ← h3.1, e3, unlisted_listed]
  rw [script, e, ht, h1]
  simp only [portion_eq]
theorem listed_map {ι α β : Type} [Fintype ι] (f : ι → α) (g : α → β) : (Layout.listed f).map g = Layout.listed (g ∘ f) := List.map_ofFn
attribute [local irreducible] Layout.listed unlisted
theorem entry_eq (V : View) (ω : Join.ModP) (j : Box.Party G) : unlisted (a.entry (put u ω) (V.outs P)).told = V.sh ∧
    unlisted ((a.entry (put u ω) (V.outs P)).shares j) = part _ (some j) ∘ shares P V.k a u ω ∘ V.held := by
  have e1 (u out) : (a.entry u out).told = out.told := rfl
  have e2 (u out) : (a.entry u out).shares j = out.held.map fun f => Engine.share a.t.old j (a.name u f) := rfl
  have e3 : (V.outs P).told = Layout.listed V.sh := rfl
  have e4 : (V.outs P).held = Layout.listed (P.form V.k ∘ V.held) := rfl
  rw [e1, e2, e3, e4, unlisted_listed, listed_map, unlisted_listed]
  refine ⟨rfl, ?_⟩
  funext i
  rw [comp_apply, comp_apply, comp_apply, comp_apply, shares, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    loose_held, add_zero, part_parts, nameL_apply]
  generalize a.name _ _ = v
  exact share_eq4 _ _ v
end MoulinUnaided.Proof.Names
