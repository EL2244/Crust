import Refine.MoulinBlock.Proof.ShorterNames
import MoulinUnaided.Proof.Placing.A5
import MoulinUnaided.Proof.Names.Eval
/-! # The places of key sessions at both sizes -/
noncomputable section
namespace Refine.MoulinBlock.Shorter
open Classical Function _root_.Moulin _root_.Block.Joined.Layout
open _root_.MoulinUnaided (Layout.RowId Layout.Name Layout.Pr Layout.Kind Layout.placing Layout.Lin Layout.atom Layout.Lin.lift)
open _root_.MoulinBlock.Engine (Form one)

variable {k : Kind} (hk : k.Deals)
include hk
theorem down_at (v j) : k.atPlace v j = (kindDown k).atPlace v j := by rcases hk with rfl | rfl <;> rfl
theorem down_twin (t s) : k.twinAt t s = (kindDown k).twinAt t s := by rcases hk with rfl | rfl <;> rfl
theorem down_row {r : Layout.RowId} (h : r.Uses (kindDown k)) (u) : k.rowAt (upRow r) u = (kindDown k).rowAt r u := by
  cases r
  case gate | cell | digit | cover => exact (no_block hk _ h).elim
  case key => rcases hk with rfl | rfl <;> simp [upRow, Kind.rowAt, Layout.Kind.rowAt, kindDown]
  all_goals rcases hk with rfl | rfl <;> rfl
theorem down_lists : k.cts = (kindDown k).cts ∧ k.pairs = (kindDown k).pairs ∧ k.squared = (kindDown k).squared ∧
    k.plains = (kindDown k).plains ∧ k.cts ≤ 176 ∧ k.pairs.length < 192 ∧ ∀ p ∈ k.pairs, p.1 < 176 ∧ p.2 < 176 := by
  rcases hk with rfl | rfl <;> decide +kernel
theorem fixed_up {x : Layout.Name} (h : x.Uses (kindDown k)) : k.fixed (upName x) = (kindDown k).fixed x := by
  rcases x with s | p | m | i
  · cases s
    case qm | bit => rfl
    all_goals exact (no_block hk _ h).elim
  · rfl
  · cases m
    case key r u l => exact congrArg some ((down_at hk ..).trans (by rw [down_row hk h.1]; rfl))
    case mask r i => exact congrArg some ((down_at hk ..).trans (by rw [down_row hk h, down_c hk]; rfl))
    case blind => rfl
    case left τ | right τ =>
      cases τ
      · exact congrArg some (down_twin hk ..)
      · exact (no_block hk _ h).elim
    case sg => exact (no_block hk _ h).elim
    case copy => exact h.elim fun _ h => (no_block hk _ h.1).elim
    case tw => exact congrArg some (down_twin hk ..)
  · exact congrArg some (down_twin hk ..)
theorem empty_eq : k.Empty = (kindDown k).Empty := funext fun _ => propext
  ⟨fun h x hx => fixed_up hk hx ▸ h _ ((name_uses hk x).2 hx), fun h y hy => by
    obtain ⟨x, rfl⟩ := name_onto hk hy
    have hx := (name_uses hk x).1 hy
    exact fixed_up hk hx ▸ h x hx⟩
theorem free_eq : k.Free = (kindDown k).Free := funext fun _ => by
  obtain ⟨-, -, a, b, -⟩ := down_lists hk
  rw [Kind.Free, Layout.Kind.Free, a, b, empty_eq hk]
theorem address_up {x : Layout.Name} (h : x.Uses (kindDown k)) : k.address (upName x) = (kindDown k).address x := by
  have f := fixed_up hk h
  rcases x with s | p | m | i
  · show (k.fixed (upName (.sign s))).getD (Nat.nth k.Free (signNo (upSign s))) = ((kindDown k).fixed (.sign s)).getD _
    rw [f, free_eq hk]
    rcases s with _ | ⟨_ | _ | _, _, _⟩ | _ | _ | _ | _
    case qm | bit.cand.key => rfl
    all_goals exact (no_block hk _ h).elim
  · show Nat.nth k.Empty (k.plainNo p) = Nat.nth _ ((kindDown k).plainNo p)
    rw [empty_eq hk]
    rcases hk with rfl | rfl <;> cases p <;> simp [Kind.plainNo, Layout.Kind.plainNo, kindDown]
  · cases m
    case blind β =>
      show Nat.nth k.Free (blindNo (upBlind β)) = Nat.nth _ ((kindDown k).blindNo β)
      rw [free_eq hk]
      rcases β with ⟨_ | _ | _, _⟩ | ⟨_ | ⟨_ | _⟩ | _, _, _, _⟩ | _ | _
      case pair.cand.key | round.good.key | round.cap | gram => rfl
      case pair.U | pair.cand.try => exact (no_block hk _ h).elim
      all_goals exact (no_block hk _ h.1).elim
    all_goals exact congrArg (·.getD 0) f
  · exact congrArg (·.getD 0) f
theorem spot_up {x : Layout.Name} (h : x.Uses (kindDown k)) :
    (placing k).spot (upName x) = upSpot ((Layout.placing (kindDown k)).spot x) := by
  obtain ⟨a, -, -, -, b, -⟩ := down_lists hk
  have := _root_.MoulinUnaided.Proof.Placing.address_lt (down_valid hk) h
  refine Prod.ext (Fin.ext ?_) ?_
  · show k.address (upName x) / 16384 % 656 = (kindDown k).address x / 16384 % 176
    rw [address_up hk h]; omega
  · show Fin.ofNat 16384 (k.address (upName x)) = .ofNat 16384 _
    rw [address_up hk h]
theorem at_up {p : Layout.Pr} (h : p.Uses (kindDown k)) : (placing k).at k (upPr p) =
    Prod.map upPair id ((Layout.placing (kindDown k)).at (kindDown k) p) := by
  obtain ⟨-, a, -, -, -, b, -⟩ := down_lists hk
  refine Prod.ext (Fin.ext ?_) ?_
  · show k.pairs.idxOf (k.address ((upPr p).sides k).1 / 16384, k.address ((upPr p).sides k).2 / 16384) % 728 =
      (kindDown k).pairs.idxOf (_, _) % 192
    rw [sides_up hk h, address_up hk h.1, address_up hk h.2, ← a]
    have := List.idxOf_le_length (l := k.pairs) (a := ((kindDown k).address (p.sides (kindDown k)).1 / 16384,
      (kindDown k).address (p.sides (kindDown k)).2 / 16384))
    omega
  · show ((placing k).spot ((upPr p).sides k).1).2 = _
    rw [sides_up hk h, spot_up hk h.1]; rfl

/-- The squares of the signs of key generation have the same slots, also in a resharing. -/
theorem at_sign {s} (h : k.address (.sign (upSign s)) = (kindDown k).address (.sign s)) : (placing k).at k (.sign (upSign s)) =
    Prod.map upPair id ((Layout.placing (kindDown k)).at (kindDown k) (.sign s)) := by
  obtain ⟨-, a, -, -, -, b, -⟩ := down_lists hk
  refine Prod.ext (Fin.ext ?_) (congrArg (Fin.ofNat 16384) h)
  show k.pairs.idxOf (k.address (.sign (upSign s)) / 16384, k.address (.sign (upSign s)) / 16384) % 728 =
    (kindDown k).pairs.idxOf ((kindDown k).address (.sign s) / 16384, (kindDown k).address (.sign s) / 16384) % 192
  rw [h, ← a]
  have := List.idxOf_le_length (l := k.pairs) (a := ((kindDown k).address (.sign s) / 16384, (kindDown k).address (.sign s) / 16384))
  omega

omit hk
theorem upVar_inj : Injective upVar := Sum.map_injective.2
  ⟨Prod.map_injective.2 ⟨Fin.castLE_injective _, injective_id⟩, Prod.map_injective.2 ⟨Fin.castLE_injective _, injective_id⟩⟩
/-- formUp is linear. -/
def formMap : Engine.Form →ₗ[Fp] Form where
  toFun := formUp
  map_add' f g := Prod.ext (funext fun v => by
    show extend upVar (f.1 + g.1) 0 v = extend upVar f.1 0 v + extend upVar g.1 0 v
    simp only [extend_def]; split_ifs <;> simp) rfl
  map_smul' c f := Prod.ext (funext fun v => by
    show extend upVar (c • f.1) 0 v = c * extend upVar f.1 0 v
    simp only [extend_def]; split_ifs <;> simp) rfl
theorem form_one (v) : formMap (Engine.one v) = one (upVar v) := Prod.ext (funext fun w => by
  show extend upVar (Pi.single v 1) 0 w = (Pi.single (upVar v) 1 : _ → Fp) w
  by_cases h : ∃ u, upVar u = w
  · obtain ⟨u, rfl⟩ := h
    rw [upVar_inj.extend_apply, Pi.single_apply, Pi.single_apply]; simp [upVar_inj.eq_iff]
  · rw [extend_apply' _ _ _ h, Pi.single_eq_of_ne fun e => h ⟨v, e.symm⟩]; rfl) rfl
theorem form_unit : formMap 1 = 1 := Prod.ext (funext fun w => by
  show extend upVar 0 0 w = 0
  simp only [extend_def]; split_ifs <;> rfl) rfl
theorem narrow_up (f) : narrowForm (formUp f) = f := Prod.ext (funext fun _ => upVar_inj.extend_apply ..) rfl
theorem sum_extend {ι κ : Type} [Fintype ι] [Fintype κ] {e : ι → κ} (he : Injective e) (f : ι → Fp) (σ : κ → Fp) :
    ∑ w, extend e f 0 w * σ w = ∑ v, f v * σ (e v) :=
  (Finset.sum_of_injOn e he.injOn (fun _ _ => Finset.mem_univ _) (fun w _ hw => by
    rw [extend_apply' _ _ _ fun ⟨v, e⟩ => hw ⟨v, Finset.mem_coe.2 (Finset.mem_univ v), e⟩]; exact zero_mul _)
    fun v _ => by rw [he.extend_apply]).symm
theorem on_up (f) (σ) : (formUp f).on σ = f.on (σ ∘ upVar) := sum_extend upVar_inj f.1 σ
theorem share_up (h : Holder) (f) : h.share (formUp f) = (holderDown h).share f := by
  cases h with
  | coordinator => rfl
  | party σ least => rw [Holder.share, on_up]; rfl

/-- A formula on the names at the larger size. -/
def Φ : Layout.Lin →ₗ[Fp] Lin := Layout.Lin.lift (atom ∘ upAtom) 1
theorem Φ_atom (a) : Φ (Layout.atom a) = atom (upAtom a) := _root_.MoulinUnaided.Proof.Names.lift_atom ..
theorem Φ_one : Φ 1 = 1 := _root_.MoulinUnaided.Proof.Names.lift_one ..
theorem lift_atom {S : Type} [AddCommGroup S] [Module Fp S] (f : Atom → S) (u : S) (a : Atom) : Lin.lift f u (atom a) = f a := by
  show Finsupp.linearCombination Fp f (Finsupp.single a 1) + (0 : Fp) • u = f a
  rw [Finsupp.linearCombination_single, one_smul, zero_smul, add_zero]
theorem lift_one {S : Type} [AddCommGroup S] [Module Fp S] (f : Atom → S) (u : S) : Lin.lift f u 1 = u := by
  show Finsupp.linearCombination Fp f 0 + (1 : Fp) • u = u
  rw [map_zero, one_smul, zero_add]
include hk
theorem form_up (x) : (placing k).form k (Φ x) = formUp ((Layout.placing (kindDown k)).form (kindDown k) x) := by
  refine LinearMap.congr_fun (f := (placing k).form k ∘ₗ Φ) (g := formMap ∘ₗ (Layout.placing (kindDown k)).form (kindDown k))
    (_root_.MoulinUnaided.Proof.Names.lin_ext (fun a => ?_) ?_) x
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Φ_atom, Placing.form, lift_atom, _root_.MoulinUnaided.Layout.Placing.form,
      _root_.MoulinUnaided.Proof.Names.lift_atom]
    rcases a with x | p | _
    · by_cases h : x.Uses (kindDown k)
      · simp only [upAtom, if_pos h, if_pos ((name_uses hk x).2 h), form_one, spot_up hk h]; rfl
      · simp only [upAtom, if_neg h, if_neg (mt (name_uses hk x).1 h), map_zero]
    · by_cases h : p.Uses (kindDown k)
      · simp only [upAtom, if_pos h, if_pos ((pr_uses hk p).2 h), form_one, at_up hk h]; rfl
      · simp only [upAtom, if_neg h, if_neg (mt (pr_uses hk p).1 h), map_zero]
    · exact (map_zero _).symm
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Φ_one, Placing.form, lift_one, _root_.MoulinUnaided.Layout.Placing.form,
      _root_.MoulinUnaided.Proof.Names.lift_one, form_unit]
end Refine.MoulinBlock.Shorter
