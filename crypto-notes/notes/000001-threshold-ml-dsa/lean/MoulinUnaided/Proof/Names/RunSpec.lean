import MoulinUnaided.Proof.Names.RunSolve
import MoulinUnaided.Proof.Names.RunView
import MoulinUnaided.Proof.Names.Script
open Moulin Moulin.Engine Moulin.Proof
noncomputable section
namespace MoulinUnaided.Proof.Names
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Layout Shared.Games
open Moulin.Engine (Form Cell Heard Layout OnePolynomial)
variable {G : Engine.Setup} (P : Placing) {k : Layout.Kind}

def _root_.MoulinUnaided.Layout.Placing.evAt (val : Engine.Spot → Fp) (f : Form) : Fp :=
  f.on (Sum.elim val fun x => val ((P.pairs.getD x.1 0).1, x.2) * val ((P.pairs.getD x.1 0).2, x.2)) + f.2
def onL (σ : Var → Fp) : Form →ₗ[Fp] Fp where
  toFun f := f.on σ + f.2
  map_add' f f' := by
    show ∑ v, (f.1 v + f'.1 v) * σ v + (f.2 + f'.2) = ∑ v, f.1 v * σ v + f.2 + (∑ v, f'.1 v * σ v + f'.2)
    simp only [add_mul, sum_add_distrib]; ring
  map_smul' c f := by
    show ∑ v, c * f.1 v * σ v + c * f.2 = c * (∑ v, f.1 v * σ v + f.2)
    simp only [mul_add, mul_sum, mul_assoc]
theorem onL_one (σ : Var → Fp) (v) : onL σ (one v) = σ v := by
  simp only [onL, LinearMap.coe_mk, AddHom.coe_mk, Form.on, one]
  rw [add_zero, Fintype.sum_eq_single v fun w h => by rw [Pi.single_eq_of_ne h, zero_mul], Pi.single_eq_same, one_mul]
theorem form_ev (hP : P.Ok k) (val : Engine.Spot → Fp) (f : Lin) :
    P.evAt val (P.form k f) = ev k (val ∘ P.spot) 0 f := by
  let σ : Var → Fp :=
    Sum.elim val fun x => val ((P.pairs.getD x.1 0).1, x.2) * val ((P.pairs.getD x.1 0).2, x.2)
  show onL σ (P.form k f) = _
  refine LinearMap.congr_fun (f := onL σ ∘ₗ P.form k) (lin_ext (fun a => ?_) ?_) f
  · rw [LinearMap.comp_apply, Placing.form, lift_atom, ev, lift_atom]
    rcases a with x | p | ⟨e, p⟩
    · dsimp only; split_ifs <;> simp [onL_one, σ]
    · dsimp only
      split_ifs with hp
      · rw [onL_one]
        obtain ⟨hc, hg⟩ := hP.paired p hp
        simp only [σ, Sum.elim_inr, Placing.at, List.getD_eq_getElem?_getD, hg, Option.getD_some, comp_apply]
        rw [show P.spot (Pr.sides k p).2 = ((P.spot (Pr.sides k p).2).1, (P.spot (Pr.sides k p).1).2) from Prod.ext rfl hc.symm]
      · exact map_zero _
    · exact map_zero _
  · rw [LinearMap.comp_apply, Placing.form, lift_one, ev, lift_one]
    simp only [onL, LinearMap.coe_mk, AddHom.coe_mk, Form.on]
    exact (congrArg (· + (1 : Form).2) (sum_eq_zero fun w _ => zero_mul (σ w))).trans (zero_add _)
theorem layout_exact (r : Proof.Row) (dst : Option ℕ) (val) (f : Form) :
    f.on ((P.layout k r dst : Layout G).exact val) + f.2 = P.evAt val f := rfl
def _root_.MoulinUnaided.Layout.Placing.view (k : Layout.Kind) (r : Proof.Row) (cells : Fin 192 → Cell → Fp) (g : Engine.Coin) : View :=
  ⟨k, r, fun s => uncurry cells (P.at k (.sign s)), fun l p => g l (spotNo p), 0⟩
theorem ran_view (hP : P.Ok k) (r : Proof.Row) (dst : Option ℕ) (cells : Fin 192 → Cell → Fp) (g₀ : Engine.Coin)
    {seen : List (Form × Fp)} {out : Results} {last : Heard G}
    (h : ((P.layout k r dst : Layout G).run cells g₀).Ran ⟨g₀, 0, []⟩ seen (some out) last) :
    ∃ V : View, V.k = k ∧ V.r = r ∧ V.sq = (P.view k r cells g₀).sq ∧ V.g = (P.view k r cells g₀).g ∧ V.Squares ∧
      (k ≠ .reshare → V.Goods ∧ V.Cubes) ∧ out = V.outs P ∧ last.g = g₀ ∧ (∀ ρ ∈ dst, OnePolynomial ρ (fun l => V.sh (.Y l)) last.y) ∧
      ∀ val lo, (∀ y ∈ seen, y.2 = P.evAt val y.1) ↔ ∀ x, V.Shows x → V.sh x = ev k (val ∘ P.spot) lo (V.told x) := by
  change Rounds.Ran (ite (P.view k r cells g₀).Squares (steps P dst (k.last - 3) 4 (P.view k r cells g₀)) _) _ _ _ _ at h
  split_ifs at h with hq
  swap
  · exact nomatch h.2.1
  obtain ⟨s, -, o, hg, -, hy, hG, hT⟩ := ran_steps dst _ 4 _ _ seen le_rfl h
  refine ⟨(P.view k r cells g₀).re s, rfl, rfl, rfl, rfl, hq, fun hk => ⟨hG.1 (by omega) ?_, hG.2 (by omega) (by cases k <;> simp [Kind.last])⟩, o, hg,
    hy rfl (by cases k <;> simp [Kind.last]), fun val lo => ?_⟩
  · cases k; exacts [by simp [Kind.last], by simp [Kind.last], absurd rfl hk]
  · rw [hT (P.evAt val) (ev k (val ∘ P.spot) 0) (ev k (val ∘ P.spot) lo) (form_ev P hP val)
      ((lift_one ..).trans (lift_one ..).symm) (fun _ => by rw [ev, ev, lift_atom, lift_atom])
      fun _ => by rw [ev, ev, prod, lift_atom, lift_atom]]
    refine forall₂_congr fun x hx => ⟨fun h => h (flight_le hx).1 ?_, fun h _ _ => h⟩
    have : x.round k ≤ k.last := (flight_le hx).2
    show x.round k < 4 + (k.last - 3)
    omega
theorem spotNo_at (i : Fin 5895) : spotNo (spotAt i) = i := by
  unfold spotAt
  split_ifs <;> refine Fin.ext ?_ <;> simp only [spotNo, Fin.val_ofNat] <;> omega
theorem spotNo_inj : Injective spotNo := by
  rintro (⟨b, a⟩ | l | ⟨b, a⟩) (⟨b', a'⟩ | l' | ⟨b', a'⟩) e <;> have e' := congrArg Fin.val e <;> simp only [spotNo] at e' <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq] <;> omega
theorem spotAt_no (p : Box.Spot) : spotAt (spotNo p) = p := spotNo_inj (spotNo_at _)
def Free (k : Layout.Kind) : Key → Prop
  | .inl x => x.Uses k ∧ ∀ m, x = .mask m → m.round k = 0
  | .inr _ => True
def cellStates (c : Fin 127 → Box.Place → Fp) :
    States ((Engine.Spot → Fp) × (Fin 127 → Engine.Place → Fp)) :=
  ⟨fun ω => ω.1 ∘ P.spot, fun ω e p => c e p + ω.2 e (p.map spotNo id)⟩
theorem even (hP : P.Ok k) (c : Fin 127 → Box.Place → Fp) (V : View) (hk : V.k = k) :
    Even ((cellStates P c).reading V.k) (Aux (cellStates P c) V) {x | Free k x} := by
  subst hk
  intro δ
  let up (s) : Fp := if h : ∃ x, Free V.k (.inl x) ∧ P.spot x = s then δ (.inl h.choose) else 0
  obtain ⟨S, hS, hO⟩ : ∃ S : Cells → Cells, (∀ a m, V.Shows (.tie m) → ∀ lo, V.tie m = ev V.k (S a ∘ P.spot) lo (V.told (.tie m))) ∧
      ∀ a s, (∀ m, ¬ TiedAt P V s m) → S a s = a s :=
    ⟨(solve P V · (V.k.last + 1)), fun a m hm => solve_true hP a hm (Nat.lt_succ_of_le (flight_le (x := .tie m) hm).2),
      fun a s hs => solve_off a hs _⟩
  refine ⟨fun ω => (S (ω.1 + up), ω.2 + fun e p => δ (.inr (e, p.map spotAt id))), fun ω hω ω' hω' e => ?_,
    fun ω _ => ⟨fun m hm => hS _ m hm _, ?_⟩⟩
  · refine Prod.ext (tied_unique hω hω' hP fun s hs => ?_) (add_right_cancel (congrArg Prod.snd e))
    have := congrFun (congrArg Prod.fst e) s
    simp only [hO _ s hs] at this
    exact add_right_cancel this
  · rintro (x | ⟨e, p⟩) hx
    · have hex : ∃ y, Free V.k (.inl y) ∧ P.spot y = P.spot x := ⟨x, hx, rfl⟩
      have hc : hex.choose = x := hP.apart hex.choose_spec.1.1 hx.1 hex.choose_spec.2
      refine (φ_name _ hx.1 _).trans (Eq.trans ?_ (congrArg (· + _) (φ_name _ hx.1 _).symm))
      refine (hO _ _ fun m hm => hm.1.2.1 (hx.2 m (tied_eq_of hP hx.1 hm))).trans ?_
      have e : up (P.spot x) = δ (.inl x) := by simp only [up, dif_pos hex, hc]
      exact congrArg (ω.1 (P.spot x) + ·) e
    · refine (lift_atom ..).trans (Eq.trans ?_ (congrArg (· + _) (lift_atom ..).symm))
      have : (p.map spotNo id).map spotAt id = p := by cases p; exacts [congrArg _ (spotAt_no _), rfl]
      show c e p + (ω.2 e _ + δ (.inr (e, (p.map spotNo id).map spotAt id))) = c e p + ω.2 e _ + _
      rw [this, add_assoc]
end MoulinUnaided.Proof.Names
