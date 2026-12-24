import Moulin.Proof.Majority.Link.ComCoinLoose
import Moulin.Proof.Majority.Link.StringLaw
import Moulin.Proof.Majority.Roster.LoneKey
import MoulinUnaided.Whole.Crs
open Common Moulin.Engine.End
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical Finset
open Common (each)
open scoped ENNReal
open Common (avg)
open Shared.Gauss.Tool.Hyb (avg_map avg_bind' avg_comm avg_const)
variable {d N : ℕ} {ι β γ : Type} {E : Moulin.Engine.Setup}
attribute [local irreducible] Moulin.Engine.poly Moulin.Engine.co Moulin.Engine.In

theorem vals_raised [NeZero N] (v : Vals d N) : valsOf d N (raised v) = v := funext fun k => by
  rw [valsOf, raised, Moulin.Engine.Base.co_poly_nth (d := d) (fun k => ((v k).val : ℤ)) k, Int.cast_natCast, ZMod.natCast_zmod_val]
theorem below_law [NeZero N] : belowP N = (PMF.uniformOfFintype (ZMod N)).map fun z => (z.val : ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rfl
theorem family_flat [Fintype ι] [Fintype β] [Nonempty β] {x : Fintype (ι → β)} :
    familyP (fun _ : ι => PMF.uniformOfFintype β) = PMF.uniformOfFintype (ι → β) :=
  KeyStore.flat_of_const _ fun b => by
    rw [Moulin.Engine.Maj.Com.Names.familyP_apply]
    simp only [PMF.uniformOfFintype_apply]
    rfl
theorem family_of [Fintype ι] [Fintype β] [Nonempty β] {x : Fintype (ι → β)} {μ : PMF γ} {f : β → γ}
    (h : μ = (PMF.uniformOfFintype β).map f) :
    familyP (fun _ : ι => μ) = (PMF.uniformOfFintype (ι → β)).map fun v i => f (v i) := by
  rw [h, ← Moulin.Engine.Maj.Com.Names.familyP_map, family_flat]
theorem elt_law [NeZero N] : eltP d (belowP N) = (PMF.uniformOfFintype (Vals d N)).map raised := by
  rw [eltP, below_law, show (each _ fun _ => (PMF.uniformOfFintype (ZMod N)).map fun z => (z.val : ℤ)) = _ from
    Moulin.Engine.Base.each_map (m := PMF) (fun _ z => ((z : ZMod N).val : ℤ)) _, show (each (16384 / d) fun _ => PMF.uniformOfFintype (ZMod N)) = _ from
    Moulin.Engine.Maj.Com.each_flat _]
  exact PMF.map_comp ..

instance : Fintype Wide := have : Finite Wide := inferInstance; .ofFinite _
instance : Fintype Bare := have : Finite Bare := inferInstance; .ofFinite _
instance : Fintype (Moulin.Engine.Party E → Wide) := .ofFinite _
def strOf (y : Bare) (w : Moulin.Engine.Party E → Wide) : Moulin.Engine.Crs E :=
  ⟨fun k => raised (y.1 k), fun r => raised (y.2.1 r), raised y.2.2.1, raised y.2.2.2.1, raised y.2.2.2.2.1,
    fun i e => raised (y.2.2.2.2.2 i e), fun j g e => raised (w j g e)⟩
def bareOf (s : Moulin.Engine.Crs E) : Bare := (fun i => valsOf 1 Moulin.Engine.Q (s.a i), fun r => valsOf 1 Moulin.Engine.Q (s.ka r), valsOf 1 Moulin.Engine.Q0 s.ca, valsOf 1 Moulin.Engine.Q0 s.cb,
  valsOf 1 Moulin.Engine.Q s.cm, fun i e => valsOf 16 Moulin.Engine.Q0 (s.Ae i e))
def widesOf (s : Moulin.Engine.Crs E) : Moulin.Engine.Party E → Wide := fun j g e => valsOf 16 Moulin.Engine.Q0 (s.W j g e)
theorem bare_str (y : Bare) (w : Moulin.Engine.Party E → Wide) : bareOf (strOf y w) = y := by simp only [bareOf, strOf, vals_raised]
theorem wides_str (y : Bare) (w : Moulin.Engine.Party E → Wide) : widesOf (strOf y w) = w := by
  funext j g e; simp only [widesOf, strOf, vals_raised]
theorem avg_pair {y : Fintype β} [Nonempty β] {z : Fintype γ} [Nonempty γ] {x : Fintype (β × γ)} (g : β × γ → ℝ≥0∞) :
    avg (PMF.uniformOfFintype (β × γ)) g = avg (PMF.uniformOfFintype β) fun a => avg (PMF.uniformOfFintype γ) fun b => g (a, b) := by
  obtain rfl := Subsingleton.elim (instFintypeProd β γ) x
  simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply, mul_sum, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)), mul_assoc]
  exact Fintype.sum_prod_type fun a => (Fintype.card β : ℝ≥0∞)⁻¹ * ((Fintype.card γ : ℝ≥0∞)⁻¹ * g a)
theorem avg_same {x y : Fintype β} [Nonempty β] {f g : β → ℝ≥0∞} (h : ∀ b, f b = g b) :
    avg (@PMF.uniformOfFintype β x _) f = avg (@PMF.uniformOfFintype β y _) g := by
  rw [Subsingleton.elim x y, funext h]
attribute [local irreducible] eltP familyP raised in
theorem string_law : Moulin.Engine.distM 0 (Moulin.Engine.crs : Moulin.Engine.M (Moulin.Engine.Crs E)) =
    (unif Bare).bind fun y => (unif (Moulin.Engine.Party E → Wide)).map (strOf y) := by
  refine Moulin.Base.ext_mean fun g => ?_
  change avg _ g = avg _ g
  have u {ι : Type} [Fintype ι] (d N : ℕ) [NeZero N] := family_of (ι := ι) (x := .ofFinite _) (elt_law (d := d) (N := N))
  have v {ι κ : Type} [Fintype ι] [Fintype κ] := @family_of ι (κ → Vals 16 Moulin.Engine.Q0) _ _ (.ofFinite _) _ (.ofFinite _) _ _ (u (ι := κ) 16 Moulin.Engine.Q0)
  have w := @family_of (Moulin.Engine.Party E) Wide _ _ _ _ inferInstance _ _ ((v (ι := Fin 32) (κ := Fin 6)).trans (by congr!))
  rw [Moulin.Engine.End.lawM_string, stringP]
  simp only [avg_bind', avg_pure]
  rw [u, u, elt_law, elt_law, v, w]
  simp only [avg_map]
  refine Eq.trans ?_ (avg_pair (y := .ofFinite _) (z := .ofFinite _) _).symm
  refine avg_same fun a => Eq.trans ?_ (avg_pair (y := .ofFinite _) (z := .ofFinite _) _).symm
  refine avg_same fun b => Eq.trans ?_ (avg_pair (y := .ofFinite _) (z := .ofFinite _) _).symm
  refine avg_same fun c => Eq.trans ?_ (avg_pair (y := .ofFinite _) (z := .ofFinite _) _).symm
  refine avg_same fun d => Eq.trans ?_ (avg_pair (y := .ofFinite _) (z := .ofFinite _) _).symm
  exact avg_same fun e => avg_same fun f => rfl
theorem avg_string (g : Moulin.Engine.Crs E → ℝ≥0∞) : avg (Moulin.Engine.distM 0 (Moulin.Engine.crs : Moulin.Engine.M (Moulin.Engine.Crs E))) g =
    avg (unif Bare) fun y => avg (unif (Moulin.Engine.Party E → Wide)) fun w => g (strOf y w) := by
  simp only [string_law, avg_bind', avg_map]
theorem str_eq {s : Moulin.Engine.Crs E} (h : s ∈ (Moulin.Engine.distM 0 (Moulin.Engine.crs : Moulin.Engine.M (Moulin.Engine.Crs E))).support) : strOf (bareOf s) (widesOf s) = s := by
  rw [string_law, PMF.mem_support_bind_iff] at h
  obtain ⟨y, -, h⟩ := h
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rw [bare_str, wides_str]
theorem avg_swap {x : Fintype β} [Nonempty β] (e : β × β ≃ β × β) (g : β → ℝ≥0∞) :
    avg (PMF.uniformOfFintype β) (fun a => avg (PMF.uniformOfFintype β) fun b => g (e (a, b)).1) = avg (PMF.uniformOfFintype β) g := by
  have two (ψ : β × β → ℝ≥0∞) : avg (PMF.uniformOfFintype β) (fun a => avg (PMF.uniformOfFintype β) fun b => ψ (a, b)) =
      ∑ z, (Fintype.card β : ℝ≥0∞)⁻¹ * ((Fintype.card β : ℝ≥0∞)⁻¹ * ψ z) := by
    simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [two fun z => g (e z).1, e.sum_comp fun z => _ * (_ * g z.1), ← two fun z => g z.1]
  simp only [avg_const]
theorem avg_redraw {x : Fintype (ι → β)} [Nonempty β] (P : ι → Prop) {_ : DecidablePred P} (g : (ι → β) → ℝ≥0∞) :
    avg (PMF.uniformOfFintype (ι → β)) (fun w => avg (PMF.uniformOfFintype (ι → β)) fun w' => g fun n => if P n then w' n else w n) =
      avg (PMF.uniformOfFintype (ι → β)) g :=
  avg_swap (Function.Involutive.toPerm (fun z : (ι → β) × (ι → β) =>
    (fun n => if P n then z.2 n else z.1 n, fun n => if P n then z.1 n else z.2 n)) fun z =>
      Prod.ext (funext fun x => by dsimp only; split_ifs <;> rfl) (funext fun x => by dsimp only; split_ifs <;> rfl)) g
theorem avg_names {κ : Type} [Fintype ι] [Fintype κ] [Fintype β] [Nonempty β] {x : Fintype (ι → β)} {y : Fintype (κ → β)} {e : ι → κ}
    (he : Function.Injective e) (g : (ι → β) → ℝ≥0∞) :
    avg (PMF.uniformOfFintype (κ → β)) (fun w => g fun i => w (e i)) = avg (PMF.uniformOfFintype (ι → β)) g := by
  let q : κ ≃ ι ⊕ {k // k ∉ Set.range e} := (Equiv.Set.sumCompl (Set.range e)).symm.trans
    (Equiv.sumCongr (Equiv.ofInjective e he).symm (.refl _))
  let r := (q.arrowCongr (.refl β)).trans (Equiv.sumArrowEquivProdArrow _ _ β)
  have h (w : κ → β) : (fun i => w (e i)) = (r w).1 := funext fun i => by
    simp [r, q, Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr]
  simp only [h]
  rw [← avg_map _ r fun z => g z.1, Shared.Circuit.Base.uniform_map_equiv, avg_pair (y := x) (z := inferInstance)]
  simp only [avg_const]
theorem avg_block {x : Fintype (Fin 128 → Wide)} (g : Block → ℝ≥0∞) : avg (unif Block) g =
    avg (unif SeedLayer.Block) fun a => avg (PMF.uniformOfFintype (Fin 128 → Wide)) fun b =>
      avg (unif Bare) fun y => g (a, b, y) :=
  (avg_pair (z := .ofFinite _) g).trans (congrArg _ (funext fun _ => avg_pair _))

open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place)
open MoulinUnaided.Whole.KeyStore (Store Source)
variable {G : Moulin.Engine.Setup} {D : Finset (Fin 256)}
theorem wide_eq (k : Supply D G) (n : Name G) : k.wide n = widesOf k.2 (Fintype.equivFin _ n) := rfl
theorem first_eq (k : Supply D G) : k.first.1 none =
    some (fun x => cellsOf (k.1.fixed.1 x), fun x => widesOf k.2 (Fintype.equivFin (Name G) (.inl x)), bareOf k.2) := rfl
theorem str_blocks (c b : Block) : c.str (G := G) b = strOf c.2.2 fun j => b.2.1 (rank j) := rfl
theorem first_law {x : Fintype (Fin 128 → Wide)} (g : (Fin 128 → Wide) → Bare → ℝ≥0∞) :
    avg (Moulin.Engine.distM 0 (Moulin.Engine.crs : Moulin.Engine.M (Moulin.Engine.Crs (naming D G).N))) (fun s => g (fun x => widesOf s (Fintype.equivFin (Name G) (.inl x))) (bareOf s)) =
      avg (PMF.uniformOfFintype (Fin 128 → Wide)) fun b => avg (unif Bare) (g b) := by
  rw [avg_string, avg_comm (PMF.uniformOfFintype (Fin 128 → Wide))]
  simp only [bare_str, wides_str]
  exact congrArg _ (funext fun y => avg_names (e := fun x => Fintype.equivFin (Name G) (.inl x))
    ((Fintype.equivFin _).injective.comp Sum.inl_injective) (g · y))
def InRow (n : Fin G.R) (i : Moulin.Engine.Party (naming D G).N) : Prop := ∃ b x, (Fintype.equivFin (Name G)).symm i = .inr (some n, b, x)
def rewide (s s' : Moulin.Engine.Crs (naming D G).N) (n : Fin G.R) : Moulin.Engine.Crs (naming D G).N :=
  { s with W := fun i => if InRow n i then s'.W i else s.W i }
theorem avg_rewide (n : Fin G.R) (g : Moulin.Engine.Crs (naming D G).N → ℝ≥0∞) :
    avg (Moulin.Engine.distM 0 Moulin.Engine.crs) (fun s => avg (Moulin.Engine.distM 0 Moulin.Engine.crs) fun s' => g (rewide s s' n)) = avg (Moulin.Engine.distM 0 Moulin.Engine.crs) g := by
  simp only [avg_string]
  refine congrArg _ (funext fun y => Eq.trans ?_ (@avg_redraw _ _ _ _ (InRow n) (fun _ => propDecidable _) fun w => g (strOf y w)))
  have e (w y') (w' : Moulin.Engine.Party (naming D G).N → Wide) : rewide (strOf y w) (strOf y' w') n = strOf y fun i => if InRow n i then w' i else w i := by
    simp only [rewide, strOf, Moulin.Engine.Crs.mk.injEq, true_and]
    funext i
    split_ifs <;> rfl
  simp only [e, avg_const]
theorem row_law {x : Fintype (Fin 128 → Wide)} (n : Fin G.R) (P : Fin 128 → Prop) {_ : DecidablePred P} (c : Fin 128 → Bool)
    (g : (Fin 128 → Wide) → ℝ≥0∞) :
    avg (Moulin.Engine.distM 0 (Moulin.Engine.crs : Moulin.Engine.M (Moulin.Engine.Crs (naming D G).N))) (fun s => avg (PMF.uniformOfFintype (Fin 128 → Wide)) fun b =>
      g fun x => if P x then widesOf s (Fintype.equivFin (Name G) (.inr (some n, c x, x))) else b x) =
      avg (PMF.uniformOfFintype (Fin 128 → Wide)) g := by
  rw [avg_string]
  simp only [wides_str, avg_const]
  exact (avg_names (x := x) (e := fun y => Fintype.equivFin (Name G) (.inr (some n, c y, y)))
    (fun a b e => (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj ((Fintype.equivFin _).injective e))).2).2)
    fun a => avg (PMF.uniformOfFintype (Fin 128 → Wide)) fun b => g fun x => if P x then a x else b x).trans
    ((avg_comm ..).trans (avg_redraw P g))
end MoulinUnaided.Whole.CrsLayer
