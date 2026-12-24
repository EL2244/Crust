import Target.Terms
import Target.IdealA
/-! The value of the reduction on a table of the oracle. -/
namespace MlDsa.Target
open Skel Skel.Q Skel.Dist Classical Quant
open Cnt (Key Str)
open Problems (Y Env Mat Sb Sol unifT matLaw flatT)
open FinSum (univ card)
open Modular (Fq)
variable {J : Type} [FinSum.FinT J] [Nonempty J]
variable {X K α : Type} (hot : K → Option Pt) (P : Plan J)

namespace Id
theorem full (Z : Type) [FinSum.FinT Z] : Full (univ Z) := ⟨FinSum.nodup_univ, FinSum.mem_univ⟩
attribute [local irreducible] FinSum.FinT.elems Plan.answer tabs

theorem step_mean {zs : List K} (hn : zs.Nodup) {κ : K} (hκ : κ ∈ zs) (γ : Pt → Ball) (τ : Table K (Aux J))
    (G : Y × Table K (Aux J) → Rat) (Φ : Y → (K → Aux J) → Rat)
    (hG : ∀ y τ', (∀ x, look τ x ≠ none → look τ' x ≠ none) → G (y, τ') = (tabs (univ (Aux J)) (aux₀ J) zs).E fun a => Φ y (over τ' a)) :
    pv γ G (step hot P τ κ) = (tabs (univ (Aux J)) (aux₀ J) zs).E fun a => Φ (tableOf hot P γ (over τ a) κ) (over τ a) := by
  have e : pv γ G (step hot P τ κ) = (lazy (univ (Aux J)) τ κ).E fun r =>
      G (value hot P κ (γ ((hot κ).getD (fun _ _ => 0, []))).1 r.1, r.2) := by
    unfold step
    refine E_congr _ fun r => ?_
    cases z : hot κ with
    | some g => rfl
    | none => unfold value; rw [z]; rfl
  rw [e]
  exact lazy_mean (full (Aux J)) (aux₀ J) hn hκ τ _ (fun a₀ => Φ (value hot P κ (γ ((hot κ).getD (fun _ _ => 0, []))).1 a₀))
    fun r hr => hG _ _ (lazy_keeps hr)
theorem step_all {zs : List K} (hn : zs.Nodup) (γ : Pt → Ball) (g : α → Rat) (T : Prog K Y α) (c : Br.PCov zs T) (τ : Table K (Aux J)) :
    pv γ (fun r => g r.1) (T.via (step hot P) τ) =
      (tabs (univ (Aux J)) (aux₀ J) zs).E fun a => pv (tableOf hot P γ (over τ a)) g T := by
  induction T generalizing τ with
  | ret x => simp only [Prog.via, pv]; rw [E_const, tabs_mass (full (Aux J)), Rat.one_mul]
  | ask κ k ih =>
    simp only [Prog.via, pv, pv_bind]
    exact step_mean hot P hn c.1 γ τ _ (fun y a => pv (tableOf hot P γ a) g (k y)) fun y τ' _ => ih y (c.2 y) τ'
  | coin d k ih =>
    simp only [Prog.via, pv]
    rw [E_comm (tabs (univ (Aux J)) (aux₀ J) zs)]
    exact E_congr_supp fun b hb => ih b (c b hb) τ
theorem pcov_of {R : Reg K Y} {zs : List K} (T : Prog K Y α) (c : Cov zs (QP.ofProg T : QP R K Y α)) : Br.PCov zs T := by
  induction T with
  | ret x => trivial
  | ask x k ih => exact ⟨c.1, fun y => ih y (c.2 y)⟩
  | coin d k ih => exact fun b hb => ih b (c b hb)
theorem some_pcov (T : Prog K Y α) : ∃ zs, Br.PCov zs T := by
  induction T with
  | ret x => exact ⟨[], trivial⟩
  | ask x k ih =>
    let R : Reg K Y := ⟨Unit, [()], by simp, by simp, (), fun _ => 0, fun _ => x, fun _ b => b, fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨z, c⟩ := Br.some_cov (full Y) (QP.ofProg (.ask x k) : QP R K Y α)
    exact ⟨z, pcov_of _ c⟩
  | coin d k ih =>
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice ih
    have mono : ∀ {z z' : List K} (T : Prog K Y α), (∀ x ∈ z, x ∈ z') → Br.PCov z T → Br.PCov z' T := fun T h c => by
      induction T with
      | ret x => trivial
      | ask x k ih => exact ⟨h x c.1, fun y => ih y (c.2 y)⟩
      | coin d k ih => exact fun b hb => ih b (c b hb)
    exact ⟨d.atoms.flatMap fun p => f p.1, fun b hb =>
      mono _ (fun z hz => hb.elim fun w hw => List.mem_flatMap.2 ⟨(b, w), hw.1, hz⟩) (hf b)⟩
theorem pcov_mono {z z' : List K} (T : Prog K Y α) (h : ∀ x ∈ z, x ∈ z') (c : Br.PCov z T) : Br.PCov z' T := by
  induction T with
  | ret x => trivial
  | ask x k ih => exact ⟨h x c.1, fun y => ih y (c.2 y)⟩
  | coin d k ih => exact fun b hb => ih b (c b hb)

variable (key : X → K) (R : Reg X Y)
def nought : Tern := fun _ => 0
/-- The state v, with the register for a challenge at zero. -/
noncomputable def ext (v : R.V) : (reg hot key R).V := fun b => if b.2 = nought then v b.1 else 0
theorem nrm_ext (v : R.V) : (reg hot key R).nrm (ext hot key R v) = R.nrm v :=
  sum_ext (l := R.uB) (full Tern) nought (fun b => v b * v b) (fun b => ext hot key R v b * ext hot key R v b)
    (fun b => by unfold ext; rw [if_pos rfl]) fun c h => by unfold ext; rw [if_neg h, Rat.zero_mul]
theorem v0_ext : (reg hot key R).v0 = ext hot key R R.v0 := funext fun b => by
  obtain ⟨b, z⟩ := b
  have e : ((b, z) : R.B × Tern) = (R.b0, nought) ↔ b = R.b0 ∧ z = nought := Prod.mk.injEq .. ▸ Iff.rfl
  unfold ext Reg.v0
  by_cases h : z = nought <;> by_cases h' : b = R.b0
  · exact (if_pos (e.2 ⟨h', h⟩)).trans ((if_pos h).trans (if_pos h')).symm
  · exact (if_neg fun x => h' (e.1 x).1).trans ((if_pos h).trans (if_neg h')).symm
  · exact (if_neg fun x => h (e.1 x).2).trans (if_neg h).symm
  · exact (if_neg fun x => h (e.1 x).2).trans (if_neg h).symm
section lift
variable {β : Type} (I : Ins R β) (N : β → (reg hot key R).B → (reg hot key R).B → Rat)
  (h1 : ∀ o b c, c.2 = b.2 → N o b c = I.M o b.1 c.1) (h2 : ∀ o b c, c.2 ≠ b.2 → N o b c = 0)
include h1 h2
theorem row (o : β) (w : (reg hot key R).V) (b : R.B) (z : Tern) :
    (reg hot key R).app (N o) w (b, z) = R.app (I.M o) (fun c => w (c, z)) b :=
  lift_row (l := R.uB) (full Tern) (I.M o b) z (N o (b, z)) w (h1 o (b, z)) (h2 o (b, z))
theorem lift_ok (w : (reg hot key R).V) : lsum I.l (fun o => (reg hot key R).nrm ((reg hot key R).app (N o) w)) ≤ (reg hot key R).nrm w := by
  have a : ∀ w : (reg hot key R).V, (reg hot key R).nrm w = lsum (univ Tern) fun z => R.nrm fun c => w (c, z) := fun w =>
    (lsum_pairs (l := R.uB) (u := univ Tern) fun b => w b * w b).trans (lsum_comm _ _ _)
  refine Rat.le_trans (le_of_eq' ((lsum_congr fun o _ => a _).trans (lsum_comm _ _ _))) (Rat.le_trans ?_ (le_of_eq' (a w).symm))
  refine lsum_le fun z _ => Rat.le_trans (le_of_eq' (lsum_congr fun o _ => ?_)) (I.le fun c => w (c, z))
  exact congrArg R.nrm (funext fun c => row hot key R I N h1 h2 o w c z)
theorem lift_ext (o : β) (v : R.V) : (reg hot key R).app (N o) (ext hot key R v) = ext hot key R (R.app (I.M o) v) :=
  funext fun b => by
    obtain ⟨b, z⟩ := b
    rw [row hot key R I N h1 h2]
    unfold ext
    by_cases h : z = nought
    · simp only [if_pos h]
    · simp only [if_neg h]
      exact congrFun (Reg.app_zero _) b
end lift
theorem flip_zero (c z : Tern) : ((fun j => c j - z j) = nought ↔ z = c) ∧ (fun j => c j - nought j) = c := by
  have a : ∀ x y : Fin 3, x - y = 0 ↔ y = x := by decide
  have b : ∀ x : Fin 3, x - 0 = x := by decide
  exact ⟨⟨fun h => funext fun j => (a _ _).1 (congrFun h j), fun h => funext fun j => (a _ _).2 (congrFun h j)⟩,
    funext fun j => b _⟩
/-- Call, act, call again. -/
theorem three (γ : Pt → Ball) (t : Tern → X → Y) (v : R.V) :
    (reg hot key R).orc γ (fun b => (reg hot key R).orc γ (ext hot key R v) (R.act (t b.2 (R.pt b.1)) b.1, b.2)) =
      ext hot key R (R.orc (fun p => t (γ ((hot (key p)).getD (fun _ _ => 0, []))).1 p) v) := funext fun b => by
  obtain ⟨b, z⟩ := b
  have e : ∀ (w : (reg hot key R).V) (b : R.B) (z : Tern), (reg hot key R).orc γ w (b, z) =
      w (b, fun j => (γ ((hot (key (R.pt b))).getD (fun _ _ => 0, []))).1 j - z j) := fun _ _ _ => rfl
  rw [e, e, R.pt_act]
  generalize hc : (γ ((hot (key (R.pt b))).getD (fun _ _ => 0, []))).1 = c
  unfold ext
  by_cases h : z = nought
  · subst h
    have f := (flip_zero c c).2
    rw [if_pos rfl, f, if_pos ((flip_zero c c).1.2 rfl)]
    subst hc
    rfl
  · have a : ∀ x y : Fin 3, x - y = x → y = 0 := by decide
    rw [if_neg h, if_neg fun x => h (funext fun j => a _ _ (congrFun ((flip_zero c _).1.1 x) j))]
theorem ev_lift {β : Type} (I : Ins R β) (N : β → (reg hot key R).B → (reg hot key R).B → Rat)
    (h1 : ∀ o b c, c.2 = b.2 → N o b c = I.M o b.1 c.1) (h2 : ∀ o b c, c.2 ≠ b.2 → N o b c = 0) (γ : Pt → Ball) (g : α → Rat)
    (k : β → QP (reg hot key R) Pt Ball α) (v : R.V) : ev γ g (.meas (insOf I.l N) k) (ext hot key R v) =
      lsum I.l fun o => ev γ g (k o) (ext hot key R (R.app (I.M o) v)) := by
  rw [ev, insOf_l _ _ (lift_ok hot key R I N h1 h2), insOf_M]
  exact lsum_congr fun o _ => by rw [lift_ext hot key R I N h1 h2]
theorem ev_three (γ : Pt → Ball) (g : α → Rat) (t : Tern → X → Y) (k : QP (reg hot key R) Pt Ball α) (v : R.V) :
    ev γ g (.qry [] <| .meas (perm (R := reg hot key R) fun b => (R.act (t b.2 (R.pt b.1)) b.1, b.2)) fun _ => .qry [] k)
      (ext hot key R v) = ev γ g k (ext hot key R (R.orc (fun p => t (γ ((hot (key p)).getD (fun _ _ => 0, []))).1 p) v)) := by
  rw [ev, over_nil, ← three]
  refine Eq.trans (ev_perm (G := reg hot key R) (fun b => by
    obtain ⟨b, z⟩ := b
    exact Prod.ext (by dsimp only; rw [R.pt_act, R.act_act]) rfl) _ _ _ _) ?_
  rw [ev, over_nil]
theorem compile_all {xs : List X} {zs : List K} (hn : zs.Nodup) (hx : ∀ x ∈ xs, key x ∈ zs) (γ : Pt → Ball) (g : α → Rat)
    (T : QP R X Y α) (c : Cov xs T) (τ : Table K (Aux J)) (hτ : ∀ p ∈ R.pts, look τ (key p) ≠ none) (v : R.V) :
    ev γ g (compile hot key R P T τ) (ext hot key R v) =
      (tabs (univ (Aux J)) (aux₀ J) zs).E fun a => ev (fun p => tableOf hot P γ (over τ a) (key p)) g T v := by
  induction T generalizing τ v with
  | ret x => simp only [compile, ev]; rw [nrm_ext, E_const, tabs_mass (full (Aux J)), Rat.one_mul]
  | ask p k ih =>
    simp only [compile, ev, ev_ofProg_bind]
    exact step_mean hot P hn (hx p c.1) γ τ _ (fun y a => ev (fun p => tableOf hot P γ a (key p)) g (k y) v)
      fun y τ' m => ih y (c.2 y) τ' (fun p hp => m _ (hτ p hp)) v
  | coin d k ih =>
    simp only [compile, ev]
    rw [E_comm (tabs (univ (Aux J)) (aux₀ J) zs)]
    exact E_congr_supp fun b hb => ih b (c b hb) τ hτ v
  | meas I k ih =>
    rw [compile]
    refine (ev_lift hot key R I _ (fun _ _ _ h => if_pos h) (fun _ _ _ h => if_neg h) γ g _ v).trans ?_
    simp only [ev]
    rw [E_lsum]
    exact lsum_congr fun o ho => ih o (c o ho) τ hτ _
  | qry u k ih =>
    rw [compile]
    refine (ev_three hot key R γ g (fun z => over u fun p =>
      value hot P (key p) z ((look τ (key p)).getD (Classical.ofNonempty, R.y0))) _ v).trans ?_
    rw [ih c τ hτ]
    refine E_congr _ fun a => ?_
    rw [ev]
    refine congrArg _ (funext fun b => congrArg (fun y => v (R.act y b)) ?_)
    have m := hτ (R.pt b) (List.mem_map.2 ⟨b, R.all b, rfl⟩)
    unfold over tableOf
    cases z : look τ (key (R.pt b)) with
    | none => exact absurd z m
    | some y => simp only [over, z, Option.getD_some]
theorem step_budget (τ : Table K (Aux J)) (κ : K) : (step hot P τ κ).Budget (fun _ => 1) 1 := fun r _ => by
  dsimp only
  split
  · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  · trivial
theorem compile_budget {T : QP R X Y α} {q : Nat} (h : T.Budget (fun _ => 1) 1 q) (τ : Table K (Aux J)) :
    (compile hot key R P T τ).Budget (fun _ => 1) 1 (2 * q) := by
  induction T generalizing q τ with
  | ret x => trivial
  | ask p k ih =>
    have := h.1
    exact ((QP.Budget.ofProg (step_budget hot P τ (key p))).bind fun r => ih r.1 (h.2 r.1) r.2).mono (by dsimp only at *; omega)
  | coin d k ih => exact fun b hb => ih b (h b hb) τ
  | meas I k ih => exact fun o => ih o (h o) τ
  | qry u k ih =>
    have := h.1
    exact ⟨by omega, fun _ => ⟨by omega, (ih h.2 τ).mono (by omega)⟩⟩
theorem finish_budget (x : Sol) : (finish x).Budget (fun _ => 1) 1 := ⟨Nat.le_refl _, fun _ => trivial⟩
end Id
open Id

theorem step_pv (T : Prog K Y α) : Large fun zs => ∀ (γ : Pt → Ball) (g : α → Rat),
    pv γ (fun r => g r.1) (T.via (step hot P) []) = (tabs (univ (Aux J)) (aux₀ J) zs).E fun a => pv (tableOf hot P γ a) g T :=
  have ⟨z, c⟩ := some_pcov T
  ⟨z, fun _ hn h γ g => step_all hot P hn γ g T (pcov_mono T h c) []⟩
theorem compile_ev (key : X → K) (R : Reg X Y) (T : QP R X Y α) : Large fun zs => ∀ (γ : Pt → Ball) (g : α → Rat),
    ((fill (univ (Aux J)) (R.pts.map key) []).E fun τ => ev γ g (compile hot key R P T τ) (reg hot key R).v0) =
      (tabs (univ (Aux J)) (aux₀ J) zs).E fun a => ev (fun p => tableOf hot P γ a (key p)) g T R.v0 := by
  obtain ⟨xs, c⟩ := Br.some_cov (full Y) T
  refine ⟨R.pts.map key ++ xs.map key, fun zs hn h γ g => ?_⟩
  rw [v0_ext]
  refine (E_congr_supp fun τ hτ => compile_all hot P key R hn (fun x hx => h _ (List.mem_append_right _ (List.mem_map_of_mem hx)))
    γ g T c τ (fun p hp => (fill_total _ _ hτ).1 _ (List.mem_map_of_mem hp)) R.v0).trans ?_
  exact fill_mean (full (Aux J)) (aux₀ J) hn _ (fun x hx => h x (List.mem_append_left _ hx)) []
    fun a => ev (fun p => tableOf hot P γ a (key p)) g T R.v0
theorem reduce_budget {D : Dist (Maps J)} {B : Sb → Mat → List Fq → Prog Bytes Y Sol} {q : Nat} (h : ∀ sb M t, (B sb M t).Budget (fun _ => 1) q)
    (A : Wide) : (reduce D B A).Budget (fun _ => 1) (q + 1) := fun P _ =>
  Prog.Budget.bind (Prog.Budget.via (step_budget parse P) (h _ _ _) []) fun r => finish_budget r.1
theorem reduceQ_budget {D : Dist (Maps J)} {B : QRed} {q : Nat} (h : ∀ sb M t, (B.solve sb M t).Budget (fun _ => 1) 1 q) (A : Wide) :
    ((reduceQ D B).run A).Budget (fun _ => 1) 1 (2 * q + 1) := fun P _ τ _ =>
  (compile_budget hotOf P (keyOf B.inH) B.R (h _ _ _) τ).bind fun x => .ofProg (finish_budget x)
end MlDsa.Target
