import MoulinUnaided.Proof.EngineWitness.PathValue
import MoulinUnaided.Proof.EngineWitness.TextAll
open Moulin.Engine MoulinUnaided.Engine.Witness MoulinUnaided.Layout
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Proof.Names MoulinUnaided.Join
open Shared.Games
open _root_.Common (fixed)
open Moulin.Engine (Task World Form Scene uncell lawD)
open MoulinUnaided.Engine.Witness (Crew plainTape Start)
open MoulinUnaided.Engine.Witness.Calm (keptOf shares)
variable {G : MoulinUnaided.Box.Setup} (z : Engine.Spot → Fp)

def cellsOf (k : MoulinUnaided.Layout.Kind) : States Unit := ⟨fun _ => z ∘ (placing k).spot, fun _ => 0⟩
def strOf (G : MoulinUnaided.Box.Setup) : Crs (eng G) := Small.lone fun k => uncell fun c => z (k, c)
def Sources : Prop := ∀ i, z ((placing .keygen).spot (.source i)) = if i = (.inl 0, 0) then unity else 1
variable {z} {σ : Sign → Bool} {t : Engine.Task (eng G)}
theorem live (ht : t.Ok) (X : Crew (eng G)) (D : Scene (eng G)) (hD : Start D) (e1 : D.t = t) {r}
    (e2 : D.L = (placing (kindOf t)).layout (kindOf t) r t.to) (hv : X.val D = D.L.exact z)
    (hz : ∀ s, s.Uses (kindOf t) → z ((placing (kindOf t)).spot (.sign s)) = sign (σ s)) (hc : (∀ c i a, σ (.bit (.cand c) i a) = false) ∧ Sources z) :
    (X.ran D).1 ≠ none ∧ ∀ s, s.Uses (kindOf t) → ((placing (kindOf t)).view (kindOf t) r (X.shown D) (X.g0 D)).sq s = 1 := by
  have poly ρ := Calm.one_poly X hD (ρ := ρ)
  subst e1
  have hP := placed _ ht
  set P := placing (kindOf D.t)
  have hg : D.t.to.isSome = true → X.g0 D = X.g := fun h => if_pos h
  let V₀ := P.view (kindOf D.t) r (X.shown D) (X.g0 D)
  let φ := (cellsOf z (kindOf D.t)).φ (kindOf D.t) ()
  have he (f) : onL (X.val D) (P.form (kindOf D.t) f) = φ f := by
    rw [hv, e2]; exact form_ev P hP _ f
  have hq (s) (hs : s.Uses (kindOf D.t)) : V₀.sq s = 1 := by
    have := he (prod (.sign s))
    rw [φ_sign _ hs, φ_name _ (x := .sign s) hs, prod, Placing.form, lift_atom] at this
    show X.shown D _ _ = 1
    rw [Crew.shown, if_pos (by rw [e2]; exact ⟨s, hs, rfl⟩), ← sign_mul_sign (σ s), ← hz s hs]
    simp only [if_pos (show (Pr.sign s).Uses _ from ⟨hs, hs⟩), onL_one] at this
    exact this
  refine ⟨?_, hq⟩
  obtain ⟨sh, es, -⟩ := far_re (P := P) (φ := φ) ((kindOf D.t).last - 3) 4 V₀
  have all (x) (hx : (V₀.re sh).Shows x) : sh x = φ ((V₀.re sh).told x) := by
    have := upto_far (P := P) (φ := φ) ((kindOf D.t).last - 3) 4 V₀ fun x hx h => absurd (flight_le hx).1 (not_le.2 h)
    rw [es] at this
    exact this x hx (by
      have : x.round (kindOf D.t) ≤ (kindOf D.t).last := (flight_le hx).2
      show x.round (kindOf D.t) < _; omega)
  rw [Calm.ran_eq, program, e2, run_eq,
    if_pos (show V₀.Squares from fun s hs => by rw [hq s hs]; exact ⟨IsSquare.one, one_ne_zero⟩)]
  refine steps_live (φ := φ) _ _ 4 V₀ _ le_rfl he (fun _ ρ hρ => ?_) (fun _ _ => ?_) fun _ _ => ?_ <;> rw [es]
  · have ky : (kindOf D.t).Deals := by
      unfold kindOf
      cases e : D.t.kind <;> simp [Task.to, e, Kind.Deals] at hρ ⊢
    have h0 := hg (by rw [Option.mem_def.1 hρ]; rfl)
    have := poly ρ hρ
    rw [e2, ← h0, ← funext (told_Y (V := V₀.re sh) (g := X.g0 D) ht r _ _ rfl rfl)] at this
    rw [← h0, funext fun l => (all (.Y l) ky).trans (he _).symm]
    exact this
  · have gd (c) (hc' : c.Uses (kindOf D.t)) : sh (.good c) = 1 := (all (.good c) hc').trans
      (Signs.good (Z := cellsOf z (kindOf D.t)) (V := V₀.re sh) ⟨fun m hm => all _ hm, hq, hz⟩ hc' (hc.1 c))
    refine ⟨fun c hc => .inr (gd c hc), fun hk => ?_⟩
    rw [View.goods, List.filter_eq_self.2 fun c _ => decide_eq_true (gd (.key c) hk)]
    simp
  · refine cubes_of (Z := cellsOf z (kindOf D.t)) (V := V₀.re sh) (ω := ()) (fun m hm => all _ hm) all fun hk i => ?_
    have hk : kindOf D.t = .keygen := hk
    show z ((placing (kindOf D.t)).spot _) ≠ 0
    rw [hk, hc.2 i]
    split_ifs
    exacts [by unfold unity; decide +kernel, one_ne_zero]
theorem held_clear {P : Placing} {k} (hP : P.Ok k) (V : View) (x : Out) {s : Sign} (hs : s.Uses k) :
    (P.form k (V.held x)).1 (.inr (P.at k (.sign s))) = 0 := by
  let φ := weightAt (.inr (P.at k (.sign s))) ∘ₗ P.form k
  have hc (y) : φ (atom (.cell y)) = 0 := by
    rw [LinearMap.comp_apply, Placing.form, lift_atom]; dsimp only
    split_ifs
    exacts [weight_one nofun, map_zero _]
  have hp (r l i) : φ (prod (.row r l i)) = 0 := by
    rw [LinearMap.comp_apply, Placing.form, prod, lift_atom]; dsimp only
    split_ifs with hu
    exacts [weight_one fun e => Pr.noConfusion (at_sign hP hs hu (Sum.inr.inj e).symm), map_zero _]
  show φ (V.held x) = 0
  cases x <;> simp only [View.held, alpha, MoulinUnaided.Layout.cell, MoulinUnaided.Layout.plain, View.rowProd, apply_ite φ, map_zero, map_add, map_smul, hc, hp,
    smul_zero, add_zero, ite_self]
structure Entry (z) (σ : Sign → Bool) (t : Engine.Task (eng G)) (h : MoulinUnaided.Box.Party G) (e : Entered G) (V : View) : Prop where
  task : e.t = t ∧ V.k = kindOf t ∧ V.r = (G.cls (homeOf t)).row ∧ unlisted e.told = V.sh
  signs : Signs (cellsOf z V.k) V () σ
  true : () ∈ Aux (cellsOf z V.k) V ∩ Tr (cellsOf z V.k) V (Open V) ∧ (V.k ≠ .reshare → V.Goods ∧ V.Cubes)
  sources : Sources z
  sum : ∀ x, ∑ j ∈ t.old, unlisted (e.shares j) x = (cellsOf z V.k).φ V.k () (V.held x)
  lone : ∀ j ∈ t.old, j ≠ h → ∀ r i, unlisted (e.shares j) (Out.mask r i) = 0
  wide : ∀ j ∈ t.old, e.wide j = 0
  given : ∀ j ∈ t.new, (∀ p, upPlaces (e.given j).1 p = z ((placing V.k).spot (V.k.base p))) ∧ (e.given j).2 = 0
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Small
attribute [local irreducible] Engine.cell uncell Form.on
def loneCrew (h : MoulinUnaided.Box.Party G) : Crew (eng G) := ⟨fun j => plainTape (if j = h then 1 else 0) 0, fun _ _ => (0, 0, 1, 0), 0⟩
variable {h : MoulinUnaided.Box.Party G} {D : Scene (eng G)}
theorem bit_mem (j : MoulinUnaided.Box.Party G) : (if j = h then 1 else 0 : ℤ) ∈ ({0, 1} : Set ℤ) := by split_ifs <;> simp
theorem lone_cells (hs : D.s = strOf z G) (j) (x : Engine.Spot) :
    Calm.shares (loneCrew h) D j (.inl x) = if j = h then z x else 0 := by
  refine (Calm.shares_inl j x).trans ((congrArg (Engine.cell · x.2) (phase_plain D hs
    (fun k => (size_uncell _).trans (by norm_num [Engine.q])) (j = h) 0 x.1)).trans ?_)
  split_ifs
  exacts [cell_uncell _ _, cell_zero _]
theorem lone_val (hs : D.s = strOf z G) (hh : h ∈ D.t.old) : (loneCrew h).val D = D.L.exact z :=
  congrArg D.L.exact (funext fun x => (sum_congr rfl fun j _ => (Calm.shares_inl j x).symm.trans (lone_cells hs j x)).trans (by
    rw [sum_ite_eq', if_pos hh]))
theorem lone_fair (hD : Start D) : Calm.Fair (loneCrew h) D :=
  ⟨ownR, sums_hold, hD, fun j _ => rangedOf _ j _ (nulls (eng G) j 0 rfl _ (bit_mem j)).1⟩
theorem lone_calm (hD : Start D) {out} (ho : ((loneCrew h).ran D).1 = some out) :
    (fun j => if j ∈ D.t.old ∪ D.t.new then some (keptOf (loneCrew h) D out j) else none) ∈
      (honestRun D 0 fun j => do D.party j (← drawn j)).support := by
  have eq := (lone_fair (h := h) hD).calm_eq (skip := ∅) (by simp) (by simp)
  have c0 := coins_plain (loneCrew h) D rfl
  have go (j) : ((loneCrew h).τ j).Goes ((loneCrew h).late D) j (challenge ((loneCrew h).coins D).2.2) :=
    goes_plain _ j (by rw [late_c1, c0]) (late_lane _ _ c0) (bit_mem j) _ _
  rw [Calm.outcome, ho, Option.elim_some, if_pos fun j _ => Calm.pass_of_goes (go j)] at eq
  rw [lifts, PMF.mem_support_bind_iff]
  refine ⟨(loneCrew h).τ, by
    rw [lawD_eq]
    exact (mem_support_family _).2 fun j =>
      lawD_eq false (taped j) ▸ (nulls (eng G) j 0 rfl _ (bit_mem j)).1, ?_⟩
  rw [PMF.mem_support_bind_iff]
  exact ⟨(loneCrew h).c, PMF.mem_support_uniformOfFintype _,
    (congrArg (_ ∈ PMF.support ·) eq).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩
theorem lone_given {j} (hj : j ∈ D.t.new) : (∀ p, ((loneCrew h).given D j).1 p = (loneCrew h).val D (.inl (D.L.base p))) ∧
    ((loneCrew h).given D j).2 = 0 := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ ∈ D.t.to := by
    rcases e : D.t.to with _ | ρ
    · simp [Task.new, e] at hj
    · exact ⟨ρ, rfl⟩
  have n0 {α : Type} [Zero α] (e) : Engine.nth (0 : Fin 127 → α) e = 0 := by unfold Engine.nth; split <;> rfl
  refine ⟨fun p => (Calm.given_fst _ hρ j _).trans ?_, funext fun l => (Calm.given_snd _ hρ j l).trans ?_⟩
  · rw [base, on_one]
    simp [loneCrew, plainTape, n0]
  · simp [loneCrew, plainTape, n0]
theorem share_cell {j} (σ) (v) : D.share j σ (one v) = σ v ∧
    D.share j σ 0 = 0 := by
  constructor
  · rw [Scene.share, on_one]; simp [show ∀ v, (one v).2 = 0 from fun _ => rfl]
  · simp [Scene.share, Form.on, show (0 : Form).1 = 0 from rfl, show (0 : Form).2 = 0 from rfl]
theorem outs_held (V : View) (P : Placing) : (V.outs P).held = MoulinUnaided.Layout.listed (P.form V.k ∘ V.held) := by rw [View.outs]
theorem outs_told (V : View) (P : Placing) : (V.outs P).told = MoulinUnaided.Layout.listed V.sh := by rw [View.outs]
theorem lone_entry (ht : t.Ok) (hD : Start D) (hs : D.s = strOf z G) (e1 : D.t = t) (hh : h ∈ t.old)
    (e2 : D.L = (placing (kindOf t)).layout (kindOf t) (G.cls (homeOf t)).row t.to)
    (hz : ∀ s, s.Uses (kindOf t) → z ((placing (kindOf t)).spot (.sign s)) = sign (σ s)) (hc : (∀ c i a, σ (.bit (.cand c) i a) = false) ∧ Sources z)
    {out e} (ho : ((loneCrew h).ran D).1 = some out) (he : MoulinUnaided.Engine.Witness.Holds D (keptOf (loneCrew h) D out) out e) : ∃ V, Entry z σ t h e V := by
  have hv := lone_val hs (e1 ▸ hh)
  have hq := (live ht _ D hD e1 e2 hv hz hc).2
  have hP := placed t ht
  have gv j hj := lone_given (h := h) (D := D) (j := j) hj
  have F := (lone_fair (h := h) hD).even
  have ph := lone_cells (h := h) hs
  have wd (j) : ((loneCrew h).τ j).x.loose.2.2 = 0 := rfl
  generalize loneCrew h = X at *
  have ran := Calm.truly_ran (X.val D) X.g (fun i => if i ∈ D.t.new then Engine.said X.g (X.given D i) else 0)
    (program D.L (X.shown D) (X.g0 D)) ⟨X.g0 D, 0, []⟩
  rw [← Calm.ran_eq, ho, program, e2] at ran
  obtain ⟨V, v1, v2, v3, -, -, v6, rfl, -, -, v9⟩ := ran_view _ hP _ _ _ _ ran
  have all := (v9 z 0).1 fun y hy => (Calm.truly_true (X.val D) _ _ _ _ y hy).trans
    ((congrArg (fun v => y.1.on v + y.1.2) (e2 ▸ hv)).trans (layout_exact _ _ _ _ _))
  subst e1
  rw [← v1] at all hq hz hP e2 v3 v6 he
  have S : Signs (cellsOf z V.k) V () σ := ⟨fun m hm => all _ hm, fun s hs => v3 ▸ hq s hs, hz⟩
  have sh (j) (hj : j ∈ D.t.old) (x) : unlisted (e.shares j) x = D.share j (Calm.shares X D j) ((placing V.k).form V.k (V.held x)) := by
    rw [(he.2.2.1 j hj).1, outs_held, listed_map, unlisted_listed, comp_apply, comp_apply,
      show (keptOf X D _ j).σ = Calm.shares X D j from congrArg (·.σ) (Calm.kept_old _ hj)]
  refine ⟨V, ⟨he.1, v1, v2, by rw [he.2.1, outs_told, unlisted_listed]⟩, S, ⟨⟨S.aux, ?_⟩, v6⟩, hc.2, fun x => ?_,
    fun j hj ne r i => ?_, fun j hj => by rw [(he.2.2.1 j hj).2, Calm.kept_old _ hj]; exact wd j, fun j hj => ?_⟩
  · rintro (s | y) hy
    exacts [S.holds hy, all y hy.1]
  · rw [sum_congr rfl fun j hj => sh j hj x, Calm.sum_share D ⟨h, hh⟩, F.on_shares, hv, e2]
    · exact form_ev _ hP _ _
    · rw [Calm.Fine, e2]
      exact ⟨form_inside hP _, fun p c ⟨s, hs, e'⟩ => e' ▸ held_clear hP V x hs⟩
  · rw [sh j hj, View.held]
    split_ifs
    · rw [map_zero, (share_cell _ default).2]
    · rw [MoulinUnaided.Layout.cell, Placing.form, lift_atom]; dsimp only
      split_ifs
      exacts [(share_cell _ _).1.trans ((ph j _).trans (if_neg ne)), (share_cell _ default).2]
  · rw [he.2.2.2 j hj, Calm.kept_given]
    refine ⟨fun p => ((gv j hj).1 _).trans ?_, (gv j hj).2⟩
    have e : (p.map spotNo id).map spotAt id = p := by rcases p with p | _ <;> simp [MoulinUnaided.Proof.Names.spotAt_no]
    rw [hv, Calm.exact_inl, e2]
    exact congrArg (fun p => z ((placing V.k).spot (V.k.base p))) e
end Moulin.Proof.Wit
