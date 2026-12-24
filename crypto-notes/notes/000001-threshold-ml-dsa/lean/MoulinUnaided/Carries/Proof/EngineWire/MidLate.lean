import MoulinUnaided.Carries.Proof.EngineWire.MidOps
import MoulinUnaided.Proof.EngineWire.MidLate
/-! # A late opening, on both sides -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α β γ : Type} {Γ : Suite G} {K : Rest G α} {ρ : Rules G} {s : Crs G} {L : Limits}
attribute [local irreducible] Tosses.opening plant matrix Common.each PMF.uniformOfFintype PMF.map PMF.bind PMF.pure ZMod

variable {u : St K Γ} {n : Name G} {e : Echo} {i : Party G} {d : Digest G} {c : Piece × Γ.W}
theorem late_leftC {δ : Type} {Rel} {p' : Prog K.Z K.V δ} (hv : u.toss.vowed ((n, e), i) = some (c, none))
    (h : Cp Rel (sample Γ.plan.μ >>= fun v => sample Γ.plan.ν >>= fun m =>
      (fun r => (r.1, (u.left ρ).1, { (u.left ρ).2 with toss := r.2 })) <$>
        sample (Tosses.opening (P := Γ.plan) (n, e) i d c v m u.toss)) p') :
    Cp Rel ((prim (.toss (.reveal (n, e) i d))).serve (midC ρ s (K.after ρ.lay)) (u.left ρ)) p' := by
  rw [serve_prim]
  have : Tosses.host false (.reveal (n, e) i d) u.toss = Γ.plan.μ.bind fun v => Γ.plan.ν.bind fun m =>
    Tosses.opening (P := Γ.plan) (n, e) i d c v m u.toss := by simp only [Tosses.host, hv]
  show Cp _ (_ <$> sample (PMF.map _ (Tosses.host false (.reveal (n, e) i d) u.toss))) _
  rw [this]
  exact Cp.left3 (V := K.V) _ _ _ _ h
theorem late_rightC (hv : u.toss.vowed ((n, e), i) = some (c, none)) :
    (prim (.toss (.reveal (n, e) i d))).serve (hybC ρ s L (K.after ρ.lay)) (u.right ρ) = lateC ρ s L (K.after ρ.lay) n e i d c (u.right ρ) := by
  rw [serve_prim, hyb_revealC, show (u.right ρ).2.1.toss.vowed ((n, e), i) = some (c, none) from hv]
/-- The network shows no value. -/
theorem late_noneC (hG : G.Ok) (hP : Plants) (hv : u.toss.vowed ((n, e), i) = some (c, none)) (he : e = .four)
    (hn : ¬ ∀ j ∈ d.1.new \ G.C, (u.w.tag .four d j).isSome) :
    TriC ρ s L u (prim (.toss (.reveal (n, e) i d))) (prim (.toss (.reveal (n, e) i d)))
      fun a b u' => a = b ∧ ∃ v, Opened L u n e i d c v u.w.fours u.cr a u' := by
  subst he
  unfold TriC; rw [late_rightC hv]
  refine late_leftC hv ?_
  have : Engine.Shared.answerC (F := K.face) ρ (fun _ => s) (realC ρ s) (.coin .four d) u.w = pure (none, u.w) :=
    (if_neg fun h => h.1 rfl).trans (if_neg fun h => hn h.2.1)
  unfold lateC
  erw [this]
  exact Cp.same _ fun v _ => (late_tail hG hP (fun h => by cases h) v _ _).mono fun _ _ ⟨u', a, b, q, o⟩ => ⟨u', a, b, q, v, o⟩
/-- The network draws toss 4. -/
theorem late_fourC (hG : G.Ok) (hP : Plants) (hv : u.toss.vowed ((n, e), i) = some (c, none)) (he : e = .four)
    (hn : (d.1.new \ G.C).Nonempty ∧ (∀ j ∈ d.1.new \ G.C, (u.w.tag .four d j).isSome) ∧ u.w.NearTagged .one d.rid)
    (hl : u.w.fours.lookup d.near = none) (hR : u.cr.length < G.R) :
    TriC ρ s L u (prim (.toss (.reveal (n, e) i d))) (prim (.toss (.reveal (n, e) i d)))
      fun a b u' => a = b ∧ ∃ v y, Opened L u n e i d c v ((d.near, v.2) :: u.w.fours) (y :: u.cr) a u' := by
  subst he
  unfold TriC; rw [late_rightC hv]
  refine late_leftC hv ?_
  have : (ofCoins (Engine.Shared.answerC (F := K.face) ρ (fun _ => s) (realC ρ s) (.coin .four d) u.w)).serve (K.after ρ.lay).around (u.k, u.cr) =
      sample (unif Coin) >>= fun g => pure ((some (u.w.coin .four d, g), { u.w with fours := (d.near, g) :: u.w.fours }),
        u.k, (d.1.to.getD 0, 0, g) :: u.cr) := by
    rw [show Engine.Shared.answerC (F := K.face) ρ (fun _ => s) (realC ρ s) (.coin .four d) u.w = _ from
      (if_neg fun h => h.1 rfl).trans ((if_pos ⟨hn.1, hn.2.1, fun _ => hn.2.2⟩).trans (if_pos rfl)), World.four, hl]
    show (K.functionality ρ.lay (.inr (none, .toss _ _)) (u.k, u.cr)).bind _ = _
    rw [Rest.functionality, if_pos hR]; rfl
  have h2 : lateC ρ s L (K.after ρ.lay) n .four i d c (u.right ρ) = sample (unif Coin) >>= fun g => sample Γ.plan.μ >>= fun v =>
      sample Γ.plan.ν >>= fun m : Matrices => sample (if Echo.four = .two then plant (slotOf L u.w n i) (n.1.new.sort (· ≤ ·)) m u.rows
        else .pure (m, u.rows)) >>= fun y => (fun r => (r.1, ({ u.w with fours := (d.near, g) :: u.w.fours }, u.k,
          (d.1.to.getD 0, 0, g) :: u.cr), { (u.right ρ).2.1 with toss := r.2 }, y.2)) <$>
          sample (Tosses.opening (P := Γ.plan) (n, .four) i d c (mix .four (some (u.w.coin .four d, g)) v) y.1 u.toss) := by
    unfold lateC
    erw [this, LawfulMonad.bind_assoc]
  have h3 : ∀ g v, mix .four (some (u.w.coin .four d, g)) v = (v.1, g) := fun _ _ => if_pos rfl
  rw [h2]; simp only [h3]
  refine Cp.two _ _ (fun _ => Γ.plan.μ) (fun g v => (v.1, g)) (fun g => ?_) fun g v _ => ?_
  · simp only [mean_unif_prod, mean_const]; exact mean_comm ..
  · refine (late_tail hG hP (fun h => by cases h) (v.1, g) _ _).mono ?_
    rintro _ _ ⟨u', a, b, q, o⟩
    exact ⟨u', a, b, q, (v.1, g), _, o⟩
/-- The value of toss 1, 2 or 3 is the fresh draw of `i₀`. -/
theorem late_leadC (hG : G.Ok) (hP : Plants) {U : Coins G → St K Γ} (hU : ∀ x, (U x).left ρ = (U (0, 0, 1, 0)).left ρ)
    (hv : ∀ x, (U x).toss.vowed ((n, e), i) = some (c, none)) (he : ∀ x, Engine.Shared.Early (U x).w e d)
    (hc : ∀ x, (U x).w.coin e d = x) (fresh : ∀ x, e = .two → ∀ j ∈ n.1.new, (U x).rows (row (slotOf L (U x).w n i) j) = none) :
    TriSC ρ s L U (prim (.toss (.reveal (n, e) i d))) (prim (.toss (.reveal (n, e) i d)))
      fun a b u' => a = b ∧ ∃ v, Opened L (U v.1) n e i d c v (U v.1).w.fours (U v.1).cr a u' := by
  unfold TriSC
  refine late_leftC (hv _) ?_
  have : ∀ x, (prim (.toss (.reveal (n, e) i d))).serve (hybC ρ s L (K.after ρ.lay)) ((U x).right ρ) = sample Γ.plan.μ >>= fun v =>
      sample Γ.plan.ν >>= fun m : Matrices => sample (if e = .two then plant (slotOf L (U x).w n i) (n.1.new.sort (· ≤ ·)) m (U x).rows
        else .pure (m, (U x).rows)) >>= fun y => (fun r => (r.1, ((U x).w, (U x).k, (U x).cr), { ((U x).right ρ).2.1 with toss := r.2 }, y.2)) <$>
          sample (Tosses.opening (P := Γ.plan) (n, e) i d c (x, v.2) y.1 (U x).toss) := fun x => by
    rw [late_rightC (hv x)]
    unfold lateC
    erw [show Engine.Shared.answerC (F := K.face) ρ (fun _ => s) (realC ρ s) (.coin e d) (U x).w = _ from if_pos (he x)]
    rw [hc]
    have (v : Coins G × Coin) : mix e (some (x, 0)) v = (x, v.2) := if_neg (he x).1
    simp only [← this]; rfl
  simp only [this]
  refine Cp.two _ _ (fun _ => Γ.plan.μ) (fun x v => (x, v.2)) (fun g => ?_) fun x v _ => ?_
  · simp only [mean_unif_prod, mean_const]
  · have t : (U (0, 0, 1, 0)).toss = (U x).toss := (congrArg (·.2.toss) (hU x)).symm
    rw [← hU x, t]
    exact (late_tail hG hP (fresh x) (x, v.2) _ _).mono fun _ _ ⟨u', a, b, q, o⟩ => ⟨u', a, b, q, (x, v.2), o⟩
end MoulinUnaided.EngineWire
