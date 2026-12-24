import Frm.StdMain
import Frm.EvTwo
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O Out HX HY α : Type}

def fHash : FA Pt In HX → Nat | .hash _ => 1 | _ => 0
def fEval : FA Pt In HX → Nat | .eval _ => 1 | _ => 0
/-- A call of H costs 1, and an opening costs c. -/
def oHash (c : Nat) : EA Pt In Sl ⊕ (SA Pt ⊕ HX) → Nat | .inl (.opn _ _) => c | .inr (.inr _) => 1 | _ => 0
def oOpn : EA Pt In Sl ⊕ (SA Pt ⊕ HX) → Nat | .inl (.opn _ _) => 1 | _ => 0
theorem liftH_hash {U : Prog HX HY α} {c : Nat} (h : Budget (fun _ => 1) U c) :
    Budget fHash (liftH U : FP Pt Pb In Out HX HY α) c := by
  induction U generalizing c with
  | ret x => trivial
  | ask x k ih => simp only [liftH]; exact ⟨h.1, fun a => by cases a <;> first | exact ih _ (h.2 _) | exact budget_fail _ _⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem liftH_eval (U : Prog HX HY α) (c : Nat) : Budget fEval (liftH U : FP Pt Pb In Out HX HY α) c := by
  induction U generalizing c with
  | ret x => trivial
  | ask x k ih => simp only [liftH]; exact ⟨Nat.zero_le _, fun a => by cases a <;> first | exact ih _ _ | exact budget_fail _ _⟩
  | coin d k ih => exact fun b _ => ih b c
theorem getPub_budget {c : FA Pt In HX → Nat} (h0 : c .pub = 0) {k : Pb → FP Pt Pb In Out HX HY α} {n : Nat}
    (h : ∀ p, Budget c (k p) n) : Budget c (getPub k) n :=
  ⟨h0 ▸ Nat.zero_le _, fun a => by rw [h0]; cases a <;> first | exact h _ | exact budget_fail _ _⟩

variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (mk : List Pt → Pb) (idx : Sl → Option Nat) (n : Nat)
  {sim : Sl → List Pb → In → Out → Prog HX HY (List O)}
theorem cost_of {c : FA Pt In HX → Nat} {c' : EA Pt In Sl ⊕ (SA Pt ⊕ HX) → Nat} (p0 : c .pub = 0) (a0 : c .appr = 0)
    (g0 : ∀ i, c (.give i) = 0) (hh : ∀ x, Budget c (liftH (call x) : FP Pt Pb In Out HX HY HY) (c' (.inr (.inr x))))
    (ho : ∀ a x m p o, c (.eval m) ≤ c' (.inl (.opn a x)) ∧
      Budget c (liftH (sim a p m o) : FP Pt Pb In Out HX HY _) (c' (.inl (.opn a x)) - c (.eval m))) (o0 : Out) :
    (simStd Γ P mk idx n sim).Cost c' c := fun s q => by
  rcases q with (_ | ⟨i, g⟩ | ⟨a, x⟩ | ⟨a, x⟩) | (_ | i | ⟨g, W⟩ | ⟨g, i⟩) | x <;> refine budget_map ?_ _
  · exact ⟨a0 ▸ Nat.zero_le _, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
  · cases g <;> simp only [simE] <;> split <;> first | trivial | exact getPub_budget p0 fun _ => trivial
  · refine getPub_budget p0 fun _ => ⟨a0 ▸ Nat.zero_le _, fun a => ?_⟩
    cases a <;> first | exact budget_fail _ _ | (dsimp only; split <;> trivial)
  · simp only [simE]
    split
    · trivial
    · trivial
    · exact getPub_budget p0 fun p => ⟨(ho a x _ [] o0).1, fun z => by
        cases z <;> first | exact budget_fail _ _ | exact budget_map (ho a x _ _ _).2 _⟩
  · exact getPub_budget p0 fun _ => trivial
  · exact ⟨g0 i ▸ Nat.zero_le _, fun _ => trivial⟩
  · simp only [simS]; split <;> trivial
  · simp only [simS]; split <;> trivial
  · exact hh x
/-- The simulator calls the algorithm at most once for each opening, and H at most c times per opening plus once per H query, if sim calls H at most c times. -/
theorem simStd_cost {c : Nat} (h : ∀ a p m o, Budget (fun _ => 1) (sim a p m o) c) (o0 : Out) :
    (simStd Γ P mk idx n sim).Cost (oHash c) fHash ∧ (simStd Γ P mk idx n sim).Cost oOpn fEval :=
  ⟨cost_of Γ P mk idx n rfl rfl (fun _ => rfl) (fun x => liftH_hash (budget_call _ x))
      (fun a _ m p o => ⟨Nat.zero_le _, liftH_hash (h a p m o)⟩) o0,
   cost_of Γ P mk idx n rfl rfl (fun _ => rfl) (fun _ => liftH_eval _ _) (fun _ _ _ _ _ => ⟨Nat.le_refl _, liftH_eval _ _⟩) o0⟩

theorem lazy_mass {uY : List HY} (hY : uY ≠ []) (τ : Table HX HY) (x : HX) : (lazy uY τ x).mass = 1 := by
  unfold Dist.mass
  cases e : look τ x with
  | some y => exact E_lazy_some e _
  | none => rw [E_lazy_none e]; exact mass_unif hY
theorem hp_mass {uY : List HY} (hY : uY ≠ []) (p : HP HX HY α) (τ) : (p.prog.run (lazy uY) τ).E (fun _ => 1) = 1 :=
  ghost (f := fun _ => 1) (fun τ x => (lazy_mass hY τ x).symm) p τ
theorem step_total {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {uY : List HY} (hY : uY ≠ []) (hD : ∀ k, (D k).mass = 1) (x0 : X)
    (s : RS Pt Pb In Sl X O HX HY) (q) : (rStep gen pub D mk n uY Γ P x0 s q).E (fun _ => 1) = 1 := by
  obtain ⟨e, s, τ⟩ := s
  rcases q with (x | a | i) | (_ | ⟨i, g⟩ | ⟨a, x⟩ | ⟨a, x⟩) | (_ | i | ⟨g, W⟩ | ⟨g, i⟩) | x
  · exact (r_hon ..).trans ((E_run_map _ _ _ _ _).trans ((E_H gen pub D mk n uY _ _ _ _).trans ((E_call _ _ _ _).trans (lazy_mass hY τ x))))
  · exact (r_hon ..).trans (E_ret _ _ _ _)
  · exact (r_hon ..).trans ((E_run_map _ _ _ _ _).trans (E_read gen pub D mk n uY _ i 0 _ _ _))
  · exact (r_net ..).trans (E_ret _ _ _ _)
  · exact (r_net ..).trans ((E_run_map _ _ _ _ _).trans (E_read gen pub D mk n uY _ i g _ _ _))
  · refine (r_net ..).trans ?_
    simp only [exec]; split <;> exact E_ret _ _ _ _
  · refine (r_net ..).trans ?_
    simp only [exec]; split
    · exact (E_run_map _ _ _ _ _).trans ((E_H gen pub D mk n uY _ _ _ _).trans (hp_mass hY _ τ))
    · exact E_ret _ _ _ _
  · exact (r_src ..).trans (E_pure _ _)
  · exact (r_src ..).trans (E_pure _ _)
  · refine (r_src ..).trans ?_
    simp only [stdSrc]; split
    · exact (E_map _ _ _).trans (hD _)
    · exact E_pure _ _
  · refine (r_src ..).trans ?_
    simp only [stdSrc]; split <;> exact E_pure _ _
  · exact (r_hash ..).trans (lazy_mass hY τ x)
/-- All coins of the program have mass 1. -/
def Full {Q A : Type} : Prog Q A α → Prop
  | .ret _ => True
  | .ask _ k => ∀ a, Full (k a)
  | .coin d k => d.mass = 1 ∧ ∀ b, Full (k b)
/-- **The ideal execution on the standard source has mass 1** (for a full T), so its realizations are two-sided (Ev.two_sided). -/
theorem ideal_total {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {uY : List HY} (hY : uY ≠ []) (hg : gen.mass = 1)
    (hD : ∀ k, (D k).mass = 1) (x0 : X) {T : Prog (Qu Pt In Sl HX) (Ans Pt Pb In O HY) α} (hT : Full T) :
    (T.out (ideal Γ P x0 uY (stdSrc gen pub D mk n)).sys).mass = 1 := by
  have key : ∀ (T : Prog (Qu Pt In Sl HX) (Ans Pt Pb In O HY) α), Full T → ∀ s,
      (T.run (rStep gen pub D mk n uY Γ P x0) s).E (fun _ => 1) = 1 := fun T => by
    induction T with
    | ret x => exact fun _ s => E_ret _ _ _ _
    | ask q k ih => exact fun h s => (E_ask _ _ _ _ _).trans ((E_congr _ fun r => ih r.1 (h _) r.2).trans (step_total Γ P mk n hY hD x0 s q))
    | coin d k ih => exact fun h s => (E_coin _ _ _ _ _).trans ((E_congr _ fun b => ih b (h.2 b) s).trans h.1)
  refine (E_out _ _ _).trans ((E_congr _ fun s => key T hT s).trans ?_)
  exact (E_map _ _ _).trans ((E_bind (gen.map fun k => ({ k := k } : SSt Pt X))
    (fun s => (Dist.pure ([] : Table HX HY)).map fun t => (s, t)) _).trans ((E_map _ _ _).trans ((E_congr _ fun k =>
      (E_map (fun t => (({ k := k } : SSt Pt X), t)) (Dist.pure ([] : Table HX HY)) _).trans (E_pure _ _)).trans hg)))

end Frm.Std
