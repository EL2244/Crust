import Faest.QProof.HopColl
import Faest.QProof.SufDefsQ
/-! The collision hop for strong unforgeability. -/
namespace Faest
open Prog hiding pure bind
open HC
namespace Ctx
variable {C : Ctx}

def scSigs (s : C.Log) : List (Bits × Option Bits) := s.map fun r => (r.1, r.2.2.2.2)

theorem sc_ev_oracles (H : Fn C.P.M) (rho : Prog C.O C.Key) (k pk x) (s : C.Log)
    (F : C.WSig.R x × List (Bits × Option Bits) → Rat) :
    (C.qSufOracles rho k pk x (scSigs s)).ev H F =
      (C.logOracles (C.realT rho k pk) k pk x s).ev H fun r => F (r.1, scSigs r.2) := by
  cases x with
  | ro q => rfl
  | sign msg =>
    have e := fun ρ => congrArg (fun p : Prog C.O (Option Bits) =>
      p.ev H fun σ => F (σ, (msg, σ) :: scSigs s)) (hc_sign_eq (C := C) k pk msg ρ)
    simp only [HC.ev_bind] at e
    simp only [qSufOracles, logOracles, realT, HC.ev_bind]
    exact (congrArg (rho.ev H) (funext fun ρ => e ρ)).trans rfl

theorem sc_runK_oracles {d α} (H : Fn C.P.M) (rho : Prog C.O C.Key) (k pk) (p : QProg C.WSig C.P.M d α)
    (s : C.Log) (ψ) (K : α × List (Bits × Option Bits) → QState d → Rat) :
    (p.simulate (C.qSufOracles rho k pk) (fun _ _ => none) (scSigs s)).runK H ψ K =
      (p.simulate (C.logOracles (C.realT rho k pk) k pk) (fun _ _ => none) s).runK H ψ
        fun r => K (r.1, scSigs r.2) := by
  induction p generalizing s ψ with
  | pure a => rfl
  | unif n kk ih => exact avg_congr fun i => ih i s ψ
  | gate U _ kk ih => exact ih s _
  | measure b kk ih => simp only [QProg.simulate, QProg.runK, ih]
  | qquery x put _ kk ih => exact ih s _
  | query x kk ih =>
    simp only [QProg.simulate, HC.runK_bind, HC.runK_ofProg]
    exact (sc_ev_oracles H rho k pk x s _).trans (congrArg _ (funext fun r => ih r.1 r.2 ψ))

def scNew (s : C.Log) (mu : C.Mu) (σ : Bits) : Bool :=
  (s.map (·.2)).all fun x => !(x.1 == mu && x.2.2.2 == some σ)

theorem sc_leaf {pk c} {s : C.Log} {msg σ mu a} (h : C.LInv pk c s)
    (hx : ((⟨.H20, C.z0 pk msg⟩ : Query), a) ∈ c) (ha : a.setWidth _ = mu)
    (hm : (scSigs s).contains (msg, some σ) = false) (hb : (scNew s mu σ && C.noClash s) = false) :
    C.CollP c := by
  rw [Bool.and_eq_false_iff] at hb
  rcases hb with hb | hb
  · simp only [scNew, List.all_map, List.all_eq_false] at hb
    obtain ⟨r, hr, hb⟩ := hb
    have hb : r.2.1 = mu ∧ r.2.2.2.2 = some σ := by simpa using hb
    obtain ⟨⟨a', x', y'⟩, _⟩ := h r hr
    refine Or.inl fun n => ?_
    have e : r.1 = msg := (z0_inj (congrArg Query.inp (n _ x' _ hx rfl rfl (by
      simp only [hcProj] at y'; simp only [y', ha, hb.1])))).2
    have : (msg, some σ) ∈ scSigs s := List.mem_map.2 ⟨r, hr, by rw [e, hb.2]⟩
    simp [this] at hm
  · exact coll_clash h hb

end Ctx
open Ctx
theorem suf_coll {C : Ctx} {A : C.QForger} {q : Tag → Nat} {qs : Nat} {rt : Rat → Rat}
    (hC : C.OK) (hA : C.QBounded A q qs) (hrt : IsRoot rt) (rho : Prog C.O C.Key)
    (hr : rho.AtMost (fun _ => true) 0) (k pk) :
    probQROM (C.qSufWith rho A k pk) ≤
      C.qEpsColl rt q qs + probQROM (C.G0c rho k pk (A.run pk) (C.finSuf pk)) := by
  have _ := hC
  refine hop_coll_gen (B := A.run pk) (hA pk) hrt hr k pk _
    (fun r s => (C.verifyBits pk r.1 r.2).bind fun ok => .pure (ok && !(scSigs s).contains (r.1, some r.2)))
    (fun r s => (C.hash .H20 (C.z0 pk r.1) (2 * C.P.lam)).bind fun mu =>
      .pure (!(scSigs s).contains (r.1, some r.2) && !(scNew s mu r.2 && C.noClash s))) _
    (fun H ψ => ?_) (fun t ht r s => ((atMost_hash ..).map _).mono (by unfold tg; split <;> omega))
    (fun H r s c hc => ?_) fun H r s => ?_
  · have e := sc_runK_oracles H rho k pk (A.run pk) [] ψ
    simp only [scSigs, List.map_nil] at e
    simp only [qSufWith, logFin, QProg.run, HC.runK_bind, e, bind_eq, pure_eq, scSigs]
    exact Rat.le_refl
  · refine al_hash ?_
    intro hb
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    exact sc_leaf (hc.mono fun _ z => List.mem_cons_of_mem _ z) List.mem_cons_self rfl hb.1 hb.2
  · simp only [finSuf, bind_eq, pure_eq, HC.ev_bind]
    rw [← HC.ev_coins H (C.verifyBits pk r.1 r.2) (Prog.ev H (C.hash _ _ _) _), ← HC.ev_add]
    refine HC.ev_mono H _ fun ok => ?_
    show b2r _ ≤ b2r (_ && !(scNew s _ r.2 && _)) + b2r ((ok && scNew s _ r.2) && C.noClash s)
    generalize scNew s _ r.2 = z
    cases ok <;> cases (scSigs s).contains (r.1, some r.2) <;> cases z <;> cases C.noClash s <;>
      simp [b2r] <;> decide +kernel

end Faest
