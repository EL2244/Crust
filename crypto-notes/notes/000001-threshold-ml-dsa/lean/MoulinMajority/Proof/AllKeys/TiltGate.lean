import Moulin.Proof.Chain.BridgeEnv
import Moulin.Proof.Chain.GateMain
open Common Moulin.Proof Moulin.Proof.Nonce
noncomputable section
namespace MoulinMajority.AllKeys.Tilt
open Classical Shared.Games Moulin.Proof Moulin.Proof.Test
open Moulin.Proof.Chain (acts layout Constants TheoremG Mixes mixer)
open Moulin.Proof.Trees (Chances)
open Shared.Gauss (Chal)
open Moulin.Proof.Window Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

theorem gates_even (cls : Moulin.Proof.Class) : ∃ bb Smax cap ρ0 : ℝ,
    0 < bb ∧ 30 * bb ^ 2 * (161 / 160) ≤ 297 / 2500 ∧ 8999995 / 1000000 * bb ≤ Smax ∧ 167996 / 10000 * bb ≤ cap ∧
    0 ≤ ρ0 ∧ ρ0 ≤ 1 / 2 ^ 41 ∧
    ∀ s, Passes cls.row s → Gate rho bb Smax cap (369 / 500) (989 / 1000) ρ0 (acts cls.row s Smax) := by
  have tail {b : ℝ} (hb : 0 < b) (hbb : 30 * (b / (1 - 1 / (16476570255361 : ℝ))) ^ 2 * (161 / 160) ≤ 1188 / 10000)
      {r : Row} (h : ∀ s, Passes r s → Gate rho (b / (1 - 1 / 16476570255361)) (9 * b) (84 / 5 * b) (369 / 500)
        (989 / 1000) (9 / 2 ^ 45) (acts r s (9 * b))) : ∃ bb Smax cap ρ0 : ℝ,
      0 < bb ∧ 30 * bb ^ 2 * (161 / 160) ≤ 297 / 2500 ∧ 8999995 / 1000000 * bb ≤ Smax ∧ 167996 / 10000 * bb ≤ cap ∧
      0 ≤ ρ0 ∧ ρ0 ≤ 1 / 2 ^ 41 ∧
      ∀ s, Passes r s → Gate rho bb Smax cap (369 / 500) (989 / 1000) ρ0 (acts r s Smax) := by
    have e : b / (1 - 1 / (16476570255361 : ℝ)) = b * (16476570255361 / 16476570255360) := by field_simp; norm_num
    exact ⟨_, _, _, _, by positivity, hbb.trans (by norm_num), by rw [e]; nlinarith, by rw [e]; nlinarith, by norm_num,
      by norm_num, h⟩
  cases cls
  · refine tail (by unfold NumA.bS64; norm_num) NumA.bbOKS64 fun s hs => gate_row _ s
      (fun c => NumA.gateNumS64 (row _ c s _) (cell_ne _ (by decide) (by decide)))
      (fun c => keyB _ 4 (by decide) rfl hs c bound32) fun c => ?_
    exact cb_le (Th := 1341888974713) (ThM := 10705314658420) (row _ c s _) (by exact_mod_cast NumA.bThS64.1)
      (by exact_mod_cast NumA.bMS64.2) (by unfold NumA.bS64; exact NumA.bSS64.2) (by norm_num) (by norm_num)
      (by unfold NumA.CIDQ; norm_num)
  · refine tail (by unfold NumA.bS128; norm_num) NumA.bbOKS128 fun s hs => gate_row _ s
      (fun c => NumA.gateNumS128 (row _ c s _) (cell_ne _ (by decide) (by decide)))
      (fun c => keyB _ 4 (by decide) rfl hs c bound128) fun c => ?_
    exact cb_le (Th := 1608560234020) (ThM := 10207528307714) (row _ c s _) (by exact_mod_cast NumA.bThS128.1)
      (by exact_mod_cast NumA.bMS128.2) (by unfold NumA.bS128; exact NumA.bSS128.2) (by norm_num) (by norm_num)
      (by unfold NumA.CIDQ; norm_num)

abbrev Action (cls : Moulin.Proof.Class) := {s : Pair // Passes cls.row s} × Moulin.Fp × Chal
def pooledActs (cls : Moulin.Proof.Class) (Smax : ℝ) : Acts layout (Action cls) where
  v j a := (acts cls.row a.1.1 Smax).v j a.2
  supp j a := (acts cls.row a.1.1 Smax).supp j a.2
  g j a := (acts cls.row a.1.1 Smax).g j a.2
  p j a := (acts cls.row a.1.1 Smax).p j a.2
theorem pooled_gate {cls : Moulin.Proof.Class} {ρ bb Smax cap gb cb ρ0 : ℝ}
    (each : ∀ s, Passes cls.row s → Gate ρ bb Smax cap gb cb ρ0 (acts cls.row s Smax)) :
    Gate ρ bb Smax cap gb cb ρ0 (pooledActs cls Smax) :=
  gate_of_family (Y' := fun _ => layout) (pooledActs cls Smax) (fun a => acts cls.row a.1.1 Smax) (fun a => a.2)
    (fun a => each a.1.1 a.1.2) (fun _ _ => by simp only [pooledActs]) (fun _ _ => by simp only [pooledActs])
    fun _ _ => by simp only [pooledActs]
theorem pooled_concl {L : Constants} (TG : TheoremG L) (mixes : Mixes) (cls : Moulin.Proof.Class) : ∃ Smax,
    Chances (pooledActs cls Smax) ∧ Chances (pooledActs cls Smax).sim ∧
    ConclM (srcG Nonce.law rho mixer) rho (pooledActs cls Smax) 512 L.s0 L.σ L.eps := by
  obtain ⟨bb, Smax, cap, ρ0, h1, h2, h3, h4, h5, h6, each⟩ := gates_even cls
  have gate := pooled_gate each
  exact ⟨Smax, fun j a x => ⟨gate.nonneg j a x, gate.le_one j a x⟩,
    fun j a _ => ⟨(gate.g_pos j a).le, (gate.g_le j a).trans (by norm_num)⟩,
    TG.2.2.2 (Fin 11264) (Fin 4) (Action cls) layout mixer _ bb Smax cap ρ0 (Fintype.card_fin _) mixes
      (Fintype.card_fin _).le h1 h2 h3 h4 h5 h6 gate⟩
end MoulinMajority.AllKeys.Tilt
