import Sylvanite.Proof.Math.Quantum.PrfGateAt
import Sylvanite.Proof.Math.Quantum.Open
/-! From R2 to R4: the inputs are opened lazily. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Suite.QPrf
open Quantum Params Points
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} (K : Keys S u) (G : Syms S u)
  [DecidableEq QR] (Z : Outs S u) {M : Reg (Q S QR)} {α : Type}

/-- Counts the adversary's hash queries; `wEval` counts its requests. -/
abbrev wHash : Op (R S RR) M ⊕ (Q S QR ⊕ PQ S u) → ℕ := weight 1 (Sum.elim (fun _ => 1) fun _ => 0)
abbrev wEval : Op (R S RR) M ⊕ (Q S QR ⊕ PQ S u) → ℕ := weight 0 (Sum.elim (fun _ => 0) PQ.wE)

variable (H : ∀ q, R S RR q)

theorem cost_gcall (w) (x) : (gcall (u := u) (M := M) x).Cost w (w x) := Cost.ask x

theorem cost_gworld (w) (a : ℕ) (hw : ∀ g b, w (.inr (.reveal g b)) ≤ a) (q : IQ S u) (T) :
    (gworld (M := M) K G Z H q T).Cost w (a * q.wRev) := by
  cases q
  case reveal g b => exact ((cost_gcall w _).map _).mono (by simpa [IQ.wRev] using hw g b)
  case hide => exact (Cost.coin _ _).map _
  all_goals exact .pure _ _

theorem cost_ghash (w) (a : ℕ) (h₁ : ∀ p, w (.inl (.inr p)) ≤ a) (h₂ : ∀ p, w (.inr (.test p)) ≤ a)
    (s T q) : (ghash (M := M) K G Z H s T q).Cost w a := by
  unfold ghash
  split
  · exact .pure _ _
  · exact ((cost_gcall w _).map _).mono (h₁ _)
  · split
    · exact ((cost_gcall w _).map _).mono (h₁ _)
    · exact ((cost_gcall w _).map _).mono (h₂ _)

theorem cost_gquery (w) (a : ℕ) (h₀ : ∀ I, w (.inl (.inl (.act I))) = 0)
    (h₁ : ∀ q, w (.inl (.inl (.query q))) = a) (h₂ : ∀ q, w (.inr (.query q)) = a) (s T q) :
    (gquery (M := M) K G Z H s T q).Cost w (3 * a) := by
  have p : ∀ e, (gperm (u := u) (M := M) e).Cost w 0 := fun e =>
    ((cost_gcall w _).map _).mono (h₀ _).le
  exact (p _).bind' (fun _ => (cost_gcall w _).bind fun _ => (cost_gcall w _).bind fun _ =>
    (cost_gcall w _).bind fun _ => p _) (by rw [h₁, h₁, h₂]; omega)

theorem gateProg_wT {B : Adv S u RR M α} {T} (h : B.Cost wHash T) :
    (gateProg K G Z H B).Cost wT (3 * T) := by
  refine (Cost.sim ?_ (h.smul 3) _).map _
  rintro ((I | q) | q | q) s
  · exact (cost_gcall _ _).map _
  · exact (cost_gquery K G Z H wT 1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ _).map _
  · exact ((cost_ghash K G Z H wT 1 (fun _ => le_rfl) (fun _ => le_rfl) _ _ _).map _).mono
      (by simp [weight])
  · exact ((Cost.sim (cost_gworld K G Z H wT 0 fun _ _ => le_rfl)
      ((cost_server K q s.1).smul 0) _).map _).mono (by simp)

theorem gateProg_wN {B : Adv S u RR M α} {n} (h : B.Cost wEval n) :
    (gateProg K G Z H B).Cost wN (S.P.nMain * n) := by
  refine (Cost.sim ?_ (h.smul S.P.nMain) _).map _
  rintro ((I | q) | q | q) s
  · exact (cost_gcall _ _).map _
  · exact (cost_gquery K G Z H wN 0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ _).map _
  · exact (cost_ghash K G Z H wN 0 (fun _ => le_rfl) (fun _ => le_rfl) _ _ _).map _
  · exact ((Cost.sim (cost_gworld K G Z H wN 1 fun _ _ => le_rfl)
      ((cost_server K q s.1).smul 1) _).map _).mono (by simp [weight, mul_comm])

variable [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] (X : Points (R1 S u) (Grp S u) S.P.F)
  (hX : X.grp = fun p => (p.1, p.2.1)) (hP : X.pt = fun _ => S.H.toX)
include hX hP

theorem gate_realVal (B : Adv S u RR M α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    X.realVal (gateProg K G Z H B) g = Ex (PMF.uniformOfFintype _) fun η =>
      Ex (gameAt K G Z true B (join1 K η H)) g := by
  have e : ∀ η, K.join η H = join1 K η H := fun η => funext fun q => by
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;> rfl
  have p : Patch (R := R1 S u) id fun η _ => η := ⟨fun _ _ _ => rfl, fun _ _ q h => absurd rfl (h q)⟩
  rw [realVal, ← law_eq_cval]
  refine (mean_law _ (g := fun o : α × _ => g o.1) (fun o => hg o.1) []).unique ((p.mean (fun _ => ex_le_of_le _ fun a _ => hg a)
    fun η => by simp only [Mean, ex_const]; exact tendsto_const_nhds).congr fun η => ?_)
  rw [← e, ← gate_lawAt K G Z H η X hX hP B, Log.overlay_nil, lawAt, lawAt, run_map]
  simp only [ex_map]

/-- **R2 against R4.** `v₂` and `v₄` are their values on a random function that extends `L`. -/
theorem gate_close (hK : K.kid.Injective) {ε₁ εT : ℝ≥0∞} (hS : S.H.Spread ε₁ εT)
    {B : Adv S u RR M α} {T n : ℕ} (hT : B.Cost wHash T) (hn : B.Cost wEval n)
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) {L : Log (Q S QR) (R S RR)} (hL : Clear K L) {v₂ v₄ : ℝ≥0∞}
    (h₂ : Mean (fun H => Ex (gameAt K G Z true B (L.overlay H)) g) v₂)
    (h₄ : Mean (fun H => X.idealVal (gateProg K G Z (L.overlay H) B) g) v₄) :
    rt v₂ ≤ rt v₄ + openErr (3 * T) (S.P.nMain * n) ε₁ ∧
    rt v₄ ≤ rt v₂ + openErr (3 * T) (S.P.nMain * n) ε₁ := by
  have hn1 : ∀ p, L.get (in1 K p) = none := fun p => by
    by_contra e
    obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 e
    exact hL _ (List.of_mem_dlookup e) p.1 rfl
  have h : Mean (fun H => X.realVal (gateProg K G Z (L.overlay H) B) g) v₂ :=
    ((patch1 K hK).mean_iff.2 h₂).congr fun H => by
      rw [gate_realVal K G Z _ X hX hP B hg]
      simp only [← (patch1 K hK).overlay hn1]
      rfl
  have o := fun H => X.open_close (fun c a => by rw [hP]; exact hS.x a)
    (gateProg_wT K G Z (L.overlay H) hT) (gateProg_wN K G Z _ hn) hg
  exact ⟨h.rt_le h₄ fun H => (o H).1, h₄.rt_le h fun H => (o H).2⟩

end Sylvanite.Suite.QPrf
