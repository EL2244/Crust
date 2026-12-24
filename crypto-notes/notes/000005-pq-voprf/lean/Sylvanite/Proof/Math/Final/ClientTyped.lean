import Sylvanite.Proof.Math.Final.ClientMain
import Sylvanite.Proof.Math.Final.LawsCost
/-! `ClientHyp` from the bundles of Core.lean, and the two facts about Sylvanite's simulator. -/
open ENNReal
namespace Sylvanite.Final
open Model Cl
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak α β : Type}

theorem cost_bind_leaves {w : Q → ℕ} {P : α → Prop} {c : Comp Q R α} {f : α → Comp Q R β} {n m}
    (h : c.Cost w n) (l : Leaves P c) (hf : ∀ a, P a → (f a).Cost w m) : (c >>= f).Cost w (n + m) := by
  induction h with
  | pure a n => exact (hf a l).mono (Nat.le_add_left ..)
  | query q k n _ ih => exact Cost.query' (fun r => ih r (l r)) (by omega)
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b (l b)

theorem cost_mapM {w : Q → ℕ} {c : α → Comp Q R β} {n} (h : ∀ a, (c a).Cost w n) (l : List α) :
    (l.mapM c).Cost w (l.length * n) := by
  induction l with
  | nil => exact .pure ..
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a).bind' (fun _ => ih.bind (m := 0) fun _ => .pure ..) (by simp [add_mul]; omega)

namespace Scheme
variable {S : Scheme Q R Leak} {X : S.ClientSim} {cKey cL cB cE cF cV : ℕ}

/-- On every path the simulator names at most `nOut` deviations. -/
def ClientSim.Few (X : S.ClientSim) : Prop :=
  ∀ st r, Leaves (fun o => ∀ d, o.1.2 = some d → d.length ≤ S.nOut) (X.finish st r)

theorem Costs.client (h : S.Costs X cKey cL cB cE cF cV) :
    S.ClientCosts cL cB (cF + S.nOut * cV) :=
  ⟨h.validate, h.stored, h.blind, fun st r => (h.finalize st r).mono (Nat.le_add_right ..)⟩

theorem Costs.simulated (h : S.Costs X cKey cL cB cE cF cV) (f : X.Few) (e) :
    (S.simulated X e).ClientCosts cL cB (cF + S.nOut * cV) := by
  refine ⟨h.validate, h.stored, fun k t xs => (h.start ..).map _, fun ⟨a, st⟩ r => ?_⟩
  refine cost_bind_leaves (h.finish st r) (f st r) ?_
  rintro ⟨⟨l, _ | d⟩, st'⟩ p
  · exact .pure ..
  · refine (cost_mapM (n := cV) (fun _ => (h.xfn ..).map _) _).bind' (m := 0) (fun _ => .pure ..) ?_
    have := p d rfl
    exact Nat.mul_le_mul_right _ (by simp; omega)

theorem ClientHyp.of {M : Model Q R} {ok good εs εk reply again} (hM : M.Pointwise ok)
    (hk : ∀ H, ok H → S.KeyLaws H) (hh : ∀ H, ok H → S.HonestLaws X reply again H)
    (hw : ∀ H, ok H → X.Width H) (f : X.Few) (hC : S.Costs X cKey cL cB cE cF cV)
    (hs : S.SimCore X M εs) (hK : S.KeyCore M good εk) :
    ClientHyp S X M ok good cL cB (cF + S.nOut * cV) (cL + cV) εs εk :=
  ⟨hM, hk, fun H o => ⟨(hh H o).sim, (hh H o).names, hw H o⟩, hC.client, hC.simulated f, hC.fn, hs, hK⟩

end Scheme

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop)

theorem clientSim_width (H) : (clientSim W Good).Width H := by
  intro ck t lens l o m
  dsimp only [clientSim] at m
  split at m
  · split_ifs at m with c
    · simp [May] at m
    · exact (not_not.1 fun e => c (.inl e)).le
  · simp [May] at m

theorem clientSim_few : (clientSim W Good).Few := by
  rintro (_ | ⟨kid, t, ct, z⟩) r
  · rintro _ ⟨⟩
  · dsimp only [clientSim]
    split
    · rintro _ ⟨⟩
    · refine .bind_all _ fun b d e => ?_
      cases b <;> cases e
      exact (List.length_ofFn ..).le

end Sylvanite.Final
