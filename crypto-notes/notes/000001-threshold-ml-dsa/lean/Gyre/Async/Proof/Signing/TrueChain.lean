import Gyre.Async.Proof.Runs.AnnexVirt
import Gyre.Async.Proof.Signing.Check
import Gyre.Async.Proof.Signing.TrueDefs
import Gyre.Async.Proof.Signing.TrueOpens
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L] (H : Bytes → Common.Out) (k : Key) (φ : Sv →ₗ[Fq] Fq) (η : Shape)
variable {H k φ η} {p : Setup L}

theorem scalars_lifted (l : List Fq) : p.scalars (lifted l) = l := by
  simp only [Setup.scalars, lifted, List.map_map]
  exact (List.map_congr_left fun a _ => sc_alg p a).trans (List.map_id _)
theorem scalars_padded (f : ℕ) (l : List Fq) : l <+: p.scalars (padded f (lifted l)) := by
  have : p.scalars (lifted l) <+: p.scalars (padded f (lifted l)) := (padded_prefix f (lifted (L := L) l)).map _
  rwa [scalars_lifted] at this

theorem lift_ev (x : Wire → V L) (ψ : Sv) : (p.lift ψ).ev x = algebraMap Fq (V L) (Sc.ev (scal p x) ψ) := by
  show algebraMap Fq (V L) (ψ.1 (scal p x)) + algebraMap Fq (V L) ψ.2 = algebraMap Fq (V L) (ψ.1 (scal p x) + ψ.2)
  rw [map_add]
theorem shows_ev (x : Wire → V L) {op : Op Sv} (h : ∃ n v, op = .reveal n v) :
    (p.shows [op]).map (·.ev x) = lifted (value (Sc.ev (scal p x)) op) := by
  obtain ⟨n, v, rfl⟩ := h
  simp only [Setup.shows, List.flatMap_singleton, value, lifted, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => lift_ev x (v i))
theorem opens_prefix {S α : Type} [AddCommGroup S] [Module Fq S] (φ : S →ₗ[Fq] Fq) (sup : ℕ → S) (c : Arith.Circ S α)
    {n i : ℕ} (hi : i < n) {X : List (List Fq)} (hX : X.length = i)
    (h : ∀ i' < i, (trueAns φ H sup c 0 n).getD i' [] <+: X.getD i' []) :
    (opens H sup c 0 X)[i]? = (opens H sup c 0 (trueAns φ H sup c 0 n))[i]? := by
  rw [← opens_fill H sup φ c 0 hi, opens_read H sup c 0 X ((List.range i).map ((trueAns φ H sup c 0 n).getD · []))
    (by simp [hX]) fun j op hop m hm => ?_]
  rcases Nat.lt_or_ge j i with hj | hj
  · have e : ((List.range i).map ((trueAns φ H sup c 0 n).getD · [])).getD j [] = (trueAns φ H sup c 0 n).getD j [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]
    have hop' : (opens H sup c 0 (trueAns φ H sup c 0 n))[j]? = some op := by
      rw [← opens_fill H sup φ c 0 (show j < n by omega), ← hop, ← Nat.add_sub_cancel' hj.le, List.range_add,
        List.map_append, opens_append H sup c 0 _ _ j (by simp)]
    obtain ⟨rest, hr⟩ := h j hj
    have hl : ((trueAns φ H sup c 0 n).getD j []).length = Forms.size op := by
      rw [getD_true H sup φ c 0 (show j < n by omega), hop']
      exact value_length φ op
    rw [e, ← hr, List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_eq_default X _ (by omega), List.getD_eq_default (List.map _ _) _ (by simpa using hj)]
end Gyre.Async.Base
