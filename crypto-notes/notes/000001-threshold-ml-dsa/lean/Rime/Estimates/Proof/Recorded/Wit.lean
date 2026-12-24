import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Proof.Recorded.Last
import Rime.Estimates.Proof.Recorded.WitSpec
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Witness.Live.KeyWin
import Rime.Witness.Live.SignBase
import Shared.Circuit.Base1
open Common.Hop
noncomputable section
namespace Rime.Estimates.Recorded
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live (forged forged_exists)
variable {G : Setting}
theorem point_forged (o : Out) (k : PK) (msg : Bytes) :
    ∃ x, Hop.eval (fun _ => o) (pointOf (call (R := fun _ => Out)) k msg (forged o)) = some x := by
  simp [pointOf, forged, (forged_exists o).choose_spec, verify, recompute, digest, size, centred]
theorem at_iff {o : Out} {p : P Bool} (n : NoDraw p) {b : Bool} : at' o p b ↔ Hop.eval (fun _ => o) p = b := by
  rw [at', fixed_eval _ n]
  exact ⟨fun h => by simpa using congrArg PMF.support h, fun h => by rw [h]⟩
def session (S : SignerSet G) (x : Bytes) : Log G :=
  S.1.toList.map (·, .bind S 0 (format [] [])) ++ S.1.toList.map (·, .answer 0 [(0, x)])
theorem bind_mem {S : SignerSet G} {x j} (h : j ∈ S.1) : (j, .bind S 0 (format [] [])) ∈ session S x := by simp [session, h]
theorem give_mem {S : SignerSet G} {x j} (h : j ∈ S.1) : (j, .answer 0 [(0, x)]) ∈ session S x := by simp [session, h]
theorem bind_eq {S S' : SignerSet G} {x j ct msg} (h : (j, .bind S' ct msg) ∈ session S x) : S' = S := by
  simp [session] at h; exact h.2.1.symm
theorem calls (y : Bytes) : NoDraw (call (R := fun _ => Out) y) := noDraw_call _
theorem head_one (k : PK) : (forged 1).take 48 = take 48 (1 : Out) :=
  let ⟨_, hx⟩ := point_forged 1 k (format [] []); head_point _ hx
theorem one_ne (k : PK) : (forged 1).take 48 ≠ zero := by rw [head_one k]; decide
theorem lost {S : SignerSet G} {i} (hi : i ∈ S.1) (k : PK) (x : Bytes) :
    at' 1 (verdict Released call k (session S x) [] [] (forged 1)) false :=
  (at_iff (noDraw_new calls ..)).2 (Bool.eq_false_iff.2 fun e => ((eval_new _).1 e).2.2 ⟨one_ne k, S, 0, 0, ⟨i, bind_mem hi⟩,
    fun _ h _ => ⟨_, x, give_mem h, List.mem_singleton_self _,
      (mem_heads _).2 ⟨mem_points (give_mem h) (List.mem_singleton_self _), head_one k⟩⟩⟩)
theorem kept (k : PK) (l : Log G) (h : ∀ has, ¬ Released l (format [] []) has) :
    at' 1 (verdict Released call k l [] [] (forged 1)) true :=
  let ⟨_, hx⟩ := point_forged 1 k (format [] [])
  (at_iff (noDraw_new calls ..)).2 ((eval_new _).2 ⟨by simp, by rw [hx]; rfl, fun t => h _ t.2⟩)
end Rime.Estimates.Recorded
