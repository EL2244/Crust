import MoulinMajority.Proof.AllKeys.ClashInvUse
import MoulinMajority.Proof.AllKeys.ClashMarg
import MoulinMajority.Proof.AllKeys.Plan
open Common.Hop
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.OneKey (omega0 lookup_put)
open scoped ENNReal
variable {g : (z : Ora) → z.Ans}

def testAt (g : (z : Ora) → z.Ans) (i j : ℕ) (w : Plants) : ℝ≥0∞ :=
  if i = j then atOne (fun x => fixed g (pairTest true x x) true) i w else atTwo (fun x y => fixed g (pairTest false x y) true) i j w
theorem pairTest_fixed (same : Bool) (x y : Late) : fixed g (pairTest same x y) true =
    if (same = false ∧ rhoOf x.2.1 = rhoOf y.2.1) ∨
      List.take 64 (pkWith (g (.a (rhoOf x.2.1))) x).encode = take 64 (g (.h (pkWith (g (.a (rhoOf y.2.1))) y).encode))
    then 1 else 0 := by
  show (PMF.pure (decide _)) true = _
  split_ifs with h
  · simp [h]
  · simp [h]
theorem leavesL_call_h {P : Out × Hop.Seen Ora.Ans → Prop} (y : Bytes) (L : Hop.Seen Ora.Ans)
    (h : P (g (.h y), ⟨.h y, g (.h y)⟩ :: L)) : LeavesL g P (call (Ora.h y) : X Out) L := by
  intro r hr
  have e : fixed g (Prog.serve (logger Up.watched) (call (Ora.h y) : X Out) L) =
    PMF.pure (g (.h y), ⟨.h y, g (.h y)⟩ :: L) := rfl
  rw [e] at hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  exact h
theorem encode_rho {pk pk' : PK} (h : pk.encode = pk'.encode) : pk.rho = pk'.rho := by
  have := List.append_inj ((PK.encode_form _).symm.trans (h.trans (PK.encode_form _))) (by simp)
  exact List.ofFn_injective this.1
theorem take_encode {pk : PK} {a b : Bytes} (ha : a.length = 64) (h : pk.encode = a ++ b) : List.take 64 pk.encode = a := by
  rw [h]; exact List.take_left' ha

theorem testAt_one {w : Plants} {i j : ℕ} {x y : Late} (hx : lateAt w i = some x) (hy : lateAt w j = some y)
    (h : (i ≠ j ∧ rhoOf x.2.1 = rhoOf y.2.1) ∨
      List.take 64 (pkWith (g (.a (rhoOf x.2.1))) x).encode = take 64 (g (.h (pkWith (g (.a (rhoOf y.2.1))) y).encode))) :
    testAt g i j w = 1 := by
  unfold testAt
  split_ifs with e
  · subst e
    rw [hx] at hy; cases hy
    simp only [atOne, hx, Option.elim]
    rw [pairTest_fixed, if_pos (h.elim (fun h => (h.1 rfl).elim) .inr)]
  · simp only [atTwo, hx, hy, Option.elim]
    rw [pairTest_fixed, if_pos (h.imp (fun h => ⟨rfl, h.2⟩) id)]
theorem mem_musOf {x : Bytes} {l : List KeyState} (h : x ∈ musOf (l.map KeyState.tries)) :
    ∃ (j : ℕ) (k : KeyState), l[j]? = some k ∧ x ∈ k.tries.mus := by
  simp only [musOf, List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, ⟨k, hk, rfl⟩, hx⟩ := h
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hk
  exact ⟨j, k, by rw [List.getElem?_eq_getElem hj, e], hx⟩
end MoulinMajority.AllKeys
