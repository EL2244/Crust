import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedRunFlew
import Refine.MoulinMajorityFull.Proof.PackedRunSettle
import MoulinMajority.Proof.Packed.ShapeFields
open Refine.MoulinMajorityFull.Packed Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable {G : Setup} {Self S : Type} {C : Setting G Self S}
variable {t : MoulinMajority.Task G} {V V' : Dealt} {member : Bool} {γ γ' : ℕ → Broadcast G} {ρ : ℕ → ℕ → Fp} {c c' : program.Program} {ms ms' : Prog}
  {made : List packed.prepare.Made} {u : List program.Masked} {k n : ℕ}

def OnW (t : MoulinMajority.Task G) (V : Dealt) (member : Bool) (γ : ℕ → Broadcast G) (ρ : ℕ → ℕ → Fp) (c : program.Program) (ms : Prog)
    (made : List packed.prepare.Made) (u : List program.Masked) : Prop := MadeAt t V member (γ 3) ρ c ms made ∧ UAt t V γ ms u
theorem OnW.grows (h : OnW t V member γ ρ c ms made u) {pts} (f : ms.Fine pts) (g : ms.Grows ms' k) (q : ms.Quiet ms') (e : Ext c c') :
    OnW t V member γ ρ c' ms' made u := by
  refine ⟨⟨h.1.1, fun b hb => ⟨(h.1.2 b hb).1.ext e, (h.1.2 b hb).2.1.grows g, (h.1.2 b hb).2.2⟩⟩, h.2.1,
    fun τ hτ => (h.2.2.1 τ hτ).grows g, fun ys => ?_⟩
  rw [← h.2.2.2 ys, show ms'.path ys = ms.path ys by unfold Prog.path; rw [g.same.2.2.2.2], Prog.seen, Prog.seen, q.1, g.same.2.2.2.2]
  exact List.map_congr_left fun z hz => congrArg (·, z.2) (Prog.board_grows f g (List.of_mem_zip hz).1)
theorem OnW.settle (h : OnW t V member γ ρ c ms made u) : OnW t V member γ ρ c ms.settle made u :=
  ⟨⟨h.1.1, fun b hb => ⟨(h.1.2 b hb).1, (h.1.2 b hb).2.1.settle, (h.1.2 b hb).2.2⟩⟩, h.2.1,
    fun τ hτ => ⟨(h.2.2.1 τ hτ).plain, (h.2.2.1 τ hτ).has.settle, (h.2.2.1 τ hτ).ready⟩, fun ys => h.2.2.2 (ms.path ys)⟩
theorem OnW.later (ht : Ok t) (h : OnW t V member γ ρ c ms made u) (h7 : 7 ≤ n) (hV : Agrees t n V V') (e3 : γ' 3 = γ 3)
    (e7 : γ' 7 = γ 7) : OnW t V' member γ' ρ c ms made u := by
  have kp {x : Affine} (hx : KeptOnly t (place t true 7) x) : MoulinMajority.read V' x = MoulinMajority.read V x :=
    hx V V' fun e he _ => hV true e (he.trans_le (place_mono t true h7))
  have F := ht.facts
  unfold OnW
  rw [e3]
  refine ⟨⟨h.1.1, fun b hb => ⟨(h.1.2 b hb).1, (h.1.2 b hb).2.1.congr fun _ g hg => (kp (kept_of (F.nxOf_kept _ ?_ _))).symm,
    (h.1.2 b hb).2.2⟩⟩, h.2.1, fun τ hτ => ⟨(h.2.2.1 τ hτ).plain, (h.2.2.1 τ hτ).has.congr fun _ j hj => ?_, (h.2.2.1 τ hτ).ready⟩, fun ys => ?_⟩
  · have := h.1.1; omega
  · have := h.2.1
    have : 256 * τ + j < 256 * t.attempts := by omega
    rw [e7]
    refine congrArg (· + _) (hV true _ ?_).symm
    refine lt_of_lt_of_le ?_ (place_mono t true h7)
    rw [place_true_7]
    simp only [count, if_true]; omega
  · rw [h.2.2.2 ys, spent_congr e3 e7, spent, List.map_map, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨a, b⟩ := F.spent γ x.1 (List.fst_mem_of_mem_zipIdx hx)
    simp only [Function.comp, kp a]
    exact congrArg (fun l => ((l, _), _)) (List.map_congr_left fun p hp => by rw [kp (b p hp).1, kp (b p hp).2])
theorem OnW.flew (ht : Ok C.t) {s s' : S} {p p' : packed.program.Packed} {mw r} (h8 : 8 ≤ n)
    (h : OnW C.t (C.V s) C.party γ (C.R.read s) p.summed ms made u) (f : ms.Fine (ptsS C.t (C.V s)))
    (hf : Flew C n γ s p mw ms r s' p' ms') : OnW C.t (C.V s') C.party (update γ n r) (C.R.read s') p'.summed ms'.settle made u := by
  have g := hf.grows
  rw [landS, if_neg (by omega)] at g
  rw [hf.views.read (by omega)]
  exact ((h.grows f g.1 g.2.1 hf.ext.2).settle).later ht (by omega) hf.agrees (update_of_ne (by omega) _ _) (update_of_ne (by omega) _ _)
end Refine.MoulinMajorityFull.PackedRun
