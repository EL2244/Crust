import Rime.Estimates.Proof.Box.OneJoinBase
import Rime.Estimates.Repair.Proof.Bound.RowSide
import Rime.Estimates.Repair.Proof.ExpandA.Row
import Rime.Estimates.Repair.Proof.LateKeys.Count
import Rime.Estimates.Repair.Proof.OverTop
import Rime.Estimates.Repair.Witness.Live.KeyEval
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Witness.Live.SignBase
open Common.Hop Rime.Estimates.Repair.Bound
noncomputable section
namespace Rime.Estimates.Repair.LateKeys
open Rime.Estimates.Bound (Made Clause steps_mark sends_on Flat)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen Rime.Tool.Hyb
theorem made_late (K : Kem) {ι : Type} [Fintype ι] (c n : ℕ) (i : ι) (j : ℕ) {ok : Clause} : Made (toPairLate K c n i) (fun _ => false)
    (fun _ => false) (fun _ => ()) (fun _ => True) (fun _ => 1) 1 j False ok := by
  refine ⟨fun _ => fun | .key _ => .ret (K.gen 0).1 | .enc _ => .ret none | .dec .. => .ret none, fun _ => True, ⟨nofun, nofun⟩,
    ⟨fun _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
  obtain ⟨y, l, u, b⟩ := s
  cases x <;> simp only [toPairLate] <;> split_ifs <;>
    first | trivial | exact fun _ _ => trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => trivial⟩
          | exact ⟨le_rfl, fun _ _ _ => trivial⟩
theorem late_steps (K : Kem) {ι : Type} [Fintype ι] (c n : ℕ) (i : ι) :
    (toPairLate K c n i).Steps (fun _ => false) (onBelow (!(fun _ => false) ·)) (fun _ => True) 1 := by
  refine ⟨fun _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩
  obtain ⟨y, l, u, b⟩ := s
  cases x <;> simp only [toPairLate] <;> split_ifs <;>
    first | trivial | exact fun _ _ => trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => trivial⟩
          | exact ⟨le_rfl, fun _ _ _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ _ _ => trivial⟩
variable [Caps] (tl : Tools) (ls : Lasts) (kem : KemShape) {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
  (h : Keygen.Fit T C' ld w) (r : ℕ)
include tl ls kem h
theorem row : Row T w C' ld r := fun c j i => by
  have b := (kem G T c C' ld w r (fun _ => true) h).2
  refine ⟨((Made.comp tl ls le_rfl (fits := fun _ => True) (ok := fun _ _ _ => True)
    ⟨_, _, (kem G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b, fun _ _ => trivial, False.elim⟩
    (made_late G.W.kem _ j i 1)).mono (w' := 2 * (work G w * (work G w + 2)) + 1) (by simp only [max_self]; omega)
    fun _ _ => trivial).solver tl (fun A => ?_) rfl False.elim, fun A N s y => ?_⟩
  · rw [distinguisher, Keygen.upper]; repeat rw [tl.composes]
  · obtain ⟨_, d⟩ := (made_late (ok := fun _ _ _ => True) G.W.kem (G.n ^ 2) j i 1).reads
    have := sends_on tl (kem G T c C' ld w r (fun _ => false) h).1 (steps_mark _ b) s
    repeat rw [tl.composes] at this
    rw [distinguisher, Keygen.upper, tl.composes]
    exact Law.calls_mono (sends_on tl d (late_steps _ _ j i) this y) (by beta_reduce; omega)
theorem wideRow : WideRow T w C' ld r := fun c j i => by
  have b := (kem G T c C' ld w r (fun _ => true) h).2
  refine ((Made.comp tl ls (j := 2) (ok := fun _ _ _ => True) one_le_two (Wide.leads_mat T 2) (Made.comp tl ls one_le_two
    (fits := fun _ => True) ⟨_, _, (kem G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b, fun _ _ => trivial, False.elim⟩
    (made_late G.W.kem _ j i 2))).mono (w' := 4 * (work G w * (work G w + 2)) + 3) (by simp only [max_self]; omega)
    fun _ _ => trivial).solver tl (fun A => ?_) rfl False.elim
  rw [distinguisher, Keygen.upper]; repeat rw [tl.composes]
omit tl ls kem h
/-- The late distinguisher has the same advantage and runs with counted calls. -/
theorem claims : Claims :=
  ⟨fun _ _ _ _ _ _ _ _ _ => cca_late _ _ _ _ _,
    fun _ m _ _ _ _ f _ r => ⟨row tools lasts Keygen.claims.2.2.2.2.1 (fitFlags m f) r,
      wideRow tools lasts Keygen.claims.2.2.2.2.1 (fitFlags m f) r⟩,
    decaps, fun _ _ _ _ _ _ => ⟨inferInstanceAs (Fintype Dig), inferInstanceAs (Nonempty Dig), rfl⟩⟩
end Rime.Estimates.Repair.LateKeys
