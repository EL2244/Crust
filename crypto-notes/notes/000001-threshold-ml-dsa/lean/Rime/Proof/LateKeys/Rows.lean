import Rime.Proof.Bound.RowSide
import Rime.Proof.LateKeys.Base
open Common.Hop
noncomputable section
namespace Rime.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool.Hyb
theorem made_pairLate (K : Kem) {ι : Type} [Fintype ι] (c n : ℕ) (i : ι) (j : ℕ) : Shaped (toPairLate K c n i) (fun _ => false)
    (fun _ => false) (fun _ => ()) (fun _ => True) (fun _ => 1) 1 j False := by
  refine ⟨fun _ => fun | .key _ => .ret (K.gen 0).1 | .enc _ => .ret none | .dec .. => .ret none, fun _ => True, ⟨nofun, nofun⟩,
    ⟨fun _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
  obtain ⟨y, l, u, b⟩ := s
  cases x <;> simp only [toPairLate] <;> split_ifs <;> first | trivial | exact fun _ _ => trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | exact ⟨le_rfl, fun _ _ _ => trivial⟩
theorem pairLate_steps (K : Kem) {ι : Type} [Fintype ι] (c n : ℕ) (i : ι) :
    (toPairLate K c n i).Steps (fun _ => false) (onBelow (!(fun _ => false) ·)) (fun _ => True) 1 := by
  refine ⟨fun _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩
  obtain ⟨y, l, u, b⟩ := s
  cases x <;> simp only [toPairLate] <;> split_ifs <;> first | trivial | exact fun _ _ => trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | exact ⟨le_rfl, fun _ _ _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ _ _ => trivial⟩
variable {G : Setting} {T : Signer G}
def RowKemLate (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let U := upper C' ld T r; let n := work G w * (work G w + 2)
  ∀ c j i, Solver ((U.comp (toKem T c C' ld)).comp (toPairLate G.W.kem (G.n ^ 2) j i)) Call.isOra (fun _ => false)
    (fun A => (toPairLate G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run A))) (fun _ => ((), ())) (fun _ => True) 1
    (2 * n + 1) False
def AsksKemLate (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let U := upper C' ld T r; let n (N : ℕ) := work G w * (work G w + 2) * (N + 2) + 2
  ∀ c j i, Asks (fun A => (toPairLate G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run A))) Call.isOra n
theorem rowKemLate (tl : Tools) (ls : Lasts) (kem : KemShape) {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) :
    RowKemLate T w C' ld r := fun c j i => by
  have b := (kem G T c C' ld w r (fun _ => true) h).2
  refine ((Shaped.comp' tl ls le_rfl (fits := fun _ => True) ⟨_, _, (kem G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b,
    fun _ _ => trivial, False.elim⟩ (made_pairLate G.W.kem _ j i 1)).mono (by simp only [max_self]; omega)
    fun _ _ => trivial).solver' tl ls (fun A => ?_) rfl False.elim False.elim
  rw [tl.composes, tl.composes]
theorem asksKemLate (tl : Tools) (kem : KemShape) {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) : AsksKemLate T w C' ld r :=
    fun c j i A N s y => by
  obtain ⟨_, b⟩ := (made_pairLate G.W.kem (G.n ^ 2) j i 1).reads
  have := sends_on tl (kem G T c C' ld w r (fun _ => false) h).1 (steps_mark _ (kem G T c C' ld w r (fun _ => true) h).2) s
  rw [tl.composes] at this
  exact Law.calls_mono (sends_on tl b (pairLate_steps _ _ j i) this y) (by beta_reduce; omega)
theorem flat_pairLate (K : Kem) {ι : Type} [Fintype ι] (c j : ℕ) (i : ι) : Flat (toPairLate K c j i).ν :=
  fun _ => even fun _ => rfl
end Rime.Bound
