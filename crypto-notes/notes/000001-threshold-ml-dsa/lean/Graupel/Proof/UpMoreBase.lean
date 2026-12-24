import Graupel.LockHides.Proof.Each
import Graupel.Proof.UpSumBase
noncomputable section
namespace Graupel.Proof.Up.Sums
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel (Key)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Engine Top Caps Name Yields raised)
open Graupel (Streams)
open scoped ENNReal
variable {Q σ β Y : Type} {R : Q → Type} {E : Engine} {S : Setup E}

theorem val_draws (H : (x : Q) → σ → PMF (R x × σ)) (s : σ) : ∀ (n : ℕ) (p : Fin n → PMF β) (fin : (Fin n → β) → σ → ℝ≥0∞),
    Hop.val H fin (each n fun i => sample (p i)) s = avg (each n p) (fin · s)
  | 0, _, fin => (val_pure ..).trans (avg_pure _ (fin · s)).symm
  | n + 1, p, fin => by
    simp only [Lock.each_cons, Hyb.avg_bind', Hyb.avg_map]
    simp only [each, val_bind, val_sample, val_pure, val_draws H s n]

theorem sum_update {ι : Type} [Fintype ι] [DecidableEq ι] (w : β → ℕ) (f : ι → β) (a : ι) (v : β) :
    ∑ i, w (update f a v i) + w (f a) = ∑ i, w (f i) + w v := by
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ (fun i => w (f i)) (mem_univ a), update_self,
    sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]]
  omega
def owes : SmudgeStep → Stage Y → ℕ
  | .value, .picked _ | .lock, .picked _ | .response, .picked _ | .lock, .told _ | .response, .told _ => 1
  | _, _ => 0
def more (c : SmudgeStep → ℕ) (k : SmudgeStep) : SmudgeStep → ℕ := update c k (c k + 1)

variable (g : (z : Sign.Top) → z.Ans E)
def shut (S : Setup E) (h : Kept (Vec 5 Fq)) (sd : Fin #(h.x.set \ S.bad) → Key) (f : Fin (lockPlaces #h.x.set) → ℤ) (z : Vec 5 ℤ) : Closed :=
  (fun π => spread (f ·) π + ∑ i, encodeString h.x.set (S.hon h.x.set i) (sd i) π,
    raised h.y + fine z + ∑ i, maskOf g h.x.τ (S.hon h.x.set i) (sd i))
end Graupel.Proof.Up.Sums
