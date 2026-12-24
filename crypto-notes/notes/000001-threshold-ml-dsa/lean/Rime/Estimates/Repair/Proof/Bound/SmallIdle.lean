import Rime.Estimates.Proof.Bound.SmallIdle
import Rime.Estimates.Repair.Proof.Bound.Fit
import Rime.Estimates.Repair.Proof.Bound.SmallIdleKey
import Rime.Witness.Live.KeyZero
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
namespace Idle
open Rime.Estimates.Bound Rime.Estimates.Bound.Idle
section
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W))
theorem shown_only {B : Shown.Player ρ W} {P} (b : ∀ i, Only None P (B i)) (i) : Only None Any ((Shown.toShown C').run B i) :=
  run_quiet (Shown.toShown C') Any i trivial b fun _ _ _ _ => trivial
export Rime.Estimates.Bound.Idle (sums_only ideal_only)
theorem box_zero {B : Shown.Player ρ W} {P} (b : ∀ i, Only None P (B i)) (weak : Bool) : HardBox (Rest.Core.Many.frame ρ W 512) weak
    ((Rest.Core.Many.toIdeal C').run ((Rest.Share.toSums C').run ((Shown.toShown C').run B))) 0 :=
  hardBox (Rest.Core.Many.frame ρ W 512) weak (ideal_only C' (sums_only C' (shown_only C' b)))
end
theorem hardFlags {p : Route} (q : Quiet p) {ρ : Row} {W : World ρ.n}
    (hK : ∀ x m, W.kem.dec (W.kem.gen x).2 (W.kem.enc (W.kem.gen x).1 m).1 = (W.kem.enc (W.kem.gen x).1 m).2)
    (C' : PieceSet (Masked.setting ρ W)) (ld f c) : HardFlags p C' ld c (fun _ => .ret f) 0 0 :=
  And.intro (hardKey (T := Masked.signer ρ W) C' ld f q hK c) fun r _ => box_zero C' (dealt_only (T := Masked.signer ρ W) C' ld r f q) _
export Rime.Estimates.Bound.Idle (world)
def junk (G : Setting) (s : G.W.identity.Sig) : Forgery G := ⟨⟨0, ⟨0, 0, fun _ => [], fun _ => 0⟩, fun _ => (([], 0), s)⟩, [], [], [], []⟩
theorem unit_mass : Quantum.mass (S := { X := Unit, V := Unit, W := Unit, K := 1 }) (fun _ => 1) = 1 := by
  simp only [Quantum.mass, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast (by decide)
def still {G : Setting} {T : Signer G} (f : Forgery G) : Foe T := ⟨{ X := Unit, V := Unit, W := Unit, K := 1 }, fun _ => 1, fun _ => .ret f⟩
theorem keeps {G : Setting} {T : Signer G} (f : Forgery G) : Keeps (still (T := T) f) (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) :=
  ⟨by norm_num [Within], ⟨unit_mass, fun _ => trivial⟩, fun _ => trivial⟩
end Idle
open Rime.Estimates.Repair.Bound.Idle Rime.Estimates.Bound.Idle in
theorem idle {p : Route} (q : Quiet p) : Idle p := fun ρ hl => by
  obtain ⟨t, n, -⟩ := row_sizes ρ hl
  obtain ⟨C, -, c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n))) (n := ρ.t - 1) (by simp; omega)
  obtain ⟨h, -, hh⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by simp; omega)
  obtain ⟨ld, e⟩ := Rime.Live.lead_some (G := Masked.setting ρ (world ρ.n C h)) t n.le ⟨C, c⟩
  exact ⟨world ρ.n C h, ⟨C, c⟩, ld, still (junk _ (0, [], [])), c, ⟨hh, subset_rfl, e, by show 2 ^ 24 ≤ _; norm_num,
    fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, Idle.keeps _, hardFlags q (fun _ _ => rfl) _ _ _⟩
end Rime.Estimates.Repair.Bound
