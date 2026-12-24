import Gyre.Async.Proof.Keys.Chance
import Gyre.Async.Proof.Keys.Guess
import Gyre.Async.Proof.Keys.Map
import Gyre.Async.Proof.Keys.Reduce
import Gyre.Async.Proof.Keys.Top
import Gyre.Async.Witness.Keys.Reach
open Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I} {a : Foe L} {n : ℕ}
variable {Δ : Shift L}

variable [Fintype L]
theorem mass_split (X Y Z : Ω I → Prop) (h : ∀ ω, X ω → Y ω ∨ Z ω) : mass I X ≤ mass I Y + mass I Z := by
  unfold mass
  rw [← mean_add]
  refine mean_mono _ fun ω _ => ?_
  unfold ind
  by_cases hx : X ω
  · rcases h ω hx with hy | hy <;> simp [hx, hy]
  · simp [hx]
theorem staged (hE : E.Fit) (hp : Base.Plain a) {q b : ℕ} (hq : a.Calls (fun x => !(x matches .old (.act _))) q)
    (hb : a.Calls (· matches .old (.act _)) b) (hS : Enough E I a) (hC : Covers E I a) {test : Test} (ht : Allowed test) (n : ℕ) :
    mass I (fun ω => ∃ f, (realAt E ω a n).prog = .ret f ∧ Passes ω test f (E.p.keysIn E.u (E.c ω) (realAt E ω a n).st)) ≤
      mass I (fun ω => SimWin E ω a test n) + (q / 2 ^ 256 + (91 * (q + b) * E.p.eps : ℕ) / ((Common.q ^ 16 : ℕ) : ENNReal)) := by
  refine (mass_split _ (fun ω => RealWin E ω a test n) _ fun ω ⟨f, h1, h2⟩ =>
    (Classical.em _).imp (fun hn => ⟨f, h1, hn, h2⟩) id).trans ?_
  rw [← add_assoc]
  refine add_le_add ((win_split test).trans (add_le_add ?_
    (le_trans (Finset.sum_le_sum fun j _ => ?_) (guess_sum (I := I) hE hp hq n)))) (luck_le hE hp hC hq hb n)
  · obtain ⟨Φ, hi, hΦ⟩ := exists_map hE hp hS n
    refine mass_le Φ (hi.mono fun _ h => h.2) fun ω h => ?_
    obtain ⟨Δ, hL⟩ := hΦ ω h.2
    exact carry ht hE hL (rel_all hE hp h.2 hL n le_rfl) h.1
  · obtain ⟨Φ, hi, hΦ⟩ := exists_map hE hp hS j
    refine mass_le Φ (hi.mono fun _ h => h.1) fun ω h => ?_
    obtain ⟨Δ, hL⟩ := hΦ ω h.1
    exact hit_guess hS hL (rel_all hE hp h.1 hL j le_rfl) h.2
theorem engine_holds : Engine L := fun p H Ex 𝒜 q b test hp h𝒜 ht => by
  have h0 : ((Common.q ^ 16 : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (by decide))
  have h1 : ((q : ENNReal) / 2 ^ 256) ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
  refine (reduce p H Ex 𝒜 hp h𝒜 ht (q / 2 ^ 256 + (91 * (q + b) * p.eps : ℕ) / ((Common.q ^ 16 : ℕ) : ENNReal))
    (ENNReal.add_ne_top.2 ⟨h1, ENNReal.div_ne_top (ENNReal.natCast_ne_top _) h0⟩)
    fun E I a e hE hp hq hb hS hC => e ▸ staged hE hp hq hb hS hC ht _).mono fun S h => ?_
  rw [ENNReal.toReal_add h1 (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) h0)] at h
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h
  unfold Setup.luck
  rw [← Nat.cast_pow]
  linarith
theorem all_hold : Holds L ∧ Simulates L ∧ Unforgeable L ∧ Counts L ∧ Settles L ∧ Game.Local L ∧
    Reaches :=
  ⟨holds_of fun _ _ _ _ _ hE hp hq hb hC n => luck_le hE hp hC hq hb n, simulates_of engine_holds,
    unforgeable_of engine_holds, counts_holds, settles_holds, local_holds, reaches_holds⟩
end Gyre.Async.Coupling
