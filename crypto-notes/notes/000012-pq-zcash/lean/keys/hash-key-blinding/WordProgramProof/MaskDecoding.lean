import WordProgramProof.RowProofHiding
import WordProgramProof.RandomFunctionCalls
/-! The masks as the prover reads them: every coordinate is one symbol of one mask call, no symbol serves twice. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
open FamilyFormats
attribute [local irreducible] instFintypeQ
abbrev OmS (s : Sh) := (((((((Fin s.NS → Q) × (Fin 54 → Q)) × Q) × (Fin (2 * s.LR) → Q)) × Q) × (Fin (s.w + 1) → Fin (s.t + 1) → Q)) × (Fin s.K0 → Q)) × (Fin (s.K0 + s.r) → Q)
variable (π : Par) (s : Sh) (P : Prog)
def Sh.Z : ℕ := 4 * ((s.NS + 3) / 4 + 1)
def Sh.X : ℕ := s.Z + 8 * (s.K0 + s.r)
/-- symbol j is σ (j + 4), coefficient c of row i is σ (Z + 8 c + i); places that the prover does not read lie from X on -/
def decS (σ : ℕ → Q) : OmS s := (((((((fun j => σ (if P.NW / 2 < j ∧ j + 2 * s.LR + 63 ≤ s.NS then j + 4 else s.X + j), fun i => σ (s.NS - 1 - (1 + 2 * s.LR + i) + 4)), σ (P.NW / 2 + 4)),
  fun i => σ (s.NS - 1 - (1 + i) + 4)), σ (s.NS - 1 + 4)), fun i c => σ (s.Z + 8 * c + i)), fun c => σ (s.Z + 8 * c + (s.w + 1))), fun c => σ (s.Z + 8 * c + (s.w + 2)))
/-- symbol n = lanes 2 n, 2 n + 1 of the stream of lanes 4 to 19 -/
def symL (l : ℕ → W) (n : ℕ) : Q := val (SlotProgramsModel.q2 (l (2 * n)) (l (2 * n + 1)))
def decE (M : ℕ) (g : Fin (M + 1) → Bn π) : (F0 π s P 0).Om (C0 π s 0) := decS s P (symL fun n => g (.ofNat _ (n / 16)) 0 (.ofNat 25 (4 + n % 16)))
variable {π s P}
theorem decS_onto (w : s.w ≤ 5) (z : s.hz P = true) (ω : OmS s) : ∃ σ : ℕ → Q, ∀ τ : ℕ → Q, (∀ n < s.X + s.NS, τ n = σ n) → decS s P τ = ω := by
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩ := ω
  have z := (of_decide_eq_true z).2; have x : s.X = s.Z + 8 * (s.K0 + s.r) := rfl; have y : s.NS + 4 ≤ s.Z := by unfold Sh.Z; omega
  have k : s.K0 = s.t + 1 + s.m := rfl
  refine ⟨fun n => if s.X ≤ n then ex a (n - s.X) else if s.Z ≤ n then (if (n - s.Z) % 8 ≤ s.w then ex (fun i => ex (f i) ((n - s.Z) / 8)) ((n - s.Z) % 8) else if (n - s.Z) % 8 = s.w + 1 then ex g ((n - s.Z) / 8) else ex h ((n - s.Z) / 8)) else
    if n = P.NW / 2 + 4 then c else if n = s.NS + 3 then e else if s.NS + 3 - n ≤ 2 * s.LR then ex d (s.NS + 2 - n) else if s.NS + 3 - n ≤ 2 * s.LR + 61 then ex b (s.NS + 2 - 2 * s.LR - n) else ex a (n - 4), fun τ t => ?_⟩
  simp only [decS, Prod.mk.injEq, funext_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨fun ⟨i, l⟩ => ?_, fun ⟨i, l⟩ => ?_⟩, ?_⟩, fun ⟨i, l⟩ => ?_⟩, ?_⟩, fun ⟨i, l⟩ ⟨j, m⟩ => ?_⟩, fun ⟨i, l⟩ => ?_⟩, fun ⟨i, l⟩ => ?_⟩
  on_goal 1 => split
  all_goals try dsimp only at *
  all_goals rw [t _ (by omega)]; split_ifs <;> first | omega | rfl | exact (congrArg _ (by omega)).trans (ex_lt _ l) | skip
  rw [show (s.Z + 8 * j + i - s.Z) % 8 = i by omega, show (s.Z + 8 * j + i - s.Z) / 8 = j by omega, ex_lt _ l, ex_lt _ m]
theorem symL_add (f g : ℕ → W) : symL (fun n => f n ^^^ g n) = symL f + symL g := funext fun n => by
  have : ∀ a b c d : W, SlotProgramsModel.q2 (a ^^^ b) (c ^^^ d) = SlotProgramsModel.q2 a c + SlotProgramsModel.q2 b d := fun a b c d => (BitVec.xor_append (x₁ := c) (y₁ := a) (x₂ := d) (y₂ := b)).symm
  rw [symL, this]; exact Q.apl_add ..
theorem decS_add (σ τ) : decS s P (σ + τ) = decS s P σ + decS s P τ := rfl
theorem unif_inv {A U : Type} [Fintype A] [Fintype U] [AddGroup U] {φ : A → U} (h : ∀ d, ∃ e : A → A, e.Involutive ∧ ∀ a, φ (e a) = φ a + d) : Unif φ := fun u => by
  rw [← card_univ (α := A), card_eq_sum_card_fiberwise (f := φ) (s := univ) (t := univ) fun _ _ => mem_univ _, sum_congr rfl (g := fun _ => #{a | φ a = u}) fun v _ => ?_]; · simp [mul_comm]
  obtain ⟨e, i, s⟩ := h (-v + u)
  exact card_equiv i.toPerm fun a => by simp only [mem_filter, mem_univ, true_and, Function.Involutive.coe_toPerm, s, ← add_assoc, add_eq_right, add_neg_eq_zero]
attribute [local irreducible] symL decS in
/-- uniform answers give uniform masks -/
theorem decE_unif (w : s.w ≤ 5) (z : s.hz P = true) {M} (m : s.X + s.NS ≤ 8 * (M + 1)) : Unif (decE π s P M) := unif_inv fun d => by
  obtain ⟨σ, h⟩ := decS_onto w z d
  refine ⟨fun g i j l => g i j l ^^^ let y := unval (σ (8 * i + (l - 4) / 2)); if l.1 % 2 = 0 then KeccakPrograms.lo y else KeccakPrograms.hi y, fun g => by simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero], fun g => ?_⟩
  rw [← h (symL fun n => let y := unval (σ (8 * (n / 16 % (M + 1)) + ((4 + n % 16) % 25 - 4) / 2)); if (4 + n % 16) % 25 % 2 = 0 then KeccakPrograms.lo y else KeccakPrograms.hi y) fun n l => ?_]
  · exact (congrArg (decS s P) (symL_add _ _)).trans (decS_add ..)
  simp only [symL, show ∀ n, (4 + n % 16) % 25 = 4 + n % 16 from fun _ => Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left]
  rw [if_pos (by omega), if_neg (by omega), Nat.mod_eq_of_lt (show 2 * n / 16 < M + 1 by omega), Nat.mod_eq_of_lt (show (2 * n + 1) / 16 < M + 1 by omega), show 8 * (2 * n / 16) + 2 * n % 16 / 2 = n by omega,
    show 8 * ((2 * n + 1) / 16) + (2 * n + 1) % 16 / 2 = n by omega]
  exact (congrArg val (BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64))).trans (val_unval _)
#print axioms decE_unif
end TowerProofs.SlotPrograms
