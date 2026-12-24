import Seed.Proof.DealingGame
import Seed.Statement.Keys
/-! # One dealing: the specification's parameters, the bound's size, and two controls -/
noncomputable section
namespace Seed.Witness.DealingGame
open Finset Polynomial Common Seed.Dealing Seed.DealingGame

/-- Party 25 deals at degree 8 to the parties 1 to 24, of whom 1 to 8 are streamed, with 36 rows in the check. -/
def text (U : ℕ) : Plan Keys.Zp where
  members := (Icc 1 24).image Nat.cast
  streamed := (Icc 1 8).image Nat.cast
  U := U
  k := 36
  d := 8
  limit := 8
  zero := false
  shown := false
theorem text_ok (U : ℕ) : (text U).Ok := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [text] <;> decide +kernel

/-- With 36 rows over F_3329 and at most 128 members, each call adds at most 2^-293 to the chance of a loose post. -/
theorem bound_figure {N : ℕ} (hN : N ≤ 128) (d : ℕ) : (N.choose (d + 2) : ℝ) / 3329 ^ 36 ≤ 1 / 2 ^ 293 := by
  have h1 : N.choose (d + 2) ≤ 2 ^ 128 := (Nat.choose_le_two_pow N _).trans (Nat.pow_le_pow_right two_pos hN)
  have h2 : 2 ^ 128 * 2 ^ 293 ≤ 3329 ^ 36 := by decide +kernel
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (Nat.mul_le_mul_right _ h1).trans h2

open Classical
theorem prob_const {Ω Q α : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω] (rep : Tree.Rep Ω Q R) (𝒜 : Prog Q R α)
    (E : α → Ω → List Q → Prop) (c : ENNReal)
    (h : ∀ ω, Tree.val (rep ω) (fun a xs => if E a ω xs then 1 else 0) 𝒜 [] = c) : Tree.prob rep 𝒜 E = c := by
  have hΩ : (Fintype.card Ω : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Tree.prob, h, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_assoc, ENNReal.div_self hΩ (ENNReal.natCast_ne_top _), mul_one]

variable {F K : Type} [Field F] [Fintype F] [Fintype K] [Nonempty K]

/-- A dealer that gives the member 1 the value 1 and all others 0, at degree 0. -/
def cheat (κ : K) : Prog (Corrupt.Call F K 1 0) Corrupt.Call.Reply Unit :=
  .ask (.stream 0 κ) fun s0 => .ask (.stream 1 κ) fun s1 =>
    .ask (.post (fun j => (κ, if j = 1 then (1, 0) - s1 else -s0)) Fin.elim0 {0, 1}) fun _ => .ret ()
omit [Nonempty K] in
/-- With no row in the check, a post is loose on every draw. -/
theorem needs_rows (κ : K) : chance (fun (ω : Corrupt.Draws F K 1 0) x xs => (Corrupt.reply ω x, x :: xs)) [] (cheat κ)
    (fun _ ω xs => ∃ h Z A, Corrupt.Call.post h Z A ∈ xs ∧ Corrupt.Loose ω {0, 1} 0 h Z A) = 1 := by
  have e := Tree.chance_eq (Ω := Corrupt.Draws F K 1 0) (fun x xs => x :: xs) [] (fun ω _ x => Corrupt.reply ω x)
    (cheat κ) fun _ ω xs => ∃ h Z A, Corrupt.Call.post h Z A ∈ xs ∧ Corrupt.Loose ω {0, 1} 0 h Z A
  rw [e, prob_const _ _ _ 1 fun ω => ?_]
  · rfl
  · simp only [cheat, Tree.val]
    refine if_pos ⟨_, _, _, List.mem_cons_self, subset_rfl, nofun, fun _ _ => nofun, 0, ?_⟩
    rintro ⟨P, hP, h⟩
    have h0 := h 0 (by simp)
    have h1 := h 1 (by simp)
    rw [Polynomial.eq_C_of_natDegree_le_zero hP, Polynomial.eval_C] at h0 h1
    simp [Corrupt.point, Corrupt.reply] at h0 h1
    exact zero_ne_one (h0.symm.trans h1)

/-- One member, degree 0, and one corruption, which is one more than the degree. -/
def toy (F : Type) [Field F] : Plan F := ⟨{1}, ∅, 1, 1, 0, 1, false, false⟩
/-- It corrupts the member, computes its point and tests the value. -/
def peek : Prog ((toy F).Call K) Plan.Call.Reply Bool :=
  .ask (.corrupt 1) fun κ => .ask .posts fun y => .ask (.stream 1 (κ.getD (choice ‹_›))) fun s =>
    .ret (decide ((s + y.1 1).1 = 0))
theorem play_peek (x : Fin (toy F).U → F) : Plan.play x true (peek (K := K)) = if x = 0 then 1 else 0 := by
  have hp : (toy F).Ok := ⟨by simp [toy], empty_subset _, rfl⟩
  rw [Plan.play_eq, prob_const _ _ _ (if x = 0 then 1 else 0) fun ω => ?_]
  · split_ifs <;> simp
  · obtain ⟨hv, -, hm⟩ := Plan.honestPasses hp x ω
    obtain ⟨h1, h2, -⟩ := hm 1 (mem_singleton_self _)
    have hx : ((Plan.real x ω).point 1).1 = x := funext fun i => by
      rw [h2 i, ← (hv i).2, Polynomial.eq_C_of_natDegree_le_zero (hv i).1, Polynomial.eval_C, Polynomial.eval_C]
    have hk : Plan.rep x true ω [] (.corrupt 1) = some (ω.key 1) := by
      simp [Plan.rep, Plan.reply, Tree.after, Plan.step, toy]
    have hs : ∀ xs κ, Plan.rep x true ω xs (.stream 1 κ) = ω.stream 1 κ := fun xs κ => by simp [Plan.rep, Plan.reply]
    have hg : Option.getD (Plan.rep x true ω [] (.corrupt 1)) (choice ‹_›) = ω.key 1 := by rw [hk]; rfl
    have hy : ∀ xs, (Plan.rep x true ω xs .posts).1 = (Plan.real x ω).part := fun xs => rfl
    simp only [peek, Tree.val, hs, hg, hy, h1, hx, decide_eq_true_eq]
/-- Hiding fails if d + 1 members may be corrupted: one call tells two vectors apart for certain. -/
theorem needs_limit : (peek (F := F) (K := K)).Calls (· matches .stream ..) 1 ∧
    |Plan.play (p := toy F) 0 true (peek (K := K)) - Plan.play (p := toy F) 1 true (peek (K := K))| = 1 := by
  refine ⟨⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ?_⟩
  have : (1 : Fin (toy F).U → F) ≠ 0 := fun e => one_ne_zero (congrFun e ⟨0, Nat.one_pos⟩)
  rw [play_peek, play_peek, if_pos rfl, if_neg this]
  simp
end Seed.Witness.DealingGame
