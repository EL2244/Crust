import Adaptive.Tables.Proof.WeakGap
import Graupel.Moves.Quantum.Proof.SolveTop
import Graupel.Moves.Quantum.Witness.Shown
import Graupel.Moves.Quantum.Witness.WeakShownSpec
/-! # By weak tests, the term on capsules has content, proved -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Weak.Control
open Classical Finset Function Common Common.Threshold Quantum Adaptive.Tables
open Graupel.Reshare.Moves.Control Graupel.Reshare.Moves.Control.Paths
open Steady.Control hiding Noticed reader
open Adaptive.Tables.Box (hiddenCall exposes wins wadvantage symbols)
open Quantum.Weak (wreport)
variable {K G α : Type} {RG : G → Type} {M : Box K}

/-! ## A classical player of the box that makes one call with a string -/
section
variable {G' Z : Type} {R' : G' → Type} {pt : M.State → (Fin M.ν → M.Place) → M.X → Z} {dc up} {T : Regs} {c : K} {ok : M.X → Prop}
  {s : M.State} {e : M.E} {ψ : T.Basis → ℂ} {p : Prog (M.Call G) (Box.Call.Reply M RG) α} {w : ℝ}
theorem report_found (free : ¬ s.Tangled) (holds : ∀ y, ok y → s.Holds (G := G) e (.hash (fun _ => .str c) y))
    (h : Walk (spying RG c ok) p false fun y => y.2 = true) :
    Leaves (wins e) ((wreport (Box.host (R' := R') pt dc up) true hiddenCall (exposes e) w (after (S := T) p .ret) s).shadow ψ) := by
  induction p with
  | ret a => cases h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rw [after_ask, wreport]
    rcases h.1 with ⟨y, rfl⟩ | ⟨y, rfl, o⟩
    · rw [if_neg fun z => z.2.elim fun _ => id, if_neg (by simp [exposes]), shadow_after]
      exact (host_other y).bind fun r e => e ▸ ih r.1 (h.2 r.1 false rfl)
    · rw [if_pos ⟨free, e, holds y o⟩]; exact .inr ⟨_, rfl, holds y o⟩
theorem report_missed (apart : ¬ ∃ e' ≠ e, s.key e' = s.key e) (misses : ∀ y, ok y → ¬ s.Holds (G := G) e (.hash (fun _ => .str c) y)) {b P}
    (h : Walk (spying RG c ok) p b P) :
    Leaves (¬ wins e ·) ((wreport (Box.host (R' := R') pt dc up) true hiddenCall (exposes e) w (after (S := T) p .ret) s).shadow ψ) := by
  induction p generalizing b with
  | ret a => exact id
  | draw q k ih => exact fun a => ih a (h a)
  | ask x k ih =>
    rw [after_ask, wreport]
    rcases h.1 with ⟨y, rfl⟩ | ⟨y, rfl, o⟩
    · rw [if_neg fun z => z.2.elim fun _ => id, if_neg (by simp [exposes]), shadow_after]
      exact (host_other y).bind fun r e => e ▸ ih r.1 (h.2 r.1 b rfl)
    · split
      · exact fun z => z.elim apart fun ⟨_, i, u⟩ => misses y o (i ▸ u)
      rw [if_neg (by simp [exposes]), shadow_after]
      refine Leaves.bind (P := (·.2 = s)) ?_ fun r e => e ▸ ih r.1 (h.2 r.1 true rfl)
      unfold Box.host
      dsimp only
      split_ifs
      exacts [fun _ => rfl, rfl]
end
variable [Fintype K] [Nonempty K] (ν : (z : G) → PMF (RG z))
theorem advantage_ge {A : M.Player RG α} {p : M.Public → Prog (M.Call G) (Box.Call.Reply M RG) α} (tree : ∀ pub, A.tree pub = after (p pub) .ret)
    {c : M.Public → K} {ok : M.Public → M.X → Prop} (walk : ∀ pub, Walk (spying RG (c pub) (ok pub)) (p pub) false fun y => y.2 = true)
    (e : M.E) {n : ℕ} (sure : Prop) [Decidable sure] (bad : M.CT → M.Coins → Set K) (few : ∀ c z, (bad c z).encard ≤ n)
    (real : sure → ∀ ek u z, let s := Box.plant e (ek, M.enc ek u) z; ((¬ ∃ e' ≠ e, s.key e' = s.key e) → ¬ s.Tangled) ∧
      ∀ y, ok s.pub y → s.Holds (G := G) e (.hash (fun _ => .str (c s.pub)) y))
    (ideal : ∀ ek x u z, u ∉ bad x z → let s := Box.plant e (ek, x, u) z; (¬ ∃ e' ≠ e, s.key e' = s.key e) ∧
      ∀ y, ok s.pub y → ¬ s.Holds (G := G) e (.hash (fun _ => .str (c s.pub)) y)) (pt w) :
    (if sure then 1 else 0) - n / Fintype.card K ≤ wadvantage pt (.random ν) A e true w := by
  refine cca_ge ν sure (fun h ek u => Leaves.map _ (Leaves.map _ (Key.leaves_served (P := wins e) _ (fun z => ?_) _))) bad few
    fun ek x u => ⟨_, rfl, fun z m => Leaves.map _ (Leaves.map _ (Key.leaves_served (P := (¬ wins e ·)) _ ?_ _))⟩
  · dsimp only
    split_ifs with a b
    · exact .inl a
    · rw [tree]; exact report_found ((real h ek u z).1 a) (real h ek u z).2 (walk _)
    · exact ((real h ek u z).1 a (.inr b)).elim
  · dsimp only
    rw [if_neg (ideal ek x u z m).1]
    split_ifs
    · rw [tree]; exact report_missed (ideal ek x u z m).1 (ideal ek x u z m).2 (walk _)
    · exact id
theorem sum_ge {σ : Seeded showing} {A : (toyBox σ).Player RG α} (h : ∀ pub, ∃ p, A.tree pub = after p .ret ∧ Walk (spying RG (pub.2 (slotOf 0))
      fun y : Twin showing => sentIn y.input = some (pub.2 (slotOf 0))) p false fun y => y.2 = true) (pt w) :
    1 - 6 / 2 ^ 256 ≤ ∑ e, wadvantage pt (.random ν) A e true w := by
  choose p tree walk using h
  have one (e) : (if e = slotOf 0 then 1 else 0) - (3 : ℕ) / Fintype.card Key ≤ wadvantage pt (.random ν) A e true w := by
    refine advantage_ge (n := 3) ν tree walk e _ (fun x z => {x, z.2 (slotOf 0), z.2 (slotOf 1)}) (fun _ _ => (Set.encard_insert_le ..).trans
      ((add_le_add_left ((Set.encard_insert_le ..).trans_eq (by rw [Set.encard_singleton])) 1).trans_eq (by norm_num))) ?_ ?_ pt w
    · rintro rfl ek u z s
      refine ⟨fun a t => ?_, fun y o => ⟨id, 0, rfl, o⟩⟩
      have two (x y) (e : s.key x = s.key y) : x = y := by
        refine by_contra fun n => a ?_
        obtain ⟨x, rfl⟩ := slots_onto x; obtain ⟨y, rfl⟩ := slots_onto y
        fin_cases x <;> fin_cases y
        exacts [(n rfl).elim, ⟨_, Ne.symm n, e.symm⟩, ⟨_, n, e⟩, (n rfl).elim]
      exact t.elim (fun ⟨_, _, n, e⟩ => n (two _ _ e)) (· two)
    · intro ek x u z m s
      have key : s.key e = u := plant_key ..
      refine ⟨fun ⟨e', n, a⟩ => m ?_, fun y o ⟨_, j, a, b⟩ => m (.inl ?_)⟩
      · obtain ⟨c, rfl⟩ := slots_onto e'
        have : u = z.2 (slotOf c) := (key.symm.trans a.symm).trans (plant_other n ..).choose_spec
        fin_cases c
        exacts [.inr (.inl this), .inr (.inr this)]
      · exact key.symm.trans ((Box.Place.str.inj a).symm.trans ((Option.some.inj (o.symm.trans b)).trans (plant_pub (M := toyBox σ) ..)))
  have few : (Fintype.card (Slot singles fun _ => 1) : ℝ) ≤ 2 := by exact_mod_cast Fintype.card_le_of_surjective _ slots_onto
  have card : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  refine le_trans ?_ (sum_le_sum fun e _ => one e)
  rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _), sum_const, card_univ, nsmul_eq_mul, card]
  have := mul_le_mul_of_nonneg_right few (show (0 : ℝ) ≤ (3 : ℕ) / 2 ^ 256 by positivity)
  push_cast at this ⊢; linarith

/-! ## The reader -/
variable {E : Evaluator} {S : Source} {F : Prims E singles showing.CT}
attribute [local irreducible] rings Paths.Walk Steady.Control.reader shells Prog.serve in
theorem slots_shown {σ : Seeded showing} (hash : F.hash = kinds) {c} {d : Change} (none' : d.handle = none) (f back) :
    1 - 6 / 2 ^ 256 ≤ ∑ e, wadvantage symbols (.random (laws Spot.law Oracles.dist))
      (probe F σ (fun _ => 1) back (classical (kem := showing) F (Steady.Control.reader (S := S) F c d f))) e true 1 := by
  refine sum_ge _ (fun pub => ⟨_, (congrArg _ (funext fun _ => (serve_after' ..).trans (Quantum.after_bind ..).symm)).trans (Quantum.after_bind ..).symm, ?_⟩) _ _
  exact walk_reader hash none' f ⟨fun _ _ => rfl, fun _ _ => rfl⟩
set_option exponentiation.threshold 300 in
attribute [local irreducible] classical probe in
theorem noticed : Noticed := fun E F S σ c d f hash none' => by
  have all (back) := slots_shown (S := S) (σ := σ) (c := c) hash none' f back
  refine ⟨(Steady.Control.noticed E F S σ c d f hash none').1, by simp [strings, singles], fun back => (all back).trans_eq
    (sum_congr rfl fun e _ => Solve.cca_seeded σ _ _ _), fun s J a a' s0 priced => ?_⟩
  have big : 1 - 6 / 2 ^ 256 ≤ a := (all false).trans (priced false).2.1
  refine ⟨big, fun D table rel ε δ γ e0 d0 g0 => ?_⟩
  have low : 1 ≤ under (L := singles) (fun _ => 1) 2 a a' δ γ 0 0 1 3 := by
    have s : 0 ≤ slots (L := singles) (fun _ => 1) := sum_nonneg fun _ _ => by positivity
    have m : 0 ≤ ∑ i, meets singles 2 i := by simp only [Fin.sum_univ_four, meets, Matrix.cons_val]; positivity
    have k : 0 ≤ equal (L := singles) fun _ => 1 := by
      refine div_nonneg ?_ (by positivity)
      unfold slots
      rw [← Nat.cast_sum]
      generalize (∑ _s ∈ _, 1 : ℕ) = n
      cases n <;> push_cast <;> nlinarith
    unfold under
    dsimp only
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)) (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) zero_le_two)
    norm_num at big ⊢
    linarith
  unfold limit bound
  dsimp only
  generalize under _ _ _ _ _ _ _ _ _ _ = u at low ⊢
  refine le_add_of_nonneg_of_le ENNReal.toReal_nonneg (one_le_pow₀ (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (Real.one_le_sqrt.2 ?_) (Real.sqrt_nonneg _)) (by unfold Adaptive.calls; positivity)) ?_))
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) low) (by positivity)
  · exact add_nonneg (sum_nonneg fun _ _ => by positivity) (mul_nonneg zero_le_two (reach_nonneg s0 ..))
end Graupel.Reshare.Moves.Steady.Weak.Control
