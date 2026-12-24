import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Proof.Packed.ShapeCoins
import MoulinMajority.Proof.Packed.ShapeCount
open Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
variable {S α β : Type}

def PlainPaired : Program S β → Prop
  | .step c k => (∀ x ∈ c, x.mask = some false → x.pairs ≠ []) ∧ ∀ r, PlainPaired (k r)
  | _ => True

theorem pp_bind {p : Program S α} {f : α → Program S β} (hp : PlainPaired p) (hf : ∀ a, PlainPaired (f a)) :
    PlainPaired (p.bind f) := by
  induction p with
  | done a => exact hf a
  | fail => trivial
  | step c k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem pp_bind' {p : Program S α} {f : α → Program S β} (hp : PlainPaired p) (hf : ∀ a, PlainPaired (f a)) :
    PlainPaired (p >>= f) := pp_bind hp hf
theorem pp_pure (b : β) : PlainPaired (pure b : Program S β) := trivial
theorem pp_map {p : Program S α} (f : α → β) (hp : PlainPaired p) : PlainPaired (f <$> p) :=
  pp_bind hp fun _ => trivial
theorem pp_par {p : Program S α} {q : Program S β} (hp : PlainPaired p) (hq : PlainPaired q) : PlainPaired (p.par q) := by
  induction p generalizing q with
  | done a => exact pp_map _ hq
  | fail => cases q <;> trivial
  | step c k ih =>
    cases q with
    | done b => exact pp_map _ hp
    | fail => trivial
    | step c' k' =>
      refine ⟨fun x hx hm => ?_, fun r => ih _ (hp.2 _) (hq.2 _)⟩
      rcases List.mem_append.1 hx with h | h
      · exact hp.1 x h hm
      · exact hq.1 x h hm
theorem pp_all [Zero α] (n : ℕ) (p : ℕ → Program S α) (h : ∀ i, PlainPaired (p i)) : PlainPaired (all n p) := by
  unfold all
  refine pp_map _ ?_
  induction (List.range n) with
  | nil => trivial
  | cons a l ih => exact pp_map _ (pp_par (h a) ih)
theorem pp_need (p : Prop) : PlainPaired (need p : Program S Unit) := by
  unfold need; split <;> trivial

variable [AddCommGroup S] [Module Fp S] [One S]
omit [Module Fp S] [One S] in
theorem pp_claims (mask : Option Bool) (n : ℕ) (p : Pairs S) (v : ℕ → S) (h : mask = some false → p ≠ []) :
    PlainPaired (openRelations mask n p v) := by
  refine ⟨fun x hx hm => ?_, fun _ => trivial⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  simpa using h hm
omit [Module Fp S] [One S] in
theorem pp_tell (n : ℕ) (p : Pairs S) (v : ℕ → S) : PlainPaired (reveal n p v) :=
  pp_map _ (pp_claims _ _ _ _ fun h => by cases h)
omit [Module Fp S] [One S] in
theorem pp_masked_kept (n : ℕ) (p : Pairs S) (v : ℕ → S) : PlainPaired (maskedOpen true n p v) :=
  pp_map _ (pp_claims _ _ _ _ fun h => by cases h)
omit [Module Fp S] [One S] in
theorem pp_times (n : ℕ) (x y : ℕ → S) : PlainPaired (mulShared n x y) :=
  pp_map _ (pp_claims _ _ _ _ fun _ => by simp)
theorem pp_round : ∀ l : List (S × S), PlainPaired (mergeRound l)
  | _ :: _ :: l => pp_map _ (pp_par (pp_times _ _ _) (pp_round l))
  | [] => trivial
  | [_] => trivial
theorem pp_rounds : ∀ (n : ℕ) (l : List (S × S)), PlainPaired (mergeRounds n l)
  | 0, _ => trivial
  | n + 1, l => pp_bind' (pp_round l) fun l' => pp_rounds n l'
theorem pp_less (x : MoulinMajority.Num S) (k : ℕ) : PlainPaired (x.less k) := pp_map _ (pp_rounds 5 _)
theorem pp_good (n : ℕ) (lt : ℕ → S) : PlainPaired (revealBits n lt) :=
  pp_bind' (pp_tell _ _ _) fun _ => pp_bind' (pp_need _) fun _ => trivial
theorem pp_paired (g : ℕ) (b : ℕ → S) : PlainPaired (MoulinMajority.paired g b) := pp_times _ _ _
theorem pp_join (stage : List (ℕ × ℕ)) (m : ℕ → S) : PlainPaired (monomials stage m) :=
  pp_bind' (pp_times _ _ _) fun _ => trivial
theorem pp_hot (x : MoulinMajority.Num S) : PlainPaired x.oneHot :=
  pp_bind' (pp_bind' (pp_join _ _) fun _ => pp_join _ _) fun _ => trivial
theorem pp_ite {c : Prop} [Decidable c] {x y : Program S β} (hx : PlainPaired x) (hy : PlainPaired y) :
    PlainPaired (if c then x else y) := by
  split <;> assumption
attribute [local irreducible] PlainPaired in
theorem pp_coins (K : ℕ) (b : ℕ → ℕ → S) : PlainPaired (noiseAndMasks K b) := by
  unfold noiseAndMasks
  refine pp_bind' (pp_all _ _ fun _ => pp_paired _ _) fun p => ?_
  dsimp only
  refine pp_bind' (pp_par (pp_all _ _ fun _ => ?_) (pp_all _ _ fun _ => pp_hot _)) fun z => ?_
  · exact pp_ite (pp_less _ _) (pp_less _ _)
  · obtain ⟨lt, hot⟩ := z
    dsimp only
    refine pp_bind' (pp_par (pp_good _ _) (pp_all _ _ fun _ => pp_masked_kept _ _ _)) fun z => ?_
    obtain ⟨y, tied⟩ := z
    exact pp_pure _

variable {G : Setup} {t : MoulinMajority.Task G}
theorem pp_program (t : MoulinMajority.Task G) : PlainPaired (program t) := by
  refine ⟨fun x hx _ => ?_, fun _ => pp_coins _ _⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  dsimp only
  split_ifs <;> simp [signs]
theorem pp_prog (t : MoulinMajority.Task G) : ∀ n, PlainPaired (prog t n)
  | 0 => pp_program t
  | n + 1 => by
    have h := pp_prog t n
    simp only [prog]
    generalize prog t n = q at h ⊢
    cases q with
    | step cl k => exact h.2 _
    | done b => exact h
    | fail => exact h

theorem claimsAt_pairs' (ht : Ok t) : (∀ n ∈ Finset.Icc 4 10, ∀ x ∈ claimsAt t n, x.pairs ≠ []) ∧
    ∀ x ∈ claimsAt t 11, x.pairs = [] := by
  constructor
  · intro n hn x hx
    have hm := (kinds_of ht.facts coins_prof).1 n hn x hx
    have h := pp_prog t (n - 4)
    unfold claimsAt at hx
    generalize prog t (n - 4) = q at h hx
    cases q with
    | step cl k => exact h.1 x hx hm
    | done b => simp at hx
    | fail => simp at hx
  · intro x hx
    have h := claims_pairs ht.facts coins_prof (n := 11) (by simp)
    simp only [if_neg (show (11 : ℕ) ≠ 4 by omega), if_true, productsOf] at h
    have := List.sum_eq_zero_iff.1 h x.pairs.length (List.mem_map_of_mem hx)
    exact List.length_eq_zero_iff.1 this
end Refine.MoulinMajorityFull.Packed
