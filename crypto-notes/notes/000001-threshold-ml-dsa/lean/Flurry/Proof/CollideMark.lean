import Flurry.Proof.Plan
import Flurry.Proof.Base.Plan
import Common.Basic
import Common.MLDSA
import Common.Oracle
import Common.Dist
import Common.Tools.Mean
import Common.Prog
import Common.OracleGames.Statement.Collide
/-! # The marks of calls for the game Collide

The game Collide runs here on the oracles of the plain games: the hash of FIPS 204 and Own. A call's mark is
the first 64 bytes of its answer where the log keeps them, and else the point itself, so two distinct points share a mark
only when their answers share 64 bytes. -/
noncomputable section
open Common
namespace Flurry.Clash
open Classical Finset Function
open scoped ENNReal
variable {G : Setting}

/-- The points of the plain games. -/
abbrev Pt (G : Setting) := Bytes ⊕ Own G
/-- The 64 bytes of an answer that the log keeps, if it keeps any. -/
def digOf : (z : Pt G) → Plain G z → Option Dig
  | .inl _, o => some (head o)
  | .inr (.g x), v => mark x v
  | .inr (.pad ..), _ => none
  | .inr (.hidden ..), _ => none
/-- The mark of an answer: those 64 bytes, or the point. -/
def pmark (_ : Unit) (z : Pt G) (v : Plain G z) : Dig ⊕ Pt G := (digOf z v).elim (.inr z) .inl
/-- The point of a logged input. -/
def ptOf : GIn G ⊕ Bytes → Pt G | .inl x => .inr (.g x) | .inr y => .inl y
theorem ptOf_injective : Injective (ptOf (G := G)) := by
  rintro (x | y) (x' | y') h <;> simp_all [ptOf]
theorem take_eq_head (o : Out) : take 64 o = List.ofFn (head o) := by
  refine List.ext_getElem (by rw [take, List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun i h1 h2 => ?_
  simp only [take, head, List.getElem_take, List.getElem_ofFn]; rfl
theorem pmark_inr {u : Unit} {z w : Pt G} {v : Plain G z} (h : pmark u z v = .inr w) : z = w := by
  unfold pmark at h
  cases e : digOf z v <;> rw [e] at h <;> cases h
  rfl
theorem pmark_inl {u : Unit} {z : Pt G} {v : Plain G z} {d : Dig} : pmark u z v = .inl d ↔ digOf z v = some d := by
  unfold pmark
  cases digOf z v <;> simp
/-- The probability that a fresh answer at z has a given digest. -/
theorem mean_dig (z : Pt G) (d : Dig) : mean (plainLaw z) (fun v => ind (digOf z v = some d)) ≤ 1 / 2 ^ 512 := by
  have one : mean (unif Dig) (fun a => ind (some a = some d)) ≤ 1 / 2 ^ 512 := by
    have := mean_unif_set ({d} : Set Dig) 1 (by simp)
    rw [card_Dig, Nat.cast_one] at this
    simpa only [Option.some.injEq, Set.mem_singleton_iff] using this
  have none' : ∀ {β : Type} (p : PMF β), mean p (fun _ => ind ((none : Option Dig) = some d)) ≤ 1 / 2 ^ 512 :=
    fun p => mean_le _ fun _ _ => by simp
  rcases z with y | x | _ | _
  · have := mean_take_set 64 (by norm_num) {List.ofFn d} 1 (by simp)
    simp only [Set.mem_singleton_iff, take_eq_head, List.ofFn_inj, Nat.cast_one] at this
    simp only [digOf, Option.some.injEq]
    exact this
  · cases x with
    | commit st sd =>
      refine le_trans (le_of_eq ?_) one
      exact (mean_unif_prod fun v : Dig × Cover => ind (some v.1 = some d)).trans (by simp only [mean_const])
    | key k => exact one
    | bind b ct c => exact one
    | turn kid => exact none' _
    | spin => exact none' _
    | pair => exact none' _
  · exact none' _
  · exact none' _
theorem spread : Collide.Spread (plainLaw (G := G)) pmark (1 / 2 ^ 512) := by
  intro u z z' y' hz
  rw [PMF.toOuterMeasure_apply, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rcases ht : pmark u z' y' with d | w
  · refine le_trans (le_of_eq (tsum_congr fun y => ?_)) (mean_dig z d)
    by_cases e : digOf z y = some d <;> simp [Set.indicator, ind, e, pmark_inl]
  · have : ∀ y, pmark u z y ≠ .inr w := fun y e => hz ((pmark_inr e).trans (pmark_inr ht).symm)
    simp [Set.indicator, this]
end Flurry.Clash
