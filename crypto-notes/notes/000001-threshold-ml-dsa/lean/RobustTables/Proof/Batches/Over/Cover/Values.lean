import RobustTables.Proof.Batches.Over.Basic
import SeedEngine.Proof.Sharing

/-! # The run for the product: values from the points of the preparers that are ready -/
noncomputable section
namespace RobustTables.Batch.Over.Cover
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open Common.Negacyclic
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {ε : ℝ}

theorem cross_congr {n m : ℕ} {x x' : Vec m ℤ} (s : Vec m ℤ) (h : ∀ i, (x i : ZMod n) = x' i) (c) : (cross x s c : ZMod n) = cross x' s c := by
  simp only [cross, Finset.sum_apply, Int.cast_sum]
  refine sum_congr rfl fun l _ => ?_
  have e (y : Vec m ℤ) := map_mul' (Int.castRingHom (ZMod n)) (elt y l) (conj (elt s l)) c
  refine (e x).trans (.trans ?_ (e x').symm)
  exact congrArg (mul · _ c) (funext fun i => h _)
/-- The product reads the first part modulo 2 ^ 17 and the second part modulo 2 ^ 16. -/
theorem product_congr {x x' : Pair} (s : Pair) (h : ∀ i, (x.1 i : Short) = x'.1 i) (h' : ∀ i, (x.2 i : Narrow) = x'.2 i) (c) :
    (product x s c : Short) = product x' s c := by
  have a := cross_congr s.1 h c
  have b : ((2 * cross x.2 s.2 c : ℤ) : Short) = (2 * cross x'.2 s.2 c : ℤ) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (((ZMod.intCast_eq_intCast_iff _ _ _).1 (cross_congr s.2 h' c)).mul_left' (c := 2))
  simp only [product, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply, Int.cast_add, a, b]
/-- More than f points give the value. -/
theorem interpolate_fill {K : Type} [CommRing K] {π : Points p.Party K} {a : K} (ha : π.Slot a) {R : Finset p.Party} (hR : p.f < #R) (v : K) (y) :
    ∑ l ∈ R, π.weight a R l * π.fill a C'.1 v y l = v :=
  (Points.shares_fill ha Set.univ C'.1 v y).interpolate (Set.subset_univ _) (C'.2.trans_lt hR)
theorem pr₁_cast (ok : F.R.Ok ε) (x : ℤ) : F.R.pr₁ (x : F.R.R₁) = x := by
  have := ok.linear.1 x 1
  rwa [mul_one, ok.linear.2.1, mul_one, map_intCast] at this
theorem pr₂_cast (ok : F.R.Ok ε) (x : ℤ) : F.R.pr₂ (x : F.R.R₂) = x := by
  have := ok.linear.2.2.1 x 1
  rwa [mul_one, ok.linear.2.2.2, mul_one, map_intCast] at this
theorem sum_pieces {β γ : Type} [Zero β] [AddCommMonoid γ] (ok : F.Ok) (φ : β → γ) (r : Sets p.Party p.f → β) (h : β) :
    ∑ U, φ (update r C' h U) = ∑ i, φ (spread (C' := C') r i) + φ h := by
  rw [← sum_erase_add _ _ (mem_univ C'), update_self, ← filter_ne']
  refine congrArg (· + _) ?_
  simp only [Run.Laws.spread_eq ok]
  rw [Run.Laws.sum_known ok fun U => φ (r U)]
  exact sum_congr rfl fun U hU => by rw [update_of_ne (mem_filter.1 hU).2]
/-- The point of the second form, from all pieces, is the point that the value and the points of the known pieces give. -/
theorem lifted_fill (ok : F.Ok) (n : Nonce p.seeds) (r : Sets p.Party p.f → Fin 256 → Short) (hn : n.known = spread (C' := C') r) (c j) :
    lifted (update r C' n.hidden) n.reply c j = F.R.ptsL.fill 0 C'.1 (F.R.up (n.second c)) (lifted r n.reply c) j := by
  have z := F.apart.1.2.1
  have s := ((Points.shares_point z Set.univ fun U => F.R.up (MoulinTables.up (update r C' n.hidden U c))).add_const (F.R.up (MoulinTables.up (n.reply c)))).mono C'.2.ge
  refine (s.eq_fill z (Set.subset_univ _) trivial).trans ?_
  refine (congrFun (Points.fill_congr _ _ _ (y' := lifted r n.reply c) fun l hl => congrArg (· + _)
    (F.R.ptsL.point_congr 0 fun U hU => by rw [update_of_ne fun d : U = C' => hU (d ▸ hl)])) j).trans ?_
  refine congrArg (F.R.ptsL.fill 0 C'.1 · _ j) ?_
  rw [sum_pieces ok fun v : Fin 256 → Short => F.R.up (MoulinTables.up (v c)), Nonce.second, hn]
  simp only [Nat.cast_add, Nat.cast_sum, map_add, map_sum]

end RobustTables.Batch.Over.Cover
