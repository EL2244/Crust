import Graupel.LockHides.Proof.Box
import Graupel.LockHides.Proof.Plant
import Graupel.LockHides.Proof.Symbol
import Graupel.LockHides.Proof.Each
/-! # Planted samples against the mask -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common
open Common.Reprogram (unif_equiv unif_prod unif_update)
variable {α : Type} (N : ℕ) [NeZero N] (real : Bool)
def coin : PMF (Fin N × ZP) := if real then (realError N).map fun w => (w.1, (w.2 : ZP)) else unif _
variable {N} in
def joined (a : LockRow ZP) (D : LockSecret) (w : Fin 256 → Fin N × ZP) : GridSample N :=
  (a, fun i => (w i).1, fun i => (if real then lockDot a (fun k => (D k : ZP)) i else 0) + (w i).2)
theorem sampled_eq (D : LockSecret) :
    gridSample N real D = (unif (LockRow ZP)).bind fun a => (each 256 fun _ => coin N real).map (joined real a D) := by
  cases real
  · simp only [gridSample, coin, Bool.false_eq_true, if_false, ← unif_each]
    refine (PMF.bind_pure _).symm.trans ((unif_prod _).trans (congrArg _ (funext fun a => ?_)))
    refine (unif_equiv (Equiv.arrowProdEquivProdArrow (Fin 256) (fun _ => Fin N) fun _ => ZP) _).symm.trans ?_
    exact congrArg _ (funext fun w => congrArg PMF.pure (by simp [joined]))
  · simp only [gridSample, coin, if_true, each_pmf_map, PMF.map_comp]; rfl
abbrev Hidden (m : Fin 5) := Fin (plantCount m) → Fin 64 → Fin 256 → Fin N × ZP
def hidden (m : Fin 5) : PMF (Hidden N m) := each _ fun _ => each 64 fun _ => each 256 fun _ => coin N real
theorem rows_eq (m : Fin 5) (D : LockSecret) : (each (plantCount m) fun _ => each 64 fun _ => gridSample N real D) =
    (unif (Fin (plantCount m) → LockMatrix)).bind fun A => (hidden N real m).map fun y e r => joined real (A e r) D (y e r) := by
  have one : (each 64 fun _ => gridSample N real D) = (unif LockMatrix).bind fun A =>
      (each 64 fun _ => each 256 fun _ => coin N real).map fun y r => joined real (A r) D (y r) := by
    simp only [sampled_eq]
    rw [each_bind, ← unif_each]
    simp only [each_pmf_map]
  simp only [one]
  rw [each_bind, ← unif_each]
  simp only [each_pmf_map, hidden]
theorem each_at {n : ℕ} (P : PMF α) (e : Fin n) : (each n fun _ => P).map (· e) = P := ext_mean fun g => by
  rw [mean_map, mean_each_update _ e]
  simp only [update_self, mean_const]
theorem each_flat (P : PMF α) : (each 64 fun _ => each 256 fun _ => P).map (fun y (x : LockPlace) => y x.divNat x.modNat) =
    each (64 * 256) fun _ => P := by
  ext v
  rw [PMF.map_apply, tsum_eq_single fun r i => v (finProdFinEquiv (r, i)), if_pos, each_apply, each_apply,
    ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  · simp only [each_apply]
  · exact funext fun x => congrArg v (finProdFinEquiv.apply_symm_apply x).symm
  · exact fun y hy => if_neg fun e => hy (by
      rw [e]; funext r i
      exact congrArg (fun z : Fin 64 × Fin 256 => y z.1 z.2) (finProdFinEquiv.symm_apply_apply (r, i)).symm)
theorem hidden_at (m : Fin 5) (e : Fin (plantCount m)) (q : Request) :
    (hidden N real m).map (fun y π => y e (q.place π).divNat (q.place π).modNat) = each q.n fun _ => coin N real := by
  rw [← each_restrict _ (Fin.castLE_injective q.fits), ← each_flat, ← each_at (each 64 _) e, PMF.map_comp, PMF.map_comp]
  rfl
theorem wrapped_eq (rest V : ℝ) : (noisyReal N rest V).map Int.cast =
    (realError N).bind fun w => noisyMod rest (V + (gridPoint w.1 + w.2) / P) := by
  simp only [noisyReal, PMF.map_bind, wireMod_eq]; rfl
variable {S : Setting}
theorem placed_whole (q : Request) {M M' : LockPlace → ℝ} (h : ∀ x, Whole (M x - M' x)) : masked S q M' = masked S q M := by
  unfold masked
  refine congrArg _ (funext fun π => ?_)
  rw [wrapped_eq, wrapped_eq]
  refine congrArg _ (funext fun w => (wireMod_whole q.pos.ne' ?_).symm)
  obtain ⟨z, hz⟩ := h (q.place π)
  exact ⟨z, by linear_combination hz⟩
def kept {N : ℕ} [NeZero N] (m : Fin 5) (D : LockSecret) (y : Hidden N m) (a : Picked) (F : Family) : LockTag → Fin 64 → GridSample N :=
  extend (plantTag m a.v) (fun e r => joined real ((unit e.val • F (plantTag m a.v e)) r) D (y e r)) (blank N)
def given (m : Fin 5) (y : Hidden S.N m) : Answer (Fin 5 → LockSecret) := fun a F q D =>
  planted S m a F (kept real m (D m) y a F) q (update D m 0)
def late (m : Fin 5) : Answer (Fin 5 → LockSecret) := fun a F q D => (hidden S.N real m).bind fun y => given (S := S) real m y a F q D
theorem hidden_bind {β : Type} (m : Fin 5) (e : Fin (plantCount m)) (q : Request) (K : Fin q.n → Fin N × ZP → PMF β) :
    ((hidden N real m).bind fun y => each q.n fun π => K π (y e (q.place π).divNat (q.place π).modNat)) =
      each q.n fun π => (coin N real).bind (K π) := by
  rw [each_bind, ← hidden_at N real m e q, PMF.bind_map]; rfl
theorem place_real {rest M M' : ℝ} (h : rest ≠ 0) (u : ℝ) {c : ZP} (w : Whole (M - M' - c.val / P)) :
    ((coin N true).bind fun w => noisyMod rest (M' + u + (gridPoint w.1 + (c + w.2).val) / P)) =
      (noisyReal N rest (M + u)).map Int.cast := by
  rw [coin, if_pos rfl, PMF.bind_map, wrapped_eq]
  refine congrArg _ (funext fun y => (wireMod_whole h ?_).symm)
  obtain ⟨z, hz⟩ := w
  obtain ⟨z', hz'⟩ := whole_of_cast (y := c.val + y.2) (w := c + y.2) (by simp)
  refine ⟨z + z', ?_⟩
  rw [Int.cast_add, Int.cast_natCast] at hz'
  rw [Int.cast_add]
  linear_combination hz + hz'
variable {m : Fin 5} {a : Picked} {F : Family} {q : Request} {D : Fin 5 → LockSecret}
theorem late_own (own : lead (a.delta q.v') (a.rejected q.v') = some m) {e} (he : plantTag m a.v e = lockTag m q.v') :
    late (S := S) real m a F q D = each q.n fun π => (coin S.N real).bind fun w => noisyMod q.width
      (mask (fun j => F (lockTag j q.v')) (update D m 0) (a.delta q.v') (a.rejected q.v') (q.place π) + q.offset π +
        (gridPoint w.1 + ((if real then lockDot (unit e.val • F (plantTag m a.v e) (q.place π).divNat) (fun k => (D m k : ZP))
          (q.place π).modNat else 0) + w.2).val) / P) := by
  rw [← hidden_bind S.N real m e q, late]
  refine congrArg _ (funext fun y => (if_neg (by simp [own])).trans ((if_pos own).trans ?_))
  rw [← he, kept, (spot_injective m _).extend_apply]
  rfl
theorem late_other (own : lead (a.delta q.v') (a.rejected q.v') ≠ some m) {n : ℕ} (le : n ≤ 1) :
    late (S := S) real m a F q D = outcome S (turn m + n) a F q D := by
  rw [late, outcome]
  by_cases early : ∃ k ∈ lead (a.delta q.v') (a.rejected q.v'), turn k < turn m
  · rw [if_pos (early.imp fun k h => ⟨h.1, by omega⟩)]
    exact (congrArg _ (funext fun y => if_pos early)).trans (PMF.bind_const ..)
  have after (k) (h : lead (a.delta q.v') (a.rejected q.v') = some k) : turn m < turn k := by
    have : turn k ≠ turn m := fun e => own (by rw [h, (by decide : ∀ m k, turn m = turn k → m = k) k m e])
    have : ¬ turn k < turn m := fun l => early ⟨k, h, l⟩
    omega
  rw [if_neg fun ⟨k, h, l⟩ => by have := after k h; omega]
  refine (congrArg _ (funext fun y => (if_neg early).trans (if_neg own))).trans ((PMF.bind_const ..).trans ?_)
  refine placed_whole q fun x => ?_
  cases h : lead (a.delta q.v') (a.rejected q.v') with
  | none => exact ⟨0, by rw [(level a q.v').2.2 h, (level a q.v').2.2 h]; simp⟩
  | some k => exact (adds m).2 k (after k h) a q.v' _ D x h
theorem late_eq (fits : S.Fits) (m : Fin 5) : late (S := S) real m = outcome S (turn m + (!real).toNat) := by
  funext a F q D
  by_cases own : lead (a.delta q.v') (a.rejected q.v') = some m
  swap; · exact late_other real own (Bool.toNat_le _)
  obtain ⟨e, he, -⟩ := (adds m).1 a q.v' F D 0 own
  rw [late_own real own he, outcome]
  cases real
  · rw [if_pos ⟨m, own, by simp⟩, unif_each]
    refine congrArg _ (funext fun π => ?_)
    simp only [coin, Bool.false_eq_true, if_false, zero_add]
    exact wire_uniform q.pos.ne' _ _ (pow_dvd_pow 2 fits.grid)
  · rw [if_neg (by simp [own]), masked]
    refine congrArg _ (funext fun π => ?_)
    obtain ⟨e', he', w⟩ := (adds m).1 a q.v' F D (q.place π) own
    obtain rfl : e = e' := spot_injective m _ (he.trans he'.symm)
    exact place_real S.N q.pos.ne' _ w
end Graupel.Lock
