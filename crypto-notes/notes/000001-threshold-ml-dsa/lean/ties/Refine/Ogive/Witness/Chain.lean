import Refine.Ogive.Statement.Agrees.Chain
import Refine.Ogive.Witness.Pick
/-! # A stage of two pairs with a joint pass -/
noncomputable section
namespace Refine.Ogive.Witness
open Classical Common
open Fips204 (toMat)

/-- Each framed input gives zeros. -/
def zeroed : Fns := { toy with h := fun _ _ => 0 }
theorem shift_zeroed (g : Group) (coin d1 k) : lateShift zeroed g coin d1 k = some fun _ => 4 := by
  have e : zeroed.H g.τ.form "shift" [coin, d1, Rust.le 2 k] 1536 = List.replicate 1536 0 := read_flat 0 0 1536
  have f (m : ℕ) : field (List.replicate 1536 0) (4 * m) 4 = 0 := Finset.sum_eq_zero fun e _ => by
    rw [if_neg]
    simp only [bitAt, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> simp
  have v : (upTo 3072 fun m => field (List.replicate 1536 0) (4 * m) 4).filter (· < 9) = List.replicate 3072 0 := by
    rw [funext f, upTo, List.map_const', List.length_range, List.filter_replicate_of_pos (by decide)]
  rw [lateShift, e]
  simp only [v, List.length_replicate]
  rw [if_pos (by decide)]
  refine congrArg some (funext fun p => ?_)
  rw [getElem!_pos _ _ (by have := p.isLt; rw [List.length_replicate]; omega), List.getElem_replicate]; rfl
/-- With a share of zeros and coins of zeros, Rime's test accepts at row 13. -/
theorem accept_zero (c : Rime.Challenge) (y : Pair) : Rime.accept (64 * row₁₃.V) 1 row₁₃.lnMZ c 0 y 0 = true := by
  have z {n : ℕ} : scale c (0 : Vec n ℤ) = 0 := funext fun i => by simp [scale, ringMul]
  have t : ∀ j : Fin 64, (row₁₃.lnMZ.testBit j → 0 < (Rime.powers (64 * row₁₃.V) 64 192).getD j 0) := by decide +kernel
  have le0 : Rime.le (0 : Rime.B 8) = 0 := by simp [Rime.le]
  simp only [Rime.accept, Rime.cross, Rime.energy, Rime.dot, Prod.fst_zero, Prod.snd_zero, z, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Int.toNat_natCast, le0, Nat.cast_zero, Bool.or_eq_true,
    decide_eq_true_eq]
  exact .inr t
/-- The lists and the session for an opened sum W with the pick P, at a group whose test accepts on zeros. -/
theorem met_of (φ : Fns) (g : Group) (pairs : g.τ.form ≠ .three) (mu : Bytes) (W : Vec 6 Fq) (P : Pick) (w : ℕ)
    (hP : (pick φ g mu W [] [] 0).map (·.1) = some P) (zero : Rime.accept (64 * g.τ.row.V) 1 g.τ.row.lnMZ P.c 0 0 0 = true) :
    ∃ c G x l s, c.g = g ∧ Paired c G x ∧ Chained φ c G l s ∧ Staged φ c x l s 1 ∧ s.plan.slots = w ∧ s.stage.length = 1 ∧
      groupFlag c x l s 0 0 ∧ groupFlag c x l s 1 0 ∧ (∀ p < 4, (l p).d1 = s.d1) ∧ s.coin = coinOfHalves φ c G x s.d1 := by
  let c : Coordinator := ⟨g, 15, [], [], []⟩
  let x (p : ℕ) : Pool := { (default : Pool) with places := c.places, p := p, i := c.places[p]!, links := [default], shares := [0], taken := [] }
  let key := linkKey φ c.places fun _ => default
  let a : Attempt := ⟨[], 0, 0, [], W, [⟨0, default, 0⟩]⟩
  let l (p : ℕ) : Listing := ⟨[], [], [], mu, w, [a], .tested, [], [], 0, .new [], ⟨[], [key (2 - 2 * (p / 2)), key (3 - 2 * (p / 2))], []⟩⟩
  have same (p k e) : flagAt g (x p) (l p) k e =
      Rime.accept (64 * g.τ.row.V) 1 g.τ.row.lnMZ e 0 (([a][k]!).drawn[0]!).y (([a][k]!).drawn[0]!).coins := by
    rw [flagAt, show (x p).shares = [0] from rfl, show (l p).attempts = [a] from rfl, List.getElem!_cons_zero]
  have fl (p : ℕ) : flagAt g (x p) (l p) 0 P.c = true := by
    rw [same, List.getElem!_cons_zero, show a.drawn = [⟨0, default, 0⟩] from rfl, List.getElem!_cons_zero]; exact zero
  have pk (p : ℕ) : (l p).pick φ g 0 = some P := by
    rw [Listing.pick, show (l p).attempts = [a] from rfl, List.getElem!_cons_zero]; exact hP
  refine ⟨c, fun _ => default, x, l, ⟨[], [], ⟨1, 1, 1, w⟩, [], [], [], [], [], .test, coinOfHalves φ c (fun _ => default) x [], 1,
    [⟨0, P, 0⟩], 0, [[], []], []⟩, rfl, ⟨pairs, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩, ⟨le_rfl, fun p hp => ⟨?_, rfl, rfl⟩⟩,
    ⟨fun p _ => ?_, fun p _ => ⟨rfl, ?_, fun _ h => nomatch h⟩, fun _ _ _ _ => (same ..).trans (same ..).symm⟩, rfl, rfl,
    by rw [groupFlag, List.getElem!_cons_zero]; exact fl _, by rw [groupFlag, List.getElem!_cons_zero]; exact fl _, fun _ _ => rfl, rfl⟩
  · interval_cases p <;> rfl
  · show List.filterMap _ [0] = _
    rw [List.filterMap_cons, pk]; rfl
  · rw [Session.link, Fips204.part, List.drop_nil, List.take_nil]
theorem chainMet : ChainMet := by
  intro f hf
  have pairs : f ≠ .three := by rintro rfl; simp at hf
  obtain ⟨rho, B, t, ctx, msg, v, -, -, -, -, -, -, h⟩ := pick_pairs
  obtain ⟨g, e1, e2, e3, e4, e5⟩ : ∃ g : Group, g.τ.form = f ∧ g.τ.row = row₁₃ ∧ g.rho = rho ∧ g.A = toMat B ∧ g.t = t :=
    ⟨⟨⟨f, row₁₃, 2, 4, 3⟩, [], [], rho, [], [], [t], toMat B⟩, rfl, rfl, rfl, rfl, List.sum_singleton⟩
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (h g (e1 ▸ pairs) e2 e3 e4 e5)
  obtain ⟨c, G, x, l, s, rfl, k⟩ := met_of zeroed g (e1 ▸ pairs) (muOf g.tr ctx msg) (g.τ.row.opened v - g.A.app (modq fun _ => 4)) P
    (if f = .slots then 1 else 0) (by rw [pick, shift_zeroed, Option.bind_eq_bind, Option.bind_some, sub_add_cancel, hP]; rfl)
    (e2 ▸ accept_zero _ _)
  exact ⟨zeroed, c, G, x, l, s, e1, e2 ▸ by decide, k⟩
end Refine.Ogive.Witness
