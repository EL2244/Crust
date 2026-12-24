import HelpersCores.Statement.Locks
import StagedHelpers.Witness.Lock
import Common.Tools.Law
/-! # The locks of the design, and controls on them -/
noncomputable section
namespace HelpersCores.Witness
open Classical Finset Function Common
open StagedHelpers (High)
open StagedHelpers.Witness (designLock designLock_ok)

/-- The field with `2^260` elements. -/
abbrev K260 := GaloisField 2 260
instance : Fintype K260 := Fintype.ofFinite _
theorem card_K260 : Fintype.card K260 = 2 ^ 260 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 260 (by norm_num)
def basis260 : Module.Basis (Fin 260) (ZMod 2) K260 := Module.finBasisOfFinrankEq (ZMod 2) K260 (GaloisField.finrank 2 (by norm_num))
/-- Bit `m` of `W`, four to a place, and zeros after the last. -/
def bit (W : High) (m : ℕ) : ZMod 2 := if h : m / 4 < 6 * 256 then (if (W ⟨m / 4, h⟩).val.testBit (m % 4) then 1 else 0) else 0
/-- The locks of the design: element `e` of the second lock has the bits from `260 e` on as its coordinates in a fixed basis. -/
def design : Locks := { designLock with E := K260, n := 24, top W e := basis260.equivFun.symm fun c => bit W (260 * e + c) }
set_option exponentiation.threshold 300 in
/-- **The locks of the design meet the premise at `ε = q^-11`.** -/
theorem design_ok : design.Ok (1 / q ^ 11) where
  first := designLock_ok
  covers W W' h := funext fun i => by
    have bits (r : Fin 4) : (W i).val.testBit r = (W' i).val.testBit r := by
      have hi := i.2; have hr := r.2
      have := congrFun (basis260.equivFun.symm.injective (congrFun h ⟨(4 * i + r) / 260, by show _ < 24; omega⟩)) ⟨(4 * i + r) % 260, Nat.mod_lt _ (by norm_num)⟩
      have a : (4 * i.val + r) / 4 = i := by omega
      have b : (4 * i.val + r) % 4 = r := by omega
      simp only [Nat.div_add_mod, bit, a, b, hi, dif_pos, Fin.eta] at this
      revert this
      cases (W i).val.testBit r <;> cases (W' i).val.testBit r <;> decide
    exact (by decide : ∀ x y : ZMod 16, (∀ r : Fin 4, x.val.testBit r = y.val.testBit r) → x = y) _ _ bits
  large := by
    rw [show Fintype.card design.E = 2 ^ 260 from card_K260, Nat.cast_pow]
    exact one_div_le_one_div_of_le (by norm_num [q]) (by norm_num [q])
set_option exponentiation.threshold 7000 in
/-- Control: 23 elements do not cover all bits. -/
theorem short (top : High → Fin 23 → K260) : ¬ Injective top := fun h => by
  have := Fintype.card_le_of_injective _ h
  simp only [Fintype.card_fun, card_K260, ZMod.card, Fintype.card_fin] at this
  rw [← pow_mul, show 16 = 2 ^ 4 from rfl, ← pow_mul, Nat.pow_le_pow_iff_right (by norm_num)] at this
  omega

variable {L : Locks}
/-- A caller that has the sums shown, names them at the cover and asks whether it is bare. -/
def tries (x x' : Value) : Prog (Unit × Op L) Named Prop := do
  let s ← call (R := Named) ((), .sums (some (x, x'))); call (R := Named) ((), .cover (s.getD 0)); call (R := Named) ((), .bare)
theorem tries_calls (x x' : Value) : (tries (L := L) x x').Calls (·.2.isCover) 1 := ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem tries_real (x x' : Value) : (realLocks L id).Pr (tries x x') = (mean (unif (Unit → L.Key)) fun K => ind (L.tag (K ()) x = L.tag (K ()) x')).toReal := by
  simp only [Env.pr_eq_mean, realLocks, tries, mean_map', mean_lawWith_call_seq, lawWith_call, onCells, Cell.real, if_true, mean_pure', update_self,
    Option.map_some, Option.getD_some, id]
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left', List.mem_singleton, add_sub_assoc, left_eq_add, sub_eq_zero, mean_const]
  convert rfl
theorem tries_ideal (x x' : Value) : (idealLocks L Unit).Pr (tries x x') = (ind (x = x')).toReal := by
  simp only [Env.pr_eq_mean, idealLocks, tries, mean_map', mean_lawWith_call_seq, lawWith_call, onCells, Cell.ideal, if_true, mean_pure', update_self,
    Option.map_some, Option.getD_some]
  refine congrArg _ ((mean_congr (g' := fun _ => ind (x = x')) _ fun g _ => ind_congr ⟨?_, ?_⟩).trans (mean_const ..))
  · rintro ⟨y, g', e, -⟩; cases e; rfl
  · rintro rfl; exact ⟨x, g, rfl, List.mem_singleton_self _⟩
/-- **True values open the locks,** with keys and with none. -/
theorem opens (x : Value) : (realLocks L id).Pr (tries x x) = 1 ∧ (idealLocks L Unit).Pr (tries x x) = 1 := by
  simp [tries_real, tries_ideal, ind]
/-- Control: if the second lock does not tell two tops apart, a false top opens the locks at one call. -/
theorem uncovered {W W' : High} (ne : W ≠ W') (h : L.top W = L.top W') :
    (realLocks L id).Pr (tries (0, W) (0, W')) = 1 ∧ (idealLocks L Unit).Pr (tries (0, W) (0, W')) = 0 := by
  simp [tries_real, tries_ideal, ind, Locks.tag, h, ne]
/-- Control: the same for the first lock and false values `(ψ*, ψ'*)`. -/
theorem unpacked {v v'} (ne : v ≠ v') (h : L.pack v = L.pack v') :
    (realLocks L id).Pr (tries (v, 0) (v', 0)) = 1 ∧ (idealLocks L Unit).Pr (tries (v, 0) (v', 0)) = 0 := by
  simp [tries_real, tries_ideal, ind, Locks.tag, h, ne]
end HelpersCores.Witness
