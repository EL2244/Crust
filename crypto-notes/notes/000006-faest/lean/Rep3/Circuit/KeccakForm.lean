import Forms.Keccak
import Rep3.Spec.KeccakCircuit
import Faest.Spec.Laws.Poly
/-! The layers of the circuit, iterated, give Keccak-f and SHAKE128 of FIPS 202. -/
namespace Faest.Rep3.Keccak
open List (range)

def round (n : Nat) (A : Cube) : Cube := iota n (chi (linear A))

def store (A : Cube) : Array Bool := (tab 1600 A).toArray
def load (S : Array Bool) : Cube := fun i => S.getD i false

def keccakF (S : Array Bool) : Array Bool := (range 24).foldl (fun S n => store (round n (load S))) S

def absorb (P : Bits) : Array Bool := (range (P.length / rate)).foldl (init := #[]) fun S b =>
  keccakF (store fun i => load S i ^^ (i < rate && P.getD (rate * b + i) false))

def squeeze (S : Array Bool) (d : Nat) : Bits := ((range (d / rate + 1)).flatMap fun b => tab rate (load (b.repeat keccakF S))).take d

def shake128 (M : Bits) (d : Nat) : Bits := squeeze (absorb (M ++ padding M.length)) d

end Faest.Rep3.Keccak

namespace Faest.Rep3.KeccakForm
open Standards Standards.Fips202 Agree.Keccak
namespace N
export Faest.Rep3.Keccak (index cube column offset roundConstant theta rho pi chi iota linear round store load keccakF
  rate padding absorb squeeze shake128)
end N

/-- The first 1600 bits of a state, where bits that it lacks read as zero. -/
def stateString (S : Array Bool) : Vector Bool 1600 := .ofFn fun i => N.load S i

def view (A : Nat → Bool) : Cube := fun x y z => A (N.index x y z)

theorem view_cube (f : Cube) {x y z : Nat} (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    view (N.cube f) x y z = f x y z := by
  simp only [view, N.cube, N.index]; congr 1 <;> omega

theorem load_store (A : Nat → Bool) {i : Nat} (h : i < 1600) : N.load (N.store A) i = A i := by
  simp [N.load, N.store, Faest.tab, h]

def timesX (s : Nat) : Nat := if s < 128 then s <<< 1 else s <<< 1 ^^^ 0x171

/-- `s x^t`. The match makes a kernel evaluate each step once. -/
def timesPower : Nat → Nat → Nat
  | 0, s => s
  | t + 1, s => match timesX s with
    | 0 => timesPower t 0
    | r + 1 => timesPower t (r + 1)

theorem pmod_eq (t s : Nat) (h : s < 256) : pmod (s <<< t) 0x171 = timesPower t s := by
  induction t generalizing s with
  | zero => exact pmod_of_lt (by decide) h
  | succ t ih =>
    have c : Cong 0x171 (s <<< 1) (timesX s) := by
      unfold timesX; split
      · exact .refl ..
      · exact ⟨1, by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, one_clmul]⟩
    have e : timesPower (t + 1) s = timesPower t (timesX s) := by rw [timesPower]; split <;> simp [*]
    rw [e, ← ih _ ((by decide +kernel : ∀ s < 256, timesX s < 256) s h), Nat.add_comm, Nat.shiftLeft_add]
    exact (pmod_eq_iff_cong (by decide)).2 (c.shiftLeft t)

theorem roundConstant_eq : ∀ n < 24, ∀ z < 64, N.roundConstant n z = (constants.getD n 0).testBit z := by
  simp only [N.roundConstant, Keccak.rc, ← Nat.one_shiftLeft, pmod_eq _ 1 (by decide)]
  decide +kernel

theorem round_eq (A : Nat → Bool) {n : Nat} (hn : n < 24) : arr (view (N.round n A)) = Rnd (arr (view A)) n := by
  have θ' (A) : arr (view (N.theta A)) = θ (arr (view A)) := theta_eq _ ▸ arr_congr fun x hx y hy z hz => by
    rw [N.theta, view_cube _ hx hy hz]
    simp only [theta, parity, view, N.column, N.index, Nat.mod_mod, Bool.xor_assoc, show z + 64 - 1 = z + 63 from rfl]
  have ρ' (A) : arr (view (N.rho A)) = ρ (arr (view A)) := rho_eq _ ▸ arr_congr fun x hx y hy z hz => by
    have e : ∀ x < 5, ∀ y < 5, N.offset x y = offsets.getD (x + 5 * y) 0 := by decide
    rw [N.rho, view_cube _ hx hy hz, e x hx y hy]; simp only [rho, view, N.index, Nat.mod_mod]
  have π' (A) : arr (view (N.pi A)) = π (arr (view A)) := pi_eq _ ▸ arr_congr fun x hx y hy z hz => by
    rw [N.pi, view_cube _ hx hy hz]; simp only [pi, view, N.index, Nat.mod_mod]
  have χ' (A) : arr (view (N.chi A)) = χ (arr (view A)) := chi_eq _ ▸ arr_congr fun x hx y hy z hz => by
    rw [N.chi, view_cube _ hx hy hz]; simp only [chi, view, N.index, Nat.mod_mod]
  rw [Rnd, ← θ', ← ρ', ← π', ← χ', ← iota_eq _ hn, N.round, N.linear]
  refine arr_congr fun x hx y hy z hz => ?_
  simp only [iota, view, N.iota]
  split
  next h => rw [← roundConstant_eq n hn z hz]; congr 2; simp only [N.index]; omega
  next h =>
    rw [N.roundConstant, List.any_eq_false.2 fun j hj => ?_, Bool.xor_false]
    have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_lt_succ (List.mem_range.1 hj))
    rw [decide_eq_false (by simp only [N.index]; omega)]; simp

theorem keccakF_eq (S : Array Bool) : stateString (N.keccakF S) = KECCAK_p 1600 24 (stateString S) := by
  have e (S) : stateString S = string (view (N.load S)) := by
    ext i h
    simp only [stateString, Vector.getElem_ofFn, getElem_string, view, N.index]; congr 1; omega
  rw [e, e]
  refine (rounds_eq (fun S => view (N.load S)) (fun _ => True) (fun S n => N.store (N.round n (N.load S)))
    (fun S _ n hn => ⟨trivial, round_eq _ hn ▸ arr_congr fun x _ y _ z _ => load_store _ ?_⟩) (Nat.le_refl 24) S
    trivial).2 ▸ ?_
  · simp only [N.index]; omega
  · simp only [N.keccakF, Nat.sub_self, Nat.zero_add]

/-- For messages and outputs of any number of bits. -/
theorem shake128_eq (M : Bits) (d : Nat) : N.shake128 M d = (SHAKE128 M d).toList := by
  have pad : M ++ N.padding M.length = (M ++ [1, 1, 1, 1]) ++ pad10s1 1344 (M ++ [1, 1, 1, 1]).length := by
    have e : ((-((M ++ [1, 1, 1, 1]).length : Nat) - 2) mod 1344).val = 1344 - 1 - (M.length + 5) % 1344 := by
      rw [val_mod, List.length_append, show ([1, 1, 1, 1] : Bits).length = 4 from rfl]; omega
    rw [N.padding, N.rate, ← e]; simp [pad10s1]
  have absorb (P : Bits) : stateString (N.absorb P) = absorb (KECCAK_p 1600 24) 1344 (by decide) P := by
    have e : List.range (P.length / 1344) = (List.finRange (P.length / 1344)).map Fin.val :=
      List.ext_getElem (by simp) (by simp)
    rw [Fips202.absorb, N.absorb, N.rate, e, List.foldl_map,
      show zeros 1600 = stateString #[] by ext i h; simp [stateString, N.load]]
    refine (List.foldl_hom stateString fun S b => ?_).symm
    rw [keccakF_eq]
    refine congrArg _ (Vector.ext fun i h => ?_).symm
    have := b.isLt
    rw [getElem_xor, Vector.getElem_cast, Vector.getElem_append]
    simp only [stateString, Vector.getElem_ofFn, load_store _ h]
    split
    next c => simp [block, c, show 1344 * b.val + i < P.length by omega]
    next c => simp [c]
  have calls (k : Nat) (S) : stateString (k.repeat N.keccakF S) = k.repeat (KECCAK_p 1600 24) (stateString S) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.repeat, keccakF_eq, ih, Nat.repeat]
  have blocks (g : Nat → Nat → Bool) (n : Nat) : ((List.range n).flatMap fun b => Faest.tab 1344 (g b)) =
      (List.range (1344 * n)).map fun i => g (i / 1344) (i % 1344) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.map_append, List.map_map,
        List.flatMap_singleton, Faest.tab]
      refine congrArg _ (List.map_congr_left fun i hi => ?_)
      have := List.mem_range.1 hi
      simp only [Function.comp]; congr 1 <;> omega
  rw [N.shake128, N.squeeze, N.rate, blocks fun b => N.load _, pad]
  refine List.ext_getElem (by simp; omega) fun i _ hi => ?_
  have hi : i < d := by simpa using hi
  refine Eq.trans ?_ (getElem_SPONGE _ pad10s1 1344 (M ++ [1, 1, 1, 1]) d (by decide) i hi).symm
  simp only [← absorb, ← calls]
  simp [stateString]

end Faest.Rep3.KeccakForm
