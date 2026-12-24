import Proof.Frodo.Mem
import Proof.X86.WideEval
import Proof.X86.Routines.FrodoParts

/-!
# The lists of the interleaved Keccak in the routines `frodo_aes_*`

What each list of the round of Keccak in general registers and of the end of a permutation
computes, at any address of the records.
-/

namespace FrodoAsm.X86

open Frodo Keccak trace_event

/-- The events `ev` are `ev0` under events inside the regions. -/
def ride_grown (rr ws : List (BitVec 64 × Nat)) (ev0 ev : List trace_event) : Prop :=
  ∃ evs, ev = evs ++ ev0 ∧ trace_within evs rr ws

section grown
variable {rr ws : List (BitVec 64 × Nat)} {ev0 ev : List trace_event} {a : BitVec 64}
  {k n : Nat}

theorem ride_grown_refl : ride_grown rr ws ev ev := ⟨[], rfl, trace_within_nil _ _⟩

theorem ride_grown_load (h1 : inside a k rr) (h : ride_grown rr ws ev0 ev) :
    ride_grown rr ws ev0 (Loads a k :: ev) := by
  obtain ⟨evs, rfl, h⟩ := h
  exact ⟨_ :: evs, rfl, inbounds_load_iff.2 ⟨h1, h⟩⟩

theorem ride_grown_store (h1 : inside a k ws) (h : ride_grown rr ws ev0 ev) :
    ride_grown rr ws ev0 (Stores a k :: ev) := by
  obtain ⟨evs, rfl, h⟩ := h
  exact ⟨_ :: evs, rfl, inbounds_store_iff.2 ⟨h1, h⟩⟩

/-- Bytes at an offset, in a region at a smaller offset of the same address. -/
theorem ride_inside {i o : Nat} (h : i ≤ o ∧ o + k ≤ i + n) :
    inside (a + BitVec.ofNat 64 o) k [(a + BitVec.ofNat 64 i, n)] := by
  have e : a + BitVec.ofNat 64 o = a + BitVec.ofNat 64 i + BitVec.ofNat 64 (o - i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h.1]
  rw [e]
  exact inside_offset List.mem_cons_self (by omega)

end grown

/-- The 25 words at `p` are the state `S`. -/
def ride_holds (p : BitVec 64) (S : List (BitVec 64)) (m : Memory) : Prop :=
  ∀ l, l < 25 → load64 (p + BitVec.ofNat 64 (8 * l)) m = nth l S

/-- Lane `i` of the state after `θ`, `ρ` and `π`. -/
def ride_lane (S : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  BitVec.rotateLeft (nth (pi_source i) S ^^^ theta_d S (pi_source i % 5)) (rho_offset (pi_source i))

/-- `r8` to `r12` hold the lanes `D` of `θ`. -/
def ride_d (S : List (BitVec 64)) (r : BitVec 4 → BitVec 64) : Prop :=
  r 8#4 = theta_d S 0 ∧ r 9#4 = theta_d S 1 ∧ r 10#4 = theta_d S 2 ∧ r 11#4 = theta_d S 3 ∧
    r 12#4 = theta_d S 4

/-- Five registers hold row `y` before `χ`. -/
def ride_b (S : List (BitVec 64)) (y : Nat) (r : BitVec 4 → BitVec 64) : Prop :=
  r 0#4 = ride_lane S (5 * y) ∧ r 3#4 = ride_lane S (5 * y + 1) ∧ r 1#4 = ride_lane S (5 * y + 2) ∧
    r 2#4 = ride_lane S (5 * y + 3) ∧ r 5#4 = ride_lane S (5 * y + 4)

/-- A rotation right is a rotation left. -/
theorem ride_ror (x : BitVec 64) {k : Nat} (h : 0 < k ∧ k < 64) :
    BitVec.rotateRight x k = BitVec.rotateLeft x (64 - k) := by
  have e1 : k % 64 = k := by omega
  have e2 : (64 - k) % 64 = 64 - k := by omega
  have e3 : 64 - (64 - k) = k := by omega
  rw [BitVec.rotateRight_def, BitVec.rotateLeft_def, e1, e2, e3, BitVec.or_comm]

/-- A lane of a round. -/
theorem ride_round (S : List (BitVec 64)) (r : Nat) {y x : Nat} (hy : y < 5) (hx : x < 5) :
    nth (5 * y + x) (keccak_round S r) =
      ~~~ride_lane S (5 * y + (x + 1) % 5) &&& ride_lane S (5 * y + (x + 2) % 5) ^^^
        ride_lane S (5 * y + x) ^^^ if 5 * y + x = 0 then round_constant r else 0#64 := by
  have hp : ∀ i, i < 25 → pi_source i < 25 := by decide
  have hb : ∀ i, i < 25 → nth i (pi (rho (theta S))) = ride_lane S i := fun i hi => by
    rw [pi, nth_lanes _ hi, rho, nth_lanes _ (hp i hi), theta, nth_lanes _ (hp i hi), ride_lane]
  have hc : nth (5 * y + x) (chi (pi (rho (theta S)))) =
      ~~~ride_lane S (5 * y + (x + 1) % 5) &&& ride_lane S (5 * y + (x + 2) % 5) ^^^
        ride_lane S (5 * y + x) := by
    have e1 : ((5 * y + x) % 5 + 1) % 5 + 5 * ((5 * y + x) / 5) = 5 * y + (x + 1) % 5 := by omega
    have e2 : ((5 * y + x) % 5 + 2) % 5 + 5 * ((5 * y + x) / 5) = 5 * y + (x + 2) % 5 := by omega
    rw [chi, nth_lanes _ (by omega), e1, e2, hb _ (by omega), hb _ (by omega), hb _ (by omega),
      BitVec.xor_comm]
  rw [← hc, keccak_round, iota]
  have hl : 0 < (chi (pi (rho (theta S)))).length := by rw [chi, length_lanes]; decide
  generalize chi _ = C at hl
  generalize 5 * y + x = i
  cases C with
  | nil => exact absurd hl (by decide)
  | cons c C => cases i <;> simp [nth]

section lists
variable {p : BitVec 64} {S : List (BitVec 64)} {ws : List (BitVec 64 × Nat)}

/-- A word of the state at an offset. -/
theorem ride_holds.at {m : Memory} (h : ride_holds p S m) {o : Nat} (ho : o % 8 = 0 ∧ o < 200) :
    load64 (p + BitVec.ofNat 64 o) m = nth (o / 8) S := by
  rw [← h (o / 8) (by omega), show 8 * (o / 8) = o by omega]

/-- The first word of the state. -/
theorem ride_holds.first {m : Memory} (h : ride_holds p S m) : load64 p m = nth 0 S := by
  simpa only [Nat.mul_zero, BitVec.add_zero] using h 0 (by decide)

/-- A lane of a row, as the lists compute it. -/
theorem ride_lane_of {l x k i : Nat} (h : l = pi_source i ∧ x = l % 5 ∧ rho_offset l = 64 - k ∧
    0 < k ∧ k < 64) : BitVec.rotateRight (nth l S ^^^ theta_d S x) k = ride_lane S i := by
  obtain ⟨rfl, rfl, h, hk⟩ := h
  rw [ride_lane, h, ride_ror _ hk]

theorem ride_theta_run (v : wide_state) (h6 : v.regs 6#4 = p) (hS : ride_holds p S v.mem) :
    ride_grown [(p, 208)] ws v.ev (wide_run frodo_ride_theta v).ev ∧
      ride_d S (wide_run frodo_ride_theta v).regs := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  dsimp only at h6 hS
  rw [file16_eta r]
  wide_eval frodo_ride_theta [h6, ride_d]
  constructor
  · repeat first
      | exact ride_grown_refl
      | refine ride_grown_load (inside_offset List.mem_cons_self (by decide)) ?_
      | refine ride_grown_load (inside_start List.mem_cons_self (by decide)) ?_
  · simp (disch := decide) only [hS.at, hS.first, ride_ror, theta_d, theta_c, Nat.reduceDiv,
      Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub, Nat.zero_add]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact BitVec.xor_comm _ _

/-- The list of `ρ` and `π` for row `y`. -/
def ride_rho : Nat → List instruction
  | 0 => frodo_ride_rho0
  | 1 => frodo_ride_rho1
  | 2 => frodo_ride_rho2
  | 3 => frodo_ride_rho3
  | _ => frodo_ride_rho4

/-- The list of `χ` for row `y`. -/
def ride_chi : Nat → List instruction
  | 0 => frodo_ride_chi0
  | 1 => frodo_ride_chi1
  | 2 => frodo_ride_chi2
  | 3 => frodo_ride_chi3
  | _ => frodo_ride_chi4

/-- The lists of `ρ` and `π`. -/
theorem ride_rho_run {y : Nat} (hy : y < 5) (v : wide_state) (h6 : v.regs 6#4 = p)
    (hS : ride_holds p S v.mem) (hd : ride_d S v.regs) :
    ride_grown [(p, 208)] ws v.ev (wide_run (ride_rho y) v).ev ∧
      ride_b S y (wide_run (ride_rho y) v).regs := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  obtain ⟨h8, h9, h10, h11, h12⟩ := hd
  dsimp only at h6 hS h8 h9 h10 h11 h12
  rw [file16_eta r, h6, h8, h9, h10, h11, h12]
  have l0 : nth 0 S ^^^ theta_d S 0 = ride_lane S (5 * 0) := by
    rw [ride_lane, show pi_source (5 * 0) = 0 by decide, rho_offset_zero,
      op_rol_eq _ (by decide), ite_eq_left rfl]
  obtain rfl | rfl | rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
  all_goals
    dsimp only [ride_rho]
    first
      | wide_eval frodo_ride_rho0 [ride_b]
      | wide_eval frodo_ride_rho1 [ride_b]
      | wide_eval frodo_ride_rho2 [ride_b]
      | wide_eval frodo_ride_rho3 [ride_b]
      | wide_eval frodo_ride_rho4 [ride_b]
    constructor
    · repeat first
        | exact ride_grown_refl
        | refine ride_grown_load (inside_offset List.mem_cons_self (by decide)) ?_
        | refine ride_grown_load (inside_start List.mem_cons_self (by decide)) ?_
    · simp (disch := decide) only [hS.at, hS.first, Nat.reduceDiv]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | exact l0 | exact ride_lane_of (by decide +kernel)

/-- The lists of `χ` and `ι`. -/
theorem ride_chi_run {y t : Nat} (hy : y < 5) (v : wide_state) (h6 : v.regs 6#4 = p)
    (hc : load64 (p + 200#64) v.mem = round_constant t) (hb : ride_b S y v.regs) :
    ride_grown [(p, 208)] [(p + BitVec.ofNat 64 (208 + 40 * y), 40)] v.ev
        (wide_run (ride_chi y) v).ev ∧
      ∀ x, x < 5 → load64 (p + BitVec.ofNat 64 (208 + 40 * y + 8 * x))
        (wide_run (ride_chi y) v).mem = nth (5 * y + x) (keccak_round S t) := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  obtain ⟨h0, h3, h1, h2, h5⟩ := hb
  dsimp only at h6 hc h0 h3 h1 h2 h5
  rw [file16_eta r, h6, h0, h3, h1, h2, h5]
  obtain rfl | rfl | rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
  all_goals
    dsimp only [ride_chi]
    first
      | wide_eval frodo_ride_chi0 [hc]
      | wide_eval frodo_ride_chi1 []
      | wide_eval frodo_ride_chi2 []
      | wide_eval frodo_ride_chi3 []
      | wide_eval frodo_ride_chi4 []
    refine ⟨?_, fun x hx => ?_⟩
    · repeat first
        | exact ride_grown_refl
        | refine ride_grown_store (ride_inside (by decide)) ?_
        | refine ride_grown_load (inside_offset List.mem_cons_self (by decide)) ?_
    · rw [ride_round S t hy hx]
      obtain rfl | rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
      all_goals simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, load_store,
        Nat.reduceEqDiff, ite_true, ite_false, BitVec.xor_zero]

variable {s q : BitVec 64}

/-- The events of the copy of the last record. -/
theorem ride_copy_events (v : wide_state) (h14 : v.regs 14#4 = s) (h13 : v.regs 13#4 = q)
    (hno : no_overlap (s, 5248) (q, 136)) :
    ride_grown [(s, 5248)] [(s, 200), (q, 136)] v.ev (wide_run frodo_ride_copy v).ev ∧
      (wide_run frodo_ride_copy v).zf = some (decide (v.regs 9#4 = 168#64)) := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  dsimp only at h14 h13
  rw [file16_eta r, h14, h13]
  wide_eval frodo_ride_copy [load_store, show (sign_ext 168#32 : BitVec 64) = 168#64 by decide,
    and_true]
  have hl := fun o => @inside_offset [(s, 5248)] s _ (.head _) o 8
  have hs := fun o => @inside_offset [(s, 200), (q, 136)] s _ (.head _) o 8
  have hq := fun o => @inside_offset [(s, 200), (q, 136)] q _ (.tail _ (.head _)) o 8
  iterate 8 refine ride_grown_store (hs _ (by decide)) (ride_grown_load (hl _ (by decide)) ?_)
  iterate 16 refine ride_grown_store (hq _ (by decide)) (ride_grown_store (hs _ (by decide))
    (ride_grown_load (hl _ (by decide)) ?_))
  exact ride_grown_store (inside_start (.tail _ (.head _)) (by decide)) (ride_grown_store
    (inside_start (.head _) (by decide)) (ride_grown_load (hl _ (by decide)) ride_grown_refl))

/-- The last record goes to the first, and 17 words of it to the block. -/
theorem ride_copy_run (v : wide_state) (h14 : v.regs 14#4 = s) (h13 : v.regs 13#4 = q)
    (hno : no_overlap (s, 5248) (q, 136)) (hS : ride_holds (s + 4992#64) S v.mem) :
    ride_holds s S (wide_run frodo_ride_copy v).mem ∧ ∀ l, l < 17 →
      load64 (q + BitVec.ofNat 64 (8 * l)) (wide_run frodo_ride_copy v).mem = nth l S := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  dsimp only at h14 h13 hS
  have hw : ∀ o, 4992 ≤ o ∧ o % 8 = 0 ∧ o < 5192 →
      load64 (s + BitVec.ofNat 64 o) m = nth (o / 8 - 624) S := fun o ho => by
    rw [← hS _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      show 4992 + 8 * (o / 8 - 624) = o by omega]
  rw [file16_eta r, h14, h13]
  wide_eval frodo_ride_copy [load_store]
  simp (disch := decide) only [hw, Nat.reduceDiv, Nat.reduceSub]
  simp only [ride_holds, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
    Nat.reduceMul, BitVec.add_zero, load_store, and_self]

/-- Four more words go to the block. -/
theorem ride_more_run (v : wide_state) (h14 : v.regs 14#4 = s) (h13 : v.regs 13#4 = q)
    (hno : no_overlap (s, 5248) (q, 168)) (hS : ride_holds s S v.mem) :
    ride_grown [(s, 5248)] [(q + 136#64, 32)] v.ev (wide_run frodo_ride_more v).ev ∧
      ∀ l, l < 4 → load64 (q + BitVec.ofNat 64 (8 * (17 + l)))
        (wide_run frodo_ride_more v).mem = nth (17 + l) S := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  dsimp only at h14 h13 hS
  rw [file16_eta r, h14, h13]
  wide_eval frodo_ride_more [load_store]
  simp (disch := decide) only [hS.at, Nat.reduceDiv]
  constructor
  · repeat first
      | exact ride_grown_refl
      | refine ride_grown_load (inside_offset List.mem_cons_self (by decide)) ?_
      | refine ride_grown_store (ride_inside (by decide)) ?_
  · simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
      Nat.reduceMul, Nat.reduceAdd, load_store, and_self]

end lists

end FrodoAsm.X86
