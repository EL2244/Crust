import Rime.Counted.Proof.Bytes.Stub
import Rime.Counted.Proof.Forgery.Twin
import Rime.Counted.Proof.Outer.Base
open Cost Rime.Counted.Library.Tables
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Forgery
open Classical Finset Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs)
open Cost.Data (code)
open Rime.Counted.Outer
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {δ : ℝ≥0∞} {vk : Keys x.ρ x.W} {t : Val}

abbrev below (E : Library) (x : Caps) (φ : Fees) :=
  Chain.onto E (signsPort x φ) 64 (pieceAt (x := x) ⟨1, fun _ => none⟩) (pieceOf x.L)
class Tolled (E : Library) (φ : Fees) : Prop where
  long : ∀ k, E.toll (.inr (3, pair (num 0) k)) ≤ φ.call + φ.bit * k.size
  bits : ∀ k n, n < 2 ^ 32 → E.toll (.inr (1, pair k (num (8 * n)))) ≤ (n / 136 + 2) * φ.cell + φ.bit * k.size
def tolls (φ : Fees) : Fees := { φ with
  call := φ.call + 3 * φ.bit + 2 ^ 8, big := φ.call + 3 * φ.bit + 2 ^ 23 + 2 ^ 8, cell := φ.cell + 2 ^ 13, bit := φ.bit + 2 }
def lowFees (φ : Fees) : Fees := { φ with
  call := φ.call + (2 ^ 15 + 3) * φ.bit + (lightWork + 2 ^ 23 + 2 ^ 17), big := 30 * φ.call + (2 ^ 22 + 90) * φ.bit + (heavyWork + 2 ^ 25)
  cell := 2 * φ.cell + 2 ^ 10 * φ.bit + (cellWork + 2 ^ 15), bit := φ.bit + (bitWork + 2), long := φ.long + (bitWork + 2) * φ.β }
theorem pays (φ : Fees) : Pays (lowFees φ) (tolls φ) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [lowFees, tolls] <;> omega
theorem lends_low [h : Lends E x φ] : Lends E x (lowFees φ) :=
  { h with long := ⟨by have := h.long.1; simp only [lowFees]; nlinarith, h.long.2⟩ }

theorem bytes_code {n : ℕ} (o : B n) : Library.Tables.bytesOf (code o) = o := funext fun i => Fin.ext (by
  have l := body_lt (List.ofFn o); have g := body_getD (List.ofFn o) i
  rw [List.length_ofFn] at l
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn] at g
  change pack (List.ofFn o) / 256 ^ i.val % 256 = _
  obtain ⟨d, e⟩ : ∃ d, n = i + 1 + d := ⟨n - i - 1, by omega⟩
  rw [pack_eq, List.length_ofFn, ← g, pow8, show 2 ^ (8 * n) = 2 ^ (8 * i.val) * (256 * 2 ^ (8 * d)) by
    rw [show 8 * n = 8 * i + (8 + 8 * d) by omega, pow_add, pow_add]; rfl, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]; rfl)
theorem bytes_bits {n k : ℕ} (h : k < 2 ^ (8 * n)) : num (k + 1 * 2 ^ (8 * n)) = code (Library.Tables.bytesOf (num k) : B n) := by
  have e : (Library.Tables.bytesOf (num k) : B n) = Cost.bytesOf n k := funext fun i => Fin.ext (by simp [Library.Tables.bytesOf, Val.nat, pow8])
  change _ = num (pack _)
  rw [e, pack_eq, body_bytesOf h, List.length_ofFn, one_mul]
abbrev keyC : Code := .comp .snd .snd
abbrev offCode : Code := pick (.comp .fst .snd) [.num 0,
  .comp (ap .add .snd (ap .shl (.num 1) (.comp .snd .fst))) (.pair keyC (.comp (.keep 1) keyC)),
  .comp .ask (.pair (.num 0) (.pair (.num 0) keyC)),
  .ite (ap .bits keyC (.num 0)) (.comp .ask (.pair (.num 0) (.pair (.num 1) keyC))) (.comp (.keep 3) keyC)] 0
theorem off_vias [h : Lends E x φ] [T : Tolled E φ] :
    Vias E δ (piecePort ⟨1, vk⟩ (most x φ) (tolls φ)) (below E x φ) t (sendOff x) offCode := by
  refine Vias.of (fun _ _ hc => by cases hc.1) fun p u ⟨e, hs, hf⟩ => ?_
  obtain rfl := Sum.inl.inj e
  cases p with
  | str y =>
    have m : Shake.moveString x.C (1 : Equiv.Perm (B 2592))⁻¹ y = y := move_one x h.row y
    simp only [pieceAt, m] at hs ⊢
    have s := size_pack y
    have s' : (code y).size = 8 * y.length + 2 := Cost.Met.bytes_size y
    refine ⟨_, Ex.pick (k := 3) (m := 3) rfl rfl (n := 2 * (code y).size + hashFee φ ((code y).size + 3) + 100) ⟨?_⟩, ?_⟩
    · change Sim _ _ _ _ (Prog.bind (if num (pack y).size = num 0 then _ else _) _)
      rw [if_neg (by simp [s])]
      exact .ask ⟨rfl, by change 1 + (2 + (code y).size + 1) + 1 ≤ _; omega, nofun⟩ fun r w hr => .ret ⟨hr, by
        change _ + (0 + (hashFee φ (2 + (code y).size + 1) + 64 + 6)) ≤ _
        rw [show 2 + (code y).size + 1 = (code y).size + 3 by omega]
        simp only [Op.run, Val.size, Val.fst, Val.snd, code, Val.nat, Nat.size_zero, Nat.size_one] at *; omega⟩
    · simp only [piecePort, pieceAt, m, pieceFee, tolls, hashFee, show Nat.size 3 = 2 from rfl]; ring_nf; omega
  | xof y =>
    refine ⟨_, Ex.pick (k := 2) (m := 3) rfl rfl (n := (code y).size + hashFee φ ((code y).size + 2) + 100) ⟨?_⟩, ?_⟩
    · exact .ask ⟨rfl, by change 1 + (1 + (code y).size + 1) + 1 ≤ _; change (code y).size ≤ _ at hs; omega, nofun⟩ fun r w hr => .ret ⟨hr, by
        change _ + (0 + (hashFee φ (1 + (code y).size + 1) + 64 + 6)) ≤ _
        rw [show 1 + (code y).size + 1 = (code y).size + 2 by omega]
        simp only [Val.size, Val.snd, Nat.size_zero, pieceAt]; omega⟩
    · simp only [piecePort, pieceAt, pieceFee, tolls, hashFee, show Nat.size 2 = 2 from rfl]; ring_nf; omega
  | long k =>
    have := Witness.reach_le x h.row; have := T.long k; have := (h.str (pair (num 0) k)).2
    refine ⟨_, Ex.pick (k := 3) (m := 3) rfl rfl (n := 2 * k.size + φ.call + φ.bit * k.size + 2 ^ 23 + 30) ⟨?_⟩, ?_⟩
    · change Sim _ _ _ _ (Prog.bind (if num 0 = num 0 then _ else _) _)
      rw [if_pos rfl]
      refine .ask rfl fun r w ⟨a, b⟩ => .ret ⟨?_, ?_⟩
      · change w ∈ (E.law 3 _).support at b
        rw [(h.str _).1] at b
        obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 b
        exact congrArg code ((bytes_code o).symm.trans a.symm)
      · change _ + (0 + E.toll (.inr (3, pair (num 0) k))) ≤ _
        simp only [Op.run, Val.size, Val.fst, Val.snd, Val.nat, Nat.size_zero, pieceAt]; omega
    · simp only [piecePort, pieceAt, pieceFee, tolls, Val.size, Nat.size_zero, show Nat.size 3 = 2 from rfl]; ring_nf; omega
  | bits k n =>
    have hn : n < 2 ^ 16 := hf
    have := T.bits k n (by omega); have f := (h.bits (pair k (num (8 * n)))).2
    have := Nat.size_le.2 (show 8 * n < 2 ^ 19 by omega)
    refine ⟨_, Ex.pick (k := 1) (m := 3) rfl rfl (n := 2 * k.size + (n / 136 + 2) * φ.cell + φ.bit * k.size + 32 * n + 100) ⟨?_⟩, ?_⟩
    · refine .ask rfl fun r w ⟨a, b⟩ => ?_
      change w ∈ (E.law 1 _).support at b
      rw [(h.bits _).1] at b
      obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 b
      have lo : o.val < 2 ^ (8 * n) := o.isLt
      have := Nat.size_le.2 lo
      refine .ret ⟨(bytes_bits lo).trans (congrArg code a.symm), ?_⟩
      change _ + (0 + E.toll (.inr (1, pair k (num (8 * n))))) ≤ _
      simp only [Op.run, Val.size, Val.fst, Val.snd, Val.nat, Nat.size_one, one_mul, Nat.size_pow, pieceAt] at *; omega
    · simp only [piecePort, pieceAt, pieceFee, tolls, Val.snd, Val.fst, Val.nat, Nat.size_one, show 8 * n / 1088 = n / 136 by omega]
      ring_nf; omega
def lowCode (x : Caps) : Code := .comp (.comp .fst (.serve (box_way x false).code (viaHost offCode))) (.pair .id (.num 0))
instance : Sized (lowCode x) (2 ^ 22 + 200) := ⟨by
  have : (box_way x false).code.size ≤ 2 ^ 22 := (box_way x false).choose_spec.2
  simp only [lowCode, offCode, pick, Code.size, Nat.size_zero, Nat.size_one, Nat.reduceAdd, show Nat.size 2 = 2 from rfl, show Nat.size 3 = 2 from rfl]; omega⟩
theorem low_ex [h : Lends E x φ] [T : Tolled E φ] {z v} (hc : (lowPort ⟨1, vk⟩ (lowFees φ)).call z (.inl v)) :
    Cost.Ex E δ (below E x φ) v (low x z) ((lowPort ⟨1, vk⟩ (lowFees φ)).reply z) (lowCode x) ((lowPort ⟨1, vk⟩ (lowFees φ)).fee z - 50) := by
  have := lends_low (h := h)
  have k := Sim.port (δ' := δ) zero_le (fun _ _ h => ⟨h, rfl, fun _ _ => id⟩) ((box_way x false).spec E (lowFees φ) ⟨1, vk⟩ _ (pays φ) z v hc)
  refine ⟨(Sim.via (off_vias (h := h) (vk := vk) (t := num 0)) k).right _ ?_⟩
  rintro a y g ⟨y', g', ⟨h1, h2⟩, h3, h4⟩
  exact ⟨h3 ▸ h1, by simp only [Nat.size_zero]; omega⟩
end Rime.Counted.Forgery
