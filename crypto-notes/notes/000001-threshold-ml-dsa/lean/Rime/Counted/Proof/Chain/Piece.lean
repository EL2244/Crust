import Quantum.Proof.WalkChainRuleCut
import Rime.Counted.Proof.Chain.Sound
import Rime.Counted.Proof.Chain.Up
import Rime.Counted.Proof.Library.Programs.LawAt
import Rime.Proof.Shake.TurnString
open Cost Rime.Counted.Library.Programs Rime.Counted.Library.Tables
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted
open Classical Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
open Function
variable {x : Caps} {D : Val → PMF ℤ} {y : Prices} {i : ℕ} {E : Library} {φ : Fees} {Q' : Type} {R' : Q' → Type}

theorem wire_wired : Model.Wired (wire (ρ := x.ρ) (W₀ := x.W₀) (k := x.k) x.suite) := by
  have i (n) : Function.Injective (B.bytes (n := n)) := List.ofFn_injective
  have l (n) (y : B n) : y.bytes.length = n := List.length_ofFn
  exact ⟨⟨i 2592, i 1568, i 1568, l 2592, l 1568⟩, l 1568, Or.inl (Eq.refl _)⟩
theorem length_move {G : Setting} {T : Signer G} {C : Whole.Coding T} (f : C.w.Fits) (τ) (z : Bytes) : (moveString C τ z).length = z.length :=
  Shake.moveString_length f
theorem move_length (τ) (z : Bytes) : (moveString x.C τ z).length = z.length := length_move (wire_wired (x := x)).1 τ z
theorem moved_size (θ : Ghost x) (z : Hash) : (code (moved θ z)).size = (code z).size := by
  cases z with
  | inl => rfl
  | inr z =>
    change _ + (code (moveString x.C θ.τ z)).size + 1 = _ + (code z).size + 1
    rw [Cost.Met.bytes_size, Cost.Met.bytes_size, move_length]
theorem move_short (row : x.ρ ∈ Rime.rows) (τ) {z : Bytes} (h : z.length < 128) : moveString x.C τ z = z :=
  Shake.moveString_off fun d => by
    have := Shake.described_long (wire_wired (x := x)).1 ((by decide : ∀ ρ ∈ Rime.rows, 0 < ρ.n) _ row) d; omega
theorem move_id (z : Bytes) : moveString x.C 1 z = z := Shake.moveString_one (wire_wired (x := x)).1
theorem pieceAt_inj (θ : Ghost x) : Injective (pieceAt θ)
  | .str a, .str b, h => by rw [Shake.moveString_inj (wire_wired (x := x)).1 (Inj.out (α := Bytes) (Prod.mk.inj h).2)]
  | .xof a, .xof b, h => by rw [Inj.out (α := Bytes) (Prod.mk.inj h).2]
  | .long a, .long b, h => by rw [(pair.inj (Prod.mk.inj h).2).2]
  | .bits a n, .bits b m, h => by
    obtain ⟨rfl, e⟩ := pair.inj (Prod.mk.inj h).2
    rw [show n = m by have := num.inj e; omega]
  | .str _, .long _, h | .long _, .str _, h => Val.noConfusion (Prod.mk.inj h).2
  | .str _, .xof _, h | .str _, .bits .., h | .xof _, .str _, h | .xof _, .long _, h | .xof _, .bits .., h | .long _, .xof _, h
  | .long _, .bits .., h | .bits .., .str _, h | .bits .., .xof _, h | .bits .., .long _, h => absurd (Prod.mk.inj h).1 (by decide)
theorem bytes_of_code {n : ℕ} (o : B n) : Library.Tables.bytesOf (code o) = o := funext fun i => Fin.ext (by
  have l := body_lt (List.ofFn o); have g := body_getD (List.ofFn o) i
  rw [List.length_ofFn] at l
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn] at g
  change pack (List.ofFn o) / 256 ^ i.val % 256 = _
  obtain ⟨d, e⟩ : ∃ d, n = i + 1 + d := ⟨n - i - 1, by omega⟩
  rw [pack_eq, List.length_ofFn, ← g, pow8, show 2 ^ (8 * n) = 2 ^ (8 * i.val) * (256 * 2 ^ (8 * d)) by
    rw [show 8 * n = 8 * i + (8 + 8 * d) by omega, pow_add, pow_add]; rfl, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]; rfl)
theorem piece_law (l : Lends E x φ) (θ : Ghost x) : ∀ z, (E.law (pieceAt θ z).1 (pieceAt θ z).2).map (pieceOf x.L z) = Piece.law x.L z
  | .str _ | .long _ => by
    change (E.law 3 _).map Library.Tables.bytesOf = unif (B x.L)
    rw [(l.str _).1, PMF.map_comp, show Library.Tables.bytesOf ∘ code = id from funext bytes_of_code, PMF.map_id]
  | .xof _ => by
    change (E.law 2 _).map Library.Tables.bytesOf = unif (B 1344)
    rw [(l.xof _).1, PMF.map_comp, show Library.Tables.bytesOf ∘ code = id from funext (bytes_of_code (n := 1344)), PMF.map_id]
  | .bits k n => @At.law_bytes E l.toFlips n _ inferInstance k
def plain (x : Caps) : Ghost x := ⟨1, fun _ => none⟩
theorem piece_turns (l : Lends E x φ) : Turns E (Piece.law x.L) pieceAt (pieceOf x.L) (plain x) turns where
  inj := pieceAt_inj
  law := piece_law l
  fix θ
    | .str z, h => by
      have : z.length < 128 := by simpa [turns] using h
      simp only [pieceAt, move_short l.row _ this]
    | .xof _, _ | .long _, _ | .bits .., _ => rfl
  turn θ
    | .str z, h => ⟨.str (moveString x.C θ.τ⁻¹ z), by simpa [turns, move_length] using h, by simp only [pieceAt, plain, inv_one, move_id]⟩
theorem Turns.beside {Z Z₀ Θ : Type} {V : Z → Type} {V₀ : Z₀ → Type} [IsEmpty Z₀] {ν e m θ₀ bad} (h : Turns (Θ := Θ) (V := V) E ν e m θ₀ bad)
    (ν₀ : (z : Z₀) → PMF (V₀ z)) (e₀ : Θ → Z₀ → ℕ × Val) (n₀) : Turns (V := Two V₀ V) E (laws ν₀ ν) (fun θ => Sum.elim (e₀ θ) (e θ)) (joint n₀ m) θ₀
      (Sum.elim (fun _ => false) bad) where
  inj θ := fun | .inl a, _, _ | _, .inl a, _ => isEmptyElim a | .inr _, .inr _, u => congrArg _ (h.inj θ u)
  law θ := fun | .inl a => isEmptyElim a | .inr z => h.law θ z
  fix θ := fun | .inl a, _ => isEmptyElim a | .inr z, u => h.fix θ z u
  turn θ := fun | .inl a, _ => isEmptyElim a | .inr z, u => let ⟨z', a, b⟩ := h.turn θ z u; ⟨.inr z', a, b⟩
abbrev low (θ : Ghost x) (E : Library) (R' : Q' → Type) [Cost.Data Q'] [∀ z, Cost.Data (R' z)] := Port.low E R' (2 ^ 23) (pieceAt θ) (pieceOf x.L)
theorem join_low [Cost.Data Q'] [∀ z, Cost.Data (R' z)] {Q Z Z' : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {U : Port Q R} {k ρ : ℕ} {e n e' n'} :
    (onto (V := V) E U k e n).join (Port.low (V := V') E R' ρ e' n') = Port.low E R' ρ (Sum.elim e e') (joint n n') := by
  unfold Port.join onto Port.low; congr 1 <;> funext z <;> rcases z with _ | _ | _ <;> rfl

def Prices.bit (y : Prices) : ℕ := y.g / 1088 + 1
theorem blocks_bit (y : Prices) (n : ℕ) : y.g * (n / 1088) ≤ y.bit * n := by
  have a : n / 1088 * 1088 ≤ n := Nat.div_mul_le_self ..
  have b : y.g ≤ y.bit * 1088 := by unfold Prices.bit; omega
  calc y.g * (n / 1088) ≤ y.bit * 1088 * (n / 1088) := Nat.mul_le_mul_right _ b
    _ = y.bit * (n / 1088 * 1088) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ a
theorem toll_le (y : Prices) {s n p q : ℕ} (h : s - 1 ≤ n + 1088) (l : p ≤ q) : y.g * ((s - 1) / 1088 + p) ≤ (q + 1) * y.g + y.bit * n := by
  have a := blocks_bit y n
  have b := Nat.mul_le_mul_left y.g (show (s - 1) / 1088 + p ≤ n / 1088 + (q + 1) by omega)
  rw [Nat.mul_add y.g (n / 1088), Nat.mul_comm y.g (q + 1)] at b; omega
theorem perms_xof : perms x 0 .all = 8 := (by decide : (10753 + 1344 - 2) / 1344 = 8)
theorem perms_out : perms x 2 .all = 2 := (by decide : (2049 + 1088 - 2) / 1088 = 2)
theorem tolls_env {p : ℕ} (hp : perms x 1 .all ≤ p) (big : p * y.g ≤ φ.big) (call : 8 * y.g ≤ φ.call) (cell : y.g ≤ φ.cell) (bit : y.bit ≤ φ.bit) :
    Tolls (library x D y i) φ := by
  have key (s q : ℕ) : y.g * ((s - 1) / 1088 + q) ≤ q * y.g + φ.bit * s := by
    have := blocks_bit y s; have := Nat.mul_le_mul_right s bit
    have := Nat.mul_le_mul_left y.g (show (s - 1) / 1088 ≤ s / 1088 by omega)
    rw [Nat.mul_add, Nat.mul_comm q]; omega
  refine ⟨fun v => (key v.size (perms x 1 .all)).trans ?_, fun v => (key v.size (perms x 0 .all)).trans ?_, fun k n l => ?_⟩
  · have := Nat.mul_le_mul_right y.g hp; omega
  · rw [perms_xof]; omega
  · have s : (8 * n).size ≤ 35 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul_right k.size bit; have := Nat.mul_le_mul_left (n / 136 + 2) cell
    refine (toll_le y (n := k.size) (p := 8 * n / 1088 + 1) (q := n / 136 + 1) (by simp only [Val.size]; omega) (by omega)).trans ?_
    change (n / 136 + 2) * y.g + _ ≤ _; omega
section
variable [Cost.Data Q'] [∀ z, Cost.Data (R' z)] {θ : Ghost x}
theorem lands_of {U : Port Q' R'} (h : ∀ z u, U.call z u → u = .inl (code z) ∧ E.toll u ≤ U.fee z + 70)
    (r : ∀ z a, (code a).size ≤ 2 ^ 23 → U.reply z a (code a)) : Lands (onM θ E U idM) (low θ E R')
  | .inl z, u, c => ⟨(h z u c).1, by rintro a _ ⟨rfl, l⟩; exact r z a l, by
      have := (h z u c).2; rw [(h z u c).1] at this; exact this⟩
  | .inr _, _, c => ⟨c, fun _ _ => id, le_rfl⟩
theorem lands_game {b : ℕ} (hi : i = 1 ∨ i = 2) (h : y.ζ ≤ φ.req) : Lands (onM θ (library x D y i) (gamePort R' b φ) idM) (low θ (library x D y i) R') :=
  lands_of (fun z u c => ⟨c.1, by
    rw [c.1]; change ite _ _ y.ζ ≤ φ.req + 70; rw [if_neg (by omega)]; omega⟩) fun _ _ _ => rfl
end
theorem lands_nothing {θ : Ghost x} : Lands (onM θ E nothing idM) (low θ E Nothing) := lands_of (fun z => z.elim) fun z => z.elim
theorem lands_fips {θ : Ghost x} (call : 3 * y.g ≤ φ.call) (bit : y.bit ≤ φ.bit) :
    Lands (onM θ (library x D y 4) (fipsPort φ) idM) (low θ (library x D y 4) fun _ : Bytes => Out) :=
  lands_of (fun z u c => ⟨c.1, by
    have := toll_le y (s := (code z).size) (n := (code z).size) (by omega) (perms_out (x := x)).le
    have := Nat.mul_le_mul_right (code z).size bit
    rw [c.1]; change y.g * (_ + perms x 2 .all) ≤ φ.call + φ.bit * _ + 70; omega⟩) fun _ _ _ => rfl
theorem lands_signs {θ : Ghost x} {p : ℕ} (hp : perms x 1 .all ≤ p) (l : 8 ≤ p) (call : (p + 1) * y.g ≤ φ.call) (bit : y.bit ≤ φ.bit)
    (req : y.ζ ≤ φ.req) : Lands (onM θ (library x D y 0) (signsPort x φ) idM) (low θ (library x D y 0) (Signs x.L Bytes)) :=
  lands_of (fun z u c => ⟨c.1, by
    rw [c.1]
    rcases z with z | z
    · have a : perms x (code (Sum.inl z : Hash ⊕ Signed × Key)).snd.fst.nat .all ≤ p := by cases z; exacts [perms_xof.le.trans l, hp]
      have := toll_le y (s := (code (Sum.inl z : Hash ⊕ Signed × Key)).size) (n := (code z).size)
        (by change 1 + (code z).size + 1 - 1 ≤ _; omega) a
      have := Nat.mul_le_mul_right (code z).size bit
      change ite _ _ _ ≤ φ.call + φ.bit * _ + 70; rw [if_pos (.inr ⟨rfl, rfl⟩), if_neg (by decide)]; omega
    · change ite _ _ y.ζ ≤ φ.req + 70; rw [if_neg (by simp [code, Val.fst])]; omega⟩)
    fun z a l => by cases z; exacts [rfl, ⟨rfl, l⟩]
end Rime.Counted
