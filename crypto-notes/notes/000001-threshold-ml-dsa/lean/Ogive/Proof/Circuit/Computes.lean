import Ogive.Proof.Circuit.Number
import Ogive.Proof.Circuit.Ends
import Ogive.Proof.Circuit.Forms
import Ogive.Proof.Attempt.Verdicts
/-! # The circuit on plain bits -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common

/-- Lines 7 to 10, on the wires e. -/
def Rest (nb : ℕ) (e : List Wire) : Build Outputs := do
  let x ← Start nb; let y ← Adder x.2 e true
  pure ⟨e, x.1, ← Ends nb x.2 y.1 y.2⟩
theorem Point.rest_wp (e : Point) (k nb : ℕ) (w : List Wire) : e.Wp (Rest nb w) k fun x _ => w.length = nb → 2 ≤ nb → nb ≤ 8 →
    let r := (∑ g', numeral nb fun j => e.R g' (k + j) e.n) % 2 ^ nb
    ∀ v < 2 ^ nb, e.ev (At x.b v) = bit (r ≤ v) + bit ((r + e.num w) % 2 ^ nb < v) + bit (2 ^ nb ≤ r + e.num w) := by
  refine (e.start_wp k nb).bind fun x k₂ => (e.adder_wp k₂ x.2 w true).bind fun y k₃ => (e.ends_wp k₃ nb x.2 y.1 y.2).bind fun b _ => Point.Wp.ret ?_
  intro hb hy hx lw h2 h8 r v hv
  obtain ⟨rfl, lx, hx⟩ := hx h2
  obtain ⟨rfl, ly, c, sum, hc⟩ := hy (by omega)
  have lt : e.num y.1 < 2 ^ nb := lx ▸ ly ▸ numeral_lt _ _
  rw [lx, ← lw, ← Point.num, lw] at sum
  rw [hb lx (ly.trans lx) h8 v hv, hc rfl, show r = _ from hx.symm, ← sum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl
  · simp [bit, lt]
  · simp [bit, show (1 : ZMod 2).val = 1 from rfl]
theorem Shaped.sizes {ρ : Row} (h : Shaped ρ) : ρ.g ≤ 4 ∧ ρ.g ≤ ρ.bits ∧ 1 ≤ ρ.links ∧ (∀ i < 2 ^ ρ.g, (Alias.of (lowMasses ρ.g)).alias.getD i 0 < 2 ^ ρ.g) ∧
    2 ≤ ρ.bits ∧ ρ.bits ≤ 8 ∧ ρ.lo < ρ.G := by
  unfold Row.links Row.lo Row.G
  rcases h.cases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp only [a, b, c, Ints.Kit.table_three.2, Ints.Kit.table_four.2] <;> decide
/-- Lines 1 to 6 on a row. -/
def first (ρ : Row) : List Wire × Circuit := (Number ρ.g ρ.bits ρ.a (Alias.of (lowMasses ρ.g)).thr (Alias.of (lowMasses ρ.g)).alias).run ⟨0, []⟩
theorem first_eq (ρ : Row) : (Number ρ.g ρ.bits ρ.a (Alias.of (lowMasses ρ.g)).thr (Alias.of (lowMasses ρ.g)).alias).run ⟨0, []⟩ = first ρ := rfl
theorem run_bind {α β : Type} (x : Build α) (f : α → Build β) (C : Circuit) : (x >>= f).run C = (f (x.run C).1).run (x.run C).2 := rfl
theorem kit_eq (g nb a thr al) : Kit g nb a thr al = Number g nb a thr al >>= Rest nb := by unfold Kit Rest; rfl
theorem rest_e (nb w C) : ((Rest nb w).run C).1.e = w := by rw [Rest, run_bind, run_bind, run_bind]; rfl
theorem made_eq (ρ : Row) : (Rest ρ.bits (first ρ).1).run (first ρ).2 = made ρ ∧ (first ρ).1 = (outputs ρ).e ∧ (first ρ).2.size = early ρ := by
  have a : (Rest ρ.bits (first ρ).1).run (first ρ).2 = made ρ := by rw [made, kit_eq, run_bind, first_eq]
  exact ⟨a, by rw [outputs, ← a, rest_e], by rw [early, first_eq]⟩
attribute [local irreducible] made first early Number Rest Alias.of
variable {ρ : Row} (h : Shaped ρ) {J : ℕ} (R : Fin 3 → ℕ → Bits J) (n : Fin J)
include h
/-- The point of the values on plain bits. -/
abbrev clear (ρ : Row) (R : Fin 3 → ℕ → Bits J) (n : Fin J) : Point := ⟨J, R, (((circuit ρ).plain R).getD · 0), n, fun _ => True⟩
theorem number_clear : (first ρ).2.rands = ρ.g + 80 + ρ.links ∧ (outputs ρ).e.length = ρ.bits ∧ (clear ρ R n).num (outputs ρ).e = drawn ρ R n + ρ.lo := by
  obtain ⟨h4, hg, hnc, hal, -⟩ := h.sizes
  have a := (clear ρ R n).rest_wp _ ρ.bits (first ρ).1 (first ρ).2 rfl
  have b := (clear ρ R n).number_wp 0 ρ.g ρ.bits ρ.a (Alias.of (lowMasses ρ.g)).thr (Alias.of (lowMasses ρ.g)).alias (nc := ρ.links) rfl ⟨0, []⟩ rfl
  rw [(made_eq ρ).1] at a; rw [first_eq, (made_eq ρ).2.1] at b
  obtain ⟨k, len, num⟩ := (b (a fun t ht _ => (counts ρ h).1.plain R t ht).1).2.2 (fun _ _ => trivial) h4 hg hnc hal
  simp only [zero_add] at k num
  refine ⟨k, len, ?_⟩
  rw [num, drawn, Row.number, Row.lo, mul_add, ← add_assoc, Fin.val_ofNat, Nat.mod_eq_of_lt (numeral_lt _ _)]; rfl
/-- The verdict bits follow the number that the wires e hold, if the gates of lines 7 to 10 meet their equations. -/
theorem verdict_of {z : ℕ → Bits J} {good : ℕ → Prop} (H : Point.Holds ⟨J, R, z, n, good⟩ (circuit ρ)) (hg : ∀ t, early ρ ≤ t → good t) {E : ℕ}
    (hE : Point.num ⟨J, R, z, n, good⟩ (outputs ρ).e = E + ρ.lo) (v : ρ.Circle) :
    Wire.value R z (At (outputs ρ).b v.val) n = ρ.verdict E (∑ g, mask ρ (R g) n) v := by
  obtain ⟨-, -, -, -, h2, h8, hlo⟩ := h.sizes
  obtain ⟨k, len, -⟩ := number_clear h R n
  have a := Point.rest_wp ⟨J, R, z, n, good⟩ _ ρ.bits (first ρ).1 (first ρ).2 k
  rw [(made_eq ρ).1, (made_eq ρ).2.1, (made_eq ρ).2.2] at a
  have lt : E + ρ.lo < ρ.G := hE ▸ (numeral_lt _ _).trans_eq (congrArg (2 ^ ·) len)
  have r : (∑ g, mask ρ (R g) n).val = (∑ g, numeral ρ.bits fun j => R g (ρ.g + 80 + ρ.links + j) n) % 2 ^ ρ.bits := by
    simp only [mask, ← Nat.cast_sum, ZMod.val_natCast, (forms ρ h).masks]
    exact congrArg (· % _) (sum_congr rfl fun g _ => numeral_congr fun j hj => by rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_range', one_mul])
  rw [(verdicts ρ _ _ hlo (by unfold Row.hi; omega)).1 v, r, add_assoc _ E, ← hE]
  refine ((a H).2.2 hg len h2 h8 v.val (ZMod.val_lt v)).trans ?_
  simp only [bit, decide_eq_true_eq]
omit h in
theorem computes : Computes := fun ρ h _ R n => let ⟨_, len, E⟩ := number_clear h R n
  ⟨len ▸ E, verdict_of h R n (fun t ht _ => (counts ρ h).1.plain R t ht) (fun _ _ => trivial) E⟩
end Ogive.Wires
