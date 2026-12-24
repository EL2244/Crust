import Model.Sign.CircLess
set_option linter.unusedSectionVars false
namespace Sig.Circ
open Lean.Grind

def firstTwo (g : Nat → Bool) : Option (Nat × Nat) :=
  match (List.range 6).filter g with
  | c0 :: c1 :: _ => some (c0, c1)
  | _ => none

theorem forall_lt_six {p : Nat → Prop} : (∀ c, c < 6 → p c) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 := by
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
      h 5 (by decide)⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ c hc
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem firstTwo_spec (g : Nat → Bool) :
    (∀ c0 c1, firstTwo g = some (c0, c1) → c0 < c1 ∧ c1 < 6 ∧ g c0 = true ∧ g c1 = true ∧
      ∀ c, c < 6 → c < c1 → g c = true → c = c0) ∧
    (firstTwo g = none ↔ ∀ c, c < 6 → ∀ c', c' < 6 → g c = true → g c' = true → c = c') := by
  have hr : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
  simp only [firstTwo, hr, forall_lt_six, List.filter]
  cases h0 : g 0 <;> cases h1 : g 1 <;> cases h2 : g 2 <;> cases h3 : g 3 <;> cases h4 : g 4 <;>
    cases h5 : g 5 <;> simp [*]

section ring
variable {R : Type _} [CommRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def kgCand {α : Type _} (β : Nat → α) (c : Nat) : Nat → α := drop (30720 + 44 * c) β

def kgGoodBit (junk : Nat → R) (β : Nat → R) (c : Nat) : R := less junk (kgCand β c) 𝐏ₙ 22 5

def round16 (junkA junkB : Nat → R) (ρ : Nat → R) (o cap : Int) : R :=
  let A := (Segs.init ρ (o + 1).toNat 22).steps junkA 4
  let B := (Segs.init ρ ((o - cap) % 𝐏).toNat 22).steps junkB 4
  A.eq 0 * A.lt 1 + (- B.eq 0) * B.lt 1 + A.lt 0 - B.lt 0 + iv (o < cap)

theorem two_segments (junk : Nat → R) {ρ : Nat → R} {b : Nat → Bool} (bd : Nat)
    (h : ∀ j, j < 44 → ρ j = bit (b j)) (hb : bd < 2 ^ 44) :
    let A := (Segs.init ρ bd 22).steps junk 4
    A.n = 2 ∧ A.lt 0 + A.eq 0 * A.lt 1 = iv (numN b 44 < bd) := by
  intro A
  have hn : A.n = 2 := by rw [Segs.steps_n]; show segCount 22 4 = 2; decide
  have hv : A.val = iv (numN b 44 < bd) := by
    rw [Segs.val_steps]
    have := Segs.valFrom_init (β := ρ) bd 22 h 22 0 rfl
    rwa [Nat.mod_eq_of_lt (a := bd) (b := 4 ^ 22) hb] at this
  refine ⟨hn, ?_⟩
  rw [← hv, Segs.val, hn]
  simp only [Segs.valFrom]; grind

theorem round16_correct (junkA junkB : Nat → R) {ρ : Nat → R} {b : Nat → Bool}
    (h : ∀ j, j < 44 → ρ j = bit (b j)) (hr : numN b 44 < 𝐏ₙ) (x cap : Int) (hc : 0 ≤ cap ∧ cap < 𝐏) :
    round16 junkA junkB ρ (tbOpen x (numN b 44)) cap = iv (x % 𝐏 ≤ cap) := by
  have ho : 0 ≤ tbOpen x (numN b 44) ∧ tbOpen x (numN b 44) < 𝐏 := by unfold tbOpen; omega
  have hA := (two_segments junkA (tbOpen x (numN b 44) + 1).toNat h (by omega)).2
  have hB := (two_segments junkB ((tbOpen x (numN b 44) - cap) % 𝐏).toNat h (by omega)).2
  have ht := congrArg (fun z : Int => (z : R)) (testBit_eq x cap (numN b 44) (by omega) hc)
  simp only [testBitVal, Ring.intCast_add, Ring.intCast_sub, intCast_iv] at ht
  rw [iv_congr (p' := (numN b 44 : Int) < tbOpen x (numN b 44) + 1) (by omega)] at hA
  rw [iv_congr (p' := (numN b 44 : Int) < (tbOpen x (numN b 44) - cap) % 𝐏) (by omega)] at hB
  rw [← ht, ← hA, ← hB]
  simp only [round16]; grind

variable [IsCharP R 𝐏ₙ]

theorem bit_inj {a b : Bool} (h : (bit a : R) = bit b) : a = b := by
  rw [← natCast_toNat, ← natCast_toNat, IsCharP.natCast_ext_iff 𝐏ₙ] at h
  cases a <;> cases b <;> simp at h ⊢

theorem keyTest_correct (p : ParamSet) (hp : Listed p) (junk : Nat → Nat → R) {β : Nat → R}
    {b : Nat → Bool} (h : ∀ j, j < 30984 → β j = bit (b j)) (g : Nat → Bool)
    (hg : ∀ c, c < 6 → bit (g c) = kgGoodBit (junk c) β c) {c0 c1 : Nat}
    (hc : firstTwo g = some (c0, c1)) (x0 x1 o0 o1 : Int)
    (r0 : 0 ≤ o0 ∧ o0 < 𝐏) (r1 : 0 ≤ o1 ∧ o1 < 𝐏)
    (e0 : (o0 : R) = (x0 : R) + numR (kgCand β c0) 44) (e1 : (o1 : R) = (x1 : R) + numR (kgCand β c1) 44) :
    c0 ≠ c1 ∧ numN (kgCand b c0) 44 < 𝐏ₙ ∧ numN (kgCand b c1) 44 < 𝐏ₙ ∧
    round16 (junk 6) (junk 7) (kgCand β c0) o0 p.cap0 = iv (x0 % 𝐏 ≤ p.cap0) ∧
    round16 (junk 8) (junk 9) (kgCand β c1) o1 p.cap1 = iv (x1 % 𝐏 ≤ p.cap1) := by
  obtain ⟨hlt, h6, g0, g1, -⟩ := (firstTwo_spec g).1 c0 c1 hc
  have bits : ∀ c, c < 6 → ∀ j, j < 44 → kgCand β c j = bit (kgCand b c j) :=
    fun c hc j hj => h _ (by omega)
  have good : ∀ c, c < 6 → g c = true → numN (kgCand b c) 44 < 𝐏ₙ := by
    intro c hc hgc
    have := hg c hc
    rw [kgGoodBit, less44 _ _ (bits c hc) (by decide), hgc] at this
    apply Classical.byContradiction
    intro hn
    rw [iv_neg hn, ← bit_false] at this
    cases bit_inj this
  have opened : ∀ c, c < 6 → ∀ x o : Int, 0 ≤ o ∧ o < 𝐏 →
      (o : R) = (x : R) + numR (kgCand β c) 44 → o = tbOpen x (numN (kgCand b c) 44) := by
    intro c hc x o ho e
    rw [numR_bits (bits c hc), ← Ring.intCast_natCast, ← Ring.intCast_add,
      IsCharP.intCast_ext_iff 𝐏ₙ] at e
    unfold tbOpen; omega
  have k0 := good c0 (by omega) g0
  have k1 := good c1 h6 g1
  refine ⟨by omega, k0, k1, ?_, ?_⟩
  · rw [opened c0 (by omega) x0 o0 r0 e0]
    exact round16_correct _ _ (bits c0 (by omega)) k0 x0 _ (caps_in_range p hp).1
  · rw [opened c1 h6 x1 o1 r1 e1]
    exact round16_correct _ _ (bits c1 h6) k1 x1 _ (caps_in_range p hp).2

end ring

end Sig.Circ
