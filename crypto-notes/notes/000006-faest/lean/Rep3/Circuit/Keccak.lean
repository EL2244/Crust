import Rep3.Circuit.KeccakSponge
import Rep3.Circuit.Logic
/-! The circuit for `H₅` is in order, satisfies (L1) and is correct. -/
namespace Faest.Rep3
namespace Keccak
variable {X : Type} {R : Quads X} {Γ : Frame} {t t₀ ρ n : Nat} {ands : List Nat}

theorem aff_linear {A : X → Cube} (h : Aff R A) : Aff R fun s => linear (A s) := .pi fun i => by
  simp only [linear_eq]
  induction sources i with
  | nil => exact .const false
  | cons a l ih => exact (h.app a).xor ih
theorem aff_linearPart {A : X → Cube} (h : Aff R A) (i) : Aff R fun s => linearPart (A s) i := (h.app _).xor (h.app _)
theorem aff_iota {A : X → Cube} (h : Aff R A) : Aff R fun s => iota n (A s) := .pi fun i => (h.app i).xor (.const (roundConstant n i))

attribute [local irreducible] everywhere firstAnds lateAnds linear chi roundConstant along

theorem holds_chi {x : Sec Cube} (ht : t < Γ.last) (hx : Aff (Γ.R t ρ) x) : Holds Γ (chiCircuit t ands x) fun y =>
    Aff (Γ.R (t + 1) ρ) y ∧ ∀ i, i ∈ ands ∨ (x Γ.s (along 1 i) && x Γ.s (along 2 i)) = false → y Γ.s i = chi (x Γ.s) i := by
  refine (Holds.each fun i _ => Holds.mulBits ht (hx.app (along 1 i)) (hx.app (along 2 i)) (aff_linearPart hx i)).bind fun z hz =>
    .pure ⟨.pi fun i => ?_, fun i h => ?_⟩ <;> by_cases c : i ∈ ands
  · exact (hz.1 i c).1
  · rw [hz.2 i c]; exact (aff_linearPart hx i).mono
  · rw [chi_eq]; exact (hz.1 i c).2
  · simp only [chi_eq, hz.2 i c, h.resolve_left c, Bool.false_xor]

theorem holds_maskedChi {x : Sec Cube} (ht : t < Γ.last) (hx : Aff (Γ.At t) x) : Holds Γ (maskedChi t x) fun y =>
    y.Ok Γ 0 (t + 1) (16 * t + 1) ∧ Same (value y Γ.s) (chi (x Γ.s)) := by
  refine (Holds.each fun i _ => Holds.maskedBits ht (hx.app (along 1 i)) (hx.app (along 2 i)) (aff_linearPart hx i)).bind fun z hz => ?_
  have ok (i) : (z i).Ok Γ 0 (t + 1) (16 * t + 1) := by
    by_cases c : i ∈ everywhere
    · exact (hz.1 i c).1
    · rw [hz.2 i c]; exact ⟨.const _, .const _⟩
  exact .pure ⟨⟨.pi fun i => (ok i).m, .pi fun i => (ok i).r⟩, fun i hi => by rw [chi_eq]; exact (hz.1 i (mem_everywhere.2 hi)).2⟩

theorem holds_plain {A : Sec Cube} (ht : t < Γ.last) (hA : Aff (Γ.At t) A) : Holds Γ (plainRound t ands n A) fun B =>
    Aff (Γ.At (t + 1)) B ∧ ∀ i ∈ ands, B Γ.s i = round n (A Γ.s) i :=
  (holds_chi ht (aff_linear hA)).bind fun _ h => .pure ⟨aff_iota h.1.mono, fun i hi => by simp only [round, iota, h.2 i (.inl hi)]⟩

theorem holds_held {h : Held Cube} (h₀ : t₀ < t) (ht : t₀ < Γ.last) (ok : h.Ok Γ t₀ t (16 * t))
    (all : ∀ i, i < 1600 → i ∈ ands ∨ (linear (h.r Γ.s) (along 1 i) && linear (h.r Γ.s) (along 2 i)) = false) :
    Holds Γ (heldRound t₀ ands n h) fun B => Aff (Γ.At t) B ∧ Same (B Γ.s) (round n (value h Γ.s)) := by
  refine (holds_chi ht (aff_linear ok.r)).bind fun y hy => .pure ⟨aff_iota ?_, fun i hi => ?_⟩
  · have m : Fixed (Γ.At t) fun s => linear (h.m s) := (ok.m.map linear).mono
    have r : Aff (Γ.At t) fun s => linear (h.r s) := (aff_linear ok.r).mono
    have im : Aff (Γ.At t) y := hy.1.mono
    exact m.param (fun p s => shiftedChi p (linear (h.r s)) (y s)) fun p => .pi fun i =>
      (((Aff.const (chi p i)).xor (im.app i)).xor ((r.app _).cand _)).xor ((r.app _).cand _)
  · simp only [round, iota, shiftedChi_eq (hy.2 i (all i hi)), ← linear_xor]; rfl

theorem holds_twoRounds {h : Held Cube} (h₀ : t₀ < t) (ht : t < Γ.last) (ok : h.Ok Γ t₀ t (16 * t)) :
    Holds Γ (twoRounds t₀ t n h) fun h' =>
      h'.Ok Γ t₀ (t + 1) (16 * (t + 1)) ∧ Same (value h' Γ.s) (round (n + 1) (round n (value h Γ.s))) :=
  (holds_held h₀ (by omega) ok fun _ hi => .inl (mem_everywhere.2 hi)).bind fun A hA =>
  (holds_maskedChi ht (aff_linear hA.1)).bind fun y hy => .pure ⟨⟨hy.1.m.map (iota (n + 1)), hy.1.r.mono⟩, fun i hi => by
    rw [← hA.2.round]
    simp only [round, iota, ← hy.2 i hi, value]
    exact Bool.xor_right_comm ..⟩

theorem holds_iterate {α : Type} {f : Nat → α → Build α} {a : α} (P : Nat → α → Prop) (h0 : P 0 a) :
    ∀ n, (∀ j a, j < n → P j a → Holds Γ (f j a) (P (j + 1))) → Holds Γ (iterate f a n) (P n)
  | 0, _ => .pure h0
  | n + 1, h => (holds_iterate P h0 n fun j a hj => h j a (by omega)).bind fun a => h n a (by omega)

attribute [local irreducible] iterate round plainRound heldRound twoRounds

theorem holds_direct {h : Held Cube} (ht : t + 23 ≤ Γ.last) (ok : h.Ok Γ t t (16 * t))
    (sparse : ∀ j, ¬ (160 ≤ j ∧ j < 288) → h.r Γ.s j = false) :
    Holds Γ (directRounds t h) fun B => Aff (Γ.At (t + 23)) B ∧ ∀ i ∈ lateAnds, B Γ.s i = after (value h Γ.s) 23 i := by
  unfold directRounds
  refine (holds_held (t := t + 1) (by omega) (by omega) ok.mono fun _ hi => first_ands sparse hi).bind fun A hA => ?_
  refine (holds_iterate (fun j (B : Sec Cube) => Aff (Γ.At (t + 1 + j)) B ∧ Same (B Γ.s) (after (value h Γ.s) (j + 1))) hA 21
    fun j B hj hB => ?_).bind fun B hB => ?_
  · exact (holds_plain (by omega) hB.1).imp fun _ k => ⟨k.1, fun i hi => by rw [k.2 i (mem_everywhere.2 hi), hB.2.round, ← after]⟩
  · exact (holds_plain (t := t + 22) (by omega) hB.1).imp fun _ k => ⟨k.1, fun i hi => by rw [k.2 i hi, hB.2.round, ← after]⟩

theorem holds_masked {h : Held Cube} (ht : t + 12 ≤ Γ.last) (ok : h.Ok Γ t t (16 * t)) :
    Holds Γ (maskedRounds t h) fun B => Aff (Γ.At (t + 12)) B ∧ ∀ i ∈ lateAnds, B Γ.s i = after (value h Γ.s) 23 i := by
  unfold maskedRounds
  refine (holds_iterate (fun j (k : Held Cube) => k.Ok Γ t (t + 1 + j) (16 * (t + 1 + j)) ∧ Same (value k Γ.s) (after (value h Γ.s) (2 * j)))
    ⟨ok.mono, fun _ _ => rfl⟩ 11 fun j B hj hB => ?_).bind fun B hB => ?_
  · exact (holds_twoRounds (by omega) (by omega) hB.1).imp fun _ k => ⟨k.1, fun i hi => by
      rw [k.2 i hi, hB.2.round, Nat.mul_succ, after, after]⟩
  · refine (holds_held (t := t + 12) (by omega) (by omega) hB.1 fun _ hi => .inl (mem_everywhere.2 hi)).imp fun _ k => ⟨k.1, fun i hi => ?_⟩
    obtain ⟨_, _, _, _, m⟩ := mem_lateAnds.1 hi
    rw [k.2 i (sources_lt m), hB.2.round, ← after]

end Keccak
open Keccak

theorem isShake_shakeHash (m) : IsShake (shakeHash m) := fun _ => rfl

attribute [local irreducible] lateAnds round plainRound maskedRounds directRounds padding in
theorem Holds.h5Circuit {Γ : Frame} {C : Ctx} {H : Query → C.Ans} {masked t iv e} {lab : Sec C.Key} (hl : C.P.lam = 128) (hH : IsShake H)
    (ht : t + h5Rounds masked ≤ Γ.last) (hlab : Aff (Γ.At t) lab) : Holds Γ (h5Circuit C masked t iv e lab) fun h =>
      Aff (Γ.At (t + h5Rounds masked)) h ∧ h Γ.s = withHash H (C.h5 iv e (lab Γ.s)) := by
  have pos : 0 < h5Rounds masked := by cases masked <;> decide
  have ok : (block C iv e lab).Ok Γ t t (16 * t) := ⟨.const _, .pi fun i => (hlab.getLsbD (i - 160)).cand (decide (160 ≤ i))⟩
  have most : Holds Γ ((if masked then maskedRounds else directRounds) t (block C iv e lab)) fun B =>
      Aff (Γ.At (t + (h5Rounds masked - 1))) B ∧ ∀ i ∈ lateAnds, B Γ.s i = after (value (block C iv e lab) Γ.s) 23 i := by
    cases masked
    · refine holds_direct (Nat.le_of_succ_le ht) ok fun j hj => ?_
      simp only [block, Bool.and_eq_false_imp, decide_eq_true_eq]
      exact fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
    · exact holds_masked (Nat.le_of_succ_le ht) ok
  unfold Rep3.h5Circuit
  refine most.bind fun A hA => (holds_plain (by omega) hA.1).bind fun B hB =>
    .pure ⟨(Aff.bvOfFn fun i _ => hB.1.app i).mono, (eq_bvOfFn fun i hi => ?_).symm⟩
  rw [h5_eq hl hH iv e lab Γ.s hi, hB.2 i (List.mem_range.2 hi), round_late hA.2 hi, ← after]

end Faest.Rep3
