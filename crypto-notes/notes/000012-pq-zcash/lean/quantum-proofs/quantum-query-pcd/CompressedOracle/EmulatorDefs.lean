import CompressedOracle.Functions
/-! Corollary 11: the emulator. -/
open Finset Classical Matrix
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu]
/-- An algorithm that queries f: each step reads f on at most a points J and at most b cube points S, named in superposition. -/
inductive Prog (π : Pic F Cu Y C Pt) : (M : Type) → [Fintype M] → Type 1
  | start {M : Type} {_ : Fintype M} (m0 : M) : Prog π M
  | step {M M' : Type} {_ : Fintype M} {_ : Fintype M'} (P : Prog π M) (O : F → Matrix M' M ℂ) (J : M → Finset Pt) (S : M → Finset Cu)
      (J' : M' → Finset Pt) (S' : M' → Finset Cu) (a b : ℕ) (rd : π.Reads O J S J' S') (iso : ∀ f, (O f)ᴴ * O f = 1)
      (ha : ∀ m, #(J m) ≤ a) (hb : ∀ m, #(S m) ≤ b) : Prog π M'
/-- QRun M q χ: the states χ H come from an algorithm whose steps read H on q points in all. -/
inductive QRun (Cu Y : Type) : (M : Type) → [Fintype M] → ℕ → ((Cu → Y) → M → ℂ) → Prop
  | start {M : Type} [Fintype M] (m0 : M) : QRun Cu Y M 0 fun _ m => if m = m0 then 1 else 0
  | step {M M' : Type} [Fintype M] [Fintype M'] {q χ} (O : (Cu → Y) → Matrix M' M ℂ) (S : M → Finset Cu) (S' : M' → Finset Cu) (k : ℕ) :
      QRun Cu Y M q χ → (∀ H H' m' m, (∀ p ∈ S m, H p = H' p) → O H m' m = O H' m' m) → (∀ H m' m, O H m' m ≠ 0 → S' m' = S m) →
      (∀ H, (O H)ᴴ * O H = 1) → (∀ m, #(S m) ≤ k) → QRun Cu Y M' (q + k) fun H => O H *ᵥ χ H
/-- H on T, and 0 elsewhere -/
def only (T : Finset Cu) (H : Cu → Y) : Cu → Y := fun p => if p ∈ T then H p else 0
/-- The emulator's registers are c, a store of values and the memory. fetch adds H on T to the store. -/
def fetch {M : Type} (T : C → M → Finset Cu) (H : Cu → Y) : Matrix (C × (Cu → Y) × M) (C × (Cu → Y) × M) ℂ :=
  fun x y => if x = (y.1, y.2.1 + only (T y.1 y.2.2) H, y.2.2) then 1 else 0
namespace Pic
variable (π : Pic F Cu Y C Pt) {M M' : Type}
/-- the points to fetch, B⁺ less the tied ones, and none if they are more than ιa -/
def Kc (a : ℕ) (J : Finset Pt) (c : C) : Finset Cu := if #(π.Bp J c \ π.B c) ≤ π.iota * a then π.Bp J c \ π.B c else ∅
/-- the step G from c to c', when the cube holds T -/
def el (G : F → Matrix M' M ℂ) (T : Cu → Y) (c' : C) (m' : M') (c : C) (m : M) : ℂ :=
  (Fintype.card C : ℂ)⁻¹ * ∑ f ∈ univ.filter fun f => π.r f = T, star (π.ch c' f) * π.ch c f * G f m' m
/-- the step, with H read on S and the store elsewhere -/
def mid (G : F → Matrix M' M ℂ) (S : M → Finset Cu) (H : Cu → Y) : Matrix (C × (Cu → Y) × M') (C × (Cu → Y) × M) ℂ :=
  fun x y => if x.2.1 = y.2.1 then π.el G (fun p => if p ∈ S y.2.2 then H p else y.2.1 p) x.1 x.2.2 y.1 y.2.2 else 0
end Pic
namespace Prog
variable {π : Pic F Cu Y C Pt}
/-- the state under the oracle f -/
def run (f : F) : {M : Type} → [Fintype M] → Prog π M → M → ℂ
  | _, _, .start m0 => fun m => if m = m0 then 1 else 0
  | _, _, .step P O .. => O f *ᵥ P.run f
def off : {M : Type} → [Fintype M] → Prog π M → ℕ
  | _, _, .start _ => 0
  | _, _, .step P _ _ _ _ _ a .. => P.off + a
def cube : {M : Type} → [Fintype M] → Prog π M → ℕ
  | _, _, .start _ => 0
  | _, _, .step P _ _ _ _ _ _ b .. => P.cube + b
/-- the state of the emulator under H: fetch, apply the step, unfetch -/
def emu (H : Cu → Y) : {M : Type} → [Fintype M] → Prog π M → C × (Cu → Y) × M → ℂ
  | _, _, .start m0 => fun x => if x = (π.c0, 0, m0) then 1 else 0
  | _, _, .step P O J S J' _ a .. =>
    fetch (fun c m => π.Kc a (J' m) c) (-H) *ᵥ (π.mid O S H *ᵥ (fetch (fun c m => π.Kc a (J m) c) H *ᵥ P.emu H))
end Prog
end QueryPcd
