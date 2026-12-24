import Block.Statement.Messages
import Moulin.Proof.CoverAlgebra
/-! # Messages are additive in the shares -/
noncomputable section
namespace Block
open Common Moulin MoulinUnaided Finset
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

theorem Field.of_add (f : Field) (x y : f.T) : f.of (x + y) = f.of x + f.of y := Pi.single_add f x y
theorem Field.of_sub (f : Field) (x y : f.T) : f.of (x - y) = f.of x - f.of y := Pi.single_sub f x y
@[simp] theorem Field.of_zero (f : Field) : f.of 0 = 0 := Pi.single_zero f
@[simp] theorem Field.of_self (f : Field) (x : f.T) : f.of x f = x := Pi.single_eq_same f x
theorem Field.of_ne {f g : Field} (h : g ≠ f) (x : f.T) : f.of x g = 0 := Pi.single_eq_of_ne h x
/-- A message with one field, as an additive map. -/
def Field.hom (f : Field) : f.T →+ Val := .mk' f.of f.of_add
theorem Field.of_sum {ι : Type} (f : Field) (s : Finset ι) (x : ι → f.T) : f.of (∑ i ∈ s, x i) = ∑ i ∈ s, f.of (x i) :=
  map_sum f.hom x s

section Rows
variable {ι κ : Type} [Fintype κ]
theorem Held.opening_add (r r' : Held κ) (c : Claim κ) : (r + r').opening c = r.opening c + r'.opening c := by
  simp only [Held.opening, Prod.snd_add, Prod.fst_add, Pi.add_apply, mul_add, sum_add_distrib]
theorem Held.check_add (r r' : Held κ) (c : Claim κ) : (r + r').check c = r.check c + r'.check c := by
  simp only [Held.check, Claim.check, Prod.snd_add, Prod.fst_add, Pi.add_apply, mul_add, sum_add_distrib]; ring
theorem openings_add (r r' : ι → Held κ) (c : ι → Claim κ) : openings (r + r') c = openings r c + openings r' c :=
  funext fun _ => Held.opening_add _ _ _
theorem checks_add [Fintype ι] (r r' : ι → Held κ) (c : ι → Claim κ) : checks (r + r') c = checks r c + checks r' c := by
  simp only [checks, Pi.add_apply, Held.check_add, sum_add_distrib]
end Rows
theorem fst_plus (x y : F) : fst (x + y) = fst x + fst y := by simp only [fst, map_add, Pi.add_apply]

namespace KeyingShare
variable (x y : KeyingShare) (gen : Bool)
theorem first_add (w w' : Wide ℤ) (h h' : Auth) :
    (x + y).first gen (w + w') (h + h') = x.first gen w h + y.first gen w' h' := by
  have e : (if gen then 0 else Field.load.of (h + h' - (x + y).1) : Val) =
      (if gen then 0 else Field.load.of (h - x.1)) + if gen then 0 else Field.load.of (h' - y.1) := by
    cases gen
    · exact (congrArg Field.load.of (add_sub_add_comm ..)).trans (Field.of_add ..)
    · exact (add_zero 0).symm
  rw [first, e, first, first, add_add_add_comm, ← Field.of_add]
  refine congrArg (_ + Field.conv.of ·) (Prod.ext (funext fun k => ?_) (funext fun l => ?_)) <;>
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, fst_plus, Int.cast_add] <;> ring
theorem seed_add : (x + y).seed = x.seed + y.seed := (congrArg Field.seed.of (openings_add ..)).trans (Field.of_add ..)
theorem seedCheck_add (sd : LateSeed) (D : Auth) : (x + y).seedCheck gen sd D = x.seedCheck gen sd D + y.seedCheck gen sd D := by
  cases gen <;> simp only [seedCheck, Prod.snd_add, Prod.fst_add, checks_add, Bool.false_eq_true, if_true, if_false] <;> ring
theorem opened_add (g : Weights) (A : Mat) : (x + y).opened gen g A = x.opened gen g A + y.opened gen g A := by
  rw [opened, opened, opened, ← Field.of_add]
  cases gen <;> simp only [Prod.snd_add, Prod.fst_add, openings_add, Held.opening_add, Bool.false_eq_true, if_true, if_false,
    Prod.mk_add_mk, add_zero]
theorem openedCheck_add (g : Weights) (A : Mat) (X : Fin 21 → Fp) (b : F) (t : Vec 6 Fp) :
    (x + y).openedCheck gen g A X b t = x.openedCheck gen g A X b t + y.openedCheck gen g A X b t := by
  cases gen <;> simp only [openedCheck, Prod.snd_add, Prod.fst_add, checks_add, Held.check_add, Bool.false_eq_true, if_true,
    if_false] <;> ring
/-- The messages as additive maps, for sums and differences. -/
def firstHom : KeyingShare × Wide ℤ × Auth →+ Val := .mk' (fun z => z.1.first gen z.2.1 z.2.2) fun _ _ => first_add ..
def seedHom : KeyingShare →+ Val := .mk' seed seed_add
def seedCheckHom (sd : LateSeed) (D : Auth) : KeyingShare →+ F := .mk' (·.seedCheck gen sd D) fun _ _ => seedCheck_add ..
def openedHom (g : Weights) (A : Mat) : KeyingShare →+ Val := .mk' (·.opened gen g A) fun _ _ => opened_add ..
def openedCheckHom (g : Weights) (A : Mat) (X : Fin 21 → Fp) (b : F) (t : Vec 6 Fp) : KeyingShare →+ F :=
  .mk' (·.openedCheck gen g A X b t) fun _ _ => openedCheck_add ..
/-- The weighted stored share enters the first message in the load alone. -/
theorem first_held (w : Wide ℤ) (h h' : Auth) :
    x.first gen w (h + h') = x.first gen w h + if gen then 0 else Field.load.of h' := by
  cases gen
  · simp only [first, Bool.false_eq_true, if_false]; rw [add_sub_right_comm, Field.of_add, add_right_comm]
  · simp only [first, if_true, add_zero]
end KeyingShare

theorem listing_add (g : Weights) (x y : Wide Fq) : listing g (x + y) = listing g x + listing g y := funext fun l => by
  simp only [listing, Prod.snd_add, Prod.fst_add, Pi.add_apply, mul_add, sum_add_distrib]; ring
theorem listing_smul (g : Weights) (c : Fq) (x : Wide Fq) : listing g (c • x) = c • listing g x := funext fun l => by
  simp only [listing, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_left_comm c]

namespace BatchShare
variable (x y : BatchShare)
theorem first_add (h h' : Auth) (w w' : Slot → Fin 768 → Fp) :
    (x + y).first (h + h') (w + w') = x.first h w + y.first h' w' := by
  rw [first, first, first, add_add_add_comm, ← Field.of_add, ← Field.of_add]
  exact congrArg₂ (· + ·) (congrArg _ (add_sub_add_comm ..)) (congrArg _ (funext fun a => add_sub_add_comm ..))
theorem check_add (D : Auth) : (x + y).check D = x.check D + y.check D := checks_add ..
def checkHom (D : Auth) : BatchShare →+ F := .mk' (·.check D) fun _ _ => check_add ..
theorem first_held (h h' : Auth) (w : Slot → Fin 768 → Fp) : x.first (h + h') w = x.first h w + Field.load.of h' := by
  rw [first, first, add_sub_right_comm, Field.of_add, add_right_comm]
theorem first_packed (h : Auth) (w w' : Slot → Fin 768 → Fp) : x.first h (w + w') = x.first h w + Field.dw.of w' := by
  rw [first, first, add_assoc, ← Field.of_add]
  exact congrArg (_ + Field.dw.of ·) (funext fun a => add_sub_right_comm ..)
end BatchShare

/-! ## An attempt whose shares move by `(rows, test, mw)` -/
namespace Attempt
open MoulinUnaided.Attempt
variable (a b : Attempt) (rows : Shares AttemptRow.Mask) (test : TestMask → Fp) (mw : Fin 768 → Fp)
theorem openW_add (h : b.mw = a.mw + mw) (first : Bool) (dw : Fin 768 → Fp) : b.openW first dw = a.openW first dw + mw := by
  rw [openW, openW, h, add_right_comm]
theorem openV_add {M : Type → Type 1} [Monad M] [LawfulMonad M] (ht : b.test = a.test + test) (hp : b.pub = a.pub)
    (first : Bool) (hash : Bytes → M Out) (ρ : Moulin.Row) (d : KeyVec) (A : Mat) (mu : Bytes) (W : Fin 768 → Fp) :
    b.openV first hash ρ d A mu W = a.openV first hash ρ d A mu W >>= fun r =>
      pure (r.map fun p => (p.1, p.2 + ∑ k, vCoef ρ p.1.c d k * test k)) := by
  simp only [openV, ht, hp, bind_assoc, pure_bind, Option.map_map, Function.comp_def, Pi.add_apply, mul_add, sum_add_distrib,
    add_right_comm]
theorem openCheck_add (h : b.rows = a.rows + rows) (ρ : Moulin.Row) (d : KeyVec) (c : Poly) (dw W : Fin 768 → Fp) (v : Fp) :
    b.openCheck ρ d c dw W v = a.openCheck ρ d c dw W v + rows.masked (attemptClaims ρ d c (W - dw) v) := by
  rw [openCheck, openCheck, h, Cover.masked_add]
theorem respond_add (h : b.rows = a.rows + rows) (c : Poly) (ks ks' : Vec 5 Fq) (σ : F) :
    b.respond c ks' σ = a.respond c ks σ + (embed (b.y + scale c ks') + rows.cover σ - embed (a.y + scale c ks)) := by
  rw [respond, respond, h, Cover.shares_cover_add]; abel
end Attempt
end Block
