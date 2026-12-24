import KeyMoves.Statement.Signer
import SeedEngine.Specified.Statement.Strings
import Mathlib.Algebra.Order.Floor.Div

/-! # Moves of a key on rows: the premises are met at the sizes of proofs/key-moves-by-rows.md

Names with no collision exist. Finite local check rings meet `Rings.Ok`, with the errors of that file and of section 5 of proofs/seed-engine.md. The rings of
Table 1 of the first file exist, and so does a whole design
on them. The last claim gives the term for layouts, which the table game leaves out. -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
open SeedEngine.Specified (spared)
open MoulinTables (prime)

/-- **Names with no collision exist.** -/
def NamesExist : Prop := ∀ T : Sorts, Countable T.Prof → Countable T.Name → Infinite T.Name → ∃ H : Word T → T.Name, Injective H

/-! ## Check rings -/
/-- A check ring `Λ` with a basis over its ring of points `A`, and the forms that it checks. Form `φ` has `count φ` elements of `E φ`, and `read φ` takes
them into `Λ`. The rows of Verdict are numbered by distinct pairs. -/
structure Check where
  (A Λ : Type)
  [ringA : CommRing A] [ringΛ : CommRing Λ] [isLocal : IsLocalRing Λ] [finΛ : Fintype Λ] [algebra : Algebra A Λ]
  (rank forms side : ℕ)
  basis : Module.Basis (Fin rank) A Λ
  pt : ℕ → A
  count : Fin forms → ℕ
  E : Fin forms → Type
  [groupE : ∀ φ, AddCommGroup (E φ)] [moduleE : ∀ φ, Module A (E φ)] [finE : ∀ φ, Fintype (E φ)]
  read : ∀ φ, E φ →ₗ[A] Λ
  pair : Fin (∑ φ, count φ) ↪ Fin side × Fin side
attribute [instance] Check.ringA Check.ringΛ Check.isLocal Check.finΛ Check.algebra Check.groupE Check.moduleE Check.finE
namespace Check
variable (c : Check)
/-- The number `m` of elements, and the size `k` of the residue field. -/
abbrev m : ℕ := ∑ φ, c.count φ
@[inherit_doc m] def k : ℕ := Nat.card (IsLocalRing.ResidueField c.Λ)
abbrev V := ∀ φ, Fin (c.count φ) → c.E φ
/-- Element number `l`, read in the check ring. The forms follow one another. -/
def row (v : c.V) (l : Fin c.m) : c.Λ := let z := finSigmaFinEquiv.symm l; c.read z.1 (v z.1 z.2)
structure Ok (room : ℕ) : Prop where
  zero : c.pt 0 = 0
  units : ∀ i ≤ room, ∀ j ≤ room, i ≠ j → IsUnit (c.pt i - c.pt j)
  read : ∀ φ, Injective (c.read φ)
end Check

variable {ι : Type} [Fintype ι] (c : ι → Check) (X Prof Name : Type) [AddCommGroup X] [Fintype X]
/-- The products over all check rings. A string holds two vectors of weights for each ring, and a part `X` for other steps. -/
abbrev sorts : Sorts where
  A := ∀ i, (c i).A
  V := ∀ i, (c i).V
  B := ∀ i, (c i).Λ
  S := (∀ i, (Fin (c i).side → (c i).Λ) × (Fin (c i).side → (c i).Λ)) × X
  Prof := Prof
  Name := Name
/-- Value number `w t + h` of `y` is output `h` of dealing `t`. -/
def Laid {M : Type} {m w : ℕ} (x : Fin w → Fin m → M) (y : Fin m → M) : Prop := ∀ (h : Fin w) (t a : Fin m), a.val = w * t + h → y a = x h t
variable {c X Prof Name} in
/-- The maps: `Comb` and the deal of section 5 of specs/moulin-majority-ahead.md, on the rings of the profile, the long opening of specs/moulin-majority.md and
the weights of proofs/seed-engine.md. Deals lay out each form by its elements, and each check ring by its coordinates. The long opening fills each form with
zeros
and cuts it into groups of `w` elements. -/
structure Rings.Reads (R : Rings (sorts c X Prof Name)) : Prop where
  pt : ∀ j i, R.pt j i = (c i).pt j
  inv : R.inv = Ring.inverse
  comb : ∀ γ v i, R.comb γ v i = ∑ l : Fin (c i).m, γ i ^ (l.val + 1) * (c i).row (v i) l
  weigh : ∀ α v i, R.weigh α v i = ∑ l, (α.1 i).1 ((c i).pair l).1 * (α.1 i).2 ((c i).pair l).2 * (c i).row (v i) l
  glue : ∀ w x i φ, Laid (x · i φ) (R.glue w x i φ)
  cut : ∀ w v h i φ t, R.cut w v h i φ t = if a : w * t + h < (c i).count φ then v i φ ⟨_, a⟩ else 0
  joinCoin : ∀ w x i, Laid (fun h => (c i).basis.equivFun (x h i)) ((c i).basis.equivFun (R.joinCoin w x i))
  joinCell : ∀ w x, R.joinCell w x = (R.glue w fun h => (x h).1, R.joinCoin w fun h => (x h).2)
/-- The sum of `a/k` over all check rings. -/
def rate (a : Check → ℕ) : ℝ := ∑ i, (a (c i) : ℝ) / (c i).k
/-- **These maps exist and meet the premises,** with `e₁ = ∑ m/k`, `e₂ = ∑ 2/k` and `e₃ = ∑ 1/k`. -/
def CombSound : Prop := ∀ (ι : Type) [Fintype ι] (c : ι → Check) (X Prof Name : Type) [AddCommGroup X] [Fintype X] (room : ℕ), (∀ i, (c i).Ok room) →
  (∃ R : Rings (sorts c X Prof Name), R.Reads ∧ R.room = room) ∧
  ∀ R : Rings (sorts c X Prof Name), R.Reads → R.room = room → R.Ok (rate c Check.m) (rate c fun _ => 2) (rate c fun _ => 1)

/-! ## Table 1 -/
/-- `A` is the Galois ring `GR(p^n, w)`. For `n = 1` this is the field with `p^w` elements. -/
structure IsGalois (A : Type) [CommRing A] (p n w : ℕ) : Prop where
  char : CharP A (p ^ n)
  units : ∀ x : A, IsUnit x ↔ ¬ (p : A) ∣ x
  residues : Nat.card (A ⧸ Ideal.span {(p : A)}) = p ^ w
/-- Points in `GR(p^n, w)` and checks in `GR(p^n, l)`. An entry `(e, a)` of `forms` is a form of `a` elements modulo `p^e`. -/
structure Shape where (p n w l : ℕ) (forms : List (ℕ × ℕ))
/-- An element modulo `p^e` is read times `p^(n - e)`, and each vector of weights has about `√m` entries. -/
structure Check.Has (c : Check) (s : Shape) : Prop where
  points : IsGalois c.A s.p s.n s.w
  check : IsGalois c.Λ s.p s.n s.l
  forms : ∃ e : Fin c.forms → ℕ, List.ofFn (fun φ => (e φ, c.count φ)) = s.forms ∧ ∀ φ, ∃ up : c.A →ₗ[c.A] c.E φ, Surjective up ∧
    ∀ a, (up a = 0 ↔ (s.p : c.A) ^ e φ ∣ a) ∧ c.read φ (up a) = algebraMap _ _ (s.p ^ (s.n - e φ) * a)
  side : c.side = c.m.sqrt + 1
/-- On seeds: `s₁` modulo `2^n`, `s₂` modulo `2^(n - 1)`, `s₁` modulo `q` and `Γ` modulo `P`. For large groups: `s₁` and `s₂` modulo `2^17`, `Γ` modulo `2^64`
and `s₁` modulo `q`. An element modulo a power of 2 holds `w` values. -/
def shapes (large : Bool) (n w l : ℕ) : Fin 3 → Shape :=
  if large then ![⟨2, 17, w, l, [(17, 5 * (256 ⌈/⌉ w)), (17, 6 * (256 ⌈/⌉ w))]⟩, ⟨2, 64, w, l, [(64, 128 ⌈/⌉ w)]⟩, ⟨q, 1, 1, 11, [(1, 1280)]⟩]
  else ![⟨2, n, w, l, [(n, 1280 ⌈/⌉ w), (n - 1, 1536 ⌈/⌉ w)]⟩, ⟨q, 1, 1, 11, [(1, 1280)]⟩, ⟨prime, 1, 1, 6, [(1, 128)]⟩]
/-- **The rings exist,** each with as many points as the smallest residue field of points holds. For large groups the points agree modulo `2^17`. -/
def RingsExist : Prop := ∀ large, ∀ n ∈ [17, 18], ∀ w l room, w ∣ l → 256 ≤ l → room < 2 ^ w → room < q →
  ∃ c : Fin 3 → Check, (∀ i, (c i).Has (shapes large n w l i) ∧ (c i).Ok room) ∧ (large → ∃ red : (c 1).A →+* (c 0).A, ∀ j, red ((c 1).pt j) = (c 0).pt j)
/-- The bits of a vector. -/
def Shape.bits (s : Shape) : ℕ := (s.forms.map fun x => x.2 * s.w * Nat.clog 2 (s.p ^ x.1)).sum
/-- **Figures.** The errors for all rings of these shapes, and the bytes of a key vector at `w = 8`. The first two are those of Table 1 of proofs/key-moves-by-rows.md, and the third is for large groups. -/
def SizeFigures : Prop :=
  (∀ large n w l (c : Fin 3 → Check), 1 ≤ w → 256 ≤ l → (∀ i, (c i).Has (shapes large n w l i)) →
    rate c Check.m < 1 / 2 ^ 242 ∧ rate c (fun _ => 2) < 1 / 2 ^ 251 ∧ rate c (fun _ => 1) < 1 / 2 ^ 252) ∧
  [(false, 17), (false, 18), (true, 17)].map (fun x => ∑ i, (shapes x.1 x.2 8 256 i).bits) = [8 * 10256, 8 * 10608, 8 * 10688]

/-- The rule passes all tests for the kind that the signer asks for, on each set of `N - f` or more lines and with tops only. On seeds it passes for own
set-ups too. One setting has, in each epoch, committees with `f` lines in `C_K` whose other lines honest places can take. Their sizes are those up to `room`
with `N = 3f + 1` on seeds, and with `N` not divisible by 3 for large groups. -/
structure Design.Serves {T : Sorts} (D : Design T) (large : Bool) (room : ℕ) : Prop where
  signer : ∀ P, D.large P = large ∧ (D.rings P).room = room
  first : ∀ (K : Com T) L, K.Ok D → L ⊆ K.all → K.N - K.f ≤ #L → let kind : Kind := if large then .pairs else .whole
    (D.forest K kind L).Fits D L K kind ∧ ∀ W, (D.forest K kind L).parent W = none
  own : ∀ (K : Com T) L, K.Ok D → large = false → L ⊆ K.all → 2 * K.f + 1 ≤ #L → (D.forest K .own L).Fits D L K .own
  lists : ∃ σ, ∀ epoch N, 4 ≤ N → N ≤ room → (if large then N ≤ 128 ∧ N % 3 ≠ 0 else N ≤ 25 ∧ N % 3 = 1) → ∃ K : Com T,
    K.setting = σ ∧ K.epoch = epoch ∧ K.N = N ∧ K.f = (N - 1) / 3 ∧ K.Admissible D ∧ #(K.bad D) = K.f ∧
      ∀ j ∈ K.all \ K.bad D, ∃ p, K.line j = some (p, p) ∧ D.named p = false ∧ D.home p = (σ, epoch)
/-- **A whole design exists on these rings.** Degrees `w = 5` or 6 serve 25 points, and `w = 8` serves 128. A rule for the signer fits it, in which all
members prepare and `2f + 1` sign. This last part has content on seeds only, since `Rule.Ok` asks nothing of the profiles for large groups. -/
def DesignExists : Prop := ∀ large, ∀ n ∈ [17, 18], ∀ w l room, w ∣ l → 256 ≤ l → room < 2 ^ w → room < q → ∀ (X : Type) [AddCommGroup X] [Fintype X],
  ∃ (c : Fin 3 → Check) (D : Design (sorts c X Unit ℕ)), (∀ i, (c i).Has (shapes large n w l i)) ∧ (∀ P, (D.rings P).Reads) ∧
    D.Ok (1 / 2 ^ 242) (1 / 2 ^ 251) (1 / 2 ^ 252) ∧ D.Serves large room ∧
    ∃ ρ : Rule _, ρ.Ok D ∧ ∀ K kind L, let p := ρ.profile K kind L; p.T = 2 * K.f + 1 ∧ ∀ j, j ∈ p.preparers ↔ j.val + 1 ∈ L

/-! ## Layouts -/
/-- For each of `a` values one string of `b` bits and `s` spares. -/
abbrev Strings (a s b : ℕ) := Fin a → Fin (s + 1) → Fin (2 ^ b)
/-- **The term for layouts.** A piece of a mask holds values of `n` and `n - 1` bits, 1,280 residues modulo `q` with 32 spares each, and 128 residues
modulo `P` from strings of 64 bits with 16 spares each. It lies this near to uniform. -/
def LayoutFigure : Prop := ∀ n a b : ℕ, statDist
  ((unif (Strings a 0 n × Strings b 0 (n - 1) × Strings 1280 32 23 × Strings 128 16 64)).map fun t => (fun i => spared 1 (2 ^ n) (t.1 i),
    fun i => spared 1 (2 ^ (n - 1)) (t.2.1 i), fun i => spared 1 q (t.2.2.1 i), fun i => spared ((2 ^ 64 - 1) / prime) prime (t.2.2.2 i)))
  (unif _) ≤ 128 / 2 ^ 265 + 1280 / 2 ^ 320

end KeyMoves
