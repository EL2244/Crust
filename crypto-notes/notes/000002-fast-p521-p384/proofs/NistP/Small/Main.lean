import NistP.Small.Verify
import NistP.Small.Wholes
import NistP.Small.Chained
import NistP.Small.Extra.Halves
import NistP.Small.Extra.Whole
import NistP.Small.Extra.Lift
import NistP.Small.Extra.BatchRuns
import NistP.Small.Some
import NistP.Small.Extra.Signs
import NistP.Small.Refuse
import NistP.Spec.P384
import NistP.Spec.P521
import NistP.SmallBase.Math.Shapes
/-! # What a run of each program promises (statements), for every function on words that the checks accept -/
namespace NistP.Small
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open Isa (W Calls Fn)
open NistP.SmallBase.Trace (real RTree)
variable (C : Curve) (D : Dump) (K : Consts) (ι : ℕ → List ℕ)

def InRange (b : Bytes) : Prop := 0 < beNat b ∧ beNat b < C.n
def refusal (n : ℕ) : List (List ℕ) := [1] :: .replicate n [0]

/-- What the writer of comb i shows of the point (x, y): zero for the test, then start and entries in the order of places, at scale F, or for i = 2 at a scale that follows. -/
def Spread (F : C.F) (i : ℕ) (P : C.Point) (r : List (List ℕ)) : Prop :=
  ∃ (Z : C.F) (l : List (List ℕ)), Z ≠ 0 ∧ (i ≠ 2 → Z = F) ∧ Lists (K.shape i) (i == 2) P Z l ∧ r = [0] :: l

def Written (i : ℕ) (P : C.Point) (r : List (List ℕ)) : Prop := Spread C K 1 i P r

/-- The inputs 16 and 17 are the coordinates of P. -/
def Located (P : C.Point) : Prop := ∃ x y : ℕ, ι 16 = [x] ∧ ι 17 = [y] ∧ x < C.p ∧ y < C.p ∧ IsAff P (x : C.F) y
/-- The point of ECDH: with a factor for TIMES, else as a comb or as the tables of a method. -/
def Offered (P : C.Point) : Prop := if K.times then Located C ι P ∧ ∃ F, ι 12 = [F] ∧ 0 < F ∧ F < C.p else if K.method = 0 then HasComb K 2 ι P else HasWindows K ι P

/-- The property of the results, in the order of Run.want, for inputs ι. -/
def Says : ℕ → List (List ℕ) → Prop
  | 0, r => ∀ d, ι 0 = values d → d.length = C.bytes → HasComb K 1 ι C.G →
      if InRange C d then ∃ x y : C.F, IsAff ((beNat d : C.S) • C.G) x y ∧ r = [0] :: shown (beBytes C.bytes x.val ++ beBytes C.bytes y.val) else r = refusal (2 * C.bytes)
  | 1, r => ∀ d (P : C.Point), ι 0 = values d → d.length = C.bytes → P ≠ 0 → Offered C K ι P →
      if InRange C d then ∃ x : C.F, C.EcdhSecret (beNat d) P x ∧ r = [0] :: shown (beBytes C.bytes x.val) else r = refusal C.bytes
  | 2, r => ∀ d k e, ι 0 = values d → ι 1 = values k → ι 12 = [e] → d.length = C.bytes → k.length = C.bytes → e < 2 * C.n → HasComb K 1 ι C.G →
      if InRange C d ∧ InRange C k ∧ ∃ a b, C.EcdsaSigns (beNat d) (beNat k) e a b then
        ∃ a b, a < C.n ∧ b < C.n ∧ C.EcdsaSigns (beNat d) (beNat k) e a b ∧ r = [0] :: shown (beBytes C.bytes a ++ beBytes C.bytes b)
      else r = refusal (2 * C.bytes)
  | 3, r => ∀ a b e, ι 0 = values a → ι 1 = values b → ι 12 = [e] → a.length = C.bytes → b.length = C.bytes → e < 2 * C.n → InRange C a → InRange C b →
      ∃ k₁ k₂, Halves C e (beNat a) (beNat b) k₁ k₂ ∧ r = [[0], [beNat a], [k₂], [k₁], [0], [1]]
  | 4, r => ∀ k₁ k₂, ι 12 = [k₁] → ι 11 = [k₂] → k₁ < C.n → k₂ < C.n → r = [0] :: (digitsOf C (K.shape 0) (k₁ + K.lift) ++ digitsOf C (K.shape 0) (k₂ + 2 ^ (K.shape 0).columns) ++ K.last).map ([·])
  | 5, r => ∀ (P Q : C.Point) t t' k₁ k₂, Begun 1 (K.shape 0) P t → Scaled 1 (K.shape 0) Q t' → k₁ < C.n → k₂ < C.n →
      Picked ι (rowsFor C (K.shape 0) 2 t t' (k₁ + K.lift) (k₂ + 2 ^ (K.shape 0).columns)) → (K.top = false → Paired ι 30 (startOf (K.shape 0) t)) →
      ∃ X ZZ : C.F, r = [[0], [ZZ.val], [X.val], [ZZ.val]] ∧ Decides ((2 * k₁ : C.S) • P + (2 * k₂ : C.S) • Q) X ZZ ∧ Summed C K t t' k₁ k₂ X ZZ
  | 6, r => ∀ (Q : C.Point) k₂, Q ≠ 0 → HasComb K 2 ι Q → ι 11 = [k₂] → k₂ < C.n → k₂ ≠ 0 →
      ∃ (E : C.F) (v : C.F × C.F), E ≠ 0 ∧ Over E ((2 * k₂ : C.S) • Q) v ∧ r = [[0], [v.1.val], [v.2.val], [(E ^ 2).val], [(E ^ 3).val]]
  | 7, r => ∀ t k₁ (A : C.Point) (E : C.F) (v : C.F × C.F), Begun 1 (K.shape 0) C.G t → Picked ι (rowsFor C (K.shape 0) 1 t t k₁ k₁) → Paired ι 30 (startOf (K.shape 0) t) →
      k₁ < C.n → k₁ ≠ 0 → E ≠ 0 → Over E A v → Paired ι 20 v → Paired ι 22 (E ^ 2, E ^ 3) →
      let B := (2 * k₁ : C.S) • C.G
      ∃ u X ZZ : C.F, r = [[0], [u.val], [ZZ.val], [X.val], [ZZ.val]] ∧ Decides (A + B) X ZZ ∧ (ZZ = 0 → (u = 0 → A = B) ∧ (u ≠ 0 → A + B = 0))
  | 9, r => ∀ x y : ℕ, x < C.p → y < C.p → ι 10 = [x] → ι 11 = [y] → ι 13 = [(4 * C.b : C.F).val] →
      ∃ σ η t H : C.F, r = [[0], [(offBy C x y).val], [0], [1], [σ.val], [η.val], [t.val], [H.val]] ∧ ∀ P : C.Point, IsAff P (x : C.F) y → Opened K P σ η t H
  | 10, r => ∀ (P : C.Point) (σ η t H : C.F), P ≠ 0 → Opened K P σ η t H → Paired ι 40 (σ, η) → Paired ι 42 (t, H) → Factor C ι 2 → Written C K 2 P r
  | 11, r => ∀ u, ι 12 = [u] → u < C.n → r = [0] :: (digitsOf C (K.shape 0) u ++ [0]).map ([·])
  | 13, r => ∀ k₁ k₂, ι 12 = [k₁] → k₁ < C.n → (K.windows ≠ 0 → ι 11 = [k₂]) → k₂ < C.n →
      r = [0] :: (digitsOf C (K.shape 0) (k₁ + 2 ^ (K.shape 0).columns) ++ [0] ++ if K.windows = 0 then [] else [quarter C k₂]).map ([·])
  | 14, r => ∀ (P Q : C.Point) t k₁ k₂, Scaled 1 (K.shape 0) P t → HasComb K 2 ι Q → k₁ < C.n → k₂ < C.n → (if K.windows = 0 then ι 11 = [k₂] else ι 13 = [quarter C k₂]) →
      Picked ι (rowsFor C (K.shape 0) 1 t t (k₁ + 2 ^ (K.shape 0).columns) (k₁ + 2 ^ (K.shape 0).columns)) →
      ∃ X ZZ : C.F, r = [[0], [ZZ.val], [X.val], [ZZ.val]] ∧ Decides ((2 * k₁ : C.S) • P + (2 * k₂ : C.S) • Q) X ZZ ∧ Merged C K Q t k₁ k₂ X ZZ
  | 12, r => ∀ d (P : C.Point), ι 0 = values d → d.length = C.bytes → P ≠ 0 → HasComb K 3 ι P →
      if InRange C d then ∃ x : C.F, C.EcdhSecret (beNat d) P x ∧ r = [0] :: shown (beBytes C.bytes x.val) else r = refusal C.bytes
  | 15, r => if K.opens then ∀ (A B : C.Point) (a b G d e E : C.F), ι 44 = [a.val] ∧ ι 45 = [b.val] ∧ ι 46 = [G.val] ∧ ι 16 = [d.val] ∧ ι 17 = [e.val] ∧ ι 18 = [E.val] → Rep.jac B a b G → Rep.jac A d e E →
      ∃ X ZZ : C.F, r = [[0], [ZZ.val], [X.val], [ZZ.val]] ∧ Decides (B + A) X ZZ else if K.sums ∧ K.times then ∀ (Q : C.Point) k₁ k₂, Located C ι Q → ι 18 = [1] → ι 12 = [k₁] → ι 11 = [k₂] → k₁ < C.n → k₂ < C.n → k₁ ≠ 0 → k₂ ≠ 0 →
      ∃ X ZZ : C.F, r = [[0], [ZZ.val], [X.val], [ZZ.val]] ∧ Decides ((2 * k₁ : C.S) • C.G + (2 * k₂ : C.S) • Q) X ZZ else r = [[0]]
  | 16, r => if K.times ∨ K.opens then ∀ x y : ℕ, x < C.p → y < C.p → ι 16 = [x] → ι 17 = [y] → ι 13 = [K.b] → r = [[if offBy C x y = 0 then 0 else 1]] else r = [[0]]
  | 17, r => if K.method = 0 then r = [[0]] else ∀ (P : C.Point) (σ η t H : C.F), P ≠ 0 → Opened K P σ η t H → Paired ι 40 (σ, η) → Paired ι 42 (t, H) → Factor C ι 2 → Windowed K P r
  | 18, r => if K.opens then ∀ (Q : C.Point) k₁ k₂, Located C ι Q → ι 18 = [1] → ι 12 = [k₁] → ι 11 = [k₂] → k₁ < C.n → k₂ < C.n → k₁ ≠ 0 → k₂ ≠ 0 →
      ∃ a b c d e f : C.F, r = [[0], [a.val], [b.val], [c.val], [d.val], [e.val], [f.val]] ∧ Rep.jac ((2 * k₁ : C.S) • C.G) a b c ∧ Rep.jac ((2 * k₂ : C.S) • Q) d e f else if K.times then ∀ (Q : C.Point) k₂, Located C ι Q → ι 18 = [1] → ι 11 = [k₂] → k₂ < C.n → k₂ ≠ 0 →
      ∃ (E : C.F) (v : C.F × C.F), E ≠ 0 ∧ Over E ((2 * k₂ : C.S) • Q) v ∧ r = [[0], [v.1.val], [v.2.val], [(E ^ 2).val], [(E ^ 3).val]] else r = [[0]]
  | 20, r => ∀ d (P : C.Point), ι 0 = values d → d.length = C.bytes → P ≠ 0 → HasComb K 2 ι P →
      if InRange C d then ∃ x y : C.F, IsAff ((beNat d : C.S) • P) x y ∧ r = [0] :: shown (beBytes C.bytes x.val ++ beBytes C.bytes y.val) else r = refusal (2 * C.bytes)
  | 21, r => ∀ d, ι 0 = values d → d.length = 8 * C.bytes → HasComb K 1 ι C.G →
      if ∀ i < 8, InRange C (part C.bytes d i) then ∃ x y : ℕ → C.F, (∀ i < 8, IsAff ((beNat (part C.bytes d i) : C.S) • C.G) (x i) (y i)) ∧
        r = [0] :: shown (eight.flatMap fun i => beBytes C.bytes (x i).val ++ beBytes C.bytes (y i).val) else r = refusal (16 * C.bytes)
  | 22, r => ∀ d k (e : ℕ → ℕ), ι 0 = values d → ι 1 = values k → (∀ i < 8, ι (50 + i) = [e i] ∧ e i < C.n) → d.length = 8 * C.bytes → k.length = 8 * C.bytes → HasComb K 1 ι C.G →
      if ∀ i < 8, InRange C (part C.bytes d i) ∧ InRange C (part C.bytes k i) ∧ ∃ a b, C.EcdsaSigns (beNat (part C.bytes d i)) (beNat (part C.bytes k i)) (e i) a b then
        ∃ a b : ℕ → ℕ, (∀ i < 8, a i < C.n ∧ b i < C.n ∧ C.EcdsaSigns (beNat (part C.bytes d i)) (beNat (part C.bytes k i)) (e i) (a i) (b i)) ∧
          r = [0] :: shown (eight.flatMap fun i => beBytes C.bytes (a i) ++ beBytes C.bytes (b i))
      else r = refusal (16 * C.bytes)
  | 98, r => ∀ h, ι 0 = values h → h.length = 8 * K.stride → (∀ i < 8, beNat ((part K.stride h i).take C.bytes) < 2 * C.n) →
      r = [0] :: eight.map fun i => [beNat ((part K.stride h i).take C.bytes) % C.n]
  | 38, r => Lift.Says C ι 1 r | 39, r => Lift.Says C ι 4 r | 44, r => Lift.Says C ι 8 r | 45, r => Lift.Says C ι 16 r
  | 50, r => Batch.Says C K ι 0 r | 51, r => Batch.Says C K ι 1 r | 52, r => Batch.Says C K ι 2 r | 53, r => Batch.Says C K ι 3 r | 54, r => Batch.Says C K ι 4 r | 55, r => Batch.Says C K ι 5 r | 56, r => Batch.Says C K ι 6 r | 57, r => Batch.Says C K ι 7 r | 58, r => Batch.Says C K ι 8 r | 59, r => Batch.Says C K ι 9 r | 60, r => Batch.Says C K ι 10 r | 61, r => Batch.Says C K ι 11 r
  | 23, r => ∀ (T : ℕ → C.Point) A, (∀ i < 6, Stashed ι (40 + 4 * i) (T (sixOrder.getD i 0))) → Stashed ι (40 + 4 * 6) A → Factor C ι 2 → ∃ l, Dealt T A l ∧ r = [0] :: l
  | 24, r => ∀ u, ι 12 = [u] → u < C.n → r = [0] :: (digitsOf C (K.shape 0) (u + 2 ^ (K.shape 0).columns) ++ [0]).map ([·])
  | 25, r => ∀ (P : C.Point) t T A k₁ u, (K.shape 0).columns < K.across → Scaled 1 (K.shape 0) P t → HasTeeth ι T A → k₁ < C.n → ι 11 = [u] → u < 2 ^ 576 →
      Picked ι (rowsFor C (K.shape 0) 1 t t (k₁ + 2 ^ (K.shape 0).columns) (k₁ + 2 ^ (K.shape 0).columns)) →
      ∃ (E : C.F) (v : C.F × C.F), r = [[0], [(E ^ 2).val], [v.1.val], [v.2.val], [(E ^ 2).val], [(E ^ 3).val]] ∧ Arrived ((2 * k₁ : C.S) • P + (2 ^ K.across • A + spanned T K.across u)) E v
  | 26, r => ∀ (x y : ℕ) (v z : C.F × C.F), ι 10 = [x] → ι 11 = [y] → x < C.p → y < C.p → Paired ι 20 v → Paired ι 22 z → r = [[0], [((x * z.1 - v.1) ^ 2 + (2 * y * z.2 - v.2) ^ 2).val], [z.1.val]]
  | 46, r => ∀ t k₁ (A : C.Point) (E : C.F) (v : C.F × C.F), Begun 1 (K.shape 0) C.G t → Picked ι (rowsFor C (K.shape 0) 1 t t k₁ k₁) → Paired ι 30 (startOf (K.shape 0) t) →
      k₁ < C.n → k₁ ≠ 0 → E ≠ 0 → Over E A v → Paired ι 20 v → Paired ι 22 (E ^ 2, E ^ 3) →
      let B := (2 * k₁ : C.S) • C.G
      ∃ (u Z : C.F) (w : C.F × C.F), r = [[0], [u.val], [(Z ^ 2).val], [w.1.val], [w.2.val], [(Z ^ 2).val], [(Z ^ 3).val]] ∧ Arrived (A + B) Z w ∧ (Z = 0 → (u = 0 → A = B) ∧ (u ≠ 0 → A + B = 0))
  | 97, r => ∀ x y : ℕ, x < C.p → y < C.p → ι 10 = [x] → ι 11 = [y] → ι 13 = [(4 * C.b : C.F).val] →
      ∃ σ η t H : C.F, r = [[0], [(offBy C x y).val], [0], [1], [σ.val], [η.val], [t.val], [H.val]] ∧ ∀ P : C.Point, IsAff P (x : C.F) y → Opened K P σ η t H
  | i, r => if 27 ≤ i ∧ i < 38 then ∀ (B : C.Point) (σ η t H : C.F), B ≠ 0 → Opened K B σ η t H → Paired ι 40 (σ, η) → Paired ι 42 (t, H) →
        ∃ l, States (shareOf K.across (6 / (pieceOf i).1) ((pieceOf i).2 == 0) B) l ∧ r = [0] :: l
      else ∀ a (X ZZ : C.F), ι 10 = [a] → a < C.p → ι 20 = [X.val] → ι 22 = [ZZ.val] → r = [[0], [(X - a * ZZ).val], [ZZ.val]]

/-- A premise that Says has for the inputs: without one, nothing is said. -/
def Meets (i : ℕ) : Prop := ¬ ∀ r, Says C K ι i r

/-- If the words x hold inputs ι as the run is given them, the words y hold results of which Says holds; SCALARS has status 1 for r or s out of range. -/
def Promise (X : Format C.p) (i : ℕ) (x y : List W) : Prop :=
  ∀ ι, (∀ g ∈ (D.run i).given, g.Holds X ι x) →
    (Meets C D.consts ι i → ∃ r, Shows X y (D.run i).want r ∧ Says C D.consts ι i r) ∧
    (i = 3 → ∀ a b, ι 0 = values a → ι 1 = values b → a.length = C.bytes → b.length = C.bytes → ¬ (InRange C a ∧ InRange C b) → Shows X y [.data 0 [0]] [[1]])

/-- What is asked of the numbers in a dump; R is 2^(64 words). -/
def Dump.Fine (R : ℕ) : Prop :=
  let K := D.consts
  K.p = C.p ∧ K.n = C.n ∧ K.size = C.bytes ∧ R % C.n ≠ 0 ∧ (K.half < C.n ∧ 2 * K.half % C.n = R % C.n) ∧ (K.rr < C.n ∧ K.rr = R * R % C.n) ∧
  (K.halfY < C.p ∧ 2 * K.halfY = C.p + 1) ∧ (3 * C.n < 2 ^ 576 ∧ 2 ^ 257 < C.p ∧ 32 ≤ C.bytes) ∧ (∀ i < 4, (K.shape i).count ≤ 1000) ∧
  ((∀ i < 4, (i = 2 → K.windows = 0) → (K.shape i).join = 0 → (Fits C (K.shape i) ∧ Ahead C (K.shape i)) ∧ K.offset i = (K.shape i).ahead C.n ∧ K.offset i + 2 * C.n < 2 ^ 576) ∧
    (∀ i < 4, (K.shape i).join ≠ 0 → Topped C (K.shape i) ∧ K.offset i = (K.shape i).bare C.n ∧ K.offset i + 2 * C.n < 2 ^ 576) ∧ ((K.shape 0).join = 0 ∧ (K.shape 2).join = 0) ∧
    (K.windows ≠ 0 → K.shape 2 = six ∧ Room C six ∧ Wide C (K.windows - 1) ∧ (K.shape 0).columns = 8 ∧ K.offset 2 = offsetOf C (K.windows - 1) ∧ K.offset 2 + 2 * C.n < 2 ^ 576)) ∧
  (2 ≤ (K.shape 0).count ∧ (K.shape 2).count = 1 ∧ (K.windows = 0 → (K.shape 0).columns < (K.shape 2).columns) ∧ K.bare = K.offset 0 + 2 ^ (K.shape 0).columns ∧ K.bare + C.n < 2 ^ 576) ∧ (K.b = 4 * C.b % C.p ∧ K.bits = C.bits) ∧
  (∀ i < 4, Writable (K.shape i) (i == 2)) ∧ 4 * (K.shape 0).count * (K.shape 0).columns < 10000 ∧
  (D.run 0).want.length = 2 * C.bytes + 1 ∧ (D.run 1).want.length = C.bytes + 1 ∧ (D.run 2).want.length = 2 * C.bytes + 1 ∧ (D.run 12).want.length = C.bytes + 1 ∧
  (K.method ≠ 0 → K.Chained C ∧ (K.chain.selected → (K.extra 1 * R + K.chain.bad C ^ 2) % C.n = 0))
set_option synthInstance.maxSize 1024 in
instance (R : ℕ) : Decidable (D.Fine C R) := by unfold Dump.Fine; infer_instance
/-- And of the routines that it names -/
def Dump.Ok (R : ℕ) : Prop := D.Fine C R ∧ Wholes C D.consts

variable {C D K ι}

theorem Dump.Ok.plain {R : ℕ} (h : D.Fine C R ∧ D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) : D.Ok C R :=
  ⟨h.1, fun c => absurd (h.2.1.symm.trans c) nofun, fun c => absurd (h.2.2.1.symm.trans c) nofun, fun c => absurd (h.2.2.2.symm.trans c) nofun⟩

theorem Dump.Ok.of {R : ℕ} (h : D.Ok C R) (apart : Bool) : (D.consts apart).Of C R := by
  obtain ⟨⟨a, b, c, d, e, f, g, i, j, k, l, m, -, -, -, -, -, -, me⟩, w⟩ := h
  refine ⟨a, b, c, fun z => d (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 z)), ⟨e.1, ?_⟩, ⟨f.1, ?_⟩, ⟨g.1, ?_⟩, i, j, k.1, k.2.1, k.2.2.1, k.2.2.2, l, m.1.trans ?_, m.2, w,
    fun z => ⟨(me z).1, fun s => by exact_mod_cast (ZMod.natCast_eq_zero_iff _ C.n).2 (Nat.dvd_of_mod_eq_zero ((me z).2 s))⟩⟩
  · exact_mod_cast (ZMod.natCast_eq_natCast_iff' _ _ _).2 e.2
  · show ((D.consts.rr : ℕ) : C.S) = _
    rw [f.2, ZMod.natCast_mod, Nat.cast_mul]
  · show 2 * (D.consts.halfY : C.F) = 1
    simpa using congrArg (Nat.cast : ℕ → C.F) g.2
  · rw [← ZMod.val_natCast, Nat.cast_mul]; rfl

theorem Dump.Ok.writable {R : ℕ} (h : D.Ok C R) : ∀ i < 4, Writable (D.consts.shape i) (i == 2) := h.1.2.2.2.2.2.2.2.2.2.2.2.2.1

omit rt in
theorem Paired.congr {ι' : ℕ → List ℕ} (s : ∀ i < rawBase, ι' i = ι i) {h} (lt : h < 100) {q : C.F × C.F} (e : Paired ι h q) : Paired ι' h q :=
  ⟨(s _ (by unfold rawBase; omega)).trans e.1, (s _ (by unfold rawBase; omega)).trans e.2⟩
omit rt in
theorem Picked.congr {ι' : ℕ → List ℕ} (s : ∀ i < rawBase, ι' i = ι i) {c : Shape} (room : 4 * c.count * c.columns < 10000) {n t t' u u'} (hn : n ≤ 2)
    (e : Picked ι (rowsFor C c n t t' u u')) : Picked ι' (rowsFor C c n t t' u u') := fun j hj => by
  have l : (rowsFor C c n t t' u u').length ≤ 2 * (c.count * c.columns) := by simpa [rowsFor, Ops.rows, mul_assoc] using Nat.mul_le_mul_right _ hn
  rw [mul_assoc] at room
  rw [s, s]; exact e j hj
  all_goals unfold rawBase; omega

omit rt in
theorem HasComb.congr {ι' : ℕ → List ℕ} (s : ∀ i < rawBase, ι' i = ι i) {i} (few : (K.shape i).count ≤ 1000) {P : C.Point} (h : HasComb K i ι P) : HasComb K i ι' P := by
  obtain ⟨F, t, a, b, c⟩ := h
  have d {n} (hn : n ≤ 1001) (h : Describes n ι t) : Describes n ι' t := fun m hm => by
    rw [s, s]; exact h m hm
    all_goals unfold rawBase; omega
  refine ⟨F, t, a, b, ?_⟩
  have : (K.shape i).starts ≤ 1 := by unfold Shape.starts; split <;> omega
  split_ifs at c ⊢
  exacts [⟨d (by omega) c.1, c.2.1.congr s (by decide), c.2.2.congr s (by decide)⟩, ⟨d (by omega) c.1, (s 12 (by decide)).trans c.2⟩, ⟨d (by omega) c.1, c.2⟩]

omit rt in
theorem Stashed.congr {ι' : ℕ → List ℕ} (s : ∀ i < rawBase, ι' i = ι i) {h} (lt : h < 90) {P : C.Point} : Stashed ι h P → Stashed ι' h P :=
  fun ⟨σ, η, t, H, e, a, b⟩ => ⟨σ, η, t, H, e, a.congr s (by omega), b.congr s (by omega)⟩
omit rt in
theorem HasTeeth.congr {ι' : ℕ → List ℕ} (s : ∀ i < rawBase, ι' i = ι i) {T} {A : C.Point} : HasTeeth ι T A → HasTeeth ι' T A :=
  fun ⟨F, t, q, l, d, a, b, o⟩ => ⟨F, t, q, l, fun m hm => by rw [s, s]; exact d m hm; all_goals (unfold rawBase; omega), a.congr s (by decide), b.congr s (by decide), o⟩

omit rt in
theorem Located.congr {ι' : ℕ → List ℕ} (s : ∀ i < rawBase, ι' i = ι i) {P : C.Point} : Located C ι P → Located C ι' P :=
  fun ⟨x, y, a, b, c⟩ => ⟨x, y, (s 16 (by decide)).trans a, (s 17 (by decide)).trans b, c⟩
theorem Offered.congr {ι' : ℕ → List ℕ} (s : ∀ i < rawBase, ι' i = ι i) {R} (k : K.Of C R) {P : C.Point} (h : Offered C K ι P) : Offered C K ι' P := by
  unfold Offered at h ⊢; split at h <;> rename_i c
  · rw [if_pos c]; exact ⟨h.1.congr s, let ⟨F, a, b⟩ := h.2; ⟨F, (s 12 (by decide)).trans a, b⟩⟩
  · rw [if_neg c]; split at h <;> rename_i z
    · rw [if_pos z]; exact h.congr s (k.few 2 (by decide))
    · obtain ⟨F, t, a, b, d, e⟩ := h
      have := (k.method z).1.2.1.1
      rw [if_neg z]; exact ⟨F, t, a, b, fun m hm => by rw [s, s]; exact d m hm; all_goals (unfold rawBase; omega), e.1.congr s (by decide),
        (s 11 (by decide)).trans e.2.1, (s 16 (by decide)).trans e.2.2.1, (s 17 (by decide)).trans e.2.2.2⟩

section
variable {R : C.S} (k : K.Of C R) {d : Bytes} (e : ι 0 = values d) (l : d.length = C.bytes) (v : InRange C d)
include k e l v
theorem key_real (hc : HasComb K 1 ι C.G) : ∃ x y : C.F, IsAff ((beNat d : C.S) • C.G) x y ∧ (program (real C.p (ideal C R) ι) K 0).Holds (ideal C R) ([0] :: shown (beBytes C.bytes x.val ++ beBytes C.bytes y.val)) := by
  simp only [program]; split
  exacts [Whole.key_real (k.whole.1 ‹_›) rfl k _ e l v, times_real k (i := 1) (by simp) true C.G_ne_zero hc e l v.1 v.2]
theorem ecdh_real {P : C.Point} (hP : P ≠ 0) (hc : Offered C K ι P) : ∃ x : C.F, C.EcdhSecret (beNat d) P x ∧ (program (real C.p (ideal C R) ι) K 1).Holds (ideal C R) ([0] :: shown (beBytes C.bytes x.val)) := by
  simp only [program]; unfold Offered at hc; split <;> rename_i c
  · rw [if_pos c] at hc
    obtain ⟨⟨x, y, a, b, x1, y1, q⟩, F, f, f0, f1⟩ := hc
    exact Whole.shared_real (k.whole.2.1 c) rfl k _ e l a b f x1 y1 f0 f1 q v
  · rw [if_neg c] at hc
    split at hc <;> rename_i z
    · obtain ⟨x, y, a, b⟩ := times_real k (i := 2) (by simp) false hP hc e l v.1 v.2
      exact ⟨x, ⟨y, a⟩, by simpa [z] using b⟩
    · obtain ⟨x, y, a, b⟩ := byMethod_real k z hP hc e l v.1 v.2
      exact ⟨x, ⟨y, a⟩, by rwa [if_neg z]⟩
theorem signing_real (hc : HasComb K 1 ι C.G) {b : Bytes} {h : ℕ} (e1 : ι 1 = values b) (e2 : ι 12 = [h]) (lb : b.length = C.bytes) (he : h < 2 * C.n) (u : InRange C b) :
    ∃ out, (program (real C.p (ideal C R) ι) K 2).Holds (ideal C R) out ∧
      ((∃ r σ, r < C.n ∧ σ < C.n ∧ C.EcdsaSigns (beNat d) (beNat b) h r σ ∧ out = [0] :: shown (beBytes C.bytes r ++ beBytes C.bytes σ)) ∨
        out = [1] :: shown (zeros C.bytes ++ zeros C.bytes) ∧ ¬ ∃ r σ, C.EcdsaSigns (beNat d) (beNat b) h r σ) := by
  simp only [program]; split
  exacts [Whole.signed_real (k.whole.1 ‹_›) rfl k _ e e1 e2 l lb he v.1 v.2 u.1 u.2, sign_real k hc e e1 e2 l lb he v.1 v.2 u.1 u.2]
end
omit rt in
theorem program_ret {α δ} (S : Trace.Sig α δ) {i} (h : i < 3) : ∃ n v, program S K i = .ret n v := by
  interval_cases i <;> simp only [program] <;> split_ifs <;> exact ⟨_, _, rfl⟩

omit rt in
theorem values_inj {a b : Bytes} (h : values a = values b) : a = b := List.map_injective_iff.2 (fun _ _ => UInt8.toNat_inj.1) h
omit rt in
theorem bigEndian_values (b : Bytes) : bigEndian (values b) = beNat b := by simp [bigEndian, values, beNat, List.foldl_map, mul_comm]
omit rt in
theorem shown_zeros (n : ℕ) : [1] :: shown (zeros n ++ zeros n) = refusal (2 * n) := by simp [shown, zeros, refusal, two_mul]

omit rt in
theorem Holds.unique {T : RTree (List ℕ)} {I r r'} (h : T.Holds I r) (h' : T.Holds I r') (e : ∃ n v, T = .ret n v) : r = r' := by
  obtain ⟨n, v, rfl⟩ := e; exact h.2.symm.trans h'.2

/-- The words y show what the tree gives on what x holds. -/
def Takes (C : Curve) (R : C.S) (X : Format C.p) (given : List Given) (x y : List W) (want : List Arg) (E : Trace.Expected) : Prop := ∀ ι, (∀ g ∈ given, g.Holds X ι x) →
  ∀ Q : List (List ℕ) → Prop, (∀ ι', (∀ i < rawBase, ι' i = ι i) → ∃ r, (E (real C.p (ideal C R) ι')).Holds (ideal C R) r ∧ Q r) → ∃ r, Shows X y want r ∧ Q r
/-- With the string h of n bytes out of range, they show the status 1 and zeros. -/
def Spurns (X : Format C.p) (given : List Given) (x y : List W) (want : List Arg) (h n m : ℕ) : Prop := ∀ ι, (∀ g ∈ given, g.Holds X ι x) →
  h < rawBase → (ι h).length = n → ¬ (0 < bigEndian (ι h) ∧ bigEndian (ι h) < m) → Shows X y want ([1] :: .replicate (want.length - 1) [0])

/-- One of the eight numbers in a row is out of range. -/
def Bad8 (D : Dump) (b : List ℕ) : Prop := b.length = 8 * D.form.size ∧ ∃ j < 8, let a := bigEndian ((b.drop (D.form.size * j)).take D.form.size); ¬ (0 < a ∧ a < D.constant 4)

theorem promise_with {R : ℕ} (ok : D.Ok C R) {i} (apart) {T : List Arg → List (List ℕ) → Prop}
    (c1 : ∀ Q : List (List ℕ) → Prop, (∀ ι', (∀ i < rawBase, ι' i = ι i) → ∃ r, (program (real C.p (ideal C R) ι') (D.consts apart) i).Holds (ideal C R) r ∧ Q r) → ∃ r, T (D.run i).want r ∧ Q r)
    (c2 : ∀ h ∈ (if i < 2 ∨ i = 12 ∨ i = 20 then [0] else if i < 4 then [0, 1] else []), h < rawBase → (ι h).length = D.form.size → ¬ (0 < bigEndian (ι h) ∧ bigEndian (ι h) < D.constant 4) →
      let want := if i = 3 then [.data 0 [0]] else (D.run i).want; T want ([1] :: .replicate (want.length - 1) [0]))
    (c3 : ∀ h ∈ inRows i, Bad8 D (ι h) → T (D.run i).want ([1] :: .replicate ((D.run i).want.length - 1) [0]) := by intro h hh; unfold inRows at hh; split_ifs at hh <;> first | omega | cases hh) :
    (Meets C D.consts ι i → ∃ r, T (D.run i).want r ∧ Says C D.consts ι i r) ∧
    (i = 3 → ∀ a b, ι 0 = values a → ι 1 = values b → a.length = C.bytes → b.length = C.bytes → ¬ (InRange C a ∧ InRange C b) → T [.data 0 [0]] [[1]]) := by
  have k := ok.of apart
  have refuse (h : ℕ) (hh : h ∈ (if i < 2 ∨ i = 12 ∨ i = 20 then [0] else if i < 4 then [0, 1] else [])) {b : Bytes} (e : ι h = values b) (l : b.length = C.bytes) (bad : ¬ InRange C b) :=
    c2 h hh (by split_ifs at hh <;> simp at hh <;> unfold rawBase <;> omega) (by rw [e, values, List.length_map, l]; exact k.size.symm)
      (by rw [e, bigEndian_values, show D.constant 4 = C.n from k.n]; exact bad)
  dsimp only at refuse
  have refuse8 (h : ℕ) (hh : h ∈ inRows i) {b : Bytes} (e : ι h = values b) (l : b.length = 8 * C.bytes) (bad : ¬ ∀ j < 8, InRange C (part C.bytes b j)) := c3 h hh <| by
    have z : D.form.size = C.bytes := k.size
    simp only [not_forall] at bad
    obtain ⟨j, hj, bad⟩ := bad
    refine ⟨by rw [e, values, List.length_map, l, z], j, hj, ?_⟩
    rw [e, z, values, ← List.map_drop, ← List.map_take, ← values, bigEndian_values, show D.constant 4 = C.n from k.n]; exact bad
  refine ⟨fun m => ?_, fun i3 a b ea eb la lb bad => ?_⟩; swap
  · subst i3
    rcases not_and_or.1 bad with z | z
    exacts [refuse 0 (by simp) ea la z, refuse 1 (by simp) eb lb z]
  have go {Q : List (List ℕ) → Prop} (h : ∀ ι', (∀ i < rawBase, ι' i = ι i) → ∃ r, (program (real C.p (ideal C R) ι') (D.consts apart) i).Holds (ideal C R) r ∧ Q r) :=
    c1 Q h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, wr, room, w0, w1, w2, w3, -⟩ := ok.1
  simp only [Meets, not_forall] at m
  obtain ⟨r0, m⟩ := m
  have bs (i) : Batch.Says C (D.consts apart) ι i = Batch.Says C D.consts ι i := by funext r; unfold Batch.Says; rfl
  unfold Says at m ⊢
  split at m <;> (try simp only [not_forall] at m)
  · obtain ⟨d, e, l, hc, -⟩ := m
    by_cases v : InRange C d
    · refine go fun ι' s => ?_
      obtain ⟨x, y, a, b⟩ := key_real k ((s 0 (by decide)).trans e) l v (hc.congr s (k.few 1 (by decide)))
      exact ⟨_, b, fun d' e' _ _ => by obtain rfl := values_inj (e.symm.trans e'); rw [if_pos v]; exact ⟨x, y, a, rfl⟩⟩
    · exact ⟨_, refuse 0 (by simp) e l v, fun d' e' _ _ => by obtain rfl := values_inj (e.symm.trans e'); simp [v, w0, refusal]⟩
  · obtain ⟨d, P, e, l, hP, hc, -⟩ := m
    by_cases v : InRange C d
    · refine go fun ι' s => ?_
      have t := fun P hP hc => ecdh_real (ι := ι') k ((s 0 (by decide)).trans e) l v (P := P) hP (Offered.congr s k hc)
      obtain ⟨x, a, b⟩ := t P hP hc
      refine ⟨_, b, fun d' P' e' _ hP' hc' => ?_⟩
      obtain rfl := values_inj (e.symm.trans e')
      obtain ⟨x', a', b'⟩ := t P' hP' hc'
      rw [if_pos v]; exact ⟨x', a', Holds.unique b b' (program_ret _ (by decide))⟩
    · exact ⟨_, refuse 0 (by simp) e l v, fun d' _ e' _ _ _ => by obtain rfl := values_inj (e.symm.trans e'); simp [v, w1, refusal]⟩
  · obtain ⟨d, n, e, e0, e1, e2, l0, l1, he, hc, -⟩ := m
    have same {d' n' e'} (a : ι 0 = values d') (b : ι 1 = values n') (c : ι 12 = [e']) : d = d' ∧ n = n' ∧ e = e' :=
      ⟨values_inj (e0.symm.trans a), values_inj (e1.symm.trans b), by simpa using e2.symm.trans c⟩
    by_cases v : InRange C d; swap
    · exact ⟨_, refuse 0 (by simp) e0 l0 v, fun _ _ _ a b c _ _ _ _ => by obtain ⟨rfl, rfl, rfl⟩ := same a b c; simp [v, w2, refusal]⟩
    by_cases u : InRange C n; swap
    · exact ⟨_, refuse 1 (by simp) e1 l1 u, fun _ _ _ a b c _ _ _ _ => by obtain ⟨rfl, rfl, rfl⟩ := same a b c; simp [u, w2, refusal]⟩
    refine go fun ι' s => ?_
    obtain ⟨out, a, b⟩ := signing_real k ((s 0 (by decide)).trans e0) l0 v (hc.congr s (k.few 1 (by decide))) ((s 1 (by decide)).trans e1) ((s 12 (by decide)).trans e2) l1 he u
    refine ⟨_, a, fun _ _ _ a b' c _ _ _ _ => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := same a b' c
    rcases b with ⟨r, σ, b⟩ | b
    · rw [if_pos ⟨v, u, _, _, b.2.2.1⟩]; exact ⟨r, σ, b⟩
    · rw [if_neg fun c => b.2 c.2.2, b.1, shown_zeros]
  · obtain ⟨a, b, e, e0, e1, e2, l0, l1, he, v, u, -⟩ := m
    refine go fun ι' s => ?_
    obtain ⟨k₁, k₂, h, t⟩ := scalars_real k ((s 0 (by decide)).trans e0) ((s 1 (by decide)).trans e1) ((s 12 (by decide)).trans e2) l0 l1 he v.1 v.2 u.1 u.2
    refine ⟨_, t, fun _ _ _ a b c _ _ _ _ _ => ?_⟩
    obtain rfl := values_inj (e0.symm.trans a)
    obtain rfl := values_inj (e1.symm.trans b)
    obtain rfl : e = _ := by simpa using e2.symm.trans c
    exact ⟨_, _, h, rfl⟩
  · obtain ⟨k₁, k₂, e1, e2, h1, h2, -⟩ := m
    refine go fun ι' s => ?_
    have t := fun a b (e1 : ι 12 = [a]) (e2 : ι 11 = [b]) => prepared_real (ι := ι') k ((s 12 (by decide)).trans e1) ((s 11 (by decide)).trans e2)
    exact ⟨_, t _ _ e1 e2 h1 h2, fun _ _ a b c d => Holds.unique (t _ _ e1 e2 h1 h2) (t _ _ a b c d) ⟨_, _, rfl⟩⟩
  · obtain ⟨P, Q, t, t', k₁, k₂, a, b, h1, h2, e, hs, -⟩ := m
    refine go fun ι' s => ?_
    have g := fun P Q t t' k₁ k₂ a b h1 h2 e (hs : _ → _) => preparedSum_real (ι := ι') k (P := P) (Q := Q) (t := t) (t' := t') a b (k₁ := k₁) (k₂ := k₂) h1 h2 (.congr s room le_rfl e) fun c => .congr s (by decide) (hs c)
    obtain ⟨_, _, t, -⟩ := g _ _ _ _ _ _ a b h1 h2 e hs
    refine ⟨_, t, fun _ _ _ _ _ _ a b h1 h2 e hs => ?_⟩
    obtain ⟨X, ZZ, t', z⟩ := g _ _ _ _ _ _ a b h1 h2 e hs
    exact ⟨X, ZZ, Holds.unique t t' ⟨_, _, rfl⟩, z⟩
  · obtain ⟨Q, k₂, hQ, hc, e, h1, h2, -⟩ := m
    refine go fun ι' s => ?_
    have g := fun Q a hQ hc (e : ι 11 = [a]) => onceKey_real (ι := ι') k (Q := Q) hQ (HasComb.congr s (k.few 2 (by decide)) hc) ((s 11 (by decide)).trans e)
    obtain ⟨E, v, -, -, t⟩ := g _ _ hQ hc e h1 h2
    refine ⟨_, t, fun _ _ a b c d e => ?_⟩
    obtain ⟨E', v', x, y, t'⟩ := g _ _ a b c d e
    exact ⟨E', v', x, y, Holds.unique t t' ⟨_, _, rfl⟩⟩
  · obtain ⟨t0, k₁, A, E, v, hc, e, hs, h1, h2, E0, o, i0, i2, -⟩ := m
    refine go fun ι' s => ?_
    have g := fun t0 a A E v hc e hs h1 h2 E0 o i0 i2 => onceG_real (ι := ι') k (t := t0) hc (k₁ := a) (.congr s room one_le_two e) (.congr s (by decide) hs) h1 h2 (A := A) (E := E) (r := v) E0 o
      (.congr s (by decide) i0) (.congr s (by decide) i2)
    obtain ⟨_, _, _, t, -⟩ := g _ _ _ _ _ hc e hs h1 h2 E0 o i0 i2
    refine ⟨_, t, fun _ _ _ _ _ hc e hs h1 h2 E0 o i0 i2 => ?_⟩
    obtain ⟨u, X, ZZ, t', z⟩ := g _ _ _ _ _ hc e hs h1 h2 E0 o i0 i2
    exact ⟨u, X, ZZ, Holds.unique t t' ⟨_, _, rfl⟩, z⟩
  · obtain ⟨a, b, ha, hb, e0, e1, e3, -⟩ := m
    refine go fun ι' s => ?_
    have g := fun a b ha hb (e0 : ι 10 = [a]) (e1 : ι 11 = [b]) => curveTest_real (R := R) (K := D.consts apart) (ι := ι') ha hb ((s 10 (by decide)).trans e0) ((s 11 (by decide)).trans e1) ((s 13 (by decide)).trans e3)
    obtain ⟨_, _, _, _, t, -⟩ := g _ _ ha hb e0 e1
    refine ⟨_, t, fun _ _ a b c d _ => ?_⟩
    obtain ⟨σ, η, u, H, t', z⟩ := g _ _ a b c d
    exact ⟨σ, η, u, H, Holds.unique t t' ⟨_, _, rfl⟩, z⟩
  · obtain ⟨P, σ, η, u, H, hP, e, e0, e1, hF, -⟩ := m
    refine go fun ι' s => ?_
    have g := fun P σ η u H hP e e0 e1 => onceComb_real (ι := ι') k (wr 2 (by decide)) (P := P) hP (σ := σ) (η := η) (t := u) (H := H) e (.congr s (by decide) e0) (.congr s (by decide) e1)
      (by rwa [Factor, s 12 (by decide)])
    obtain ⟨_, _, -, -, t⟩ := g _ _ _ _ _ hP e e0 e1
    refine ⟨_, t, fun _ _ _ _ _ a b c d _ => ?_⟩
    obtain ⟨Z, l, z, y, t'⟩ := g _ _ _ _ _ a b c d
    exact ⟨Z, l, z, by simp, y, Holds.unique t t' ⟨_, _, rfl⟩⟩
  · obtain ⟨a, e, h, -⟩ := m
    refine go fun ι' s => ?_
    have g := fun a (e : ι 12 = [a]) => onceDigits_real (ι := ι') k ((s 12 (by decide)).trans e)
    exact ⟨_, g _ e h, fun _ a b => Holds.unique (g _ e h) (g _ a b) ⟨_, _, rfl⟩⟩
  · obtain ⟨a, b, e, h, e', h', -⟩ := m
    refine go fun ι' s => ?_
    have g := fun a b (e : ι 12 = [a]) h (e' : _ → ι 11 = [b]) => bothDigits_real (ι := ι') k ((s 12 (by decide)).trans e) h fun w => (s 11 (by decide)).trans (e' w)
    exact ⟨_, g _ _ e h e' h', fun _ _ a b c d => Holds.unique (g _ _ e h e' h') (g _ _ a b c d) ⟨_, _, rfl⟩⟩
  · obtain ⟨P, Q, t, k₁, k₂, a, b, h1, h2, e, hs, -⟩ := m
    refine go fun ι' s => ?_
    have g := fun P Q t k₁ k₂ a b h1 h2 (e : if _ then ι 11 = [k₂] else ι 13 = [quarter C k₂]) hs => bothSum_real (ι := ι') k (P := P) (Q := Q) (t := t) a (HasComb.congr s (k.few 2 (by decide)) b) (k₁ := k₁) h1 h2
      (by rwa [s 11 (by decide), s 13 (by decide)]) (.congr s room one_le_two hs)
    obtain ⟨_, _, t, -⟩ := g _ _ _ _ _ a b h1 h2 e hs
    refine ⟨_, t, fun _ _ _ _ _ a b h1 h2 e hs => ?_⟩
    obtain ⟨X, ZZ, t', z⟩ := g _ _ _ _ _ a b h1 h2 e hs
    exact ⟨X, ZZ, Holds.unique t t' ⟨_, _, rfl⟩, z⟩
  · obtain ⟨d, P, e, l, hP, hc, -⟩ := m
    by_cases v : InRange C d
    · refine go fun ι' s => ?_
      have t := fun P hP hc => times_real (ι := ι') k (i := 3) (by simp) false (P := P) hP (HasComb.congr s (k.few 3 (by decide)) hc) ((s 0 (by decide)).trans e) l v.1 v.2
      obtain ⟨x, y, a, b⟩ := t P hP hc
      refine ⟨_, b, fun d' P' e' _ hP' hc' => ?_⟩
      obtain rfl := values_inj (e.symm.trans e')
      obtain ⟨x', y', a', b'⟩ := t P' hP' hc'
      rw [if_pos v]; exact ⟨x', ⟨y', a'⟩, by simpa using Holds.unique b b' ⟨_, _, rfl⟩⟩
    · exact ⟨_, refuse 0 (by simp) e l v, fun d' _ e' _ _ _ => by obtain rfl := values_inj (e.symm.trans e'); simp [v, w3, refusal]⟩
  · refine go fun ι' s => ?_
    simp only [program]
    split at m <;> rename_i c'
    · simp only [not_forall] at m
      obtain ⟨A, B, a, b, G, d, e, E, i, jb, ja, -⟩ := m
      rw [if_pos (show (D.consts apart).opens from c')]
      have g := fun A B a b G d e E (i : ι 44 = _ ∧ ι 45 = _ ∧ ι 46 = _ ∧ ι 16 = _ ∧ ι 17 = _ ∧ ι 18 = _) => openSum_real (ι := ι') k (A := A) (B := B) (a := a) (b := b) (G := G) (d := d) (e := e) (E := E)
        (by rwa [s 44 (by decide), s 45 (by decide), s 46 (by decide), s 16 (by decide), s 17 (by decide), s 18 (by decide)])
      obtain ⟨_, _, t, -⟩ := g _ _ _ _ _ _ _ _ i jb ja
      refine ⟨_, t, (if_pos c').mpr fun _ _ _ _ _ _ _ _ a b d => ?_⟩
      obtain ⟨X, ZZ, t', z⟩ := g _ _ _ _ _ _ _ _ a b d
      exact ⟨X, ZZ, Holds.unique t t' ⟨_, _, rfl⟩, z⟩
    rw [if_neg (show ¬ (D.consts apart).opens from c')]
    simp only [if_neg c']
    split at m <;> rename_i c
    · simp only [not_forall] at m
      obtain ⟨Q, k₁, k₂, hQ, ez, e1, e2, h1, h2, z1, z2, -⟩ := m
      rw [if_pos (show ((D.consts apart).sums && (D.consts apart).times) = true from Bool.and_eq_true_iff.2 c)]
      have g := fun Q k₁ k₂ (hQ : Located C ι Q) (e1 : ι 12 = [k₁]) (e2 : ι 11 = [k₂]) h1 h2 z1 z2 => let ⟨_, _, a, b, x1, y1, q⟩ := hQ.congr s
        summed_real (ι := ι') k ⟨(Bool.and_eq_true_iff.1 c.1).1, c.2⟩ ((s 12 (by decide)).trans e1) ((s 11 (by decide)).trans e2) a b ((s 18 (by decide)).trans ez) h1 h2 z1 z2 x1 y1 q
      obtain ⟨_, _, t, -⟩ := g _ _ _ hQ e1 e2 h1 h2 z1 z2
      refine ⟨_, t, (if_pos c).mpr fun _ _ _ a _ b d e f u w => ?_⟩
      obtain ⟨X, ZZ, t', z⟩ := g _ _ _ a b d e f u w
      exact ⟨X, ZZ, Holds.unique t t' ⟨_, _, rfl⟩, z⟩
    · rw [if_neg (show ¬ ((D.consts apart).sums && (D.consts apart).times) = true from fun e => c (Bool.and_eq_true_iff.1 e))]
      exact ⟨_, ⟨fine_real, congrArg ([·]) fine_status⟩, (if_neg c).mpr rfl⟩
  · refine go fun ι' s => ?_
    simp only [program]
    split at m <;> rename_i c
    · simp only [not_forall] at m
      obtain ⟨a, b, ha, hb, e0, e1, e3, -⟩ := m
      rw [if_pos (by simpa [Dump.consts] using c)]
      have g := fun a b ha hb (e0 : ι 16 = [a]) (e1 : ι 17 = [b]) => pointCheck_real (ι := ι') k ((s 16 (by decide)).trans e0) ((s 17 (by decide)).trans e1) ((s 13 (by decide)).trans e3) ha hb
      exact ⟨_, g _ _ ha hb e0 e1, (if_pos c).mpr fun _ _ a' b' c' d' _ => Holds.unique (g _ _ ha hb e0 e1) (g _ _ a' b' c' d') ⟨_, _, rfl⟩⟩
    · rw [if_neg (by simpa [Dump.consts] using c)]
      exact ⟨_, ⟨fine_real, congrArg ([·]) fine_status⟩, (if_neg c).mpr rfl⟩
  · refine go fun ι' s => ?_
    simp only [program]
    split at m <;> rename_i z
    · rw [if_pos (show (D.consts apart).method = 0 from z)]
      exact ⟨_, ⟨fine_real, congrArg ([·]) fine_status⟩, (if_pos z).mpr rfl⟩
    simp only [not_forall] at m
    obtain ⟨P, σ, η, u, H, hP, e, e0, e1, hF, -⟩ := m
    rw [if_neg (show ¬ (D.consts apart).method = 0 from z)]
    have g := fun P σ η u H hP e e0 e1 => windowTables_real (ι := ι') k z (P := P) hP (σ := σ) (η := η) (t := u) (H := H) e (.congr s (by decide) e0) (.congr s (by decide) e1)
      (by rwa [Factor, s 12 (by decide)])
    obtain ⟨_, t, -⟩ := g _ _ _ _ _ hP e e0 e1
    refine ⟨_, t, (if_neg z).mpr fun _ _ _ _ _ a b c d _ => ?_⟩
    obtain ⟨_, t', y⟩ := g _ _ _ _ _ a b c d
    exact Holds.unique t t' ⟨_, _, rfl⟩ ▸ y
  · refine go fun ι' s => ?_
    simp only [program]
    split at m <;> rename_i c
    · simp only [not_forall] at m
      obtain ⟨Q, k₁, k₂, hQ, ez, e1, e2, h1, h2, z1, z2, -⟩ := m
      rw [if_pos (show (D.consts apart).opens from c)]
      have g := fun Q k₁ k₂ (hQ : Located C ι Q) (e1 : ι 12 = [k₁]) (e2 : ι 11 = [k₂]) h1 h2 z1 z2 => let ⟨_, _, a, b, x1, y1, q⟩ := hQ.congr s
        openPair_real (ι := ι') k c ((s 12 (by decide)).trans e1) ((s 11 (by decide)).trans e2) a b ((s 18 (by decide)).trans ez) h1 h2 z1 z2 x1 y1 q
      obtain ⟨_, _, _, _, _, _, t, -⟩ := g _ _ _ hQ e1 e2 h1 h2 z1 z2
      refine ⟨_, t, (if_pos c).mpr fun _ _ _ a _ b d e f u w => ?_⟩
      obtain ⟨_, _, _, _, _, _, t', z⟩ := g _ _ _ a b d e f u w
      exact ⟨_, _, _, _, _, _, Holds.unique t t' ⟨_, _, rfl⟩, z⟩
    rw [if_neg (show ¬ (D.consts apart).opens from c)]
    simp only [if_neg c]
    split at m <;> rename_i c
    · simp only [not_forall] at m
      obtain ⟨Q, k₂, hQ, ez, e2, h2, z2, -⟩ := m
      rw [if_pos (show (D.consts apart).times from c)]
      have g := fun Q k₂ (hQ : Located C ι Q) (e2 : ι 11 = [k₂]) h2 z2 => let ⟨_, _, a, b, x1, y1, q⟩ := hQ.congr s
        timesKey_real (ι := ι') k c ((s 11 (by decide)).trans e2) a b ((s 18 (by decide)).trans ez) h2 z2 x1 y1 q
      obtain ⟨_, _, -, -, t⟩ := g _ _ hQ e2 h2 z2
      refine ⟨_, t, (if_pos c).mpr fun _ _ a _ b d e => ?_⟩
      obtain ⟨E, v, x, y, t'⟩ := g _ _ a b d e
      exact ⟨E, v, x, y, Holds.unique t t' ⟨_, _, rfl⟩⟩
    · rw [if_neg (show ¬ (D.consts apart).times from c)]
      exact ⟨_, ⟨fine_real, congrArg ([·]) fine_status⟩, (if_neg c).mpr rfl⟩
  · obtain ⟨d, P, e, l, hP, hc, -⟩ := m
    by_cases v : InRange C d
    · refine go fun ι' s => ?_
      have t := fun P hP hc => times_real (ι := ι') k (i := 2) (by simp) true (P := P) hP (HasComb.congr s (k.few 2 (by decide)) hc) ((s 0 (by decide)).trans e) l v.1 v.2
      obtain ⟨x, y, a, b⟩ := t P hP hc
      refine ⟨_, b, fun d' P' e' _ hP' hc' => ?_⟩
      obtain rfl := values_inj (e.symm.trans e')
      obtain ⟨x', y', a', b'⟩ := t P' hP' hc'
      rw [if_pos v]; exact ⟨x', y', a', by simpa using Holds.unique b b' ⟨_, _, rfl⟩⟩
    · exact ⟨_, refuse 0 (by simp) e l v, fun d' _ e' _ _ _ => by
        obtain rfl := values_inj (e.symm.trans e'); simp [v, refusal, Dump.run, Dump.plain, Dump.make, Dump.places, show D.form.size = C.bytes from k.size]⟩
  · obtain ⟨d, e, l, hc, -⟩ := m
    by_cases v : ∀ i < 8, InRange C (part C.bytes d i)
    · refine go fun ι' s => ?_
      obtain ⟨x, y, a, b⟩ := keys8_real k (hc.congr s (k.few 1 (by decide))) ((s 0 (by decide)).trans e) l v
      exact ⟨_, b, fun d' e' _ _ => by obtain rfl := values_inj (e.symm.trans e'); rw [if_pos v]; exact ⟨x, y, a, rfl⟩⟩
    · exact ⟨_, refuse8 0 (by decide) e l v, fun d' e' _ _ => by
        obtain rfl := values_inj (e.symm.trans e'); rw [if_neg v]; simp [refusal, Dump.run, Dump.plain, Dump.make, Dump.places, show D.form.size = C.bytes from k.size]⟩
  · obtain ⟨d, n, e, e0, e1, e2, l0, l1, hc, -⟩ := m
    have w : (D.run 22).want.length - 1 = 16 * C.bytes := by simp [Dump.run, Dump.plain, Dump.make, Dump.places, show D.form.size = C.bytes from k.size]
    by_cases v : ∀ i < 8, InRange C (part C.bytes d i); swap
    · exact ⟨_, refuse8 0 (by decide) e0 l0 v, fun _ _ _ a _ _ _ _ _ => by obtain rfl := values_inj (e0.symm.trans a); rw [if_neg fun c => v fun i hi => (c i hi).1, w, refusal]⟩
    by_cases u : ∀ i < 8, InRange C (part C.bytes n i); swap
    · exact ⟨_, refuse8 1 (by decide) e1 l1 u, fun _ _ _ _ b _ _ _ _ => by obtain rfl := values_inj (e1.symm.trans b); rw [if_neg fun c => u fun i hi => (c i hi).2.1, w, refusal]⟩
    refine go fun ι' s => ?_
    obtain ⟨out, a, b⟩ := signs8_real k (hc.congr s (k.few 1 (by decide))) ((s 0 (by decide)).trans e0) ((s 1 (by decide)).trans e1)
      (fun i hi => ⟨(s _ (by unfold rawBase; omega)).trans (e2 i hi).1, (e2 i hi).2⟩) l0 l1 v u
    refine ⟨_, a, fun _ _ e' a b' c _ _ _ => ?_⟩
    obtain rfl := values_inj (e0.symm.trans a)
    obtain rfl := values_inj (e1.symm.trans b')
    have z (i) (hi : i < 8) : e' i = e i := by simpa using (c i hi).1.symm.trans (e2 i hi).1
    rcases b with ⟨r, σ, b⟩ | b
    · rw [if_pos fun i hi => ⟨v i hi, u i hi, _, _, z i hi ▸ (b.1 i hi).2.2⟩]; exact ⟨r, σ, fun i hi => z i hi ▸ b.1 i hi, b.2⟩
    · rw [if_neg fun c => b.2 fun i hi => z i hi ▸ (c i hi).2.2, b.1, refusal]
  · obtain ⟨h, e, l, lt, -⟩ := m
    exact go fun ι' s => ⟨_, digests8_real k ((s 0 (by decide)).trans e) l lt, fun _ e' _ _ => by obtain rfl := values_inj (e.symm.trans e'); rfl⟩
  iterate 4 exact go fun ι' s => Lift.promised k (by decide) (by decide) r0 (by simpa [Lift.Says] using m) fun i h => s i (by unfold rawBase; omega)
  iterate 12 exact go fun ι' s => by rw [← bs] at m ⊢; have := Batch.promised k _ (fun i h => s i (by unfold rawBase; omega)) _ m; exact this
  · obtain ⟨T, A, a, b, c, -⟩ := m
    refine go fun ι' s => ?_
    have g := fun T A (a : ∀ i < 6, _) b => bases_real (R := R) (ι := ι') (T := T) (A := A) (fun i hi => Stashed.congr s (by omega) (a i hi)) (Stashed.congr s (by omega) b) (by rwa [Factor, s 12 (by decide)])
    obtain ⟨_, -, t⟩ := g _ _ a b
    refine ⟨_, t, fun _ _ a b _ => ?_⟩
    obtain ⟨l, z, t'⟩ := g _ _ a b
    exact ⟨l, z, Holds.unique t t' ⟨_, _, rfl⟩⟩
  · obtain ⟨a, e, h, -⟩ := m
    refine go fun ι' s => ?_
    have g := fun a (e : ι 12 = [a]) => halves_real (ι := ι') k ((s 12 (by decide)).trans e)
    exact ⟨_, g _ e h, fun _ a b => Holds.unique (g _ e h) (g _ a b) ⟨_, _, rfl⟩⟩
  · obtain ⟨P, t, T, A, k₁, u, lt, a, b, h1, e, h2, hs, -⟩ := m
    refine go fun ι' s => ?_
    have g := fun P t T A k₁ u a b h1 (e : ι 11 = [u]) h2 hs => halvesSum_real (ι := ι') k lt (P := P) (t := t) a (T := T) (A := A) (HasTeeth.congr s b) (k₁ := k₁) h1 ((s 11 (by decide)).trans e) h2 (.congr s room one_le_two hs)
    obtain ⟨_, _, t, -⟩ := g _ _ _ _ _ _ a b h1 e h2 hs
    refine ⟨_, t, fun _ _ _ _ _ _ _ a b h1 e h2 hs => ?_⟩
    obtain ⟨E, v, t', z⟩ := g _ _ _ _ _ _ a b h1 e h2 hs
    exact ⟨E, v, Holds.unique t t' ⟨_, _, rfl⟩, z⟩
  · obtain ⟨x, y, v, z, a, b, c, d, e, f, -⟩ := m
    refine go fun ι' s => ?_
    have g := fun x y v z (a : ι 10 = [x]) (b : ι 11 = [y]) c d e f => equal_real (C := C) (R := R) (ι := ι') (r := v) (z := z) ((s 10 (by decide)).trans a) ((s 11 (by decide)).trans b) c d (.congr s (by decide) e) (.congr s (by decide) f)
    exact ⟨_, g _ _ _ _ a b c d e f, fun _ _ _ _ a' b' c' d' e' f' => Holds.unique (g _ _ _ _ a b c d e f) (g _ _ _ _ a' b' c' d' e' f') ⟨_, _, rfl⟩⟩
  · obtain ⟨t0, k₁, A, E, v, hc, e, hs, h1, h2, E0, o, i0, i2, -⟩ := m
    refine go fun ι' s => ?_
    have g := fun t0 a A E v hc e hs h1 h2 E0 o i0 i2 => onceAll_real (ι := ι') k (t := t0) hc (k₁ := a) (.congr s room one_le_two e) (.congr s (by decide) hs) h1 h2 (A := A) (E := E) (r := v) E0 o
      (.congr s (by decide) i0) (.congr s (by decide) i2)
    obtain ⟨_, _, _, t, -⟩ := g _ _ _ _ _ hc e hs h1 h2 E0 o i0 i2
    refine ⟨_, t, fun _ _ _ _ _ hc e hs h1 h2 E0 o i0 i2 => ?_⟩
    obtain ⟨u, X, ZZ, t', z⟩ := g _ _ _ _ _ hc e hs h1 h2 E0 o i0 i2
    exact ⟨u, X, ZZ, Holds.unique t t' ⟨_, _, rfl⟩, z⟩
  · obtain ⟨a, b, ha, hb, e0, e1, e3, -⟩ := m
    refine go fun ι' s => ?_
    have g := fun a b ha hb (e0 : ι 10 = [a]) (e1 : ι 11 = [b]) => curveTest_real (R := R) (K := D.consts apart) (ι := ι') ha hb ((s 10 (by decide)).trans e0) ((s 11 (by decide)).trans e1) ((s 13 (by decide)).trans e3)
    obtain ⟨_, _, _, _, t, -⟩ := g _ _ ha hb e0 e1
    refine ⟨_, t, fun _ _ a b c d _ => ?_⟩
    obtain ⟨σ, η, u, H, t', z⟩ := g _ _ a b c d
    exact ⟨σ, η, u, H, Holds.unique t t' ⟨_, _, rfl⟩, z⟩
  have p : (fun ι' => program (real C.p (ideal C R) ι') (D.consts apart) i) = fun ι' => if 27 ≤ i ∧ i < 38 then piece (real C.p (ideal C R) ι') (D.consts apart) (pieceOf i).1 (pieceOf i).2 else compare (real C.p (ideal C R) ι') := by
    funext; unfold program; split <;> first | contradiction | rfl
  split at m <;> rename_i w <;> simp only [not_forall] at m
  · obtain ⟨B, σ, η, t, H, hB, e, e0, e1, -⟩ := m
    refine go fun ι' s => ?_
    have g := fun B σ η t H hB e e0 e1 => piece_real (ι := ι') k (count := (pieceOf i).1) (j := (pieceOf i).2) (by unfold pieceOf; split_ifs <;> simp) (B := B) hB (σ := σ) (η := η) (t := t) (H := H) e
      (.congr s (by decide) e0) (.congr s (by decide) e1)
    obtain ⟨_, -, u⟩ := g _ _ _ _ _ hB e e0 e1
    rw [congrFun p ι', if_pos w]
    refine ⟨_, u, ?_⟩
    rw [if_pos w]
    intro _ _ _ _ _ a b c d
    obtain ⟨l, z, u'⟩ := g _ _ _ _ _ a b c d
    exact ⟨l, z, Holds.unique u u' ⟨_, _, rfl⟩⟩
  · obtain ⟨a, X, ZZ, e, h, i0, i2, -⟩ := m
    simp only [if_neg w]
    refine go fun ι' s => ?_
    replace p := (congrFun p ι').trans (if_neg w)
    have g := fun a (X ZZ : C.F) (e : ι 10 = [a]) h (i0 : ι 20 = _) (i2 : ι 22 = _) =>
      compare_real (R := R) (ι := ι') (X := X) (ZZ := ZZ) ((s 10 (by decide)).trans e) h ((s 20 (by decide)).trans i0) ((s 22 (by decide)).trans i2)
    rw [p]
    exact ⟨_, g _ _ _ e h i0 i2, fun _ _ _ a b c d => Holds.unique (g _ _ _ e h i0 i2) (g _ _ _ a b c d) ⟨_, _, rfl⟩⟩

theorem promise_one {R : ℕ} (ok : D.Ok C R) {X : Format C.p} {i} (apart) {y : List W}
    (c1 : ∀ Q : List (List ℕ) → Prop, (∀ ι', (∀ i < rawBase, ι' i = ι i) → ∃ r, (program (real C.p (ideal C R) ι') (D.consts apart) i).Holds (ideal C R) r ∧ Q r) → ∃ r, Shows X y (D.run i).want r ∧ Q r)
    (c2 : ∀ h ∈ (if i < 2 ∨ i = 12 ∨ i = 20 then [0] else if i < 4 then [0, 1] else []), h < rawBase → (ι h).length = D.form.size → ¬ (0 < bigEndian (ι h) ∧ bigEndian (ι h) < D.constant 4) →
      let want := if i = 3 then [.data 0 [0]] else (D.run i).want; Shows X y want ([1] :: .replicate (want.length - 1) [0]))
    (c3 : ∀ h ∈ inRows i, Bad8 D (ι h) → Shows X y (D.run i).want ([1] :: .replicate ((D.run i).want.length - 1) [0]) := by intro h hh; unfold inRows at hh; split_ifs at hh <;> first | omega | cases hh) :
    (Meets C D.consts ι i → ∃ r, Shows X y (D.run i).want r ∧ Says C D.consts ι i r) ∧
    (i = 3 → ∀ a b, ι 0 = values a → ι 1 = values b → a.length = C.bytes → b.length = C.bytes → ¬ (InRange C a ∧ InRange C b) → Shows X y [.data 0 [0]] [[1]]) :=
  promise_with ok apart (T := Shows X y) c1 c2 c3

theorem judged_core {R : ℕ} (ok : D.Ok C R) {X : Format C.p} {i} (apart) {x y : List W} (c1 : Takes C R X (D.run i).given x y (D.run i).want (program · (D.consts apart) i))
    (c2 : ∀ h ∈ (if i < 2 ∨ i = 12 ∨ i = 20 then [0] else if i < 4 then [0, 1] else []), Spurns X (D.run i).given x y (if i = 3 then [.data 0 [0]] else (D.run i).want) h D.form.size (D.constant 4))
    (c3 : ∀ h ∈ inRows i, ∀ ι, (∀ g ∈ (D.run i).given, g.Holds X ι x) → Bad8 D (ι h) → Shows X y (D.run i).want ([1] :: .replicate ((D.run i).want.length - 1) [0]) := by
      intro h hh; unfold inRows at hh; split_ifs at hh <;> first | omega | cases hh) : Promise C D X i x y :=
  fun ι G => promise_one ok apart (c1 ι G) (fun h hh => c2 h hh ι G) fun h hh => c3 h hh ι G

theorem spurns_sound {R : C.S} {X : Format C.p} {F : Calls} {i means f x} (c : D.spurns i X.le means f = true) (M : ∀ g args k, .app g args k ∈ f.body → Means X (ideal C R) (F.fn g) k (means g))
    {h} (hh : h ∈ inRows i) (G : ∀ g ∈ (D.run i).given, g.Holds X ι x) (b : Bad8 D (ι h)) : Shows X (f.eval F x) (D.run i).want ([1] :: .replicate ((D.run i).want.length - 1) [0]) := by
  obtain ⟨l, j, hj, bad⟩ := b
  refine refuseAll_sound ((Bool.or_eq_true_iff.1 c).resolve_left fun z => by simp [List.isEmpty_iff.1 z] at hh) (List.mem_flatMap.2 ⟨h, hh, List.mem_map.2 ⟨j, mem_eight.2 hj, rfl⟩⟩) M G ?_ (by rw [l]; nlinarith) bad
  unfold inRows at hh; split_ifs at hh <;> simp at hh <;> unfold rawBase <;> omega

/-- STATUS: a function on words that the checks accept keeps the promise of its program, over units that mean their lanes. -/
theorem judged_sound {R : ℕ} (ok : D.Ok C R) {X : Format C.p} {F : Calls} {i means f apart} (c : D.judged i X.le means f apart = true)
    (M : ∀ g args k, .app g args k ∈ f.body → Means X (ideal C R) (F.fn g) k (means g)) (x : List W) : Promise C D X i x (f.eval F x) := by
  simp only [Dump.judged, Bool.and_eq_true, List.all_eq_true] at c
  exact judged_core ok apart (fun _ G _ h => netCheck_some basic (natural _ i) free_asks c.1.1 M G h) (fun h hh _ G => refuseCheck_sound (R := R) (c.2 h hh) M G)
    fun _ hh _ G => spurns_sound c.1.2 M hh G

theorem written {R : ℕ} (ok : D.Ok C R) {i} (hi : i < 4) {x y : ℕ} (hx : x < C.p) (hy : y < C.p) (e0 : ι 10 = [x]) (e1 : ι 11 = [y]) (e3 : ι 13 = [(4 * C.b : C.F).val])
    {P : C.Point} (hP : IsAff P (x : C.F) y) (hF : Factor C ι i) (ι' : ℕ → List ℕ) (s : ∀ i < rawBase, ι' i = ι i) :
    ∃ r, (writer (real C.p (ideal C R) ι') D.consts i).Holds (ideal C R) r ∧ Spread C D.consts (factorOf C ι i) i P r := by
  obtain ⟨Z, l, a, b, c, d⟩ := writer_real hx hy ((s 10 (by decide)).trans e0) ((s 11 (by decide)).trans e1) ((s 13 (by decide)).trans e3) (ok.of false) hi
    (ok.writable i hi) hP (by rwa [Factor, s 12 (by decide)])
  exact ⟨_, d, Z, l, a, by rwa [factorOf, s 12 (by decide)] at b, c, rfl⟩

/-- STATUS: the runs of a comb writer, one after the other, show the tables of the point. -/
theorem writer_sound {R : ℕ} (ok : D.Ok C R) {X : Format C.p} {n given carry steps x ys i} (hi : i < 4)
    (c : flowCheck X.le rawBase n given carry steps noNeed (writer · D.consts i) = true) (run : Ran X (ideal C R) n steps x ys) (G : ∀ g ∈ given, g.Holds X ι x)
    {a b : ℕ} (hx : a < C.p) (hy : b < C.p) (e0 : ι 10 = [a]) (e1 : ι 11 = [b]) (e3 : ι 13 = [(4 * C.b : C.F).val]) {P : C.Point} (hP : IsAff P (a : C.F) b) (hF : Factor C ι i) :
    ∃ r, ShowAll X steps ys r ∧ Spread C D.consts (factorOf C ι i) i P r :=
  flowCheck_some basic (writer_natural _ i) free_asks c run G (written ok hi hx hy e0 e1 e3 hP hF)

/-- STATUS: for any x and y below p, runs that pass the check show `offBy`, which is zero exactly on the curve (`offBy_zero`). -/
theorem onCurve_sound {R : ℕ} {X : Format C.p} {n given carry steps x ys}
    (c : flowCheck X.le rawBase n given carry steps noNeed onCurve = true) (run : Ran X (ideal C R) n steps x ys) (G : ∀ g ∈ given, g.Holds X ι x)
    {a b : ℕ} (hx : a < C.p) (hy : b < C.p) (e0 : ι 10 = [a]) (e1 : ι 11 = [b]) (e3 : ι 13 = [(4 * C.b : C.F).val]) :
    ShowAll X steps ys [[(offBy C a b).val]] :=
  flowCheck_sound basic onCurve_natural free_asks c run G fun _ s =>
    onCurve_real hx hy ((s 10 (by decide)).trans e0) ((s 11 (by decide)).trans e1) ((s 13 (by decide)).trans e3)

def Format.Rises {p : ℕ} (X : Format p) : Prop := ∀ a b l v, a ≤ b → X.rep a l v → X.rep b l v
def Format.weights {p : ℕ} (X : Format p) (h : X.Rises) : Format p := ⟨(· ≤ ·), X.rep, X.is, fun e => h _ _ _ _ (of_decide_eq_true e)⟩

/-- The programs on the machine as tapeFn defines it, over any units that mean its lanes, in a format whose classes rise as weights do.  The units of the
assembly fields have other classes: for their dumps this is a control of the programs, on which no other theorem rests. -/
def OnTape (C : Curve) (D : Dump) (R : ℕ) : Prop := ∀ (X : Format C.p) (F : Calls), X.Rises →
  (∀ i < 19, let t := tapeFn D.form (D.run i)
    (∀ g args k, .app g args k ∈ t.1.body → Means X (ideal C R) (F.fn g) k (t.2.getD g [])) → ∀ x, Promise C D X i x (t.1.eval F x)) ∧
  ∀ i < 4, D.places' i = places (D.consts.shape i) (i == 2) ∧ let t := writerFn D i
    (∀ g args k, .app g args k ∈ t.1.body → Means X (ideal C R) (F.fn g) k (t.2.1.getD g [])) → ∀ x ι, (∀ g ∈ D.writer.given, g.Holds X ι x) →
      ∀ (a b : ℕ) (P : C.Point), a < C.p → b < C.p → ι 10 = [a] → ι 11 = [b] → ι 13 = [(4 * C.b : C.F).val] → IsAff P (a : C.F) b → Factor C ι i →
        ∃ r, Shows X (t.1.eval F x) t.2.2 r ∧ Spread C D.consts (factorOf C ι i) i P r

theorem OnTape.of {R : ℕ} (ok : D.Ok C R) (h : (List.range 19).all D.tapeOk) (w : (List.range 4).all D.writerOk) : OnTape C D R := by
  intro X F le
  refine ⟨fun i hi M x => ?_, fun i hi => ?_⟩
  · have := List.all_eq_true.1 h i (List.mem_range.2 hi)
    simp only [Dump.tapeOk, Bool.and_eq_true] at this
    exact judged_sound (X := X.weights le) ok this.1 M x
  · have := List.all_eq_true.1 w i (List.mem_range.2 hi)
    simp only [Dump.writerOk, Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.2, fun M x ι G a b P ha hb e0 e1 e3 hP hF => netCheck_some (X := X.weights le) basic (writer_natural _ i) free_asks this.1 M G (written ok hi ha hb e0 e1 e3 hP hF)⟩

end NistP.Small
