import RangeKeys.Statement.Hashed
import RangeKeys.Proof.ListsPlan
import Common.Tools.Encoding
/-! # The plan for names that are digests -/
noncomputable section
namespace RangeKeys.Hashed
open Common ShortLived RangeKeys.Lists Classical Finset Function
open scoped BigOperators
variable {G : Setting} {B : Book G} {X : Full.Dealing G}

/-- The end of a run: the matrix, the output, the digest of its list, the verdict and the last state. -/
structure Ending (B : Book G) where (a : Rho × Mat) (f : Forgery B) (d : Dig) (ok : Prop) (s : State B)
def run (𝒜 : Adversary B X) : Code B X (Ending B) := do
  let a ← sample (unif (Rho × Mat)); let k ← each B.n fun _ => onH G.Γ.keygen
  let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (below fun j => (k j).2)
  let d : Dig ← call (Sum.inr (Name.list (.inl y.1.L)))
  pure ⟨a, y.1, d, ← onH (passes a (fun j => (k j).1) y.1 d), y.2⟩
def odds (𝒜 : Adversary B X) (Ev : Ending B → Prop) : ℝ := (lazy Point.law (Ev <$> run 𝒜) (fun _ => none) True).toReal
/-- Two sessions have one name, or a vouch was signed for another list with the digest of the forged list. -/
def Ending.Clash (r : Ending B) : Prop := r.s.clash ∨ ∃ e ∈ r.s.signed, e.lid = r.d ∧ e.x ≠ .inl r.f.L
/-- A win in which a place that is not filled had its vouch for the key signed in a session on the list. -/
def Ending.Kept (r : Ending B) : Prop := r.ok ∧ (∃ e ∈ r.s.signed, r.s.toFront.Fits r.f e) ∧ #(r.s.held r.a r.f) < r.f.sigs.length
variable (c : Cut G) (F : Pads c)
abbrev Cell (B : Book G) (X : Full.Dealing G) := Full.Point (bare G) (bareDealing X) ⊕ Own B
abbrev Cell.Ans : Cell B X → Type := Two Full.Point.Ans (Own.Ans c)
/-- The oracles of the game, with names of sessions that show their corrupt places under `F`. -/
def showing : (z : Point B X) → Prog (Cell B X) (Cell.Ans c) z.Ans
  | .inl z => call (Sum.inl z)
  | .inr x => digestAt c F x <$> call (Sum.inr x)
def keptAt (𝒜 : Adversary B X) : ℝ :=
  (lazy (laws Full.Point.law (Own.law c)) ((Ending.Kept <$> run 𝒜).via (showing c F)) (fun _ => none) True).toReal

def Splits : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) E w, B.Fit E w → ∀ 𝒜 : Adversary B X,
  chance 𝒜 ≤ forged 𝒜 + odds 𝒜 Ending.Clash + odds 𝒜 Ending.Kept
def Collides : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (𝒜 : Adversary B X) n (v : Rules),
  Sends Move.isHash 𝒜 n → v.Bounds Move.isHash 𝒜 → odds 𝒜 Ending.Clash ≤ v.collide 1 (2 * (n + 2)) (1 / 2 ^ 512)
def Factors : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) (𝒜 : Adversary B X) n (v : Rules),
  Sends Move.isHash 𝒜 n → v.Bounds Move.isHash 𝒜 → odds 𝒜 Ending.Kept ≤ (𝔼 F, keptAt c F 𝒜) + 2 * v.factor 1 (n + 2) c.M
def Simulates : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) F E w, B.Fit E w → ∀ 𝒜 : Adversary B X,
  keptAt c F 𝒜 ≤ Lists.kept (toNamed c F 𝒜)
def Counts : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) F E w, B.Fit E w →
  ∀ (𝒜 : Adversary B X) n m, Asks 𝒜 n m → Lists.Asks (toNamed c F 𝒜) (n + 2) m ∧
    (∀ v : Rules, v.Bounds Move.isHash 𝒜 → (v.under (max · 1) (B.added w n)).Bounds Lists.Move.isHash (toNamed c F 𝒜)) ∧
    ∀ k, (∀ i, Law.Calls Move.isHash (𝒜 i) k) → ∀ i, Law.Calls Lists.Move.isHash (toNamed c F 𝒜 i) (k + B.added w n)

/-! ## Small facts -/
theorem bad_mark (κ : Fin G.U) (S : Finset (Party G)) : (B.inner κ S).bad = S := by
  ext i; by_cases h : i ∈ S <;> simp [Listing.bad, Book.inner, Book.mark, h]
theorem mark_inj {κ κ' : Fin G.U} {S S' : Finset (Party G)} (h : B.mark κ S = B.mark κ' S') : κ = κ' ∧ S = S' :=
  ⟨B.index.symm.injective (List.ofFn_injective (congrArg (·.2.1) h)),
    (bad_mark κ S).symm.trans ((congrArg (fun L : Inner B => L.bad) h).trans (bad_mark κ' S'))⟩
theorem mark_sound (κ : Fin G.U) {S : Finset (Party G)} (h : #S ≤ G.f) : (B.inner κ S).Sound :=
  ⟨(bad_mark (B := B) κ S).symm ▸ h, fun i j x hi hj => by
    simp only [Book.inner, Book.mark] at hi hj
    split at hi <;> split at hj <;> simp_all⟩
theorem show_hide (f : Fin c.M → Bits G) (S : Finset (Party G)) (r : Fin c.M) : c.show f (c.hide f S r) = S := by
  ext i; by_cases h : i ∈ S <;> simp [Cut.show, Cut.hide, bitsOf, h]
theorem places_answer (L : Members B) (y : Bytes × Bytes) (r r' : Fin c.M) :
    places c F B (B.index (digestAt (B := B) c F (.session (digestAt c F (.list (.inl L)) r, y)) r')) = L.bad := by
  simp only [places, digestAt, Equiv.symm_apply_apply, show_hide, Sum.elim_inl]
theorem pool_fit {E : Fin G.f ↪ Party G} {w} (h : B.Fit E w) (D) : (pool B D).Fit E 0 :=
  ⟨⟨h.base.size, h.base.corrupt, fun _ _ _ _ e => e, trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩, h.full,
    fun _ _ _ _ e => let z := List.append_inj e (by rw [PK.length_encode, PK.length_encode]); ⟨h.code z.2, z.1⟩⟩
end RangeKeys.Hashed
