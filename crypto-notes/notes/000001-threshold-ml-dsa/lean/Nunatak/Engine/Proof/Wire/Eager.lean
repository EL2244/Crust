import Nunatak.Engine.Proof.Wire.Tools
import Common.Channels.Statement
/-! # Random oracles on finitely many points, drawn at the start -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common
open scoped ENNReal
variable {O Z Y α υ : Type} {RO : O → Type}

/-- A uniform table. -/
def table (Z Y : Type) [Fintype Z] [Fintype Y] [Nonempty Y] : PMF (Z → Y) := unif (Z → Y)
/-- Calls answered from the values `T` drawn so far, and from the table `A` elsewhere. -/
def fill (T : Z → Option Y) (A : Z → Y) : (c : O ⊕ Z) → Prog O RO (Two RO (fun _ => Y) c)
  | .inl y => call y | .inr z => pure ((T z).getD (A z))
variable [Fintype Z] [Fintype Y] [Nonempty Y]
theorem mean_table_update (z : Z) (φ : (Z → Y) → ℝ≥0∞) :
    mean (table Z Y) φ = mean (unif Y) fun v => mean (table Z Y) fun A => φ (update A z v) := by
  let e : Equiv.Perm (Y × (Z → Y)) :=
    ⟨fun x => (x.2 z, update x.2 z x.1), fun x => (x.2 z, update x.2 z x.1), fun x => by simp, fun x => by simp⟩
  have := mean_unif_equiv e fun x => φ x.2
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm
theorem val_eager (g : (y : O) → υ → PMF (RO y × υ)) (p : Prog (O ⊕ Z) (Two RO fun _ => Y) α) (T : Z → Option Y) (u : υ)
    (φ : α → ℝ≥0∞) : val (both g fun _ => unif Y) p (T, u) φ = mean (table Z Y) fun A => val g (p.via (fill T A)) u φ := by
  induction p using Prog.induction_do generalizing T u with
  | hp a => simp only [via_pure, val_pure, mean_const]
  | hs γ l k ih => simp only [via_bind, via_sample, val_draw]; rw [mean_comm]; exact congrArg _ (funext fun b => ih b T u)
  | hc x k ih =>
    simp only [via_bind, via_call]
    rw [val_call]
    rcases x with y | z
    · simp only [both_inl, mean_map, fill, val_call]
      rw [mean_comm]; exact congrArg _ (funext fun b => ih b.1 T b.2)
    erw [both_inr]
    simp only [mean_map, fill, pure_bind]
    rcases h : T z with _ | v
    · rw [ro_none _ h, mean_map, mean_table_update z]
      refine congrArg _ (funext fun v => (ih v _ u).trans (congrArg _ (funext fun A => ?_)))
      have : fill (RO := RO) (update T z (some v)) A = fill T (update A z v) := by
        funext c; rcases c with c | c
        · rfl
        · by_cases q : c = z
          · subst q; simp [fill, h]
          · simp [fill, q]
      rw [this]; simp
    · rw [ro_some _ h, mean_pure]; exact ih v T u
/-- A table of records is a table of their first parts beside a table of the entries of their second parts. -/
theorem mean_table_split {X X' S J A P : Type} [Fintype X] [Fintype X'] [Fintype S] [Fintype J] [Fintype A] [Nonempty A] [Fintype P]
    [Nonempty P] [Fintype (A × (S → J → P))] (φ : (X × X' → A) → (X × X' × S × J → P) → ℝ≥0∞) :
    mean (table (X × X') (A × (S → J → P))) (fun T => φ (fun x => (T x).1) fun x => (T (x.1, x.2.1)).2 x.2.2.1 x.2.2.2) =
      mean (table (X × X' × S × J) P) fun B => mean (table (X × X') A) fun T => φ T B := by
  let e : (X × X' → A × (S → J → P)) ≃ (X × X' × S × J → P) × (X × X' → A) :=
    ⟨fun T => (fun x => (T (x.1, x.2.1)).2 x.2.2.1 x.2.2.2, fun x => (T x).1),
      fun U x => (U.2 x, fun s j => U.1 (x.1, x.2, s, j)), fun _ => rfl, fun _ => rfl⟩
  have := mean_unif_congr e fun U => φ U.2 U.1
  rw [mean_unif_prod] at this
  unfold table; convert this <;> rfl

section Aside
variable {Q Q' Z' : Type} {R : Q → Type} {R' : Q' → Type} {V' : Z' → Type}
/-- A host of the first family, beside the second family passed on. -/
def beside (G : (x : Q) → Prog Q' R' (R x)) : (c : Q ⊕ Z') → Prog (Q' ⊕ Z') (Two R' V') (Two R V' c)
  | .inl z => (G z).via fun y => call (Sum.inl y)
  | .inr z => call (Sum.inr z)
theorem via_aside (ν' : (z : Z') → PMF (V' z)) (p : Prog (Q ⊕ Z') (Two R V') α) (G : (x : Q) → Prog Q' R' (R x)) :
    (aside ν' p).via G = aside ν' (p.via (beside G)) := by
  unfold aside
  rw [via_map, via_serve, serve_via]
  congr 2
  funext x T
  rcases x with z | z
  · simp only [keeps, beside, via_map, via_call, serve_via, serve_call, serve_still, via_self]
  · simp only [beside, serve_call, keeps]
    split
    · rfl
    · simp only [via_map, via_sample]
end Aside
/-- The PRF under keys drawn as they are first used is the PRF under keys drawn at the start. -/
theorem val_underKeys {X K : Type} [Fintype K] [Nonempty K] (g : (y : O) → υ → PMF (RO y × υ)) (F : K → X → Y)
    (p : Prog (O ⊕ Z × X) (Two RO fun _ => Y) α) (u : υ) (φ : α → ℝ≥0∞) :
    val g (Prod.fst <$> p.serve (Common.Channels.underKeys F) fun _ => none) u φ =
      mean (table Z K) fun k => val g (p.via (fill (fun _ => none) fun x => F (k x.1) x.2)) u φ := by
  let G : (c : O ⊕ Z × X) → Prog (O ⊕ Z) (Two RO fun _ => K) (Two RO (fun _ => Y) c) := fun
    | .inl y => call (Sum.inl y) | .inr x => (F · x.2) <$> call (R := Two RO fun _ => K) (Sum.inr x.1)
  have e : p.serve (Common.Channels.underKeys F) (fun _ => none) = (p.via G).serve (keeps fun _ => unif K) fun _ => none := by
    rw [serve_via]; congr 1; funext x T
    rcases x with y | x
    · exact (serve_call _ _ _).symm
    · simp only [G, serve_map, serve_call, Common.Channels.underKeys, Common.Channels.Suite.lookup, keeps]
      cases T x.1 <;> rfl
  rw [e, val_aside, val_eager]
  refine congrArg _ (funext fun k => ?_)
  rw [via_via]; congr 2; funext x; rcases x with y | x <;> rfl
end Nunatak.Engine.Wire
