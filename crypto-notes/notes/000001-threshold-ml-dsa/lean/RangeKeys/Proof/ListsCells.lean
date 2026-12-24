import RangeKeys.Proof.ListsPlan
import RangeKeys.Proof.GuessEval
import RangeKeys.Proof.Through
/-! # Cells may be renamed by a choice that is made before they are first read -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal

section General
variable {Z Z' K Λ Q σ α : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type}
/-- Cells belong to sessions, and each choice for a session renames its cells one to one, with the same distributions. -/
structure Renaming (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (K Λ : Type) where
  (sess : Z → Option K) (sess' : Z' → Option K) (tgt : Option Λ → (z : Z) → (z' : Z') × (V' z' → V z))
  keeps : ∀ L z, sess' (tgt L z).1 = sess z
  inj : ∀ L z z', (tgt L z).1 = (tgt L z').1 → z = z'
  law : ∀ L z, (ν' (tgt L z).1).map (tgt L z).2 = ν z
variable {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (N : Renaming ν ν' K Λ)
namespace Renaming
def cell (o : K → Option Λ) (z : Z) := N.tgt ((N.sess z).bind o) z
def Open (o : K → Option Λ) (z : Z) : Prop := ∀ κ ∈ N.sess z, o κ ≠ none
def read (o : K → Option Λ) (z : Z) : Prog Z' V' (V z) := (N.cell o z).2 <$> call (N.cell o z).1
def Rel (o : K → Option Λ) (T : Tab V) (T' : Tab V') : Prop :=
  (∀ z, N.Open o z → T z = (T' (N.cell o z).1).map (N.cell o z).2) ∧ (∀ z, ¬ N.Open o z → T z = none) ∧
    ∀ z' κ, N.sess' z' = some κ → o κ = none → T' z' = none
variable {N} {o o' : K → Option Λ} {T : Tab V} {T' : Tab V'}
theorem cell_inj {z z'} (e : (N.cell o z).1 = (N.cell o z').1) : z = z' := by
  have s : N.sess z = N.sess z' := (N.keeps _ z).symm.trans ((congrArg N.sess' e).trans (N.keeps _ z'))
  unfold cell at e; rw [s] at e; exact N.inj _ _ _ e
theorem step {p : Prog Z V α} (hp : Only (N.Open o) p) (h : N.Rel o T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ N.Rel o r.2 r'.2) 1 0 (lazyT ν p T) (lazyT ν' (p.via (N.read o)) T') := by
  induction p generalizing T T' with
  | ret a => exact Coupled.pure ⟨rfl, h⟩
  | draw l k ih => exact coupled_same l fun b => ih b (hp b) h
  | ask z k ih =>
    show Coupled _ _ _ _ (lazyT ν' (.ask (N.cell o z).1 fun v => (k ((N.cell o z).2 v)).via (N.read o)) T')
    have e := h.1 z hp.1
    cases c : T' (N.cell o z).1 with
    | some v => rw [c] at e; rw [lazyT_ask_some _ c, lazyT_ask_some k e]; exact ih _ (hp.2 _) h
    | none =>
      rw [c] at e
      have l : ν z = (ν' (N.cell o z).1).map (N.cell o z).2 := (N.law _ z).symm
      rw [lazyT_ask_none _ c, lazyT_ask_none k e, l, PMF.bind_map]
      refine coupled_same _ fun v => ih _ (hp.2 _) ⟨fun y hy => ?_, fun y hy => ?_, fun y κ h1 h2 => ?_⟩
      · by_cases b : y = z
        · subst b; rw [upd_self, upd_self]; rfl
        · rw [upd_ne b, upd_ne fun x => b (cell_inj x)]; exact h.1 y hy
      · rw [upd_ne (by rintro rfl; exact hy hp.1)]; exact h.2.1 y hy
      · rw [upd_ne (by rintro rfl; exact hp.1 κ ((N.keeps _ z).symm.trans h1) h2)]; exact h.2.2 y κ h1 h2
theorem Rel.grow (h : N.Rel o T T') (le : ∀ κ L, o κ = some L → o' κ = some L) : N.Rel o' T T' := by
  have up {z} (hz : N.Open o z) : N.Open o' z ∧ N.cell o' z = N.cell o z := by
    refine ⟨fun κ hκ => ?_, ?_⟩
    · obtain ⟨L, e⟩ := Option.ne_none_iff_exists'.1 (hz κ hκ); simp [le κ L e]
    · unfold cell; cases s : N.sess z with
      | none => rfl
      | some κ => obtain ⟨L, e⟩ := Option.ne_none_iff_exists'.1 (hz κ s); simp only [Option.bind_some, e, le κ L e]
  refine ⟨fun z hz => ?_, fun z hz => h.2.1 z fun x => hz (up x).1, fun y κ h1 h2 => h.2.2 y κ h1 ?_⟩
  · by_cases b : N.Open o z
    · rw [(up b).2]; exact h.1 z b
    · rw [h.2.1 z b]
      simp only [Open, not_forall, not_not] at b
      obtain ⟨κ, h1, h2⟩ := b
      rw [h.2.2 (N.cell o' z).1 κ ((N.keeps _ z).trans h1) h2]; rfl
  · by_contra c; obtain ⟨L, e⟩ := Option.ne_none_iff_exists'.1 c; simp [le κ L e] at h2
theorem run {h : (x : Q) → σ → Prog Z V (R x × σ)} (op : σ → K → Option Λ) (h1 : ∀ x s, Only (N.Open (op s)) (h x s))
    (h2 : ∀ x s, Leaves (fun r => ∀ κ L, op s κ = some L → op r.2 κ = some L) (h x s)) (p : Prog Q R α) (s : σ)
    (hT : N.Rel (op s) T T') : Coupled (fun r r' => r.1 = r'.1 ∧ N.Rel (op r.1.2) r.2 r'.2) 1 0 (lazyT ν (p.serve h s) T)
      (lazyT ν' (p.serve (fun x s => (h x s).via (N.read (op s))) s) T') := by
  induction p generalizing s T T' with
  | ret a => exact Coupled.pure ⟨rfl, hT⟩
  | draw l k ih => exact coupled_same l fun b => ih b s hT
  | ask x k ih =>
    show Coupled _ _ _ (lazyT ν (h x s >>= _) T) (lazyT ν' ((h x s).via _ >>= _) T')
    rw [lazyT_bind, lazyT_bind]
    refine coupled_seq (coupled_support (step (h1 x s) hT) (leaves_of_path (h2 x s))) fun r r' c => ?_
    rw [← c.1.1]; exact ih _ _ (c.1.2.grow c.2)
end Renaming
end General

/-! ## The renaming for a list -/
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {α : Type} (E : Fin G.f ↪ Party G)
abbrev Low (G : Setting) (X : Full.Dealing G) := Full.Point (bare G) (bareDealing X) ⊕ Full.Point G X
abbrev Low.Ans (G : Setting) (X : Full.Dealing G) : Low G X → Type := Two Full.Point.Ans Full.Point.Ans
/-- The filled places, in the order of `E`. -/
abbrev Listing.ends (L : Listing Y) : Fin G.f ↪ Party G := E.trans L.perm.symm.toEmbedding
/-- The coefficients of the polynomial that has, at the filled places, the values that the given one has at `E`. -/
def carry {M : Type} [AddCommGroup M] [Module Fq M] (L : Listing Y) (c : Fin G.f → M) : Fin G.f → M :=
  coefOf (L.ends E) 0 fun k => Full.poly (G := G) (0, c) (E k)
variable {M : Type} [AddCommGroup M] [Module Fq M] {E}
theorem poly_through (hN : G.N ≤ 128) (E : Fin G.f ↪ Party G) (v : M × (Fin G.f → M)) [Finite M] (l : Party G) :
    through E v.1 (fun k => Full.poly v (E k)) l = Full.poly v l := by
  obtain ⟨v, c⟩ := v
  obtain ⟨u, rfl⟩ := (coefOf_bijective (E := E) hN v).2 c
  have : ∀ j, Full.poly (G := G) (v, coefOf E v u) j = through E v u j := fun j => through_coef hN v u j
  simp only [this, through_at hN]
theorem poly_carry (hN : G.N ≤ 128) [Finite M] (L : Listing Y) (v : M) (c : Fin G.f → M) (l : Party G) :
    Full.poly (G := G) (v, carry E L c) l = through (L.ends E) v (fun k => Full.poly (G := G) (v, c) (E k)) l := by
  have a : through (L.ends E) v (fun _ => v) l = v := by simpa [Full.poly] using poly_through hN (L.ends E) (v, 0) l
  have b := through_coef (E := L.ends E) hN (0 : M) (fun k => Full.poly (G := G) (0, c) (E k)) l
  have d := through_add (L.ends E) v 0 (fun _ => v) (fun k => Full.poly (G := G) (0, c) (E k)) l
  simp only [Full.poly, zero_add, add_zero, carry, pointOf] at b d ⊢
  rw [d, a, ← b]
theorem carry_bijective (hN : G.N ≤ 128) [Finite M] (L : Listing Y) : Bijective (carry (M := M) E L) := by
  refine Finite.injective_iff_bijective.1 fun c c' e => ?_
  have e := coefOf_inj hN _ e
  obtain ⟨u, rfl⟩ := (coefOf_bijective (E := E) hN (0 : M)).2 c
  obtain ⟨u', rfl⟩ := (coefOf_bijective (E := E) hN (0 : M)).2 c'
  have : ∀ u j, Full.poly (G := G) ((0 : M), coefOf E 0 u) j = through E 0 u j := fun u j => through_coef hN 0 u j
  simp only [this, through_at hN] at e
  rw [show u = u' from e]
variable (E)
def target : Option (Listing Y) → (z : Full.Point G X) → (z' : Low G X) × (Low.Ans G X z' → z.Ans)
  | _, .h x => ⟨.inl (.h x), id⟩
  | some L, .g e op => ⟨.inl (.g (label (G := G) L e) op), id⟩
  | some L, .draw e σ => ⟨.inl (.draw (label (G := G) L e) σ), id⟩
  | some L, .seed e => if L.Filled e.2.1 then ⟨.inr (.seed e), id⟩
      else ⟨.inl (.seed (label (G := G) L e)), fun v => (v.1, carry E L v.2)⟩
  | some L, .coef e => if L.Filled e.2.1 then ⟨.inr (.coef e), id⟩ else ⟨.inl (.coef (label (G := G) L e)), carry E L⟩
  | some L, .mask κ i => if L.Filled i then ⟨.inr (.mask κ i), id⟩ else ⟨.inl (.mask κ (L.perm i)), fun v => (v.1, carry E L v.2)⟩
  | none, z => ⟨.inr z, id⟩
def session {G : Setting} {X : Full.Dealing G} : Full.Point G X → Option (Fin G.U)
  | .h _ => none | .g e _ | .draw e _ | .seed e | .coef e => some e.1 | .mask κ _ => some κ
theorem label_inj (L : Listing Y) : Injective (label (G := G) L) := fun e e' h => by
  obtain ⟨a, b, c⟩ := e; obtain ⟨a', b', c'⟩ := e'
  simp only [label, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  rw [h.1, h.2.1, h.2.2]
def source (L : Option (Listing Y)) : Low G X → Full.Point G X :=
  let back (e : Label G) : Label G := (e.1, L.elim e.2.1 (·.perm.symm e.2.1), e.2.2)
  fun | .inr z => z | .inl (.h x) => .h x | .inl (.g e op) => .g (back e) op | .inl (.draw e σ) => .draw (back e) σ
      | .inl (.seed e) => .seed (back e) | .inl (.coef e) => .coef (back e)
      | .inl (.mask κ i) => .mask κ (L.elim i (·.perm.symm i))
theorem source_target (L : Option (Listing Y)) (z : Full.Point G X) : source L (target E L z).1 = z := by
  cases L with
  | none => cases z <;> rfl
  | some L =>
    cases z <;> simp only [target] <;> (try split) <;> simp only [source, label, Option.elim, Equiv.symm_apply_apply]
theorem unif_carry (hN : G.N ≤ 128) [Fintype M] (L : Listing Y) :
    (unif (Fin G.f → M)).map (carry E L) = unif _ ∧ (unif (M × (Fin G.f → M))).map (fun v => (v.1, carry E L v.2)) = unif _ :=
  ⟨unif_map_equiv (Equiv.ofBijective _ (carry_bijective hN L)),
    unif_map_equiv ((Equiv.refl M).prodCongr (Equiv.ofBijective _ (carry_bijective hN L)))⟩
theorem target_law (hN : G.N ≤ 128) (L : Option (Listing Y)) (z : Full.Point G X) :
    (laws (Full.Point.law (G := bare G) (X := bareDealing X)) (Full.Point.law (G := G) (X := X)) (target E L z).1).map (target E L z).2 =
      z.law := by
  cases L with
  | none => cases z <;> exact PMF.map_id _
  | some L =>
    cases z with
    | h | g | draw => exact PMF.map_id _
    | seed e =>
      rw [target]; by_cases c : L.Filled e.2.1
      · rw [if_pos c]; exact PMF.map_id _
      · rw [if_neg c]; exact (unif_carry E hN L).2
    | coef e =>
      rw [target]; by_cases c : L.Filled e.2.1
      · rw [if_pos c]; exact PMF.map_id _
      · rw [if_neg c]; exact (unif_carry E hN L).1
    | mask κ i =>
      rw [target]; by_cases c : L.Filled i
      · rw [if_pos c]; exact PMF.map_id _
      · rw [if_neg c]; exact (unif_carry E hN L).2
/-- The hashes of lots are renamed by the list that the name fixes, and coins by the list of the opened session. -/
def listFor {G' : Setting} {X' : Full.Dealing G'} (named : Fin G'.U → Listing Y) (L : Option (Listing Y)) :
    Full.Point G' X' → Option (Listing Y)
  | .g e _ | .draw e _ => some (named e.1)
  | _ => L
def coinSession {G : Setting} {X : Full.Dealing G} : Full.Point G X → Option (Fin G.U)
  | .seed e | .coef e => some e.1 | .mask κ _ => some κ | _ => none
def moving (hN : G.N ≤ 128) : Renaming (Full.Point.law (G := G) (X := X))
    (laws (Full.Point.law (G := bare G) (X := bareDealing X)) (Full.Point.law (G := G) (X := X))) (Fin G.U) (Listing Y) where
  sess := coinSession
  sess' := Sum.elim coinSession coinSession
  tgt L z := target E (listFor Y.named L z) z
  keeps L z := by cases L <;> cases z <;> first | rfl | (simp only [target, listFor]; split <;> rfl)
  inj L z z' e := by
    have back (z : Full.Point G X) : listFor Y.named L z =
        Sum.elim (listFor (G' := bare G) Y.named L) (listFor Y.named L) (target E (listFor Y.named L z) z).1 := by
      cases L <;> cases z <;> first | rfl | (simp only [target, listFor]; split <;> rfl)
    have s : listFor Y.named L z = listFor Y.named L z' := (back z).trans ((congrArg _ e).trans (back z').symm)
    rw [s] at e
    exact (source_target E _ z).symm.trans ((congrArg (source _) e).trans (source_target E _ z'))
  law L z := target_law E hN _ z
end RangeKeys.Lists
