import Refine.Nilas.Proof.Game.Plan
import Common.Tools.StatDistBind
/-! # On fresh bytes, the crate's draws have the laws of the sampler of specs/nilas.md -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Common Rust nilas Function
open ShortLived.Draw (num signed pair)

/-! ## Uniform tables -/
theorem map_fst_unif {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    (unif (α × β)).map Prod.fst = unif α := by
  rw [unif_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  exact (congrArg _ (funext fun a => PMF.map_const (unif β) a)).trans (PMF.bind_pure _)
/-- A uniform table, read at distinct places, is a uniform table. -/
theorem unif_comp {I J β : Type} [Fintype I] [Fintype β] [Nonempty β] [Fintype (I → β)] [Fintype (J → β)]
    {ι : J → I} (h : Injective ι) : (unif (I → β)).map (fun D => D ∘ ι) = unif (J → β) := by
  classical
  let e : J ⊕ ↥(Set.range ι)ᶜ ≃ I := (Equiv.sumCongr (Equiv.ofInjective ι h) (.refl _)).trans (Equiv.Set.sumCompl _)
  let E := (Equiv.arrowCongr e.symm (.refl β)).trans (Equiv.sumArrowEquivProdArrow _ _ β)
  have : (fun D : I → β => D ∘ ι) = Prod.fst ∘ E := rfl
  rw [this, ← PMF.map_comp, unif_map_equiv, map_fst_unif]
theorem each_map_law {α β : Type} (f : α → β) (p : PMF α) (n : ℕ) :
    (each n fun _ => p).map (fun v i => f (v i)) = each n fun _ => p.map f := by
  induction n with
  | zero => exact (PMF.pure_map _ _).trans (congrArg PMF.pure (Subsingleton.elim _ _))
  | succ n ih =>
    rw [each_cons, each_cons, PMF.map_bind, PMF.bind_map]
    refine congrArg _ (funext fun a => ?_)
    rw [comp, ← ih, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-! ## One coefficient -/
/-- The coefficient that one word of 16 bytes for each weight gives. -/
abbrev Word := Fin 16 → Fin 256
def coef (ws : List ℕ) (v : Fin ws.length → Word) : ℤ := ∑ m, (ws.get m : ℤ) * signed (num (v m))
theorem foldl_law (ws : List ℕ) (p : PMF ℤ) :
    ws.foldl (fun p (w : ℕ) => do let v ← p; let a ← ShortLived.Draw.base; pure (v + w * a)) p =
      p.bind fun v => (each ws.length fun _ => unif Word).map fun V => v + coef ws V := by
  induction ws generalizing p with
  | nil =>
    have : ∀ v : ℤ, (each 0 fun _ => unif Word).map (fun V => v + coef [] V) = PMF.pure v := fun v =>
      (PMF.pure_map _ _).trans (by simp [coef])
    exact (PMF.bind_pure p).symm.trans (congrArg _ (funext fun v => (this v).symm))
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    show (p.bind fun v => ((unif Word).map fun x => signed (num x)).bind fun a => PMF.pure (v + w * a)).bind _ =
      p.bind fun v => (each (ws.length + 1) fun _ => unif Word).map fun V => v + coef (w :: ws) V
    simp only [PMF.bind_bind, PMF.bind_map, PMF.pure_bind, each_cons, PMF.map_bind, PMF.map_comp, comp_def]
    refine congrArg _ (funext fun v => congrArg _ (funext fun x => congrArg (PMF.map · _) (funext fun V => ?_)))
    unfold coef
    rw [show (∑ m : Fin (w :: ws).length, _) = ∑ m : Fin (ws.length + 1), ((w :: ws).get m : ℤ) *
      signed (num (Fin.cons (α := fun _ => Word) x V m)) from rfl, Fin.sum_univ_succ, add_assoc]
    rfl
theorem value_law (ws : List ℕ) : ShortLived.Draw.value ws = (unif (Fin ws.length → Word)).map (coef ws) := by
  rw [ShortLived.Draw.value, foldl_law, unif_pi (α := Word)]
  exact (PMF.pure_bind _ _).trans (by simp only [zero_add])
theorem vector_law (ws : List ℕ) (n : ℕ) [Fintype (Fin n × Fin ws.length × Fin 16 → Fin 256)] :
    (unif (Fin n × Fin ws.length × Fin 16 → Fin 256)).map (fun V i => coef ws fun m b => V (i, m, b)) =
      each n fun _ => ShortLived.Draw.value ws := by
  let E : (Fin n × Fin ws.length × Fin 16 → Fin 256) ≃ (Fin n → Fin ws.length → Word) :=
    (Equiv.curry _ _ _).trans (Equiv.arrowCongr (.refl _) (Equiv.curry _ _ _))
  have : (fun (V : Fin n × Fin ws.length × Fin 16 → Fin 256) i => coef ws fun m b => V (i, m, b)) =
    (fun V i => coef ws (V i)) ∘ E := rfl
  rw [this, ← PMF.map_comp, unif_map_equiv, unif_pi, each_map_law, value_law]

/-! ## The places that a draw reads -/
/-- Byte `b` of the word of weight `m` for coefficient `i`, of `u` weights in all, from place `a` on. -/
def place (a u i m b : ℕ) : ℕ := a + 4096 * u * (i / 256) + 4096 * m + 16 * (i % 256) + b
theorem place_lt {a u n i m b : ℕ} (hi : i < n * 256) (hm : m < u) (hb : b < 16) : place a u i m b < a + 4096 * u * n := by
  have h : i / 256 + 1 ≤ n := by omega
  have := Nat.mul_le_mul_left (4096 * u) h
  rw [Nat.mul_add] at this
  unfold place; omega
theorem place_inj {a u i m b i' m' b' : ℕ} (hu : u ≤ 6) (hm : m < u) (hb : b < 16) (hm' : m' < u) (hb' : b' < 16)
    (e : place a u i m b = place a u i' m' b') : i = i' ∧ m = m' ∧ b = b' := by
  unfold place at e
  interval_cases u <;> omega
abbrev Places (n n' a u u' : ℕ) := (Fin (n * 256) × Fin u × Fin 16) ⊕ (Fin (n' * 256) × Fin u' × Fin 16) ⊕ Fin a
def spot (n n' a u u' : ℕ) : Places n n' a u u' → ℕ
  | .inl x => place a u x.1 x.2.1 x.2.2
  | .inr (.inl x) => place (a + 4096 * u * n) u' x.1 x.2.1 x.2.2
  | .inr (.inr j) => j
theorem le_place (a u i m b : ℕ) : a ≤ place a u i m b := by unfold place; omega
theorem spot_lt {n n' a u u' : ℕ} (x : Places n n' a u u') : spot n n' a u u' x < a + 4096 * u * n + 4096 * u' * n' := by
  rcases x with x | x | j
  · have := place_lt (a := a) x.1.isLt x.2.1.isLt x.2.2.isLt; simp only [spot]; omega
  · exact place_lt x.1.isLt x.2.1.isLt x.2.2.isLt
  · have := j.isLt; simp only [spot]; omega
theorem spot_inj {n n' a u u' : ℕ} (hu : u ≤ 6) (hu' : u' ≤ 6) : Injective (spot n n' a u u') := by
  rintro (x | x | j) (y | y | k) e <;> simp only [spot] at e
  · obtain ⟨h1, h2, h3⟩ := place_inj hu x.2.1.isLt x.2.2.isLt y.2.1.isLt y.2.2.isLt e
    exact congrArg _ (Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))
  · have := place_lt (a := a) x.1.isLt x.2.1.isLt x.2.2.isLt
    have := le_place (a + 4096 * u * n) u' y.1 y.2.1 y.2.2; omega
  · have := le_place a u x.1 x.2.1 x.2.2; have := k.isLt; omega
  · have := place_lt (a := a) y.1.isLt y.2.1.isLt y.2.2.isLt
    have := le_place (a + 4096 * u * n) u' x.1 x.2.1 x.2.2; omega
  · obtain ⟨h1, h2, h3⟩ := place_inj hu' x.2.1.isLt x.2.2.isLt y.2.1.isLt y.2.2.isLt e
    exact congrArg _ (congrArg _ (Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))))
  · have := le_place (a + 4096 * u * n) u' x.1 x.2.1 x.2.2; have := k.isLt; omega
  · have := le_place a u y.1 y.2.1 y.2.2; have := j.isLt; omega
  · have := le_place (a + 4096 * u * n) u' y.1 y.2.1 y.2.2; have := j.isLt; omega
  · exact congrArg _ (congrArg _ (Fin.ext e))

/-- The stream that a table of `N` bytes gives. -/
def stream {N : ℕ} (D : Fin N → Fin 256) (i : ℕ) : Fin 256 := (List.ofFn D).getD i 0
theorem stream_of_lt {N i : ℕ} (D : Fin N → Fin 256) (h : i < N) : stream D i = D ⟨i, h⟩ := by
  simp [stream, List.getD_eq_getElem?_getD, h]
/-- Both parts of a draw and the `a` bytes before them are independent, with the laws of the sampler. -/
theorem blocks_law {N a : ℕ} (n n' : ℕ) [Fintype (Fin N → Fin 256)] (ws ws' : List ℕ) (hu : ws.length ≤ 6)
    (hu' : ws'.length ≤ 6) (hN : a + 4096 * ws.length * n + 4096 * ws'.length * n' ≤ N) :
    (unif (Fin N → Fin 256)).map (fun D => ((fun i : Fin (n * 256) => coef ws fun m b => stream D (place a ws.length i.val m b),
      fun i : Fin (n' * 256) => coef ws' fun m b => stream D (place (a + 4096 * ws.length * n) ws'.length i.val m b)),
      fun j : Fin a => stream D j)) = (each _ fun _ => ShortLived.Draw.value ws).bind fun s =>
        (each _ fun _ => ShortLived.Draw.value ws').bind fun s' => (unif (Fin a → Fin 256)).map ((s, s'), ·) := by
  have lt : ∀ x : Places n n' a ws.length ws'.length, spot n n' a ws.length ws'.length x < N := fun x =>
    (spot_lt x).trans_le hN
  have inj : Injective fun x => (⟨spot n n' a ws.length ws'.length x, lt x⟩ : Fin N) := fun x y e =>
    spot_inj hu hu' (congrArg Fin.val e)
  let E := (Equiv.sumArrowEquivProdArrow (Fin (n * 256) × Fin ws.length × Fin 16)
    ((Fin (n' * 256) × Fin ws'.length × Fin 16) ⊕ Fin a) (Fin 256)).trans
      (Equiv.prodCongr (.refl _) (Equiv.sumArrowEquivProdArrow _ _ _))
  let G : ((Fin (n * 256) × Fin ws.length × Fin 16 → Fin 256) × (Fin (n' * 256) × Fin ws'.length × Fin 16 → Fin 256) ×
      (Fin a → Fin 256)) → (Vec n ℤ × Vec n' ℤ) × (Fin a → Fin 256) := fun V =>
    ((fun i => coef ws fun m b => V.1 (i, m, b), fun i => coef ws' fun m b => V.2.1 (i, m, b)), V.2.2)
  refine Eq.trans (b := (((unif (Fin N → Fin 256)).map fun D => D ∘ fun x => ⟨_, lt x⟩).map E).map G) ?_ ?_
  · rw [PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun D => Prod.ext (Prod.ext ?_ ?_) ?_)
    · exact funext fun i => congrArg (coef ws) (funext fun m => funext fun b => stream_of_lt D (lt (.inl (i, m, b))))
    · exact funext fun i => congrArg (coef ws') (funext fun m => funext fun b => stream_of_lt D (lt (.inr (.inl (i, m, b)))))
    · exact funext fun j => stream_of_lt D (lt (.inr (.inr j)))
  · rw [unif_comp inj, unif_map_equiv, unif_prod, ← vector_law, ← vector_law]
    simp only [unif_prod, PMF.map_bind, PMF.map_comp, PMF.bind_map, comp_def, G]
end Refine.Nilas.Code
