import RangeKeys.Statement.Lists
/-! # The plan for lists chosen during the game -/
noncomputable section
namespace RangeKeys.Lists
open Common ShortLived Classical Finset Function
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G}

/-- The run: the matrix, the output, the verdict and the last state. -/
def run (𝒜 : Adversary Y X) : Full.Code G X ((Rho × Mat) × Forgery Y × Prop × State Y) := do
  let a ← sample (unif (Rho × Mat)); let k ← each Y.n fun _ => onH G.Γ.keygen
  let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (below fun j => (k j).2)
  pure (a, y.1, ← onH (passes a (fun j => (k j).1) y.1), y.2)
/-- A win in which an honest party outside the filled places vouched for the card's string. -/
def Kept (r : (Rho × Mat) × Forgery Y × Prop × State Y) : Prop := let f := r.2.1; let s := (r.2.2.2.steps f.L).1
  r.2.2.1 ∧ (∃ i, ¬ f.L.Filled i ∧ (i, Y.str f.L f.pk) ∈ s.vouched) ∧ #(r.2.2.2.held r.1 f) < f.sigs.length
def kept (𝒜 : Adversary Y X) : ℝ := (lazy Full.Point.law (Kept <$> run 𝒜) (fun _ => none) True).toReal
def Splits : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → ∀ 𝒜 : Adversary Y X,
  chance 𝒜 ≤ forged 𝒜 + kept 𝒜
def Simulates : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → ∀ 𝒜 : Adversary Y X,
  kept 𝒜 ≤ Full.chance (toFull E 𝒜) InSession
def Counts : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → ∀ (𝒜 : Adversary Y X) n m (v : Rules),
  Asks 𝒜 n m → v.Bounds Move.isHash 𝒜 → Full.Asks (toFull E 𝒜) (sent G n) m ∧
    (v.under id (Y.added w n)).Bounds Full.Move.isHash (toFull E 𝒜)
def Opens : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E (𝒜 : Adversary Y X) i, Names askedFull (toFull E 𝒜 i) Y.most

/-! ## The renaming of places -/
theorem leading_mem (S : Finset (Party G)) (k : Party G) : leading S k ∈ S ↔ k.val < #S := by
  have := Tuple.lt_card_le_iff_apply_le_of_monotone (f := (fun i => if i ∈ S then 0 else 1 : Party G → ℕ) ∘ leading S) (j := k) (a := 0)
    (Tuple.monotone_sort _)
  have c : #{i | ((fun i => if i ∈ S then 0 else 1 : Party G → ℕ) ∘ leading S) i ≤ 0} = #S :=
    card_bij (fun i _ => leading S i) (fun i hi => by simpa using (mem_filter.1 hi).2) (fun _ _ _ _ e => (leading S).injective e)
      fun j hj => ⟨(leading S).symm j, mem_filter.2 ⟨mem_univ _, by simpa using hj⟩, by simp⟩
  rw [c] at this; simpa using this.symm
theorem turn_bad {E : Fin G.f ↪ Party G} {w} (h : Y.Fit E w) {L : Listing Y} (hL : L.Sound) : ∀ i ∈ L.bad, L.Filled i := fun i hi => by
  rw [Listing.Filled, Listing.perm]
  exact (leading_mem _ _).2 (((leading_mem L.bad _).1 (by simpa using hi)).trans_le (h.full ▸ hL.1))
theorem firstWith_some {p : Party G → Prop} {j} (h : firstWith p = some j) : p j := by
  rw [firstWith] at h; simpa using List.find?_some h
theorem firstWith_none {p : Party G → Prop} (h : firstWith p = none) (j) : ¬ p j := by
  rw [firstWith] at h; simpa using List.find?_eq_none.1 h j (List.mem_finRange j)
theorem card_filled {E : Fin G.f ↪ Party G} {w} (h : Y.Fit E w) (L : Listing Y) : #{i | L.Filled i} = G.f := by
  rw [← h.full]
  exact card_bij (fun i _ => L.perm i) (fun i hi => (mem_filter.1 hi).2) (fun _ _ _ _ e => L.perm.injective e)
    fun j hj => ⟨L.perm.symm j, mem_filter.2 ⟨mem_univ _, by rw [Listing.Filled, Equiv.apply_symm_apply]; exact hj⟩, by simp⟩
end RangeKeys.Lists
