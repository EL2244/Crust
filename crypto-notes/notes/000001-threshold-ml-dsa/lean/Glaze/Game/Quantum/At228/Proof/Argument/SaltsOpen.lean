import Glaze.Game.Quantum.At228.Proof.Argument.SaltsRel
/-! # Salted leaves that are hidden: an opening -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Tied each_draws each_same each_unif fold fold_apply)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Argument.Salted
export Glaze.Game.Argument.Salted (Lab Small small_finite tape_two)
end Glaze.Game.At228.Argument.Salted
namespace Glaze.Game.At228.Argument.Tied
export Glaze.Game.Argument.Tied (each ret)
end Glaze.Game.At228.Argument.Tied
noncomputable section
namespace Glaze.Game.At228.Argument.Salted
open Common hiding Vec
open Function Classical
open scoped ENNReal
variable {Γ : Setting} {α : Type}
attribute [local irreducible] fold each HashTree.grow rowOf through pointAt poly coeffs held work HashTree.path

theorem calls_work {o : Ora₃ Γ → Bool} (ho : ∀ t q v n, o (.finish t q v n) = false) (t q v m n) : (work t q v m n).Calls o 0 := by
  induction m generalizing n with
  | zero => rw [work]; trivial
  | succ m ih => rw [work]; exact (Prog.Calls.call_zero (ho ..) 0).bind (b := 0) fun _ => .ite (.pure _ _) (ih _)
variable (z : Sealed) (ds : Fin 8192 → Dig) (f : Front) (d : Dig) (b : Name Γ) (s : Shown) (leaf : Opened) (w : Spot → Score)
theorem calls_prove : (z.prove f b s leaf w).Calls (fun y => decide ¬ IsChallenge y) 0 :=
  (Prog.Calls.call_zero (by simp [IsChallenge]) 0).bind (b := 0) fun _ => (Prog.Calls.call_zero (by simp [IsChallenge]) 0).bind (b := 0)
    fun _ => .sample_bind fun _ => (calls_work (fun _ _ _ _ => by simp [IsChallenge]) ..).bind (b := 0) fun _ => .pure _ _
/-- The proof with other salts. -/
def withSalts (t : Fin 8192 → B32) (π : Proof) : Proof := { π with shown := fun p => (π.shown p).map fun y => (y.1, t p, y.2.2) }
theorem resalt_prove (t) : (resalt z t).prove f b s leaf w = withSalts t <$> z.prove f b s leaf w := by
  obtain ⟨tree, test, digest⟩ := f
  simp only [Sealed.prove, map_bind, map_pure]
  refine bind_congr fun γ => bind_congr fun e => bind_congr fun n => bind_congr fun y => congrArg pure ?_
  simp only [withSalts, Proof.mk.injEq, true_and]
  refine ⟨rfl, rfl, rfl, funext fun p => ?_⟩
  split_ifs <;> rfl
/-- The writes of an opening with given salts. -/
def writeLeaf (π : Proof) (p : Fin 8192) (salt : B32) : Pen Γ (Option Column) := (π.shown p).elim (pure none) fun y => do
  writing (leafCell b z (ds p) p salt).1 (leafCell b z (ds p) p salt).2; pure (some (y.1, salt, y.2.2))
def openWith (n : ℕ) (π : Proof) (salt : B32) (t : Fin 8192 → B32) : Pen Γ (Opened × B32 × Proof) := do
  writing (.entries b n leaf salt) d
  (fun shown => (leaf, salt, { π with shown })) <$> each 8192 fun p => writeLeaf z ds b π p (t p)
theorem openWith_congr {n π salt t t'} (e : ∀ p, π.shown p ≠ none → t p = t' p) :
    openWith z ds d b leaf n π salt t = openWith z ds d b leaf n π salt t' := by
  have this (p) : writeLeaf z ds b π p (t p) = writeLeaf z ds b π p (t' p) := by
    by_cases h : π.shown p = none
    · simp only [writeLeaf, h, Option.elim_none]
    · rw [e p h]
  simp only [openWith, this]
theorem salts_open {β : Type} {n : ℕ} (small : (b, .inr n) ∈ Small Γ) (g : B32 → (Fin 8192 → B32) → PMF β) :
    ((salts Γ).bind fun τ => g (τ (b, .inr n)) fun p => τ (b, .inl p)) = (Common.unif _).bind fun a => (Common.unif _).bind (g a) :=
  ext_mean fun φ => by
    simp only [mean_bind]
    rw [← mean_unif_congr (Equiv.funUnique Unit B32)]
    refine tape_two (small_finite Γ) (fun _ : Unit => (b, .inr n)) (fun p => (b, .inl p)) ?_ (fun _ => small) (fun p => ⟨small.1, fun _ h => by cases h⟩)
      fun a t => mean (g (a ()) t) φ
    rintro (_ | _) (_ | _) h <;> simp_all
theorem halfOpen_law (small : (b, .inr (s.1 % Γ.ρ.K)) ∈ Small Γ) (x : Opened) (k : Book Γ) (U : Table₃ Γ) :
    lawWith (pen Γ) (halfOpen z ds f d b s x w) (k, U) =
      (lawWith (oracle Γ) (z.prove f b s (fun c => x c - held z.col c) w) U).bind fun y => (salts Γ).bind fun τ => lawWith (pen Γ)
        (openWith z ds d b (fun c => x c - held z.col c) (s.1 % Γ.ρ.K) y.1 (τ (b, .inr (s.1 % Γ.ρ.K))) fun p => τ (b, .inl p)) (k, y.2) := by
  have loop (π : Proof) : (each 8192 fun p => (π.shown p).elim (pure none) fun y => sample (Common.unif B32) >>= fun salt => do
      writing (leafCell b z (ds p) p salt).1 (leafCell b z (ds p) p salt).2; pure (some (y.1, salt, y.2.2))).Same
      (sample (Common.unif _) >>= fun t : Fin 8192 → B32 => each 8192 fun p => writeLeaf z ds b π p (t p)) := by
    rw [← each_unif 8192]
    refine .trans (each_same fun p => ?_) (each_draws _ (writeLeaf z ds b π))
    unfold writeLeaf
    cases π.shown p
    exacts [(Prog.Same.sample_const _ _).symm, .refl _]
  simp only [fun y : Proof × Table₃ Γ => salts_open b small fun a t => lawWith (pen Γ)
    (openWith z ds d b (fun c => x c - held z.col c) (s.1 % Γ.ρ.K) y.1 a t) (k, y.2)]
  rw [PMF.bind_comm, halfOpen, lawWith_sample_seq]
  refine congrArg _ (funext fun salt => ?_)
  simp only [openWith, lawWith_seq, pen_write, PMF.pure_bind, pen_only (calls_prove ..), PMF.bind_map, comp_def]
  refine congrArg _ (funext fun y => ?_)
  refine (congrArg (PMF.bind · _) (loop y.1 _ _ _)).trans ?_
  simp only [lawWith_sample_seq, PMF.bind_bind, lawWith_map]
  rfl
/-- The places that an opening shows. -/
def shownAt (n : ℕ) (π : Proof) : Set (Lab Γ) := {c | c = (b, .inr n) ∨ ∃ p, c = (b, .inl p) ∧ π.shown p ≠ none}
theorem open_tied {H σ T k U n} (π : Proof) (t : Tabs H σ T (k, U)) (h₀ : H (b, .inr n) = some (entryCell b n leaf d))
    (h : ∀ p, H (b, .inl p) = some (leafCell b z (ds p) p)) :
    Tied (fun (_ : Unit) r => r.1 = (leaf, σ (b, .inr n), withSalts (fun p => σ (b, .inl p)) π) ∧
      Tabs (fun c => if c ∈ shownAt b n π then none else H c) σ T r.2 ∧
      ∀ y c s, salted y = some (c, s) → c.1 ≠ b → r.2.1.table y = k.table y)
      (.pure ()) (lawWith (pen Γ) (openWith z ds d b leaf n π (σ (b, .inr n)) fun p => σ (b, .inl p)) (k, U)) := by
  have off {k' : Book Γ} {y : Σ z : Ora₃ Γ, z.Ans} {l s'} (e : salted y.1 = some ((b, l), s'))
      (a : ∀ y c s, salted y = some (c, s) → c.1 ≠ b → k'.table y = k.table y) :
      ∀ y' c s, salted y' = some (c, s) → c.1 ≠ b → (k'.put y).table y' = k.table y' := fun y' c s e' ne => by
    have : y' ≠ y.1 := fun q => by rw [q, e] at e'; cases e'; exact ne rfl
    simpa [Book.put, update_of_ne this] using a y' c s e' ne
  let u (p : Fin 8192) (g : Cells Γ) := if π.shown p = none then g else update g (b, .inl p) none
  have folded : fold 8192 u (update H (b, .inr n) none) = fun c => if c ∈ shownAt b n π then none else H c := funext fun c => by
    have := fold_apply (u := u) (D := fun p c => c = (b, .inl p) ∧ π.shown p ≠ none) (v := fun _ _ => none)
      (fun p g c a => by simp [u, a.1, a.2]) (fun p g c a => by
        simp only [u]; split_ifs with q
        · rfl
        · exact update_of_ne (fun e => a ⟨e, q⟩) ..)
      (fun _ _ _ a a' => Sum.inl.inj (congrArg Prod.snd (a.1.symm.trans a'.1))) (update H (b, .inr n) none) c
    by_cases a : ∃ p, c = (b, .inl p) ∧ π.shown p ≠ none
    · rw [if_pos (.inr a)]; exact this.1 _ a.choose_spec
    · rw [this.2 fun p q => a ⟨p, q⟩]
      by_cases e : c = (b, .inr n)
      · rw [if_pos (.inl e), e, update_self]
      · rw [if_neg fun q => q.elim e a, update_of_ne e]
  have loop := Tied.each (h := oracle Γ) (h' := pen Γ) (f := fun p => pure ((π.shown p).map fun y => (y.1, σ (b, .inl p), y.2.2)))
    (f' := fun p => writeLeaf z ds b π p (σ (b, .inl p))) (Rel := fun _ a a' => a = a')
    (Inv := fun g T' v => T' = T ∧ Tabs g σ T v ∧ ∀ y c s, salted y = some (c, s) → c.1 ≠ b → v.1.table y = k.table y)
    (Pre := fun p g => g (b, .inl p) = some (leafCell b z (ds p) p)) (u := fun p _ => u p)
    (fun p p' _ g ne pre => by
      simp only [u]; split_ifs
      · exact pre
      · rwa [update_of_ne (by simpa using ne.symm)])
    (fun p g T' v pre i => by
      obtain ⟨k', U'⟩ := v
      unfold writeLeaf
      rcases q : π.shown p with _ | y
      · exact Tied.ret ⟨rfl, by simpa only [u, q, if_true] using i⟩
      · simp only [Option.elim_some, lawWith_seq, pen_write, PMF.pure_bind]
        exact Tied.ret ⟨rfl, i.1, by simpa [u, q] using i.2.1.show pre, off rfl i.2.2⟩)
    (g := update H (b, .inr n) none) (s := T) (t := (k.put (entryCell b n leaf d (σ (b, .inr n))), U))
    (fun p => by rw [update_of_ne (by simp), h]) ⟨rfl, t.show h₀, off rfl fun _ _ _ _ _ => rfl⟩
  rw [each_pure, folded, lawWith_pure] at loop
  simp only [openWith, lawWith_seq, pen_write, PMF.pure_bind, lawWith_map]
  exact .right (loop.point fun r c => ⟨by rw [withSalts, ← funext c.1], c.2.2⟩)

end Glaze.Game.At228.Argument.Salted
