import Sylvanite.Proof.Math.Quantum.LazyVerify
/-! The prover, as a program, does not depend on answers that it does not use. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Merkle Quantum
open Sylvanite.Comp hiding pure
variable {T : Type} {RT : T → Type}

theorem mapM_prog {α β} {f g : α → Comp T RT β} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

theorem build_prog {D : Type} {f g : ℕ → D → D → Comp T RT D} {N : ℕ} (h : ∀ i < N, f i = g i)
    (logN : ℕ) (hN : 2 ^ logN ≤ N) (leaf : ℕ → D) : build f logN leaf = build g logN leaf := by
  unfold build
  congr 1
  funext t k
  have := Nat.two_pow_pos logN
  simp only [h (2 ^ logN - 1 - k) (by omega)]

variable {St Wit Coins Msg Part Leaf X D : Type} {P : Iop St Wit Coins Msg Part Leaf X}
  {enc : ℕ → Msg → Prop} {H H' : ∀ q, Ans St Msg Leaf D X q}
  (h : Near P.grind P.pos enc ⟨fun q => H (.inl q), fun q => H (.inr q)⟩
    ⟨fun q => H' (.inl q), fun q => H' (.inr q)⟩) (hf : P.Fit enc)
  {ι ι' : ∀ q, Comp T RT (Ans St Msg Leaf D X q)}
  (e : ∀ q, H (.inl q) = H' (.inl q) → ι (.inl q) = ι' (.inl q))
  (x : ∀ q, ι (.inr q) = .pure (H (.inr q))) (x' : ∀ q, ι' (.inr q) = .pure (H' (.inr q)))

include h hf e x x' in
theorem rounds_prog (st w c r h₀ xs) (hr : xs.length + r ≤ P.n) :
    P.rounds ⟨fun q => ι (.inl q), fun q => ι (.inr q)⟩ st w c r h₀ (P.transcript st w c xs) xs =
      P.rounds ⟨fun q => ι' (.inl q), fun q => ι' (.inr q)⟩ st w c r h₀ (P.transcript st w c xs) xs := by
  induction r generalizing h₀ xs with
  | zero => rfl
  | succ r ih =>
    have := hf.n
    simp only [Iop.rounds]
    rw [x, x', show H (.inr (.chal xs.length h₀)) = H' _ from h.chal _ (by omega) _]
    simp only [← pure_def, pure_bind]
    split
    · rename_i hk
      rw [← P.transcript_concat] at hk ⊢
      rw [e _ (h.absorb _ (by omega) _ _ (hf.msg _ _ _ _ _ (by simp) (by omega) hk))]
      congr 1; funext a
      exact ih _ _ (by simp; omega)
    · rfl

include x in
theorem findNonce_prog (h₀ r s) :
    P.findNonce ⟨fun q => ι (.inl q), fun q => ι (.inr q)⟩ h₀ r s =
      .pure (P.findNonce (m := Id) ⟨fun q => H (.inl q), fun q => H (.inr q)⟩ h₀ r s) := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    simp only [Iop.findNonce, id_bind]
    rw [x]
    simp only [← pure_def, pure_bind]
    split
    · rfl
    · exact ih _

include h hf e x x' in
theorem prove_prog [Inhabited D] (st w c) :
    (P.prove romOracle st w c).subst ι = (P.prove romOracle st w c).subst ι' := by
  have r : ∀ ι : ∀ q, Comp T RT (Ans St Msg Leaf D X q), Oracle.Rel
      (Sim.ofHom (fun x => x.subst ι) (fun _ => rfl) fun _ _ => subst_bind ..) romOracle
      ⟨fun q => ι (.inl q), fun q => ι (.inr q)⟩ := fun _ => ⟨fun _ => subst_ask .., fun _ => subst_ask ..⟩
  refine ((r ι).prove P st w c).trans (Eq.trans ?_ ((r ι').prove P st w c).symm)
  have hN := hf.logN
  simp only [Iop.prove, Iop.hashLeaves]
  rw [e _ (h.init _), mapM_prog (g := fun y => ι' (.inl (.leaf (2 ^ P.logN + y) (P.leaf st w c y))))
    fun i hi => e _ (h.leaf _ (by have := List.mem_range.1 hi; omega) _)]
  congr 1; funext h₀; congr 1; funext ds
  rw [build_prog (N := 2 ^ 32) (g := fun i a b => ι' (.inl (.node i a b)))
    (fun i hi => by funext a b; exact e _ (h.node i hi a b)) _ (by omega)]
  congr 1; funext t
  rw [e _ (h.root _ _)]
  congr 1; funext h₁
  have e3 := rounds_prog h hf e x x' st w c P.n h₁ [] (by simp)
  erw [e3]
  congr 1; funext o
  rcases o with _ | ⟨h₂, ms, xs⟩
  · rfl
  have e4 := h.findNonce h₂ P.maxNonce 0 (by simpa using hf.nonce)
  dsimp only
  rw [findNonce_prog x, findNonce_prog x']
  simp only [← pure_def, pure_bind]
  generalize P.findNonce (m := Id) ⟨fun q => H (.inl q), fun q => H (.inr q)⟩ h₂ _ _ = a at e4 ⊢
  generalize P.findNonce (m := Id) ⟨fun q => H' (.inl q), fun q => H' (.inr q)⟩ h₂ _ _ = a' at e4 ⊢
  rcases a with _ | ⟨n, y⟩ <;> rcases a' with _ | ⟨n', y'⟩ <;> try cases e4
  · rfl
  obtain ⟨rfl, e5⟩ := Prod.mk.inj (Option.some.inj e4)
  dsimp only at e5 ⊢
  rw [e5]

end Sylvanite.Nizk
