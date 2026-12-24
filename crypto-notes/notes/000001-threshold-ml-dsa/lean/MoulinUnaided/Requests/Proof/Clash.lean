import MoulinUnaided.Requests.Proof.Parts
/-! # Two inputs of streams with one hashed form give a collision of the hash -/
noncomputable section
namespace MoulinUnaided.Requests
open MoulinUnaided.Lists (τ' rounds' State lists model' protocol' unlist)
open Active hiding Ora inner
open Active (Ora)
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (collision_eq)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {n : ℕ}

theorem readView_injective : Injective readView := by
  rintro ⟨⟨⟨a, b, c, L⟩ | ⟨⟨a, l, _, m, V⟩, al, b, L⟩, S⟩, h⟩ ⟨⟨⟨a', b', c', L'⟩ | ⟨⟨a', l', _, m', V'⟩, al', b', L'⟩, S'⟩, h'⟩ e <;>
    simp only [readView, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at e
  · obtain ⟨⟨rfl, rfl, rfl, rfl⟩, e⟩ := e
    have l := congrArg (List.filterMap fun x : Part => x.getLeft?.bind Sum.getLeft?) e
    have r := congrArg (List.filterMap Sum.getRight?) e
    simp [List.filterMap_map, comp_def] at l r
    rw [l, r]
  · obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, e⟩ := e
    have l := congrArg (List.filterMap fun x : Part => x.getLeft?.bind Sum.getLeft?) e
    have v := congrArg (List.filterMap fun x : Part => (x.getLeft?.bind Sum.getRight?).bind Sum.getLeft?) e
    have w := congrArg (List.filterMap fun x : Part => (x.getLeft?.bind Sum.getRight?).bind Sum.getRight?) e
    have r := congrArg (List.filterMap Sum.getRight?) e
    simp [List.filterMap_map, comp_def, List.filterMap_cons] at l v w r
    subst l v w r; rfl
deriving instance Countable for Lists.Reply
theorem encodes : Encodes := by
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat (Name ⊕ Octets 64 × Part)
  exact ⟨readView_injective, fun x => List.replicate (n x) 0, fun x y e => hn (by simpa using congrArg List.length e)⟩
theorem clash {x x' : Plain T} (ne : x ≠ x') (e : flat T x = flat T x') :
    ∃ y : _ × _, Hashes T y.1 x ∧ Hashes T y.2 x' ∧ y.1 ≠ y.2 ∧ T.hash y.1 = T.hash y.2 := by
  have early {x x'} (ne : x ≠ x') (e : T.engine.hashed x = T.engine.hashed x') : ∃ y : _ × _, (∃ z, y.1 = .inl z ∧ T.engine.Hashes z x) ∧
      (∃ z, y.2 = .inl z ∧ T.engine.Hashes z x') ∧ y.1 ≠ y.2 ∧ T.hash y.1 = T.hash y.2 := by
    obtain ⟨y, y', m, m', ne, e⟩ := EngineWire.clash _ ne e
    exact ⟨(.inl y, .inl y'), ⟨_, rfl, m⟩, ⟨_, rfl, m'⟩, fun c => ne (Sum.inl.inj c), e⟩
  rcases x with (x | ⟨i, j, d⟩) | ⟨l, i, j, v⟩ <;> rcases x' with (x' | ⟨i', j', d'⟩) | ⟨l', i', j', v'⟩ <;>
    simp only [flat, EngineWire.Suite.flat, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at e
  · exact early (fun c => ne (by rw [c])) e
  · obtain ⟨rfl, rfl, e⟩ := e
    exact early (x := .inl (.one, i, j, d, [])) (x' := .inl (.one, i, j, d', [])) (fun c => ne (by cases c; rfl))
      (by simp only [EngineWire.Suite.hashed, e])
  · simp only [Suite.hashed, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, e⟩ := e
    have p := parting_clash T.digest _ _ _ _ (fun q => ne (by rw [readView_injective (a₁ := v) (a₂ := v') q])) e
    obtain ⟨⟨k, hk, e1⟩, k', hk', e2⟩ := EngineWire.parting_mem T.digest (readView v).1 (readView v').1 (readView v).2 (readView v').2
    exact ⟨(.inr _, .inr _), ⟨k, hk, congrArg _ e1⟩, ⟨k', hk', congrArg _ e2⟩, fun c => p.1 (Sum.inr.inj c), T.bytes.injective p.2⟩
variable {K₀ X : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (A : Player Q T L n κ σ X (Forgery τ'))
theorem clash_le : collision (.random IdealSigner.Oracle.law) (fun x => pure (flat T x)) (Crossed.toClash (flat T)
    (Crossed.apart (Crossed.judged party F₀ (game ((board Q T L n).bearing.unanswered 4) A)))
    (.inr (.pad, 0, 0, (.inl ⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))) ≤ collisions party F₀ A := by
  rw [collisions, collision_eq, collision_eq, toHash, Functor.map_map]
  refine Env.pr_mono_map _ _ fun x _ h => ?_
  have ex := clash h.1 h.2
  rw [dif_pos ex]
  exact ex.choose_spec.2.2
end MoulinUnaided.Requests
