import Nunatak.Proof.Protocol.Couple.Run
/-! # Laws of the programs of this world, and the hosts unfolded -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open LowerBounds.Exact (law)

section
variable (H : Bytes → Out) (E : Rho → Mat) {α β : Type}
/-- The law of a program of this world. -/
def lawW (p : (PW H E).Prog α) : PMF α := (PW H E).env.law p
theorem lawW_pure (b : α) : lawW H E (pure b) = PMF.pure b := LowerBounds.Exact.law_pure b
theorem lawW_map (f : α → β) (p : (PW H E).Prog α) : lawW H E (f <$> p) = (lawW H E p).map f :=
  LowerBounds.Exact.law_map f p
theorem lawW_bind (p : (PW H E).Prog α) (f : α → (PW H E).Prog β) :
    lawW H E (p >>= f) = (lawW H E p).bind fun a => lawW H E (f a) := LowerBounds.Exact.law_bind p f
theorem lawW_sample_bind (q : PMF β) (f : β → (PW H E).Prog α) :
    lawW H E (sample q >>= f) = q.bind fun b => lawW H E (f b) := LowerBounds.Exact.law_sample_bind q f
theorem lawW_sample (q : PMF α) : lawW H E (sample q) = q := LowerBounds.Exact.law_sample q
end

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

theorem hostIX_eq (x : Ask M) (u : State M × Extra M) : hostIX H E c a s piece (.inr x) u =
    (lawW H E (partiesI (PW H E) c a s piece (.inr x) u.1)).map fun r => (r.1, r.2, book c a.2 piece x u.1 u.2) :=
  LowerBounds.Exact.law_map _ _

theorem hostP_eq (x : Ask M) (v : (SimState M × Nunatak.State) × List AttemptPiece) : hostP H E c a s named (.inr x) v =
    (lawW H E ((simulator (PW H E) c a (image a.2 s) named (.inr x) v.1.1).serve
      (onlineHost H E a s (answerWith H E a s (pick (.inr x) v.2))) v.1.2)).bind fun r =>
        (grow v.1.1 r.1.2 v.2).map fun l => (r.1.1, (r.1.2, r.2), l) := by
  simp only [hostP]
  rw [LowerBounds.Exact.law_map, PMF.bind_map]
  rfl

theorem grow_same {z z' : SimState M} (h : z'.st.attempts = z.st.attempts) (l : List AttemptPiece) :
    grow z z' l = PMF.pure l := by simp [grow, h]

/-- No ask of the first family exists in this world. -/
theorem coupled_inl (y : Empty) (u : State M × Extra M) (v : (SimState M × Nunatak.State) × List AttemptPiece) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv H E c a s piece r.2 r'.2) 1 0
      (hostIX H E c a s piece (.inl y) u) (hostP H E c a s named (.inl y) v) := y.elim

theorem coupled_unif {β X Y : Type} [Fintype β] [Nonempty β] {Rel : X → Y → Prop} (fL : β → X) (fO : β → Y)
    (h : ∀ b, Rel (fL b) (fO b)) : Coupled Rel 1 0 ((unif β).map fL) ((unif β).map fO) :=
  Coupled.of_joint ((unif β).map fun b => (fL b, fO b)) (by rw [PMF.map_comp]; rfl) (by rw [PMF.map_comp]; rfl)
    fun r hr => by obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact h b
end Nunatak.Protocol
