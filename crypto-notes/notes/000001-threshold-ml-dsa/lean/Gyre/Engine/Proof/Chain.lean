import Gyre.Engine.Proof.Maps
/-! # The places of one set of attempts -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup}

/-- The vectors that the program holds along the true openings of a set that begins at V. -/
def chain (nd : View p → Plan Fq) : ℕ → View p → List (View p × List Fq)
  | 0, V => if (nd V).front.1 = 4 then [(V, (nd V).front.2.1)] else []
  | k + 1, V => (V, (nd V).front.2.1) :: chain nd k (V ++ [.shown (nd V).front.2.1])
/-- The attempts that were begun at proper prefixes of V. -/
def consumed {S : Type} (nd : View p → Plan S) (V : View p) : ℕ := ∑ i ∈ range V.length, (nd (V.take i)).front.2.2.length
/-- What the steps after the lock need of spend, in the clear. -/
def SpendFacts : Prop := ∀ (p : Setup) (Γ : Suite) (_ : Γ.Good) (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (w n : ℕ)
  (rs : List (Γ.Ready Fq)) (U : View p),
  let nd : View p → Plan Fq := fun V => ((spend Γ H pk t s1 w n none rs).run V).1
  ((nd U).front.2.2 ≠ [] → (nd U).front.1 = 3 ∧
    (∃ (m : Bytes) (U₀ : View p), U₀ ++ [Event.message m, Event.echoed] <+: U ∧
      (nd U).front.2.2 = ((rs.drop (consumed nd U)).take (w + 1)).map (fun r => (Γ.pub r, m)) ∧
      ∀ sid z (W : View p) y, y ∈ script Γ sid (((rs.drop (consumed nd U)).take (w + 1)).map fun r =>
          (Γ.finish H pk.A t s1 r (muOf H pk m)).run.1) z Γ.joint (W ++ U) ↔
        y ∈ z ∨ ∃ e ∈ chain nd Γ.joint U, y = (sid, W ++ e.1, e.2)) ∧
    ∀ e ∈ chain nd Γ.joint U, e.1 ≠ U → (nd e.1).front.2.2 = []) ∧
  ((spend Γ H pk t s1 w n none rs).True U → (nd U).front.1 ∈ ({3, 4} : Set ℕ) → (nd U).front.2.2 = [] →
    ∃ (U₀ : View p) (o : List Fq), U₀ ++ [Event.shown o] <+: U ∧ (nd U₀).front.2.2 ≠ [] ∧ (U, (nd U).front.2.1) ∈ chain nd Γ.joint U₀)
theorem mem_chain {nd : View p → Plan Fq} {k : ℕ} {V : View p} {e} (h : e ∈ chain nd k V) :
    V <+: e.1 ∧ e.2 = (nd e.1).front.2.1 := by
  induction k generalizing V with
  | zero =>
    unfold chain at h; split at h
    · obtain rfl := List.mem_singleton.1 h; exact ⟨List.prefix_rfl, rfl⟩
    · simp at h
  | succ k ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨List.prefix_rfl, rfl⟩
    · exact ⟨(List.prefix_append _ _).trans (ih h).1, (ih h).2⟩
theorem chain_append (nd : View p → Plan Fq) (W : View p) (k : ℕ) (U : View p) :
    chain nd k (W ++ U) = (chain (fun V => nd (W ++ V)) k U).map fun e => (W ++ e.1, e.2) := by
  induction k generalizing U with
  | zero => unfold chain; split <;> rfl
  | succ k ih => simp only [chain, List.map_cons, List.append_assoc, ih]
end Gyre.Engine
