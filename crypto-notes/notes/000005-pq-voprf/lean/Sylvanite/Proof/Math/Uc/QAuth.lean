import Sylvanite.Spec.Uc.QAuth
import Sylvanite.Proof.Math.Uc.QDefs
import Sylvanite.Proof.Math.Final.ClientCanon
import Sylvanite.Proof.Math.Final.ClientKey
import Sylvanite.Proof.Math.Final.ClientDev
import Sylvanite.Proof.Math.Final.ClientTyped
/-!
The channel `behind` in front of parties, with lemmas on `May` and `Gives` and the service of an environment through
an authenticating channel.
-/
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model Scheme Cl
open Sylvanite.Comp hiding pure
variable {Q O Leak σ α : Type} {R : Q → Type} {S : Scheme Q R Leak} {C : S.ClientSim} {M : Model Q R}
  {free : Q → Prop} {lim : ℕ∞} {b : Bool} {qH u qU qE qV qL qS qF : ℕ} {Z : Env M free Leak α}

/-! ### `May` and `Gives` -/

section
variable {β γ : Type} {H : ∀ q, R q} {c : Comp Q R β}
theorem may_bind {f : β → Comp Q R γ} {o} : May H (c >>= f) o ↔ ∃ a, May H c a ∧ May H (f a) o := by
  simp [May]
theorem may_map {f : β → γ} {o} : May H (f <$> c) o ↔ ∃ a, May H c a ∧ f a = o := by simp [May]
theorem may_pure {a o : β} : May H (.pure a : Comp Q R β) o ↔ o = a := by simp [May]
theorem gives_eq {a o} (h : Gives H c a) (h' : May H c o) : o = a := by
  rw [May, h] at h'; simpa using h'
theorem gives_of {o} (h : ∃ a, Gives H c a) (h' : May H c o) : Gives H c o :=
  let ⟨_, e⟩ := h; gives_eq e h' ▸ e
end

/-! ### The channel -/

/-- The channel in front of parties. -/
def behind (S : Scheme Q R Leak) (b : Bool) (p : ∀ q : Call free, σ → Comp Q R (q.Ans R Leak × σ))
    (q : Call free) (s : Channel × σ) : Comp Q R (q.Ans R Leak × Channel × σ) :=
  match s.1.drop b q with
  | some r => pure (r, s)
  | none => (fun o => (o.1, s.1.note S q o.1, o.2)) <$> p q s.2

theorem serve_authentic (p : ∀ q : Call free, σ → Comp Q R (q.Ans R Leak × σ)) (s : σ) :
    serve p (authentic S b Z) s = (fun o => (o.1, o.2.2)) <$> serve (behind S b p) Z ({}, s) := by
  rw [authentic, serve_map, serve_wrap_of _ _ (behind S b p), Functor.map_map]
  intro q s
  unfold Channel.step behind
  cases s.1.drop (R := R) (Leak := Leak) b q <;> simp [Functor.map_map]

theorem may_behind {H p q} {s : Channel × σ} {o} (h : May H (behind (free := free) S b p q s) o) :
    o.2 = s ∨ s.1.drop (R := R) (Leak := Leak) b q = none ∧ May H (p q s.2) (o.1, o.2.2) ∧
      o.2.1 = s.1.note S q o.1 := by
  unfold behind at h
  split at h
  · cases may_pure.1 h; exact .inl rfl
  · obtain ⟨a, ha, rfl⟩ := may_map.1 h; exact .inr ⟨‹_›, ha, rfl⟩

end Sylvanite.Final.Uc.Wrap
