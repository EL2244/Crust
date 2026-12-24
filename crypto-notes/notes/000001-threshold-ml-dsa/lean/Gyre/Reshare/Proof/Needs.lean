import Gyre.Reshare.Proof.Basic
import Gyre.Reshare.Proof.Deal
import Gyre.Reshare.Proof.Padded
import Gyre.Reshare.Proof.Lift
import Gyre.Engine.Proof.Natural
import Gyre.Engine.Proof.OnPoly
/-! # Algebraic facts on committees and programs -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

theorem n_eval (c : Committee p) (P : Poly p) (j : Party p) : P.poly.eval (c.point j) = c.at P j := by
  simp [Engine.Poly.poly, Committee.at, eval_finsetSum, eval_monomial]
theorem n_degree {c : Committee p} {P : Poly p} (h : c.cut P = P) : P.poly.natDegree ≤ c.f := by
  unfold Engine.Poly.poly
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  by_cases hk : k.val ≤ c.f
  · exact (natDegree_monomial_le _).trans hk
  · have : P k = 0 := by rw [← h]; exact if_neg hk
    simp [this]
theorem n_cut_trim (c : Committee p) (r n : ℕ) (t) : c.cut (trim r (dealt ω c n) t) = trim r (dealt ω c n) t := by
  funext k
  unfold trim
  split
  · simp [Committee.cut]
  · simp only [Committee.cut, dealt]; split <;> simp [*]
theorem n_gift {S S' : Type} [CommRing S] [Algebra Fq S] [CommRing S'] [Algebra Fq S'] (φ : S →ₐ[Fq] S') (new : Committee p)
    (s1 : Vec 5 S) (τ : ℕ → S) (j) : gift new (φ ∘ s1) (φ ∘ τ) j = (gift new s1 τ j).map φ := by
  unfold gift
  rw [List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  simp only [Function.comp_apply, map_add, map_sum, map_smul]
theorem n_map (G : Γ.Good) {S S' : Type} [CommRing S] [Algebra Fq S] [CommRing S'] [Algebra Fq S'] (φ : S →ₐ[Fq] S') (n : ℕ)
    (s1 : Vec 5 S) (τ : ℕ → S) (kind : Kind p) :
    program Γ H E n (φ ∘ s1) (φ ∘ τ) kind = (program Γ H E n s1 τ kind).map φ := by
  cases kind with
  | keygen c => exact (Engine.natural p Γ G H E n .keygen).1 S S' φ s1 τ
  | sign name w B => exact (Engine.natural p Γ G H E n (.sign ⟨fun _ => none, [], name.key.1, name.key.2⟩ w B)).1 S S' φ s1 τ
  | reshare old new =>
    simp only [program]
    split
    · simp only [Plan.map, List.map_flatMap, ← n_gift]
    · rfl
theorem n_low (G : Γ.Good) (f n : ℕ) (s1 : Vec 5 Fq[X]) (τ : ℕ → Fq[X]) (hs : ∀ i, (s1 i).natDegree ≤ f)
    (hτ : ∀ x, (τ x).natDegree ≤ f) (kind : Kind p) : (program Γ H E n s1 τ kind).Low f := by
  cases kind with
  | keygen c => exact (Engine.natural p Γ G H E n .keygen).2.1 f s1 τ hs hτ
  | sign name w B => exact (Engine.natural p Γ G H E n (.sign ⟨fun _ => none, [], name.key.1, name.key.2⟩ w B)).2.1 f s1 τ hs hτ
  | reshare old new =>
    simp only [program]
    split
    · refine ⟨fun x hx => ?_, trivial⟩
      obtain ⟨j, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact (natDegree_add_le _ _).trans (max_le (hs i) (natDegree_sum_le_of_forall_le _ _ fun k _ =>
        (natDegree_smul_le _ _).trans (hτ _)))
    · trivial
theorem n_deal (ω : Coins p) {sid : Sid p} {h i k v} (ok : sid.1.com.Ok) (hM : ∀ j, (sid.2 j).isSome → j ∈ sid.1.com.members)
    (hk : h i = some k) (hv : k.points = some v) (hb : sid.1.com.OnDegree (passing sid k v) v) (t) :
    (rowPoly ω sid h i t).natDegree ≤ sid.1.com.f ∧ ∀ j ∈ passing sid k v, (rowPoly ω sid h i t).eval (sid.1.com.point j) = v j t :=
  dealSound ω sid ok hM hk hv hb t
theorem n_coin (ω : Coins p) (sid : Sid p) (D h s1) (V : View p) (a : (clear Γ H E ω sid D h s1).LocksAt V)
    (b : (clear Γ H E ω sid D h s1).Sized V) (c : ∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ badCoin Γ H E ω sid D h V₀)
    (d : ∀ V₀ o, V = V₀ ++ [.shown o] → o = ((clear Γ H E ω sid D h s1).run V₀).1.front.2.1) :
    (clear Γ H E ω sid D h s1).True V :=
  badCoin_spec Γ H E ω sid D h s1 V a b c d
end Gyre.Reshare
