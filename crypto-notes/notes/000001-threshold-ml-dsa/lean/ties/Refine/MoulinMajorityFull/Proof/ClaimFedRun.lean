import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.StreamKept
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.Base
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open scoped ENNReal
variable {Z α : Type} {V : Z → Type}

abbrev Chooser := ℕ → ∀ {γ : Type}, PMF γ → γ
def Chooses (ch : Chooser) : Prop := ∀ i (γ : Type) (p : PMF γ), ch i p ∈ p.support
def Chooser.any : Chooser := fun _ _ p => p.support_nonempty.choose
theorem chooses_any : Chooses Chooser.any := fun _ _ p => p.support_nonempty.choose_spec
def fedBy (T : Type) (ans : (z : Z) → V z) (ch : Chooser) : Prog Z V α → List T → ℕ → α × List T × List Z
  | .ret a, u, _ => (a, u, [])
  | .ask z k, u, i => let r := fedBy T ans ch (k (ans z)) u i; (r.1, r.2.1, z :: r.2.2)
  | .draw (β := γ) p k, u, i => if h : γ = T then (match u with
      | x :: u' => fedBy T ans ch (k (cast h.symm x)) u' i
      | [] => fedBy T ans ch (k (ch i p)) [] (i + 1))
    else fedBy T ans ch (k (ch i p)) u (i + 1)

theorem fedBy_congr (T : Type) (ans : (z : Z) → V z) (ch ch' : Chooser) :
    ∀ (p : Prog Z V α) (u : List T) (i : ℕ), (∀ j, i ≤ j → ∀ (γ : Type) (q : PMF γ), ch j q = ch' j q) →
      fedBy T ans ch p u i = fedBy T ans ch' p u i
  | .ret _, _, _, _ => rfl
  | .ask z k, u, i, h => by simp only [fedBy, fedBy_congr T ans ch ch' (k (ans z)) u i h]
  | .draw (β := γ) p k, u, i, h => by
    have h' : ∀ j, i + 1 ≤ j → ∀ (γ : Type) (q : PMF γ), ch j q = ch' j q := fun j hj => h j (by omega)
    unfold fedBy
    split_ifs with hγ
    · cases u with
      | cons x u' => exact fedBy_congr T ans ch ch' _ u' i h
      | nil => simp only [h i le_rfl γ p]; exact fedBy_congr T ans ch ch' _ [] (i + 1) h'
    · simp only [h i le_rfl γ p]; exact fedBy_congr T ans ch ch' _ u (i + 1) h'

theorem unif_succ (T : Type) [Fintype T] [Nonempty T] (m : ℕ) (q : (Fin (m + 1) → T) → PMF α) :
    (PMF.uniformOfFintype (Fin (m + 1) → T)).bind q =
      (PMF.uniformOfFintype T).bind fun x => (PMF.uniformOfFintype (Fin m → T)).bind fun v => q (Fin.cons x v) := by
  ext a
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => T).sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.card_fun, Fintype.card_fin, pow_succ', Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero)) (Or.inl (by simp)), mul_assoc]
  rfl

def fedDist (T : Type) (ans : (z : Z) → V z) : Prog Z V α → List T → PMF (α × List T × List Z)
  | .ret a, u => PMF.pure (a, u, [])
  | .ask z k, u => (fedDist T ans (k (ans z)) u).map fun r => (r.1, r.2.1, z :: r.2.2)
  | .draw (β := γ) p k, u => if h : γ = T then (match u with
      | x :: u' => fedDist T ans (k (cast h.symm x)) u'
      | [] => p.bind fun b => fedDist T ans (k b) [])
    else p.bind fun b => fedDist T ans (k b) u
theorem fedDist_support (T : Type) (ans : (z : Z) → V z) (p : Prog Z V α) :
    ∀ (u : List T) (i : ℕ), ∀ r ∈ (fedDist T ans p u).support, ∃ ch : Chooser, Chooses ch ∧ r = fedBy T ans ch p u i := by
  induction p with
  | ret a => intro u i r hr; rw [fedDist, PMF.mem_support_pure_iff] at hr; exact ⟨Chooser.any, chooses_any, hr⟩
  | ask z k ih =>
    intro u i r hr
    rw [fedDist, PMF.mem_support_map_iff] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    obtain ⟨ch, hc, e⟩ := ih (ans z) u i r' hr'
    exact ⟨ch, hc, by rw [e]; rfl⟩
  | @draw γ p k ih =>
    intro u i r hr
    have pick : ∀ (b : γ), b ∈ p.support → ∀ (v : List T), r ∈ (fedDist T ans (k b) v).support →
        ∃ ch : Chooser, Chooses ch ∧ ch i p = b ∧ r = fedBy T ans ch (k b) v (i + 1) := by
      intro b hb v hv
      obtain ⟨ch, hc, e⟩ := ih b v (i + 1) r hv
      let ch' : Chooser := fun j γ' q' =>
        if h' : j = i ∧ ∃ e : γ' = γ, HEq q' p then cast h'.2.choose.symm b else ch j q'
      have hci : ch' i p = b := by
        simp only [ch', dif_pos (⟨rfl, rfl, HEq.rfl⟩ : i = i ∧ ∃ e : γ = γ, HEq p p)]
        rfl
      refine ⟨ch', ?_, hci, ?_⟩
      · intro j γ' q'
        by_cases h' : j = i ∧ ∃ e : γ' = γ, HEq q' p
        · obtain ⟨rfl, e, hq'⟩ := h'
          cases e
          cases eq_of_heq hq'
          rw [hci]
          exact hb
        · simp only [ch', dif_neg h']
          exact hc j γ' q'
      · rw [fedBy_congr T ans ch' ch (k b) v (i + 1) fun j hj γ' q' => by
          simp only [ch']
          rw [dif_neg]
          intro h'
          omega]
        exact e
    by_cases hγ : γ = T
    · cases hγ
      cases u with
      | cons x u' =>
        simp only [fedDist] at hr
        obtain ⟨ch, hc, e⟩ := ih x u' i r hr
        exact ⟨ch, hc, by simp only [fedBy]; exact e⟩
      | nil =>
        simp only [fedDist, dite_true] at hr
        rw [PMF.mem_support_bind_iff] at hr
        obtain ⟨b, hb, hr⟩ := hr
        obtain ⟨ch, hc, hci, e⟩ := pick b hb [] hr
        exact ⟨ch, hc, by simp only [fedBy, dite_true, hci]; exact e⟩
    · simp only [fedDist, dif_neg hγ] at hr
      rw [PMF.mem_support_bind_iff] at hr
      obtain ⟨b, hb, hr⟩ := hr
      obtain ⟨ch, hc, hci, e⟩ := pick b hb u hr
      exact ⟨ch, hc, by simp only [fedBy, dif_neg hγ, hci]; exact e⟩
end Refine.MoulinMajorityFull
