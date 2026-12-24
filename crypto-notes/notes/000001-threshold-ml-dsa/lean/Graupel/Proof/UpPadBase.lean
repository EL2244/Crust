import Common.OracleGames.Proof.ReprogramWhole
import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
open Common.Reprogram
noncomputable section
namespace Graupel.Proof.Up.Pad
open Classical Finset Function Common
variable {Z M V : Type}

abbrev put (T : Tab fun _ : Z => V) (z : Z) (v : V) : Tab fun _ : Z => V := update T z (some v)
theorem put_self (T : Tab fun _ : Z => V) (z : Z) (v : V) : put T z v z = some v := update_self ..
theorem put_ne (T : Tab fun _ : Z => V) {y z : Z} (v : V) (h : y ≠ z) : put T z v y = T y := update_of_ne h ..
theorem read_path [Zero V] (ν : Z → PMF V) (c : Prop) [Decidable c] (z : Z) (T : Tab fun _ : Z => V) :
    ∀ r ∈ (lazyT ν (if c then call z else pure 0) T).support,
      (c → r.2 z = some r.1) ∧ (¬ c → r.1 = 0) ∧ ∀ y, (c → y ≠ z) → r.2 y = T y := by
  intro r hr
  by_cases h : c
  · rw [if_pos h, call] at hr
    cases e : T z with
    | some v =>
      rw [lazyT_ask_some _ e, lazyT_ret, PMF.mem_support_pure_iff] at hr
      subst hr; exact ⟨fun _ => e, (absurd h ·), fun _ _ => rfl⟩
    | none =>
      rw [lazyT_ask_none _ e, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hr⟩ := hr
      rw [lazyT_ret, PMF.mem_support_pure_iff] at hr
      subst hr; exact ⟨fun _ => put_self .., (absurd h ·), fun _ u => put_ne _ _ (u h)⟩
  · rw [if_neg h, lazyT_pure, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨(absurd · h), fun _ => rfl, fun _ _ => rfl⟩
theorem row_path [Zero V] (ν : Z → PMF V) (n : ℕ) : ∀ (c : Fin n → Prop) [DecidablePred c] (z : Fin n → Z)
    (T : Tab fun _ : Z => V), ∀ r ∈ (lazyT ν (each n fun k => if c k then call (z k) else pure 0) T).support,
      (∀ k, c k → r.2 (z k) = some (r.1 k)) ∧ (∀ k, ¬ c k → r.1 k = 0) ∧ ∀ y, (∀ k, c k → y ≠ z k) → r.2 y = T y := by
  induction n with
  | zero =>
    intro c _ z T r hr
    rw [each, lazyT_pure, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨(·.elim0), (·.elim0), fun _ _ => rfl⟩
  | succ n ih =>
    intro c _ z T r hr
    rw [each, lazyT_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨a, ha, hr⟩ := hr
    rw [lazyT_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr
    rw [lazyT_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    obtain ⟨a₁, a₂, a₃⟩ := read_path ν _ _ T a ha
    obtain ⟨b₁, b₂, b₃⟩ := ih (fun k => c k.succ) (fun k => z k.succ) a.2 b hb
    refine ⟨Fin.cases (fun h => grows _ _ b hb _ _ (a₁ h)) b₁, Fin.cases a₂ b₂, fun y u => ?_⟩
    exact (b₃ y fun k => u k.succ).trans (a₃ y (u 0))

abbrev Cell (M : Type) := M × Party × Party
abbrev Cells (M V : Type) := Tab fun _ : Cell M => V
def cell (n : M) (j k : Party) : Cell M := (n, min j k, max j k)
theorem cell_comm (n : M) (j k : Party) : cell n j k = cell n k j := by rw [cell, cell, min_comm, max_comm]
theorem cell_eq {n n' : M} {a b j k : Party} (h : cell n a b = cell n' j k) : n = n' ∧ (a = j ∧ b = k ∨ a = k ∧ b = j) := by
  simp only [cell, Prod.mk.injEq] at h
  refine ⟨h.1, ?_⟩
  rcases le_total a b with u | u <;> rcases le_total j k with v | v <;> simp_all
variable [AddCommGroup V]
theorem signed_zero (j k : Party) : signed j k (0 : V) = 0 := by simp [signed]
def sum (T : Cells M V) (n : M) (P : Finset Party) (j : Party) : V := ∑ k ∈ P.erase j, signed j k ((T (cell n j k)).getD 0)
theorem sum_sum (T : Cells M V) (n : M) (P : Finset Party) : ∑ j ∈ P, sum T n P j = 0 := by
  let w (j k : Party) : V := (T (cell n j k)).getD 0
  have one (j : Party) : sum T n P j = ∑ k ∈ P, (if j < k then w j k else 0) - ∑ k ∈ P, if k < j then w k j else 0 := by
    rw [← sum_sub_distrib, ← sum_erase P (a := j) (by simp)]
    refine sum_congr rfl fun k hk => ?_
    rw [show w k j = w j k from congrArg (fun z => (T z).getD 0) (cell_comm ..)]
    rcases lt_or_gt_of_ne (ne_of_mem_erase hk) with h | h <;> simp [signed, h, h.not_gt, w]
  simp only [one]
  rw [sum_sub_distrib, sum_comm, sub_self]
theorem sum_congr' {T T' : Cells M V} {n : M} {P : Finset Party} {j : Party}
    (h : ∀ k ∈ P.erase j, T (cell n j k) = T' (cell n j k)) : sum T n P j = sum T' n P j :=
  sum_congr rfl fun k hk => by rw [h k hk]

variable (ν : Cell M → PMF V) (n : M) (P : Finset Party) (j : Party) (T : Cells M V)
theorem among_out (h : j ∉ P) : lazyT ν (among call n P j) T = .pure (0, T) := by
  refine (PMF.bind_pure _).symm.trans ((bind_congr_on fun r hr => congrArg PMF.pure ?_).trans (PMF.bind_const ..))
  rw [among, lazyT_map, PMF.mem_support_map_iff] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  obtain ⟨-, a₂, a₃⟩ := row_path ν _ _ _ T a ha
  refine Prod.ext ?_ (funext fun y => a₃ y fun _ u => absurd u.1 h)
  show ∑ k, signed j k (a.1 k) = 0
  exact sum_eq_zero fun k _ => by rw [a₂ k fun u => h u.1, signed_zero]
theorem among_path (h : j ∈ P) : ∀ r ∈ (lazyT ν (among call n P j) T).support, r.1 = sum r.2 n P j ∧
    (∀ k ∈ P.erase j, (r.2 (cell n j k)).isSome) ∧ ∀ y, (∀ k ∈ P.erase j, y ≠ cell n j k) → r.2 y = T y := by
  intro r hr
  rw [among, lazyT_map, PMF.mem_support_map_iff] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  obtain ⟨a₁, a₂, a₃⟩ := row_path ν _ _ _ T a ha
  refine ⟨?_, fun k u => ?_, fun y u => a₃ y fun k v => u k v.2⟩
  · show ∑ k, signed j k (a.1 k) = _
    rw [← sum_subset (subset_univ (P.erase j)) fun k _ u => by rw [a₂ k fun v => u v.2, signed_zero]]
    exact sum_congr rfl fun k u => by rw [cell, a₁ k ⟨h, u⟩]; rfl
  · rw [cell, a₁ k ⟨h, u⟩]; rfl
theorem among_drawn (h : j ∈ P) (all : ∀ k ∈ P.erase j, (T (cell n j k)).isSome) :
    lazy ν (among call n P j) T = .pure (sum T n P j) := by
  rw [lazy_eq_map]
  refine (bind_congr_on fun r hr => congrArg PMF.pure ?_).trans (PMF.bind_const ..)
  refine (among_path ν n P j T h r hr).1.trans (sum_congr' fun k u => ?_)
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (all k u)
  rw [e, grows _ _ r hr _ _ e]
theorem among_unif [Fintype V] (h : j ∈ P) (K : Finset Party) (hK : K.Nonempty) : K ⊆ P.erase j → ∀ T : Cells M V,
    (∀ k ∈ P.erase j, T (cell n j k) = none ↔ k ∈ K) → lazy (fun _ => unif V) (among call n P j) T = unif V := by
  have other {i k : Party} (u : k ≠ i) (hk : k ∈ P.erase j) : cell n j k ≠ cell n j i := fun e => by
    rcases (cell_eq e).2 with e | e
    exacts [u e.2, ne_of_mem_erase hk e.2]
  induction hK using Finset.Nonempty.cons_induction with
  | singleton i =>
    intro s T e
    have hi := s (mem_singleton_self i)
    rw [← fill _ ((e i hi).2 (mem_singleton_self i))]
    have value (v : V) : lazy (fun _ => unif V) (among call n P j) (put T (cell n j i) v) =
        .pure (signed j i v + ∑ k ∈ (P.erase j).erase i, signed j k ((T (cell n j k)).getD 0)) := by
      rw [among_drawn _ n P j _ h fun k u => ?_, sum, ← add_sum_erase _ _ hi, put_self]
      · exact congrArg (fun x => PMF.pure (_ + x)) (sum_congr rfl fun k u => by
          rw [put_ne _ _ (other (ne_of_mem_erase u) (mem_of_mem_erase u))])
      · by_cases c : k = i
        · rw [c, put_self]; rfl
        · rw [put_ne _ _ (other c u), Option.isSome_iff_ne_none]; exact fun v => c (mem_singleton.1 ((e k u).1 v))
    refine (congrArg _ (funext value)).trans ?_
    unfold signed
    split_ifs
    · exact (unif_equiv (Equiv.addRight _) PMF.pure).trans (PMF.bind_pure _)
    · exact (unif_equiv ((Equiv.neg V).trans (Equiv.addRight _)) PMF.pure).trans (PMF.bind_pure _)
  | cons i K new _ ih =>
    intro s T e
    rw [← fill _ ((e i (s (mem_cons_self ..))).2 (mem_cons_self ..))]
    refine (congrArg _ (funext fun v => ih ((subset_cons new).trans s) (put T _ v) fun k u => ?_)).trans (PMF.bind_const ..)
    by_cases c : k = i
    · rw [c, put_self]; simp [new]
    · rw [put_ne _ _ (other c u), e k u]; simp [c]
end Graupel.Proof.Up.Pad
