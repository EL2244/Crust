import Frm.UovForge
namespace Frm.Oil
open Skel Skel.Dist Classical Lean.Grind Arith
attribute [local instance 5000] Classical.propDecidable
variable {K J : Type} [CommRing K]

/-- The pair is (Σ r, Σ r t) for some weights r on the targets t of the list. -/
def Cone : List (J → K) → K × (J → K) → Prop
  | [], z => z = (0, fun _ => 0)
  | u :: l, z => ∃ r y, Cone l y ∧ z = (y.1 + r, fun j => y.2 j + r * u j)
theorem Cone.zero : ∀ l : List (J → K), Cone l (0, fun _ => 0)
  | [] => rfl
  | _ :: l => ⟨0, _, zero l, Prod.ext (by grind) (funext fun j => by grind)⟩
theorem Cone.lin (c : K) : ∀ {l : List (J → K)} {a b}, Cone l a → Cone l b → Cone l (a.1 + c * b.1, fun j => a.2 j + c * b.2 j)
  | [], _, _, rfl, rfl => Prod.ext (by grind) (funext fun j => by grind)
  | _ :: _, _, _, ⟨r, _, h, rfl⟩, ⟨s, _, h', rfl⟩ => ⟨r + c * s, _, lin c h h', Prod.ext (by grind) (funext fun j => by grind)⟩
theorem Cone.append (us : List (J → K)) : ∀ {l a}, Cone l a → Cone (l ++ us) a
  | [], _, rfl => zero us
  | _ :: _, _, ⟨r, y, h, e⟩ => ⟨r, y, append us h, e⟩
theorem Cone.last (u : J → K) : ∀ l, Cone (l ++ [u]) (1, u)
  | [] => ⟨1, _, rfl, Prod.ext (by grind) (funext fun j => by grind)⟩
  | _ :: l => ⟨0, _, last u l, Prod.ext (by grind) (funext fun j => by grind)⟩
theorem Cone.weights : ∀ {l : List (J → K)} {a}, Cone l a → ∃ ws : List K, Arith.lsum (ws.zip l) (·.1) = a.1 ∧ comb (ws.zip l) = a.2
  | [], _, rfl => ⟨[], rfl, rfl⟩
  | u :: _, _, ⟨r, y, h, rfl⟩ => let ⟨ws, a, b⟩ := weights h
    ⟨r :: ws, by simp only [List.zip_cons_cons, Arith.lsum_cons, a]; grind, by simp only [List.zip_cons_cons, comb, b]; rfl⟩

variable [FinT K] [FinT (J → K)]
theorem Cone.double {l : List (J → K)} {u} (h : ¬ Cone l (1, u)) : 2 * cnt (Cone l) ≤ cnt (Cone (l ++ [u])) := by
  let A := (univ (K × (J → K))).filter fun z => decide (Cone l z)
  have mem : ∀ z, z ∈ A ↔ Cone l z := fun z => by simp [A, mem_univ]
  have nd : A.Nodup := nodup_univ.sublist List.filter_sublist
  let f : K × (J → K) → K × (J → K) := fun z => (z.1 + 1 * 1, fun j => z.2 j + 1 * u j)
  have := List.Nodup.length_le_of_subset (l₁ := A ++ A.map f) (l₂ := (univ _).filter fun z => decide (Cone (l ++ [u]) z))
    (List.nodup_append.2 ⟨nd, nodup_map_of_injOn f nd fun a _ b _ e => Prod.ext (by have := congrArg Prod.fst e; grind)
      (funext fun j => by have := congrFun (congrArg Prod.snd e) j; grind), fun a ha b hb e => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        have := Cone.lin (-1) ((mem _).1 ha) ((mem _).1 hc)
        exact h (by rwa [e, show ((f c).1 + -1 * c.1, fun j => (f c).2 j + -1 * c.2 j) = (1, u) from
          Prod.ext (by grind) (funext fun j => by grind)] at this)⟩) fun z hz => by
      refine List.mem_filter.2 ⟨mem_univ _, _root_.decide_eq_true ?_⟩
      rcases List.mem_append.1 hz with a | a
      · exact ((mem _).1 a).append _
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 a
        exact (((mem _).1 hc).append _).lin 1 (Cone.last u l)
  simp only [List.length_append, List.length_map] at this
  unfold cnt; rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  exact Nat.two_mul _ ▸ this
theorem Cone.all {l : List (J → K)} (h : card (K × (J → K)) ≤ cnt (Cone l)) (z) : Cone l z :=
  of_decide_eq_true (List.countP_eq_length.1 (Nat.le_antisymm List.countP_le_length h) z (mem_univ z))

theorem miss_le (d : Dist (J → K)) (n : Nat) : ∀ (l : List (J → K)) (j : Nat), card (K × (J → K)) ≤ 2 ^ j * cnt (Cone l) →
    ((n : Rat) + 1) * (iid d n).E (fun us => d.Pr fun t => decide (¬ Cone (l ++ us) (1, t))) ≤ j := by
  have full : ∀ {l : List (J → K)}, card (K × (J → K)) ≤ 2 ^ 0 * cnt (Cone l) → ∀ z, Cone l z := fun h => Cone.all (by rwa [Nat.pow_zero, Nat.one_mul] at h)
  induction n with
  | zero =>
    intro l j h
    simp only [iid, E_pure, List.append_nil]
    rw [show ((0 : Nat) : Rat) + 1 = 1 by simp, Rat.one_mul]
    refine E_le_const d (c := j) Rat.natCast_nonneg fun t _ => ?_
    cases j with
    | zero => simp [full h]
    | succ j => exact Rat.le_trans (ind_le_one _) (by exact_mod_cast Nat.le_add_left 1 j)
  | succ n ih =>
    intro l j h
    have mono : (iid d (n + 1)).E (fun us => d.Pr fun t => decide (¬ Cone (l ++ us) (1, t))) ≤
        d.E fun t => ind (decide (¬ Cone l (1, t))) :=
      E_le_const _ (E_nonneg _ fun _ => ind_nonneg _) fun us _ => E_mono _ fun t => by
        by_cases c : Cone l (1, t)
        · simp [c, c.append us]
        · simp only [c, not_false_eq_true, decide_true]; exact ind_le_one _
    have step : ((n : Rat) + 1) * (iid d (n + 1)).E (fun us => d.Pr fun t => decide (¬ Cone (l ++ us) (1, t))) +
        d.E (fun t => ind (decide (¬ Cone l (1, t)))) ≤ j := by
      simp only [iid, E_bind, E_map]
      rw [← E_mul_left, ← E_add]
      refine E_le_const _ Rat.natCast_nonneg fun u _ => ?_
      have e : ∀ us, l ++ u :: us = l ++ [u] ++ us := fun us => by simp
      rw [E_congr _ fun us => by rw [e]]
      by_cases c : Cone l (1, u)
      · have : cnt (Cone l) ≤ cnt (Cone (l ++ [u])) := List.countP_mono_left fun z _ a =>
          _root_.decide_eq_true ((_root_.of_decide_eq_true a).append _)
        simpa [c] using ih (l ++ [u]) j (Nat.le_trans h (Nat.mul_le_mul_left _ this))
      · cases j with
        | zero => exact absurd (full h _) c
        | succ j =>
          have := ih (l ++ [u]) j (Nat.le_trans h (by
            rw [Nat.pow_succ, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Cone.double c)))
          simp only [c, not_false_eq_true, decide_true, ind_true, Rat.natCast_add]
          exact Rat.add_le_add_right.2 this
    rw [Rat.natCast_add]; grind

/-- A solution of the linear system (Σ r, Σ r tᵢ) = (1, t) in the weights r, if there is one. -/
noncomputable def solve (ts : List (J → K)) (t : J → K) : List K := if h : Cone ts (1, t) then h.weights.choose else []

variable {Key Pk Sa Vn U V Pt In : Type} [Mod K U] [Mod K V] [FinT Vn] [FinT U] [FinT J] [Mod K Sa] [Mod K Key]
/-- **With n other messages on one slot, the forger that solves this public system wins** with probability at least 1 − j / (n + 1),
if K × K^J has at most 2^j elements. -/
theorem reuse_forged_le {S : Oil K Key Pk Sa Vn U V J} (h : S.Ok) {col} (hc : S.Inv col) {P : Pol Pt} {i : Pt} {W : List Pt}
    (hW : P.ok W) (hi : i ∈ W) (hP : P.cor i = false) {m : In} {uY : List (J → K)} (hY : uY ≠ []) (k : Key) (hs : S.salt.mass = 1)
    (f : ∃ v, S.Full k (S.vin v)) (l : List In) (nd : (m :: l).Nodup) {j : Nat} (hj : card (K × (J → K)) ≤ 2 ^ j) :
    1 - j / ((l.length : Rat) + 1) ≤ forge P false S.vf (S.reusable In col P uY k) (forger solve i W m l) := by
  refine Rat.le_trans ?_ (reuse_forged h hc solve hW hi hP k hs f l nd)
  have one : 1 ≤ cnt (Cone ([] : List (J → K))) := List.countP_pos_iff.2 ⟨_, mem_univ _, _root_.decide_eq_true (Cone.zero [])⟩
  have a := miss_le (unif uY) l.length [] j (Nat.le_trans hj (Nat.le_mul_of_pos_right _ one))
  have m1 : ∀ n, (iid (unif uY) n).mass = 1 := fun n => by
    induction n with
    | zero => exact E_pure _ _
    | succ n ih => simp only [iid, mass, E_bind, E_map]; exact (E_congr _ fun _ => ih).trans (mass_unif hY)
  have b : (iid (unif uY) l.length).E (fun us => 1 - (unif uY).Pr fun t => decide (¬ Cone ([] ++ us) (1, t))) ≤
      (iid (unif uY) l.length).E fun ts => (unif uY).Pr fun t => decide (Hits solve ts t) := E_mono _ fun ts => by
    rw [← mass_unif hY, mass, Pr, ← E_sub]
    refine E_mono _ fun t => ?_
    by_cases c : Cone ts (1, t)
    · have : Hits solve ts t := by unfold Hits solve; rw [dif_pos c]; exact c.weights.choose_spec
      simp [c, this]; grind
    · simp [c, ind_nonneg]
  refine Rat.le_trans ?_ b
  rw [E_sub, show (iid (unif uY) l.length).E (fun _ => 1) = 1 from m1 _]
  have p : (0 : Rat) < l.length + 1 := by have : (0 : Rat) ≤ l.length := Rat.natCast_nonneg; grind
  have := Rat.mul_le_mul_of_nonneg_right a (inv_nonneg' (Rat.le_of_lt p))
  rw [Rat.mul_comm, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_lt p).symm, Rat.one_mul] at this
  rw [Rat.div_def]; grind
end Frm.Oil
