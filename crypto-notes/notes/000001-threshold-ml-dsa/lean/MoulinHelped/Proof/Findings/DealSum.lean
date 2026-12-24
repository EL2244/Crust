import MoulinHelped.Proof.Findings.Deal
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Find
open Classical Finset
open Moulin.Engine (nth)
variable {G : Setup}

theorem lagrange_fp {s : Finset (Party G)} (hs : Nodes s) (Q : Polynomial Fp) (hQ : Q.natDegree < #s) (e : ℕ) :
    ∑ a ∈ s, (weight G.point s a e).1 * Q.eval ((G.point a : ℕ) : Fp) = Q.eval (e : Fp) := by
  let c : ℕ → Vals := fun k _ => (Q.coeff k, 0)
  have hc : ∀ m : ℕ, (curve Q.natDegree c m 0).1 = Q.eval (m : Fp) := by
    intro m
    rw [Polynomial.eval_eq_sum_range]
    simp [curve, c, Finset.sum_apply, mul_comm, Prod.fst_sum]
  have h := congrArg (fun v : Vals => (v 0).1) (through_curve hs hQ c e)
  simp only [through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul] at h
  rw [← hc e, ← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hc]

theorem affine_poly (A : Affine) (C : ℕ → Dealt) (d : ℕ) : ∃ Q : Polynomial Fp, Q.natDegree ≤ d ∧
    ∀ e : Fp, A (∑ k ∈ range (d + 1), e ^ k • C k) = Q.eval e := by
  refine ⟨Polynomial.C (A 0) + ∑ k ∈ range (d + 1), Polynomial.C (A.linear (C k)) * Polynomial.X ^ k, ?_, fun e => ?_⟩
  · refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
  · conv_lhs => rw [A.decomp]
    simp only [Pi.add_apply, map_sum, map_smul, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm (e ^ k) _

theorem seats_facts {t : Task G} (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) :
    3 ≤ G.minBatch t.committee ∧ t.dealers.length = 2 * t.f + 1 ∧ t.dealers.Nodup ∧ (∀ i ∈ t.dealers, i ∈ t.parties) ∧
    ∀ b, t.degree b = t.f ∧ (t.dealtTo b).Nodup ∧ 2 * t.f + 1 ≤ (t.dealtTo b).length ∧ (∀ j ∈ t.dealtTo b, j ∈ t.parties) ∧
      ∀ i ∈ t.dealers, i ∈ t.dealtTo b := by
  have h2 := f_bounds hG ht hn
  have h3 : 3 ≤ G.minBatch t.committee := le_trans (by have : t.f = G.f t.committee := rfl; omega) (G.le_least _).2
  have len : t.dealers.length = 2 * t.f + 1 := by rw [dealers_length hG ht, if_pos hn]
  have nd : t.dealers.Nodup := dealers_nodup t
  have dold : ∀ i ∈ t.dealers, i ∈ t.parties := fun i hi => dealers_subset t (List.mem_toFinset.2 hi)
  refine ⟨h3, len, nd, dold, fun b => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · cases t with
    | reshare S k ρ => exact absurd hn (ht.2.2.2.2.2).ne_empty
    | _ => cases b <;> rfl
  · cases b
    · simpa [Task.dealtTo] using nd
    · simp only [Task.dealtTo, if_true, hn]; exact Finset.sort_nodup _ _
  · cases b
    · simp [Task.dealtTo]; omega
    · simp [Task.dealtTo, hn]; omega
  · cases b
    · simpa [Task.dealtTo] using dold
    · simp [Task.dealtTo, hn]
  · cases b
    · simp [Task.dealtTo]
    · intro i hi; simpa [Task.dealtTo, hn] using dold i hi

theorem core_card {t : Task G} (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (b : Bool) : #(t.core b) = t.f + 1 := by
  obtain ⟨-, -, -, -, hb⟩ := seats_facts hG ht hn
  obtain ⟨hdeg, nd, len, sold, -⟩ := hb b
  have key : ∀ p : Party G → Bool, (∀ x, p x = false → x ∈ G.corrupt) → t.f + 1 ≤ ((t.dealtTo b).filter p).length := by
    intro p hp
    have hs := List.length_eq_length_filter_add (l := t.dealtTo b) p
    have hc : ((t.dealtTo b).filter (fun x => !p x)).length ≤ t.f := by
      rw [← List.toFinset_card_of_nodup (nd.filter _)]
      refine (Finset.card_le_card fun x hx => ?_).trans (hG.2 t.committee).2.1
      have hx := List.mem_toFinset.1 hx
      simp only [List.mem_filter, Bool.not_eq_true'] at hx
      exact Finset.mem_inter.2 ⟨ht.1 (sold x hx.1), hp x hx.2⟩
    omega
  unfold Task.core
  rw [List.toFinset_card_of_nodup ((nd.filter _).sublist (List.take_sublist _ _)), List.length_take, hdeg,
    min_eq_left (key _ ?_)]
  intro x hx
  simpa using hx

theorem natDegree_list_sum_le {l : List (Polynomial Fp)} {m : ℕ} (h : ∀ p ∈ l, p.natDegree ≤ m) :
    l.sum.natDegree ≤ m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (h a (by simp)) (ih fun p hp => h p (by simp [hp])))

theorem sum_claim {t : Task G} {o : Party G → PartyState G} (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hA : Agree t o)
    (z : List (Affine × Affine) × Affine) :
    ∑ j ∈ t.dealers.toFinset, (weightIn t.dealers.toFinset j).1 * onPoints (t.plan.eval t j (o j)) z =
      onPoints (read (totals t o)) z := by
  obtain ⟨-, dlen, dnd, dold, hb⟩ := seats_facts hG ht hn
  have nodes : ∀ s ⊆ G.members t.committee, Nodes s := fun s hs =>
    ⟨((hG.2 t.committee).1.injOn).mono (by exact_mod_cast hs), fun i _ => hG.1 i⟩
  choose cs hcs using points_curve hG ht hn hA
  let C (k : ℕ) : Dealt := fun b n => (cs b k n).1
  have hP : ∀ j ∈ t.dealers, (fun b n => (t.plan.points t j (o j) b n).1) =
      ∑ k ∈ range (t.f + 1), ((G.point j : ℕ) : Fp) ^ k • C k := by
    intro j hj
    funext b n
    rw [hcs b j ((hb b).2.2.2.2 j hj)]
    simp [curve, C, Finset.sum_apply, Prod.fst_sum]
  have core_seats : ∀ b, ∀ j ∈ t.core b, j ∈ t.dealtTo b := fun b j hj =>
    (List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))).1
  have hT : totals t o = ∑ k ∈ range (t.f + 1), ((0 : ℕ) : Fp) ^ k • C k := by
    funext b n
    have e1 : through G.point (t.core b) (fun j => t.plan.points t j (o j) b) 0 =
        through G.point (t.core b) (fun j => curve t.f (cs b) (G.point j)) 0 :=
      Finset.sum_congr rfl fun j hj => by beta_reduce; rw [hcs b j (core_seats b j hj)]
    have hcore : Nodes (t.core b) := nodes _ fun j hj => ht.1 ((hb b).2.2.2.1 j (core_seats b j hj))
    show (through G.point (t.core b) (fun j => t.plan.points t j (o j) b) 0 n).1 = _
    rw [e1, through_curve (d := t.f) hcore (by rw [core_card hG ht hn b]; omega) (cs b) 0]
    simp [curve, C, Finset.sum_apply, Prod.fst_sum]
  choose Qf hQd hQe using fun x : Affine => affine_poly x C t.f
  let Qz : Polynomial Fp := (z.1.map fun p => Qf p.1 * Qf p.2).sum + Qf z.2
  have hQz : ∀ e, onPoints (read (∑ k ∈ range (t.f + 1), e ^ k • C k)) z = Qz.eval e := by
    intro e
    simp only [onPoints, read, Qz, Polynomial.eval_add, Polynomial.eval_listSum, List.map_map, Function.comp_def,
      Polynomial.eval_mul, hQe]
  have hD : #t.dealers.toFinset = 2 * t.f + 1 := by rw [List.toFinset_card_of_nodup dnd, dlen]
  have hdeg : Qz.natDegree < #t.dealers.toFinset := by
    have : Qz.natDegree ≤ 2 * t.f := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (natDegree_list_sum_le fun p hp => ?_) ((hQd _).trans (by omega)))
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hp
      exact Polynomial.natDegree_mul_le.trans (by have := hQd y.1; have := hQd y.2; omega)
    omega
  have lhs : ∀ j ∈ t.dealers.toFinset, onPoints (t.plan.eval t j (o j)) z = Qz.eval ((G.point j : ℕ) : Fp) := by
    intro j hj
    rw [← hQz, ← hP j (List.mem_toFinset.1 hj)]
    rfl
  have hDn : Nodes t.dealers.toFinset := nodes _ fun j hj => ht.1 (dold j (List.mem_toFinset.1 hj))
  calc ∑ j ∈ t.dealers.toFinset, (weightIn t.dealers.toFinset j).1 * onPoints (t.plan.eval t j (o j)) z
      = ∑ j ∈ t.dealers.toFinset, (weight G.point t.dealers.toFinset j 0).1 * Qz.eval ((G.point j : ℕ) : Fp) :=
        Finset.sum_congr rfl fun j hj => by rw [weightIn, if_pos hj, lhs j hj]
    _ = Qz.eval ((0 : ℕ) : Fp) := lagrange_fp hDn Qz hdeg 0
    _ = onPoints (read (totals t o)) z := by rw [hT, hQz]

end MoulinHelped.Find
