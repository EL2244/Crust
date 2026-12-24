import IncrementalProofs.OracleRemoval
import IncrementalProofs.FiatShamir
/-! The query count of the prover of Lemma 11(b), and lemmas that meet the hypotheses of replay_indep. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Law

/-- query trees are local computations -/
noncomputable def Alg.toLoc {D Ω α : Type} : Alg D (fun _ => Ω) α → Loc D Ω α
  | .ret a => .ret a
  | .ask y k => (Loc.ask y).bind fun w => toLoc (k w)
theorem Alg.toLoc_spec {D Ω α : Type} (O : D → Ω) : ∀ A : Alg D (fun _ => Ω) α,
    A.toLoc.run O = A.run O ∧ A.toLoc.pts O = (A.trace O).toFinset
  | .ret _ => ⟨rfl, rfl⟩
  | .ask y k => by
      have := toLoc_spec O (k (O y))
      refine ⟨this.1, ?_⟩
      show {y} ∪ (k (O y)).toLoc.pts O = _
      rw [this.2, Alg.trace, List.toFinset_cons, Finset.insert_eq]

section pi
variable {ι A B : Type} [DecidableEq ι] [Fintype ι] [Fintype A] [Fintype B]
noncomputable def Law.pi (μ : ι → Law A) : Law (ι → A) :=
  ⟨fun x => ∏ i, (μ i).w (x i), fun _ => Finset.prod_nonneg fun _ _ => (μ _).nn _, by
    rw [← Fintype.prod_sum (fun i x => (μ i).w x)]; simp [Law.one]⟩
theorem push_mix (μ : ι → Law A) (s : ι → Prop) : Push ((Law.pi μ).prod (Law.pi μ)) (Law.pi μ)
    (fun z i => if s i then z.1 i else z.2 i) := by
  let e : (ι → A) × (ι → A) ≃ (ι → A) × (ι → A) := Function.Involutive.toPerm
    (fun z => (fun i => if s i then z.1 i else z.2 i, fun i => if s i then z.2 i else z.1 i)) (by
      intro z; ext i <;> simp only <;> split_ifs <;> rfl)
  refine (Push.equiv e fun z => ?_).trans (Push.fst (Law.pi μ) (Law.pi μ))
  show (∏ i, (μ i).w (if s i then z.1 i else z.2 i)) * (∏ i, (μ i).w (if s i then z.2 i else z.1 i))
    = (∏ i, (μ i).w (z.1 i)) * ∏ i, (μ i).w (z.2 i)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by split_ifs <;> ring
theorem push_eval (μ : ι → Law A) (j : ι) : Push (Law.pi μ) (μ j) (fun x => x j) := by
  intro p
  have := Fintype.prod_sum (fun i x => if (i = j → p x) then (μ i).w x else 0)
  rw [Finset.prod_eq_single j (fun i _ hi => by simp [hi, Law.one]) (by simp)] at this
  simp only [forall_const] at this
  rw [pr, pr, this]
  exact Finset.sum_congr rfl fun x _ => by simp [Law.pi, Fintype.prod_ite_zero]
theorem push_comm (μ : Law A) (ν : Law B) : Push ((μ.prod ν).prod (μ.prod ν))
    ((μ.prod μ).prod (ν.prod ν)) (fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))) :=
  Push.equiv (Equiv.prodProdProdComm A B A B) fun _ => mul_mul_mul_comm _ _ _ _
end pi

namespace Script
variable {D Ω Z Mu U Gc Vc Om : Type} {N : ℕ}
/-- independent inputs u_j ~ U_j and coins g_j give Indep -/
theorem indep_pi [Fintype U] [Fintype Gc] {K : ℕ} (S : Script D Ω Z Mu U Gc Vc ((Fin K → U) × (Fin K → Gc)))
    (u0 : U) (g0 : Gc) (hu : ∀ a i, S.u a i = if h : i < K then a.1 ⟨i, h⟩ else u0)
    (hg : ∀ a i, S.g a i = if h : i < K then a.2 ⟨i, h⟩ else g0)
    (μ : Fin K → Law U) (γ : Fin K → Law Gc) : S.Indep ((Law.pi μ).prod (Law.pi γ)) := by
  intro j
  refine ⟨_, (push_comm (Law.pi μ) (Law.pi γ)).trans
    ((push_mix μ fun i => (i:ℕ) ≤ j).both (push_mix γ fun i => (i:ℕ) < j)), fun x i => ?_, fun x i => ?_⟩
  · simp only [hu]; split_ifs <;> simp_all
  · simp only [hg]; split_ifs <;> simp_all
/-- fresh decoy coins at every stage -/
theorem fresh_decoys [Fintype Om] (ν : Law Om) (K : ℕ) (o : Fin N → Om) (j : ℕ) (hj : j < K) :
    Push (Law.pi fun _ : Fin K => ν.iid N) (ν.iid N)
      (fun x => (fun i => if h : i < K then x ⟨i, h⟩ else o) j) := by
  simpa only [hj, dif_pos] using push_eval (fun _ : Fin K => ν.iid N) ⟨j, hj⟩

variable (S : Script D Ω Z Mu U Gc Vc Om)
theorem tail_sub (a : Om) (d : ℕ → Fin N → Om) (O) : ∀ j n,
    (S.tail a n j ((S.gen a d j).run O)).pts O ⊆ (S.tail a (j+n) 0 S.z0).pts O
  | 0, n => by rw [Nat.zero_add]; exact fun _ => id
  | j+1, n => by
      rw [show j+1+n = j+(n+1) by omega]
      exact fun x hx => tail_sub a d O j (n+1) (Finset.mem_union_right _ (Finset.mem_union_right _ hx))
theorem gen_card {t : ℕ} (ht : ∀ j z mu a O, ((S.cont j z mu a).pts O).card ≤ t)
    (a : Om) (d : ℕ → Fin N → Om) (O) : ∀ j ≤ S.K,
    ((S.gen a d j).pts O \ (S.whole a).pts O).card ≤ j * (N * t)
  | 0, _ => by simp [gen, Loc.ret]
  | j+1, hj => by
      have h1 := S.tail_sub a d O j (S.K - (j+1) + 1)
      rw [show j + (S.K - (j+1) + 1) = S.K by omega] at h1
      have h2 : ((S.decoys j ((S.gen a d j).run O) ((S.part j ((S.gen a d j).run O) (S.u a j)).run O)
          (d j)).pts O).card ≤ N * t := Finset.card_biUnion_le.trans (by
        simpa using Finset.sum_le_card_nsmul Finset.univ _ t fun i _ => ht _ _ _ (d j i) O)
      rw [Nat.add_one_mul]
      refine le_trans (Finset.card_le_card fun x hx => ?_) ((Finset.card_union_le _ _).trans
        (add_le_add (gen_card ht a d O j (by omega)) h2))
      have h3 := @h1 x
      simp only [gen, stage, tail, whole, Loc.bind, Loc.ret, Finset.mem_sdiff, Finset.mem_union,
        Finset.notMem_empty] at hx h3 ⊢
      tauto

/-- the prover of Lemma 11(b) for slot j, built from an oracle-free prover P, as an oracle computation;
its output is the X of replay_equal -/
noncomputable def adv (a : Om) (d : ℕ → Fin N → Om) (j : ℕ)
    (P : Z × Finset D × (D → Option Ω) → Mu × (D → Ω) × Om × (Fin N → Om)) : Loc D Ω Z where
  run O := let c := S.str a d j O; S.out j c.2.1 c.1 (P c).1 (P c).2.1 (P c).2.2.1 (P c).2.2.2 O
  pts O := let c := S.str a d j O
    c.2.1 ∪ (S.cont j c.1 (P c).1 (P c).2.2.1).pts
      (ovr ((S.decoys j c.1 (P c).1 (P c).2.2.2).pts (ovr c.2.1 O (P c).2.1)) (ovr c.2.1 O (P c).2.1) O)
  loc O O' h := by
    have hT : ∀ x ∈ (S.str a d j O).2.1, O x = O' x := fun x hx => h x (Finset.mem_union_left _ hx)
    have l := (S.gen a d j).loc O O' hT
    have e : S.str a d j O' = S.str a d j O := by
      unfold str; rw [l.1, l.2]; congr 2; funext y; split_ifs with hy
      · rw [hT y hy]
      · rfl
    dsimp only at h ⊢
    rw [e]
    generalize S.str a d j O = c at *
    have e1 : ovr c.2.1 O' (P c).2.1 = ovr c.2.1 O (P c).2.1 := by
      funext y; unfold ovr; split_ifs with hy
      · rw [hT y hy]
      · rfl
    unfold out
    rw [e1]
    have l2 := (S.cont j c.1 (P c).1 (P c).2.2.1).loc _ (ovr ((S.decoys j c.1 (P c).1 (P c).2.2.2).pts
        (ovr c.2.1 O (P c).2.1)) (ovr c.2.1 O (P c).2.1) O') fun x hx => by
      have := h x (Finset.mem_union_right _ hx)
      rw [ovr, this]; rfl
    rw [l2.1, l2.2]; exact ⟨rfl, rfl⟩

/-- the prover of Lemma 11(b) queries at most (KN+1)t points -/
theorem adv_card {t : ℕ} (hN : 0 < N) (ht : ∀ j z mu a O, ((S.cont j z mu a).pts O).card ≤ t)
    (hw : ∀ a O, ((S.whole a).pts O).card ≤ t) (a : Om) (d : ℕ → Fin N → Om) {j : ℕ} (hj : j < S.K)
    (P) (O) : ((S.adv a d j P).pts O).card ≤ (S.K * N + 1) * t := by
  have h1 := S.gen_card ht a d O j hj.le
  have h2 := Finset.card_le_card_sdiff_add_card (s := (S.gen a d j).pts O) (t := (S.whole a).pts O)
  have h3 := hw a O
  refine (Finset.card_union_le _ _).trans ((add_le_add (le_refl ((S.gen a d j).pts O).card)
    (ht _ _ _ _ _)).trans ?_)
  have h4 : (j + 1) * (N * t) ≤ S.K * (N * t) := Nat.mul_le_mul_right _ hj
  have h5 : t ≤ N * t := Nat.le_mul_of_pos_left _ hN
  nlinarith
end Script

#print axioms Alg.toLoc_spec
#print axioms Script.indep_pi
#print axioms Script.fresh_decoys
#print axioms Script.adv_card
end IncrementalProofs
