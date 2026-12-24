import IncrementalProofs.SpliceOracle
/-! replay_indep and replay_equal for a fixed z_0. Slots are 0..K-1. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Law

/-- the script; Om holds all inputs u_j and coins g_j -/
structure Script (D Ω Z Mu U Gc Vc Om : Type) where
  K : ℕ
  z0 : Z
  part : ℕ → Z → U → Loc D Ω Mu
  glue : ℕ → Z → Mu → Gc → Loc D Ω Z
  ver : Z → Vc → Loc D Ω Prop
  u : Om → ℕ → U
  g : Om → ℕ → Gc

namespace Script
variable {D Ω Z Mu U Gc Vc Om : Type} (S : Script D Ω Z Mu U Gc Vc Om) {N : ℕ}
noncomputable def tail (a : Om) : ℕ → ℕ → Z → Loc D Ω Z
  | 0, _, z => .ret z
  | n+1, j, z => (S.part j z (S.u a j)).bind fun mu => (S.glue j z mu (S.g a j)).bind (tail a n (j+1))
noncomputable def whole (a : Om) : Loc D Ω Z := S.tail a S.K 0 S.z0
noncomputable def cont (j : ℕ) (z : Z) (mu : Mu) (a : Om) : Loc D Ω Z :=
  (S.glue j z mu (S.g a j)).bind (S.tail a (S.K - (j+1)) (j+1))
noncomputable def decoys (j : ℕ) (z : Z) (mu : Mu) (dj : Fin N → Om) : Loc D Ω Unit :=
  .all fun i => S.cont j z mu (dj i)
noncomputable def stage (j : ℕ) (z : Z) (uj : U) (dj : Fin N → Om) : Loc D Ω Mu :=
  (S.part j z uj).bind fun mu => (S.decoys j z mu dj).bind fun _ => .ret mu
/-- the setup for slot j: parts, decoys, glue for i < j; run = z_(j-1), pts = dom tab -/
noncomputable def gen (a : Om) (d : ℕ → Fin N → Om) : ℕ → Loc D Ω Z
  | 0 => .ret S.z0
  | j+1 => (gen a d j).bind fun z => (S.stage j z (S.u a j) (d j)).bind fun mu => S.glue j z mu (S.g a j)
/-- the oracle-free verifier up to (X,pi); W is tab > G, T = dom tab, f is the function Z of Lemma 11:
decoys under tab > f, then the continuation under tab > (f on the decoys' points) > G -/
noncomputable def out (j : ℕ) (T : Finset D) (z : Z) (mu : Mu) (f : D → Ω) (a0 : Om)
    (dj : Fin N → Om) (W : D → Ω) : Z :=
  (S.cont j z mu a0).run (ovr ((S.decoys j z mu dj).pts (ovr T W f)) (ovr T W f) W)
/-- the oracle-free scheme for slot j with the honest prover: O sampled by the setup, f, fresh G -/
def accepts (j : ℕ) (a a0 : Om) (d : ℕ → Fin N → Om) (vc : Vc) (O f G : D → Ω) : Prop :=
  let T := (S.gen a d j).pts O
  let z := (S.gen a d j).run O
  let mu := (S.part j z (S.u a j)).run (ovr T O f)
  (S.ver (S.out j T z mu f a0 (d j) (ovr T O G)) vc).run (ovr T O G)

theorem tail_gen (a : Om) (d : ℕ → Fin N → Om) (O) : ∀ j n,
    (S.tail a n j ((S.gen a d j).run O)).run O = (S.tail a (j+n) 0 S.z0).run O
  | 0, n => by rw [Nat.zero_add]; rfl
  | j+1, n => by rw [show j+1+n = j+(n+1) by omega, ← tail_gen a d O j (n+1)]; rfl
theorem gen_congr {a b : Om} (d : ℕ → Fin N → Om) : ∀ j, (∀ i < j, S.u a i = S.u b i ∧ S.g a i = S.g b i) →
    S.gen a d j = S.gen b d j
  | 0, _ => rfl
  | j+1, h => by
      rw [gen, gen, gen_congr d j fun i hi => h i (by omega), (h j (by omega)).1, (h j (by omega)).2]
theorem tail_congr {a b : Om} : ∀ n j, (∀ i, j ≤ i → S.u a i = S.u b i ∧ S.g a i = S.g b i) →
    S.tail a n j = S.tail b n j
  | 0, _, _ => by funext z; rfl
  | n+1, j, h => by
      funext z
      rw [tail, tail, tail_congr n (j+1) fun i hi => h i (by omega), (h j le_rfl).1, (h j le_rfl).2]
theorem gen_run (a : Om) (d d' : ℕ → Fin N → Om) (O) : ∀ j, (S.gen a d j).run O = (S.gen a d' j).run O
  | 0 => rfl
  | j+1 => by simp only [gen, stage, Loc.bind, Loc.ret, gen_run a d d' O j]

/-- the points first asked at stage j -/
def birth (b : Om) (d : ℕ → Fin N → Om) (O : D → Ω) (j : ℕ) : Set D :=
  ↑((S.stage j ((S.gen b d j).run O) (S.u b j) (d j)).pts O \ (S.gen b d j).pts O)
theorem birth_disj (b : Om) (d : ℕ → Fin N → Om) (O) (i j x) :
    x ∈ S.birth b d O i → x ∈ S.birth b d O j → i = j :=
  first_time_unique (fun j => ↑((S.gen b d j).pts O)) _
    (monotone_nat_of_le_succ fun _ _ hx => Finset.mem_union_left _ hx)
    (fun _ _ hx => ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.1 hx).1),
      (Finset.mem_sdiff.1 hx).2⟩) i j x
def miss (j : ℕ) (z : Z) (uj : U) (a0 : Om) (dj : Fin N → Om) (O : D → Ω) : Prop :=
  ∃ x ∈ (S.part j z uj).pts O, x ∈ (S.cont j z ((S.part j z uj).run O) a0).pts O ∧
    ∀ i, x ∉ (S.cont j z ((S.part j z uj).run O) (dj i)).pts O
noncomputable def gs (a : Om) (d : ℕ → Fin N → Om) (j : ℕ) : Loc D Ω Mu :=
  (S.gen a d j).bind fun z => S.stage j z (S.u a j) (d j)

/-- the coupling: b = inputs of a up to u_j, of a0 after -/
theorem couple {j : ℕ} (hj : j < S.K) {a a0 b : Om} (d : ℕ → Fin N → Om) (vc : Vc) (O f G Os : D → Ω)
    (hu : ∀ i, S.u b i = if i ≤ j then S.u a i else S.u a0 i)
    (hg : ∀ i, S.g b i = if i < j then S.g a i else S.g a0 i)
    (hO : Os = ovr ((S.gs a d j).pts (ovr ((S.gen a d j).pts O) O f)) (ovr ((S.gen a d j).pts O) O f) G)
    (h1 : (S.ver ((S.whole b).run Os) vc).run Os)
    (h2 : ¬ ∃ x ∈ (S.ver ((S.whole b).run Os) vc).pts Os, x ∈ S.birth b d Os j)
    (h3 : ¬ S.miss j ((S.gen a d j).run Os) (S.u a j) a0 (d j) Os) :
    S.accepts j a a0 d vc O f G := by
  have eg : S.gen b d j = S.gen a d j := S.gen_congr d j fun i hi => by simp [hu, hg, hi, hi.le]
  have eu : S.u b j = S.u a j := by simp [hu]
  have ec : ∀ z mu, S.cont j z mu b = S.cont j z mu a0 := fun z mu => by
    rw [cont, cont, S.tail_congr (a := b) (b := a0) _ _ fun i hi => by
      simp [hu, hg, show ¬ i ≤ j by omega, show ¬ i < j by omega]]
    simp [hg]
  have ew : (S.whole b).run Os = (S.cont j ((S.gen a d j).run Os)
      ((S.part j ((S.gen a d j).run Os) (S.u a j)).run Os) a0).run Os := by
    have := S.tail_gen b d Os j (S.K - (j+1) + 1)
    rw [show j + (S.K - (j+1) + 1) = S.K by omega] at this
    rw [whole, ← this, ← ec, ← eg, ← eu]; rfl
  unfold birth at h2
  rw [eg, eu] at h2
  rw [ew] at h1 h2
  unfold accepts out
  dsimp only
  obtain ⟨g1, g2⟩ := (S.gen a d j).ovr_eq O f
  have eW : ovr ((S.gen a d j).pts O) (ovr ((S.gen a d j).pts O) O G) f
      = ovr ((S.gen a d j).pts O) O f := by
    funext x; unfold ovr; split_ifs <;> rfl
  rw [eW]
  have hin : ∀ x ∈ (S.gen a d j).pts O, ovr ((S.gen a d j).pts O) O f x = O x := fun x => ovr_in
  generalize ovr ((S.gen a d j).pts O) O f = O1 at *
  simp only [gs, stage, Loc.bind, Loc.ret, g1, g2, Finset.union_empty] at hO
  have l1 := (S.gen a d j).loc O1 Os fun x hx => by
    rw [hO, ovr_in (Finset.mem_union_left _ (g2 ▸ hx))]
  rw [g1, g2] at l1
  rw [l1.1] at h1 h2 h3; rw [l1.2] at h2
  generalize (S.gen a d j).run O = z at *
  generalize (S.gen a d j).pts O = T at *
  have l2 := (S.part j z (S.u a j)).loc O1 Os fun x hx => by rw [hO, ovr_in (by simp [hx])]
  have l3 := (S.decoys j z ((S.part j z (S.u a j)).run O1) (d j)).loc O1 Os fun x hx => by
    rw [hO, ovr_in (by simp [hx])]
  unfold miss at h3
  simp only [stage, Loc.bind, Loc.ret, Finset.union_empty] at h2
  rw [l2.1] at h1 h2 h3; rw [l2.2] at h2 h3; rw [l3.2] at h2
  generalize (S.part j z (S.u a j)).run O1 = mu at *
  generalize (S.part j z (S.u a j)).pts O1 = Sj at *
  have hD : ∀ x ∈ Sj, x ∈ (S.cont j z mu a0).pts Os → x ∈ (S.decoys j z mu (d j)).pts O1 := by
    intro x hx hc
    rw [← l3.2]
    by_contra hn
    exact h3 ⟨x, hx, hc, fun i hi => hn (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hi⟩)⟩
  generalize (S.decoys j z mu (d j)).pts O1 = Dj at *
  have l4 := (S.cont j z mu a0).loc Os (ovr Dj O1 (ovr T O G)) fun x hx => by
    have := hD x
    rw [hO]; unfold ovr
    by_cases x1 : x ∈ Dj <;> by_cases x2 : x ∈ T <;> by_cases x3 : x ∈ Sj <;> simp_all
  rw [l4.1]
  refine ((S.ver _ vc).loc Os (ovr T O G) fun x hx => ?_).1 ▸ h1
  have : ¬ x ∈ (Sj ∪ Dj) \ T := fun e => h2 ⟨x, hx, Finset.mem_coe.2 e⟩
  rw [hO]; unfold ovr
  by_cases x2 : x ∈ T
  · simp [x2, hin x x2]
  · simp only [Finset.mem_sdiff, x2, not_false_eq_true, and_true] at this
    rw [if_neg x2, if_neg]
    exact fun e => (Finset.mem_union.1 e).elim x2 this

variable [Fintype D] [Fintype Ω] [Nonempty Ω] [Fintype Om] [Fintype Vc]

/-- inputs and coins of different slots are independent (see indep_pi) -/
def Indep (ν : Law Om) : Prop := ∀ j, ∃ mix : Om × Om → Om, Push (ν.prod ν) ν mix ∧
  (∀ x i, S.u (mix x) i = if i ≤ j then S.u x.1 i else S.u x.2 i) ∧
  (∀ x i, S.g (mix x) i = if i < j then S.g x.1 i else S.g x.2 i)

theorem miss_le (ν : Law Om) {m : ℕ} (hN : 0 < N) (j z u O) (hm : ((S.part j z u).pts O).card ≤ m) :
    (ν.prod (ν.iid N)).pr (fun y => S.miss j z u y.1 y.2 O) ≤ m / (Real.exp 1 * N) :=
  decoy_miss ν (fun o => {x | x ∈ (S.cont j z ((S.part j z u).run O) o).pts O}) _ hm hN

attribute [local irreducible] Law.pr Law.prod Law.unif Law.iid accepts miss birth whole in
/-- δ, dc: decoy coins, iid within each stage (fresh per stage, or one set) -/
theorem replay_indep [NeZero S.K] {Dec H : Type} [Fintype Dec] [Fintype H] (ν : Law Om) (β : Law Vc)
    (δ : Law Dec) (dc : Dec → ℕ → Fin N → Om) (μ : Law H) (h : H → D → Ω) {m t v : ℕ} {gam : ℝ}
    (hN : 0 < N) (hI : S.Indep ν) (hδ : ∀ j < S.K, Push δ (ν.iid N) (fun x => dc x j))
    (hw : TW μ h (m + N * t))
    (hm : ∀ j z u O, ((S.part j z u).pts O).card ≤ m)
    (ht : ∀ j z mu a O, ((S.cont j z mu a).pts O).card ≤ t)
    (hv : ∀ z c O, ((S.ver z c).pts O).card ≤ v)
    (hgam : ((ν.prod β).prod (RO D Ω)).pr
      (fun x => ¬ (S.ver ((S.whole x.1.1).run x.2) x.1.2).run x.2) ≤ gam) :
    1 - (gam + v / S.K + m / (Real.exp 1 * N)) ≤
    ((unif (Fin S.K)).prod (((ν.prod ν).prod (δ.prod β)).prod (((RO D Ω).prod μ).prod (RO D Ω)))).pr
      (fun x => S.accepts x.1 x.2.1.1.1 x.2.1.1.2 (dc x.2.1.2.1) x.2.1.2.2
        x.2.2.1.1 (h x.2.2.1.2) x.2.2.2) := by
  have hit := ((ν.prod (δ.prod β)).prod (RO D Ω)).unif_hit_le (K := S.K)
    (fun x => (S.ver ((S.whole x.1.1).run x.2) x.1.2.2).pts x.2)
    (fun x j => S.birth x.1.1 (dc x.1.2.1) x.2 j) v (fun _ => hv _ _ _)
    (fun _ i j x hi hj => Fin.ext (S.birth_disj _ _ _ _ _ x hi hj))
  rw [sub_le_comm, ← pr_not]
  rw [pr_prod] at hit ⊢
  have one := (unif (Fin S.K)).one
  refine le_trans (Finset.sum_le_sum (g := fun j => (unif (Fin S.K)).w j * (gam + m / (Real.exp 1 * N))
    + (unif (Fin S.K)).w j * ((ν.prod (δ.prod β)).prod (RO D Ω)).pr fun x =>
      ∃ y ∈ (S.ver ((S.whole x.1.1).run x.2) x.1.2.2).pts x.2, y ∈ S.birth x.1.1 (dc x.1.2.1) x.2 j)
    fun j _ => ?_) (by rw [Finset.sum_add_distrib, ← Finset.sum_mul, one]; linarith)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ((unif _).nn j)
  obtain ⟨mix, hmix, hu, hg⟩ := hI j
  obtain ⟨st, hst⟩ : ∃ st : (Om × Om) × Dec × Vc → ((D → Ω) × H) × (D → Ω) → D → Ω, ∀ r z, st r z =
    ovr ((S.gs r.1.1 (dc r.2.1) j).pts (ovr ((S.gen r.1.1 (dc r.2.1) j).pts z.1.1) z.1.1 (h z.1.2)))
      (ovr ((S.gen r.1.1 (dc r.2.1) j).pts z.1.1) z.1.1 (h z.1.2)) z.2 := ⟨_, fun _ _ => rfl⟩
  have pO := Push.right ((ν.prod ν).prod (δ.prod β)) (ν := ((RO D Ω).prod μ).prod (RO D Ω))
    (κ := RO D Ω) (φ := st) fun r => by
      rw [funext (hst r)]
      refine splice2 hw (S.gen r.1.1 (dc r.2.1) j) (S.gs r.1.1 (dc r.2.1) j) fun O => ?_
      simp only [gs, stage, Loc.bind, Loc.ret, Finset.union_empty, Finset.union_sdiff_left]
      refine (Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_union_le _ _).trans
        (add_le_add (hm _ _ _ _) (Finset.card_biUnion_le.trans ?_)))
      simpa using Finset.sum_le_card_nsmul Finset.univ _ t fun i _ => ht _ _ _ (dc r.2.1 j i) O
  replace hgam := (pO.trans (Push.left (RO D Ω) (hmix.both (Push.snd δ β))) _).trans_le hgam
  refine le_trans ?_ (add_le_add_right
    (pO.trans (Push.left (RO D Ω) (Push.left (δ.prod β) hmix)) _).le _)
  have d0 : ℕ → Fin N → Om := by
    refine fun _ _ => Classical.choice (not_isEmpty_iff.1 fun e => ?_)
    simpa using ν.one
  have hmiss : ((ν.prod (ν.prod (ν.iid N))).prod (RO D Ω)).pr (fun x =>
      S.miss j ((S.gen x.1.1 d0 j).run x.2) (S.u x.1.1 j) x.1.2.1 x.1.2.2 x.2)
      ≤ m / (Real.exp 1 * N) :=
    pr_prod_le' _ _ _ fun O => pr_prod_le _ _ _ fun a =>
      S.miss_le ν hN j ((S.gen a d0 j).run O) (S.u a j) O (hm _ _ _ _)
  replace hmiss := (pO.trans (Push.left (RO D Ω) (((Push.refl (ν.prod ν)).both
    ((Push.fst δ β).trans (hδ j j.2))).trans (Push.assoc ν ν (ν.iid N)))) _).trans_le hmiss
  refine le_trans (pr_mono _ fun x hx => ?_) ((pr_or _ _ _).trans
    (add_le_add_left ((pr_or _ _ _).trans (add_le_add hgam hmiss)) _))
  by_contra hn
  simp only [not_or, not_not] at hn
  exact hx (S.couple j.2 _ _ _ _ _ _ (hu x.1.1) (hg x.1.1) (hst _ _) hn.1.1 hn.2
    (by rw [S.gen_run _ _ d0]; exact hn.1.2))

/-- the oracle part of c: z_(j-1), dom tab, tab -/
noncomputable def str (a : Om) (d : ℕ → Fin N → Om) (j : ℕ) (O : D → Ω) : Z × Finset D × (D → Option Ω) :=
  ((S.gen a d j).run O, (S.gen a d j).pts O, fun x => if x ∈ (S.gen a d j).pts O then some (O x) else none)

/-- any oracle-free prover P (it also picks f, om_0, the decoy coins); samples and coins fixed.
Every event of (c, P(c), (X,pi), verdict) has the same probability in the oracle-free scheme
and when the prover of Lemma 11(b) and V run on O. -/
theorem replay_equal (a : Om) (d : ℕ → Fin N → Om) (j : ℕ) (vc : Vc)
    (P : Z × Finset D × (D → Option Ω) → Mu × (D → Ω) × Om × (Fin N → Om))
    (E : Z × Finset D × (D → Option Ω) → Z → Prop → Prop) :
    let X := fun c W => S.out j c.2.1 c.1 (P c).1 (P c).2.1 (P c).2.2.1 (P c).2.2.2 W
    ((RO D Ω).prod (RO D Ω)).pr (fun x =>
        let c := S.str a d j x.1; let W := ovr c.2.1 x.1 x.2
        E c (X c W) ((S.ver (X c W) vc).run W))
      = (RO D Ω).pr (fun O => let c := S.str a d j O; E c (X c O) ((S.ver (X c O) vc).run O)) := by
  intro X
  rw [← splice (S.gen a d j)]
  refine pr_congr _ fun x => ?_
  have : S.str a d j (ovr ((S.gen a d j).pts x.1) x.1 x.2) = S.str a d j x.1 := by
    unfold str
    rw [((S.gen a d j).ovr_eq x.1 x.2).1, ((S.gen a d j).ovr_eq x.1 x.2).2]
    congr 2; funext y; split_ifs with hy
    · rw [ovr_in hy]
    · rfl
  simp only [this]; rfl
end Script

#print axioms Script.replay_indep
#print axioms Script.replay_equal
end IncrementalProofs
