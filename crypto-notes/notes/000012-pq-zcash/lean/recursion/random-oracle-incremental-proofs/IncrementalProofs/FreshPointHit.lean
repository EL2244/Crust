import IncrementalProofs.OracleRemovalModel
/-! decoy_miss' for every fixed oracle O and column a*.
Given O, a run is a function of its messages and coins: pts = all points asked, vp = V's points. -/
open Classical
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048
namespace IncrementalProofs
open Law
section
variable {ι A : Type} [DecidableEq ι] [Fintype ι] [Fintype A]
theorem push_split (μ : ι → Law A) (j : ι) : Push ((Law.pi μ).prod (μ j)) ((Law.pi μ).prod (μ j))
    (fun z => (Function.update z.1 j z.2, z.1 j)) := by
  let e : (ι → A) × A ≃ (ι → A) × A := Function.Involutive.toPerm
    (fun z => (Function.update z.1 j z.2, z.1 j)) (by intro z; simp)
  refine Push.equiv e fun z => ?_
  show (∏ i, (μ i).w (Function.update z.1 j z.2 i)) * (μ j).w (z.1 j)
    = (∏ i, (μ i).w (z.1 i)) * (μ j).w z.2
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    Function.update_self, Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
  ring
theorem push_update (μ : ι → Law A) (j : ι) : Push ((Law.pi μ).prod (μ j)) (Law.pi μ)
    (fun z => Function.update z.1 j z.2) := (push_split μ j).trans (Push.fst _ _)
theorem iid_eq (μ : Law A) (N : ℕ) : μ.iid N = Law.pi fun _ => μ := rfl
variable {B C E F G : Type} [Fintype B] [Fintype C] [Fintype E] [Fintype F] [Fintype G]
theorem re1 (a : Law A) (b : Law B) (c : Law C) (e : Law E) :
    Push (a.prod (b.prod (c.prod e))) (((a.prod c).prod e).prod b)
      (fun z => (((z.1, z.2.2.1), z.2.2.2), z.2.1)) :=
  Push.equiv ⟨_, fun z => (z.1.1.1, z.2, z.1.1.2, z.1.2), fun _ => rfl, fun _ => rfl⟩
    fun _ => by simp only [Law.prod, Equiv.coe_fn_mk]; ring
theorem re2 (a : Law A) (b : Law B) (c : Law C) (e : Law E) :
    Push ((a.prod b).prod (c.prod e)) ((a.prod c).prod (b.prod e))
      (fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))) :=
  Push.equiv (Equiv.prodProdProdComm A B C E) fun _ => mul_mul_mul_comm _ _ _ _
end

variable {Mu Gc P : Type} [Fintype Gc] {K M : ℕ} [NeZero K]
/-- (mu_(≤i), nu_(>i)) -/
def upTo (i : Fin K) (mu nu : Fin K → Mu) : Fin K → Mu := fun k => if k ≤ i then mu k else nu k

theorem push_upTo [Fintype Mu] (ν : Fin K → Law Mu) (j : Fin K) :
    Push ((Law.pi ν).prod (Law.pi ν)) (Law.pi ν) (fun z => upTo j z.1 z.2) := by
  convert push_mix ν (· ≤ j) using 3; unfold upTo; congr

/-- designs: seeds Y, slot k reads Y on I k only -/
structure Des (S Sig Co Mu Gc P : Type) (K : ℕ) where
  I : Fin K → Finset S
  mk' : Fin K → (S → Sig) → Co → Mu
  loc : ∀ k Y Y' c, (∀ x ∈ I k, Y x = Y' x) → mk' k Y c = mk' k Y' c
  pts : (Fin K → Mu) → Gc → Finset P
  vp : (Fin K → Mu) → Gc → Finset P
namespace Des
variable {S Sig Co : Type} [Fintype S] [Fintype Sig] [Fintype Co] (T : Des S Sig Co Mu Gc P K)
/-- messages of a run of the slot-k message (Y,c) with rest, message coins, glue coins r -/
noncomputable def msgs (k : Fin K) (m : (S → Sig) × Co) (r : ((S → Sig) × (Fin K → Co)) × Gc) :
    Fin K → Mu := fun i => if i = k then T.mk' k m.1 m.2 else T.mk' i (ovr (T.I k) m.1 r.1.1) (r.1.2 i)
/-- points of M runs -/
noncomputable def U (k : Fin K) (m : (S → Sig) × Co) (ρ : Fin M → ((S → Sig) × (Fin K → Co)) × Gc) :
    Finset P := Finset.univ.biUnion fun a => T.pts (T.msgs k m (ρ a)) (ρ a).2
/-- points of a session at slot k on xi = Y|(I_j ∩ I_k) -/
noncomputable def Sess (j k : Fin K) (Y : S → Sig)
    (se : ((S → Sig) × Co) × (Fin M → ((S → Sig) × (Fin K → Co)) × Gc)) : Finset P :=
  T.U k (ovr (T.I j) Y se.1.1, se.1.2) se.2
theorem ovr_ovr (s : Finset S) (Y Y' Y'' : S → Sig) : ovr s (ovr s Y Y') Y'' = ovr s Y Y'' := by
  funext x; unfold ovr; split_ifs <;> rfl
theorem msgs_ovr (k Y Y' c r) : T.msgs k (ovr (T.I k) Y Y', c) r = T.msgs k (Y, c) r := by
  unfold msgs; simp only [ovr_ovr, T.loc k (ovr (T.I k) Y Y') Y c fun _ => ovr_in]
theorem push_ovr (σ : S → Law Sig) (s : Finset S) :
    Push ((Law.pi σ).prod (Law.pi σ)) (Law.pi σ) (fun z => ovr s z.1 z.2) := by
  convert push_mix σ (· ∈ s) using 3; unfold ovr; congr
/-- a fresh rest off s and a fresh coin at k -/
theorem push_real (σ : S → Law Sig) (κ : Law Co) (s : Finset S) (k : Fin K) :
    Push (((Law.pi σ).prod (Law.pi fun _ : Fin K => κ)).prod ((Law.pi σ).prod κ))
      ((Law.pi σ).prod (Law.pi fun _ : Fin K => κ))
      (fun z => (ovr s z.1.1 z.2.1, Function.update z.1.2 k z.2.2)) :=
  (re2 _ _ _ _).trans ((push_ovr σ s).both (push_update (fun _ => κ) k))

attribute [local irreducible] Law.pr Law.prod Law.unif Law.pi U in
/-- x = (j, (Y,c) of mu, columns, sessions); only the frame entries picked by x are drawn
(the other xi only add public runs). -/
theorem decoy_miss' (σ : S → Law Sig) (κ : Law Co) (γ : Law Gc) {v t N0 : ℕ} {e : ℝ} (he : 0 < e)
    (hv : ∀ m g, (T.vp m g).card ≤ v) (ht : ∀ m g, (T.pts m g).card ≤ t)
    (hN : K * (M * t : ℕ) / e ≤ N0) (hN0 : 0 < N0) (as : Fin M) :
    let lm := (Law.pi σ).prod κ
    let lr := ((Law.pi σ).prod (Law.pi fun _ : Fin K => κ)).prod γ
    let lc := Law.pi fun _ : Fin M => lr
    ((unif (Fin K)).prod ((lm.prod lc).prod (Law.pi fun _ : Fin K => (lm.prod lc).iid N0))).pr (fun x =>
      ∃ y ∈ T.vp (T.msgs x.1 x.2.1.1 (x.2.1.2 as)) (x.2.1.2 as).2,
        (∃ a < as, y ∈ T.pts (T.msgs x.1 x.2.1.1 (x.2.1.2 a)) (x.2.1.2 a).2) ∧
        ∀ k ≠ x.1, ∀ n, y ∉ T.Sess x.1 k x.2.1.1.1 (x.2.2 k n)) ≤ v / K + e := by
  intro lm lr lc
  let l0 := (Law.pi σ).prod (Law.pi fun _ : Fin K => κ)
  let lρ := Law.pi fun _ : Fin K => lc
  let ls := Law.pi fun _ : Fin K => (lm.prod lc).iid N0
  have hU : ∀ k m (ρ : Fin M → _), (T.U k m ρ).card ≤ M * t := fun k m ρ => by
    unfold U
    exact Finset.card_biUnion_le.trans (by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ t fun a _ => ht (T.msgs k m (ρ a)) (ρ a).2)
  have uo : ∀ k Y Y' c (ρ : Fin M → _), T.U k (ovr (T.I k) Y Y', c) ρ = T.U k (Y, c) ρ := by
    intro k Y Y' c ρ; unfold U; simp only [msgs_ovr]
  have core := decoy_count_core (K := K) (((l0.prod lρ).prod γ).prod ls)
    (fun w => T.vp (fun i => T.mk' i w.1.1.1.1 (w.1.1.1.2 i)) w.1.2) v (fun _ => hv _ _)
    (fun w i => {y | y ∈ T.U i (w.1.1.1.1, w.1.1.1.2 i) (w.1.1.2 i)})
    (fun w j => {y | ∃ k ≠ j, ∃ n, y ∈ T.Sess j k w.1.1.1.1 (w.2 k n)}) (M * t) N0 e he hN hN0
    fun j k hk => by
      have q1 := Push.left ls (Push.left γ ((re2 l0 lρ lm lc).trans
        ((push_real σ κ (T.I j) k).both (push_update (fun _ => lc) k))))
      have q2 := ((Push.fst ((l0.prod lρ).prod (lm.prod lc)) γ).both
        (push_eval (fun _ : Fin K => (lm.prod lc).iid N0) k)).trans (Push.assoc _ _ _)
      have b := pr_prod_le (l0.prod lρ) ((lm.prod lc).prod ((lm.prod lc).iid N0))
        (fun z => ∃ y ∈ T.U j (z.1.1.1, z.1.1.2 j) (z.1.2 j), y ∈ T.Sess j k z.1.1.1 z.2.1 ∧
          ∀ n, y ∉ T.Sess j k z.1.1.1 (z.2.2 n)) fun w =>
        decoy_miss (lm.prod lc) (fun se => {y | y ∈ T.Sess j k w.1.1 se}) _
          (hU j (w.1.1, w.1.2 j) (w.2 j)) hN0
      dsimp only at q1 q2
      refine (q1 _).symm.trans_le (le_trans (pr_mono _ ?_) ((q2 _).trans_le b))
      rintro ⟨⟨⟨⟨⟨Y, c⟩, ρ⟩, ⟨Y', c'⟩, ρ'⟩, g⟩, ss⟩ ⟨y, h1, h2, h3⟩
      clear q1 q2 b
      simp only [Set.mem_setOf_eq, Function.update_of_ne hk.symm, Function.update_self, uo] at h1 h2 h3
      refine ⟨y, h1, h2, fun n hn => h3 ⟨k, hk, n, ?_⟩⟩
      unfold Sess at hn ⊢; rwa [ovr_ovr]
  -- the law of the frame with extra runs
  have p1 := Push.right (unif (Fin K)) fun j => Push.left ls
    ((((Push.left lρ (((Push.assoc lm lc lr).trans (Push.right lm fun _ =>
      push_split (fun _ : Fin M => lr) as)).trans (re1 lm lc l0 γ))).trans (Push.assoc _ lc lρ)).trans
      ((Push.left γ ((Push.swap lm l0).trans (push_real σ κ (T.I j)ᶜ j))).both
        ((Push.swap lc lρ).trans (push_update (fun _ => lc) j)))).trans
      (((Push.swap _ lρ).trans (Push.right lρ fun _ => Push.swap l0 γ)).trans
        ((Push.swap lρ _).trans ((Push.assoc γ l0 lρ).trans (Push.swap γ _)))))
  dsimp only [Prod.swap] at p1
  have p0 := Push.right (unif (Fin K)) fun _ => Push.left ls
    ((Push.fst ((lm.prod lc).prod lr) lρ).trans (Push.fst (lm.prod lc) lr))
  refine (p0 _).symm.trans_le (le_trans (pr_mono _ ?_) ((p1 _).trans_le core))
  rintro ⟨j, ⟨⟨⟨⟨Y, c⟩, col⟩, r⟩, ρ⟩, ss⟩ ⟨y, hy, ⟨a, ha, h1⟩, h2⟩
  clear p0 p1 core
  dsimp only at hy h1 h2 ⊢
  have ec : ∀ Y', ovr (T.I j)ᶜ Y' Y = ovr (T.I j) Y Y' := fun Y' => by
    funext x; unfold ovr; by_cases h : x ∈ T.I j <;> simp [h]
  simp only [ec, Function.update_self, uo, Set.mem_diff, Set.mem_setOf_eq]
  refine ⟨y, ?_, ?_, ?_⟩
  · convert hy using 2
    funext i; unfold msgs; split_ifs with h
    · subst h; rw [Function.update_self]; exact T.loc _ _ _ _ fun _ => ovr_in
    · rw [Function.update_of_ne h]
  · unfold U
    exact Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, by rwa [Function.update_of_ne ha.ne]⟩
  · rintro ⟨k, hk, n, hn⟩
    refine h2 k hk n ?_
    unfold Sess at hn ⊢; rwa [ovr_ovr] at hn
end Des

#print axioms Des.decoy_miss'
end IncrementalProofs
