import Faest.Proof.SufWalk2
/-! Equal `H₂³` inputs force equal signatures up to the node keys. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

theorem suf_hash_inj {c : Cache C.P.M} {t n} (hc : ¬ C.CollT t n c) {x x' v}
    (h : evalIn c (C.hash t x n) = some v) (h' : evalIn c (C.hash t x' n) = some v) : x = x' := by
  obtain ⟨a, ha, e⟩ := evalIn_hash.1 h
  obtain ⟨a', ha', e'⟩ := evalIn_hash.1 h'
  exact Classical.byContradiction fun hx => hc ⟨_, mem_of_lookup ha, _, mem_of_lookup ha', rfl, rfl,
    fun q => hx (congrArg Query.inp q), e.trans e'.symm⟩

theorem suf_hashComs_inj {c : Cache C.P.M} (hc : ¬ C.CollT .H1 (2 * C.P.lam) c)
    {f g : Nat → Nat → C.Com} {v}
    (h : evalIn c (C.hashComs ((List.range C.P.tau).map fun i => (List.range (C.P.N i)).map (f i))) = some v)
    (h' : evalIn c (C.hashComs ((List.range C.P.tau).map fun i => (List.range (C.P.N i)).map (g i))) = some v) :
    ∀ i j, i < C.P.tau → j < C.P.N i → f i j = g i j := by
  unfold hashComs at h h'
  obtain ⟨hs, a1, a2⟩ := evalIn_bind_eq_some.1 h
  obtain ⟨hs', b1, b2⟩ := evalIn_bind_eq_some.1 h'
  rw [evalIn_mapList] at a1 b1
  have l1 : hs.length = C.P.tau := by simpa using (congrArg List.length a1).symm
  have l2 : hs'.length = C.P.tau := by simpa using (congrArg List.length b1).symm
  obtain rfl := bitsL_inj (l1.trans l2.symm) (suf_hash_inj hc a2 b2)
  intro i j hi hj
  have e1 := congrArg (·[i]?) a1
  have e2 := congrArg (·[i]?) b1
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
    List.getElem?_eq_getElem (l1 ▸ hi : i < hs.length), Option.some.injEq] at e1 e2
  have := bitsL_inj (by simp) (suf_hash_inj hc e1 e2)
  simpa [hj] using congrArg (·[j]?) this

theorem suf_evalIn_recon {c : Cache C.P.M} {iv uh δ coms nodes cc cm rc}
    (h : evalIn c (C.reconstruct iv uh δ coms nodes cc cm) = some rc) :
    evalIn c (C.hashComs (C.openedComs δ coms (C.leaves uh iv (C.openedKeys iv δ nodes)))) = some rc.com := by
  unfold reconstruct at h
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq] at h
  obtain ⟨com, h1, _, _, rfl⟩ := h
  exact h1

theorem z3Of_inj (_hP : ParamsOK C.P) {c : Cache C.P.M} (hc : ¬ C.ColS c) {pk msg msg' σ σ' z}
    (h : evalIn c (C.z3Of pk msg σ) = some z) (h' : evalIn c (C.z3Of pk msg' σ') = some z)
    (h3 : σ'.ch3 = σ.ch3) :
    msg' = msg ∧ { σ' with nodes := σ.nodes } = σ ∧
    ∀ mu iv uh, evalIn c (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) = some mu →
      evalIn c (C.hash .H4 (C.zH4 σ.ivpre mu) 128) = some iv → evalIn c (C.uhash iv) = some uh →
      ∀ i j, i < C.P.tau → j < C.P.N i → j ≠ C.idx (σ.ch3.setWidth _) i →
        (C.leafAt uh iv (C.openedKeys iv (σ.ch3.setWidth _) σ.nodes.toList) i j).2 =
          (C.leafAt uh iv (C.openedKeys iv (σ.ch3.setWidth _) σ'.nodes.toList) i j).2 := by
  have c20 := fun x => hc (.inl x)
  have c1 := fun x => hc (.inr (.inl x))
  have c21 := fun x => hc (.inr (.inr (.inl x)))
  have c22 := fun x => hc (.inr (.inr (.inr x)))
  obtain ⟨sc, scm, sut, sd, sa, scoms, snodes, sch3, siv, sctr⟩ := σ
  obtain ⟨tc, tcm, tut, td, ta, tcoms, tnodes, tch3, tiv, tctr⟩ := σ'
  dsimp only at h3 ⊢
  subst h3
  unfold z3Of at h h'
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq] at h h'
  obtain ⟨mu, a0, iv, a4, uh, au, rc, ar, ch1, a1, ch2, a2, rfl⟩ := h
  obtain ⟨mu', b0, iv', b4, uh', bu, rc', br, ch1', b1, ch2', b2, e3⟩ := h'
  obtain ⟨rfl, -, rfl, rfl⟩ := z3_vec_inj e3
  obtain ⟨rfl, rfl, -, rfl⟩ := z2_inj (suf_hash_inj c22 b2 a2)
  obtain ⟨rfl, ecom, rfl, rfl, rfl⟩ := z1_inj (suf_hash_inj c21 b1 a1)
  have em := (z0_inj (suf_hash_inj c20 b0 a0)).2
  rw [a4] at b4; obtain rfl := Option.some.inj b4
  rw [au] at bu; obtain rfl := Option.some.inj bu
  have r1 := suf_evalIn_recon ar
  have r2 := suf_evalIn_recon br
  rw [ecom] at r2
  rw [openedComs_leaves] at r1 r2
  have hall := suf_hashComs_inj c1 r1 r2
  have ecoms : tcoms = scoms := by
    apply Vector.ext; intro i hi
    have := hall i _ hi (idx_lt (tch3.setWidth _) i)
    simpa [Vector.getD, hi] using this.symm
  refine ⟨em, by rw [ecoms], fun mu2 iv2 uh2 e0 e4 eu i j hi hj hne => ?_⟩
  rw [a0] at e0; obtain rfl := Option.some.inj e0
  rw [a4] at e4; obtain rfl := Option.some.inj e4
  rw [au] at eu; obtain rfl := Option.some.inj eu
  simpa only [ite_eq_right hne] using hall i j hi hj

end Ctx
end Faest
