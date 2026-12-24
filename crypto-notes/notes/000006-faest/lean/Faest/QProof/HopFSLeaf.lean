import Faest.QProof.HopFSLog
/-! An accepted, fresh and unambiguous forgery satisfies the predicate `FS`. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx} {st : QSt C} {c : Cache C.P.M} {F : Fn C.P.M}

theorem ProgInv.none_of (h : ProgInv st) {q : Query} (h1 : q.tag ≠ .H21) (h2 : q.tag ≠ .H22)
    (h3 : q.tag ≠ .H23) : st.prog.lookup q = none :=
  lookup_eq_none_iff'.2 fun a hm => by
    obtain ⟨r, _, x | x | x⟩ := h _ hm
    · exact h1 x.1
    · exact h2 x.1
    · exact h3 x.1

theorem fs_leaf (_hC : C.OK) (top) (pk) (hp : ProgInv st) (hc : LogOK F c) {msg σ x}
    (hv : evalIn (st.prog ++ c) (C.verify pk msg σ) = some true)
    (hx : evalIn (st.prog ++ c) (C.chals pk msg σ) = some x)
    (hf : ∀ r ∈ st.recs, r.mu ≠ x.1 ∧ r.ch1 ≠ x.2.1 ∧ r.ch2 ≠ x.2.2)
    (hamb : ¬ C.Amb (st.prog ++ c) pk msg σ) : C.FS top pk F c := by
  have low : ∀ {q a}, st.prog.lookup q = none → (st.prog ++ c).lookup q = some a → (q, a) ∈ c := by
    intro q a h1 h2
    rw [lookup_app, h1] at h2
    exact mem_of_lookup h2
  have hG : Consistent C.enc04 (st.prog ++ c) (C.gOf F) := fun y a h =>
    (hc _ (low (hp.none_of (by cases y <;> simp [enc04]) (by cases y <;> simp [enc04])
      (by cases y <;> simp [enc04])) h)).symm
  have hH : Consistent C.enc5 (st.prog ++ c) (C.h5Of F) := fun y a h =>
    (hc _ (low (hp.none_of (by simp [enc5]) (by simp [enc5]) (by simp [enc5])) h)).symm
  obtain ⟨D, kD, sD, tD⟩ := exists_dedup fsT hc
  refine ⟨D, kD, sD, ?_⟩
  generalize C.gOf F = G at *
  generalize C.h5Of F = H at *
  obtain ⟨mu, iv, uh, rc, ch1, ch2, e0, e4, hg, eu, er, e1, e2, e3⟩ := sf_verify hv
  have hx' : x = (mu, ch1, ch2) := by
    unfold chals at hx
    simp only [bind_eq, pure_eq, evalIn_bind, e0, e4, eu, er, e1, e2, Option.bind_some, evalIn_pure,
      Option.some.injEq] at hx
    exact hx.symm
  subst hx'
  generalize hδ : (σ.ch3.setWidth C.P.nD : C.Chal) = δ at *
  have hiv : C.ivOf G σ.ivpre mu = iv := by
    obtain ⟨a, ha, hv⟩ := sf_hash.1 e4
    rw [ivOf, hG (.inr (σ.ivpre, mu)) a ha, hv]
  have huh : C.uhOf G iv = uh := by
    unfold uhOf; unfold uhash at eu
    split
    · rename_i h; rw [ite_eq_left h] at eu; simpa using eu
    · rename_i h; rw [ite_eq_right h] at eu
      obtain ⟨a, ha, hv⟩ := sf_hash.1 eu
      rw [hG (.inl iv) a ha, hv]
  unfold reconstruct at er
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq] at er
  obtain ⟨com, ec, hl, eh, hrc⟩ := er
  generalize hks : C.openedKeys iv δ σ.nodes.toList = ks at *
  let T := C.openedComs δ σ.coms (C.leaves uh iv ks)
  let z : Z1 C := ⟨mu, com, σ.c, σ.cmult, σ.ivpre⟩
  have hT0 : C.IsTree (st.prog ++ c) com T := ⟨shaped_openedComs uh iv δ σ.coms ks, ec⟩
  have tr : ∀ y v, C.h1v (st.prog ++ c) y = some v → C.h1v D y = some v := by
    intro y v h
    unfold h1v at h ⊢
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [kD.lookup_of_mem (tD _ (low (hp.none_of (by simp) (by simp) (by simp)) ha) (by simp [fsT]))]; rfl
  have hT : C.IsTree D com T := by
    obtain ⟨s, hs, l, i, r⟩ := isTree_iff.1 hT0
    exact isTree_iff.2 ⟨s, hs, l, fun j hj => tr _ _ (i j hj), tr _ _ r⟩
  have hFiv : (C.famOf G z T).iv = iv := hiv
  have hY : (C.famOf G z T).Y δ = C.verifierCols δ σ.c (C.streams iv (C.leaves uh iv ks)) := by
    refine verifierCols_congr δ σ.c (by simp [famOf, (shaped_streams uh iv ks).1]) ?_
    intro i j hi hj hne
    have hi : i < C.P.tau := by simpa [famOf] using hi
    simp only [famOf, ent, T, z]
    rw [hiv, huh, streams_leaves, openedComs_leaves, range_map_getD _ _ hi, range_map_getD _ _ hj,
      range_map_getD _ _ hi, range_map_getD _ _ hj, range_map_getD _ _ hi, range_map_getD _ _ hj,
      ite_eq_right hne, leafAt, sf_seed]
    intro r' hr'
    apply Classical.byContradiction; intro hn
    refine hamb ⟨mu, iv, uh, e0, e4, eu, i, j, hi, hj, hδ ▸ hne, r', ?_⟩
    rw [hδ, hks]; exact ⟨hr', hn⟩
  have hresp : (C.famOf G z T).resp H δ = rc := by
    rw [← hrc, sf_h5 hH iv eh, Fam.resp, hY, hFiv]; rfl
  have hcom : rc.com = com := by rw [← hrc]
  rw [hcom] at e1
  obtain ⟨a1, l1, v1⟩ := sf_hash.1 e1
  obtain ⟨a2, l2, v2⟩ := sf_hash.1 e2
  obtain ⟨a3, l3, v3⟩ := sf_hash.1 e3
  let y : Msg2 C := ⟨ch1, σ.ut, C.dTilde ch1 rc (C.delta δ) σ.ut, σ.d⟩
  let x : Msg3 C := ⟨ch2, C.owfVerify pk σ.d rc.Q rc.qbar ch2 (C.delta δ) σ.a, σ.a, σ.ctr⟩
  have m1 := tD _ (low (lookup_eq_none_iff'.2 fun a hm => by
    obtain ⟨r, hr, ⟨_, _, _, _, _, e⟩ | e | e⟩ := hp _ hm
    · exact (hf r hr).1 (z1_inj e).1.symm
    · cases e.1
    · cases e.1) l1) (by simp [fsT])
  have m2 := tD _ (low (lookup_eq_none_iff'.2 fun a hm => by
    obtain ⟨r, hr, e | ⟨_, _, _, _, e⟩ | e⟩ := hp _ hm
    · cases e.1
    · exact (hf r hr).2.1 (z2_inj e).1.symm
    · cases e.1) l2) (by simp [fsT])
  have m3 := tD _ (low (lookup_eq_none_iff'.2 fun a hm => by
    obtain ⟨r, hr, e | e | ⟨_, _, _, e⟩⟩ := hp _ hm
    · cases e.1
    · cases e.1
    · unfold z3 at e; simp only [List.append_assoc] at e
      exact (hf r hr).2.2 (toBits_append_inj e).1.symm) l3) (by simp [fsT])
  have L1 : C.Link1 D ch1 z T := ⟨⟨a1, m1, v1⟩, hT⟩
  have L2 : C.Link2 D ch2 y := ⟨a2, m2, v2⟩
  by_cases g1 : C.Good1 ((C.famOf G z T).resp H) ch1
  case neg => exact Or.inr (Or.inl ⟨ch1, z, T, L1, g1⟩)
  by_cases g2 : C.Good2 top pk ((C.famOf G z T).resp H) y ch2
  case neg => exact Or.inr (Or.inr (Or.inl ⟨ch2, y, z, T, L2, L1, g2⟩))
  refine Or.inr (Or.inr (Or.inr ⟨x, a3, y, z, T, m3, L2, L1, g1, g2, by rw [v3]; exact hg, ?_⟩))
  rw [v3, hδ]
  exact ⟨by unfold InA; rw [hresp], by rw [hresp]⟩

end Ctx
end Faest
