import Faest.QProof.SufFSB
/-! The leaf lemma. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx} {st : QSt C} {c E : Cache C.P.M} {F : Fn C.P.M}

theorem SfInv.none_of (h : SfInv F st c E) {q : Query} (h1 : q.tag ≠ .H21) (h2 : q.tag ≠ .H22)
    (h3 : q.tag ≠ .H23) : st.prog.lookup q = none :=
  lookup_eq_none_iff'.2 fun a hm => by rcases h.tag _ hm with x | x | x; exact h1 x; exact h2 x; exact h3 x

theorem SfInv.up (h : SfInv F st c E) {α} {p : Prog C.O α}
    (hp : AtMost (S := C.O) (fun q => q.tag = .H21 || q.tag = .H22 || q.tag = .H23) p 0) :
    evalIn (st.prog ++ c) p = evalIn c p :=
  evalIn_append_avoid (fun e he => by rcases h.tag e he with x | x | x <;> simp [x]) hp

theorem sf_no_hash {t : Tag} (h1 : t ≠ .H21) (h2 : t ≠ .H22) (h3 : t ≠ .H23) (inp n) :
    AtMost (S := C.O) (fun q => q.tag = .H21 || q.tag = .H22 || q.tag = .H23) (C.hash t inp n) 0 := by
  unfold hash ask; simp [AtMost, Prog.bind, h1, h2, h3]

theorem sf_no_uhash (iv) :
    AtMost (S := C.O) (fun q => q.tag = .H21 || q.tag = .H22 || q.tag = .H23) (C.uhash iv) 0 := by
  unfold uhash; split
  · trivial
  · exact sf_no_hash (by decide) (by decide) (by decide) _ _

theorem sf_no_coms (T) :
    AtMost (S := C.O) (fun q => q.tag = .H21 || q.tag = .H22 || q.tag = .H23) (C.hashComs T) 0 := by
  unfold hashComs
  refine AtMost.bind0 (AtMost.mono (atMost_mapList (n := 0) fun _ _ =>
    sf_no_hash (by decide) (by decide) (by decide) _ _) (by simp)) fun _ =>
    sf_no_hash (by decide) (by decide) (by decide) _ _

theorem sf_leaf (hC : C.OK) (top) (pk) (hI : SfInv F st c E) (hd : C.dupProg st = false) {msg σ mu' iv' uh'}
    (hv : evalIn (st.prog ++ c) (C.verify pk msg σ) = some true)
    (f0 : evalIn (st.prog ++ c) (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) = some mu')
    (f4 : evalIn (st.prog ++ c) (C.hash .H4 (C.zH4 σ.ivpre mu') 128) = some iv')
    (fu : evalIn (st.prog ++ c) (C.uhash iv') = some uh')
    (hnew : ∀ r ∈ st.recs, r.mu = mu' → r.sig ≠ some σ.toBits)
    (hspr : C.sprPick mu' iv' σ st.view = none) (hamb : ¬ C.ambP σ iv' uh') :
    C.FS top pk F (eff E c) := by
  have hc := hI.log
  have low : ∀ {q a}, st.prog.lookup q = none → (st.prog ++ c).lookup q = some a → (q, a) ∈ c := by
    intro q a h1 h2
    rw [lookup_app, h1] at h2
    exact mem_of_lookup h2
  have hG : Consistent C.enc04 (st.prog ++ c) (C.gOf F) := fun y a h =>
    (hc _ (low (hI.none_of (by cases y <;> simp [enc04]) (by cases y <;> simp [enc04])
      (by cases y <;> simp [enc04])) h)).symm
  have hH : Consistent C.enc5 (st.prog ++ c) (C.h5Of F) := fun y a h =>
    (hc _ (low (hI.none_of (by simp [enc5]) (by simp [enc5]) (by simp [enc5])) h)).symm
  have okE : LogOK (ovr (E.lookup ·) F) (eff E c) := fun ⟨q, a⟩ he => by
    rcases sf_mem_eff.1 he with h | ⟨h, h'⟩
    · simp [ovr, h]
    · simp only [ovr, h', Option.getD_none]; exact hc _ h
  obtain ⟨D, kD, sD, tD⟩ := exists_dedup fsT okE
  refine ⟨D, kD, sD, ?_⟩
  have inE : ∀ {q a}, (q.tag = .H23 → st.prog.lookup q = none) → (st.prog ++ c).lookup q = some a →
      fsT q = true → (q, a) ∈ D := by
    intro q a h1 h2 h3
    refine tD _ (sf_mem_eff.2 ?_) h3
    have g := hI.gh q
    cases e : st.prog.lookup q with
    | none => exact .inr ⟨low e h2, by rw [g, e]; simp⟩
    | some b =>
      rw [lookup_app, e] at h2
      obtain rfl : b = a := by simpa using h2
      have : sf12 (C := C) (q, 0) = true := by
        rcases hI.tag _ (mem_of_lookup e) with x | x | x
        · simp [sf12, show q.tag = _ from x]
        · simp [sf12, show q.tag = _ from x]
        · rw [h1 x] at e; cases e
      exact .inl (by rw [g, this, e]; rfl)
  have inP : ∀ {q a}, (q, a) ∈ st.prog → sf12 (C := C) (q, a) = true → fsT q = true → (q, a) ∈ D := by
    intro q a h1 h2 h3
    have kn : KeysNodup (st.prog.filter sf12) := by
      simp only [dupProg, Bool.not_eq_false', decide_eq_true_eq] at hd; exact hd
    have := kn.lookup_of_mem (List.mem_filter.2 ⟨h1, h2⟩)
    rw [sf_lookup_filter _ (fun _ _ _ => rfl), ← hI.gh] at this
    exact tD _ (sf_mem_eff.2 (.inl this)) h3
  by_cases gd : C.Guard D
  case neg => exact .inl gd
  generalize C.gOf F = G at *
  generalize C.h5Of F = H at *
  have ho := sf_openingOk hv
  obtain ⟨mu, iv, uh, rc, ch1, ch2, e0, e4, hg, eu, er, e1, e2, e3⟩ := sf_verify hv
  rw [e0] at f0; obtain rfl := Option.some.inj f0
  rw [e4] at f4; obtain rfl := Option.some.inj f4
  rw [eu] at fu; obtain rfl := Option.some.inj fu
  cases p3 : st.prog.lookup ⟨.H23, C.z3 ch2 (C.owfVerify pk σ.d rc.Q rc.qbar ch2
      (C.delta (σ.ch3.setWidth _)) σ.a :: σ.a.toList) σ.ctr⟩ with
  | some b =>
    exfalso
    obtain ⟨a1, l1, v1⟩ := sf_hash.1 e1
    obtain ⟨a2, l2, v2⟩ := sf_hash.1 e2
    obtain ⟨a3, l3, v3⟩ := sf_hash.1 e3
    rw [lookup_app, p3] at l3
    obtain rfl : b = a3 := by simpa using l3
    have hadm : C.admissible (b.setWidth _) = true := by
      rw [v3, admissible_iff hC.params]
      refine ⟨hg, ?_⟩
      simp only [openingOk, Bool.and_eq_true, decide_eq_true_eq, Vector.length_toList] at ho
      exact ho.1
    obtain ⟨r, hr, σ', hσ, h3, ho', iv2, uh2, com, b1, b2, vt, a0, g4, gu, gc, m1, m2, z3e⟩ :=
      hI.src _ (mem_of_lookup p3) rfl hadm
    replace h3 : σ'.ch3 = σ.ch3 := h3.trans v3
    obtain ⟨x2, -, xa, xc⟩ := z3_vec_inj z3e
    have n2 := congrArg Query.inp (gd.2.2 _ (inE (fun h => by cases h) l2 (by simp [fsT])) _ (inP m2 rfl (by simp [fsT]))
      rfl rfl (v2.trans x2))
    obtain ⟨x1, xu, -, xd⟩ := z2_inj n2
    have n1 := congrArg Query.inp (gd.2.1 _ (inE (fun h => by cases h) l1 (by simp [fsT])) _ (inP m1 rfl (by simp [fsT]))
      rfl rfl (v1.trans x1))
    obtain ⟨y1, y2, y3, y4, y5⟩ := z1_inj n1
    rw [← hI.up (sf_no_hash (by decide) (by decide) (by decide) _ _), ← y5, ← y1, e4] at g4
    obtain rfl := Option.some.inj g4
    rw [← hI.up (sf_no_uhash _), eu] at gu
    obtain rfl := Option.some.inj gu
    rw [← hI.up (sf_no_coms _), ← y2, h3] at gc
    have r1 := suf_evalIn_recon er
    rw [openedComs_leaves] at r1 gc
    have nc : ¬ C.CollT .H1 (2 * C.P.lam) (st.prog ++ c) := by
      rintro ⟨e, he, e', he', t, t', ne, eq⟩
      have k : ∀ e ∈ st.prog ++ c, e.1.tag = .H1 → e ∈ D := fun e he t => by
        have n := hI.none_of (q := e.1) (by simp [t]) (by simp [t]) (by simp [t])
        rcases List.mem_append.1 he with he | he
        · exact absurd he (lookup_eq_none_iff'.1 n e.2)
        · exact inE (fun _ => n) (by rw [lookup_app, n]; exact hc.lookup he) (by simp [fsT, t])
      exact ne (gd.1 _ (k e he t) _ (k e' he' t') t t' eq)
    have hall := suf_hashComs_inj nc r1 gc
    have ecoms : σ'.coms = σ.coms := by
      apply Vector.ext; intro i hi
      have := hall i _ hi (idx_lt (σ.ch3.setWidth _) i)
      simpa [Vector.getD, hi] using this.symm
    have hs : { σ' with nodes := σ.nodes } = σ := by
      cases σ; cases σ'; simp_all
    have hne : σ.nodes.toList ≠ σ'.nodes.toList := fun e => by
      rw [Vector.toList_inj.1 e] at hs
      exact hnew r hr y1.symm (by rw [hσ, ← hs])
    rw [h3] at ho'
    obtain ⟨t, ht, hw⟩ := sf_walk (iv := iv) (uh := uh) hC.params ho ho' (by simp) hne fun i j hi hj hn => by
      have k := hall i j hi hj
      simp only [ite_eq_right hn] at k
      exact Prod.ext (Classical.byContradiction fun x => hamb ⟨i, j, hi, hj, hn, _, k.symm, fun y => x y.symm⟩) k
    unfold sprPick at hspr
    have := List.findSome?_eq_none_iff.1 hspr _ (List.mem_map.2 ⟨r, hr, rfl⟩)
    dsimp only at this
    rw [hσ, Option.bind_some, Signature.read_toBits, ite_eq_left ⟨y1.symm, hs⟩, Option.map_eq_none_iff,
      List.find?_eq_none, openedKeys_take] at this
    exact absurd hw (this t ht)
  | none =>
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
      rw [kD.lookup_of_mem (inE (fun h => by cases h) ha (by simp [fsT]))]; rfl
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
      exact hamb ⟨i, j, hi, hj, hδ ▸ hne, r', by rw [hδ, hks]; exact ⟨hr', hn⟩⟩
    have hresp : (C.famOf G z T).resp H δ = rc := by
      rw [← hrc, sf_h5 hH iv eh, Fam.resp, hY, hFiv]; rfl
    have hcom : rc.com = com := by rw [← hrc]
    rw [hcom] at e1
    obtain ⟨a1, l1, v1⟩ := sf_hash.1 e1
    obtain ⟨a2, l2, v2⟩ := sf_hash.1 e2
    obtain ⟨a3, l3, v3⟩ := sf_hash.1 e3
    let y : Msg2 C := ⟨ch1, σ.ut, C.dTilde ch1 rc (C.delta δ) σ.ut, σ.d⟩
    let x : Msg3 C := ⟨ch2, C.owfVerify pk σ.d rc.Q rc.qbar ch2 (C.delta δ) σ.a, σ.a, σ.ctr⟩
    have m1 := inE (fun h => by cases h) l1 (by simp [fsT])
    have m2 := inE (fun h => by cases h) l2 (by simp [fsT])
    have m3 := inE (fun _ => p3) l3 (by simp [fsT])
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
