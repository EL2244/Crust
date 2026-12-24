import Faest.Proof.SoundTree
import Faest.Proof.VoleT3
import Faest.Proof.TreeLeaves
/-! An accepting, unambiguous transcript without extraction means that some answer was bad. -/
namespace Faest
open Prog

section generic
variable {m : Nat} {bad : Query → BitVec m → Cache m → Prop}

theorem notBad_suffix {c c' : Cache m} (h : ¬ BadIn bad c) (hs : c' <:+ c) : ¬ BadIn bad c' := by
  induction c with
  | nil => rw [List.suffix_nil.1 hs]; exact h
  | cons e c ih =>
    rcases List.suffix_cons_iff.1 hs with rfl | hs
    · exact h
    · exact ih (fun hb => h (Or.inr hb)) hs

theorem notBad_at {c c' : Cache m} {q a} (h : ¬ BadIn bad c) (hs : (q, a) :: c' <:+ c) : ¬ bad q a c' :=
  fun hb => notBad_suffix h hs (Or.inl hb)

theorem exists_suffix_of_mem {α : Type} {e : α} {c : List α} (h : e ∈ c) : ∃ c', e :: c' <:+ c := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨t, List.suffix_append _ _⟩

theorem suffix_order {α : Type} {e e' : α} {c c1 c2 : List α} (h1 : e :: c1 <:+ c) (h2 : e' :: c2 <:+ c)
    (hne : e ≠ e') : e :: c1 <:+ c2 ∨ e' :: c2 <:+ c1 := by
  rcases List.suffix_or_suffix_of_suffix h1 h2 with h | h
  · rcases List.suffix_cons_iff.1 h with h | h
    · exact absurd (List.cons.inj h).1 hne
    · exact Or.inl h
  · rcases List.suffix_cons_iff.1 h with h | h
    · exact absurd (List.cons.inj h).1.symm hne
    · exact Or.inr h

theorem noColl_of_notBad {t n} (hb : ∀ q a c, q.tag = t → HitAns t n a c → bad q a c) {c : Cache m}
    (h : ¬ BadIn bad c) : NoColl t n c := by
  induction c with
  | nil => intro e he; cases he
  | cons x c ih =>
    have h0 : ¬ bad x.1 x.2 c := fun hb => h (Or.inl hb)
    have ih := ih fun hb => h (Or.inr hb)
    intro e he e' he' ht ht' hv
    rcases List.mem_cons.1 he with rfl | g <;> rcases List.mem_cons.1 he' with rfl | g'
    · rfl
    · exact absurd (hb _ _ _ ht ⟨e', g', ht', hv.symm⟩) h0
    · exact absurd (hb _ _ _ ht' ⟨e, g, ht, hv⟩) h0
    · exact ih e g e' g' ht ht' hv

end generic

namespace Ctx
variable {C : Ctx}

theorem sf_hash {c : Cache C.P.M} {t inp n x} :
    evalIn c (C.hash t inp n) = some x ↔ ∃ a, c.lookup ⟨t, inp⟩ = some a ∧ a.setWidth n = x := by
  show (c.lookup ⟨t, inp⟩).bind (fun a => some (a.setWidth n)) = some x ↔ _
  cases c.lookup ⟨t, inp⟩ <;> simp

variable {top : C.Top} {pk : PK C.P} {G : C.F04} {H : C.F5}

theorem guard_of_notBad {c : Cache C.P.M} (h : ¬ BadIn (C.bad top pk G H) c) : C.Guard c :=
  ⟨noColl_of_notBad (fun q a c ht hh => by unfold bad; rw [ht]; exact Or.inl hh) h,
   noColl_of_notBad (fun q a c ht hh => by unfold bad; rw [ht]; exact Or.inl hh) h,
   noColl_of_notBad (fun q a c ht hh => by unfold bad; rw [ht]; exact Or.inl hh) h⟩

/-- A tree that exists at the end already existed when `z` was in the cache. -/
theorem hasTree_back {c c0 : Cache C.P.M} (h : ¬ BadIn (C.bad top pk G H) c) (hs : c0 <:+ c) {z : Z1 C}
    {a1} (hz : ((⟨.H21, z.bits⟩ : Query), a1) ∈ c0) (ht : C.HasTree c z.com) : C.HasTree c0 z.com := by
  induction c with
  | nil => rw [List.suffix_nil.1 hs]; exact ht
  | cons x c ih =>
    rcases List.suffix_cons_iff.1 hs with rfl | hs'
    · exact ht
    · have hc : ¬ BadIn (C.bad top pk G H) c := fun hb => h (Or.inr hb)
      refine ih hc hs' ?_
      obtain ⟨q, a⟩ := x
      by_cases hq : q.tag = .H1
      · apply Classical.byContradiction; intro hn
        refine h (Or.inl ?_)
        unfold bad; rw [hq]
        exact Or.inr ⟨(guard_of_notBad hc).1, z, ⟨a1, hs'.subset hz⟩, hn, ht⟩
      · obtain ⟨T, hT⟩ := ht
        exact ⟨T, hT.of_cons hq⟩

/-- What an accepting evaluation of `verify` reads. -/
theorem sf_verify {c : Cache C.P.M} {msg σ} (h : evalIn c (C.verify pk msg σ) = some true) :
    ∃ mu iv uh rc ch1 ch2, evalIn c (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) = some mu ∧
      evalIn c (C.hash .H4 (C.zH4 σ.ivpre mu) 128) = some iv ∧ C.grindOk σ.ch3 = true ∧
      evalIn c (C.uhash iv) = some uh ∧
      evalIn c (C.reconstruct iv uh (σ.ch3.setWidth _) σ.coms σ.nodes.toList σ.c σ.cmult) = some rc ∧
      evalIn c (C.hash .H21 (C.z1 mu rc.com σ.c σ.cmult σ.ivpre) _) = some ch1 ∧
      evalIn c (C.hash .H22 (C.z2 ch1 σ.ut (C.dTilde ch1 rc (C.delta (σ.ch3.setWidth _)) σ.ut) σ.d) _)
        = some ch2 ∧
      evalIn c (C.hash .H23 (C.z3 ch2
        (C.owfVerify pk σ.d rc.Q rc.qbar ch2 (C.delta (σ.ch3.setWidth _)) σ.a :: σ.a.toList) σ.ctr)
        C.P.lam) = some σ.ch3 := by
  unfold verify at h
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some] at h
  obtain ⟨mu, h1, iv, h2, h⟩ := h
  split at h
  · simp at h
  rename_i hg
  simp only [evalIn_bind_eq_some] at h
  obtain ⟨uh, h3, h⟩ := h
  split at h
  · simp at h
  simp only [evalIn_bind_eq_some, evalIn_pure, Option.some.injEq, beq_iff_eq] at h
  obtain ⟨rc, h4, ch1, h5, ch2, h6, ch3, h7, rfl⟩ := h
  exact ⟨mu, iv, uh, rc, ch1, ch2, h1, h2, by simpa using hg, h3, h4, h5, h6, h7⟩

theorem sf_h5 {c : Cache C.P.M} (hH : Consistent C.enc5 c H) (iv : BitVec 128) {l : List (C.Key × Nat)}
    {h : List (BitVec 10)}
    (he : evalIn c (mapList (fun le : C.Key × Nat => C.h5 iv le.2 le.1) l) = some h) :
    h = l.map fun le => C.h5val H iv le.2 le.1 := by
  rw [evalIn_mapList] at he
  have hl : l.length = h.length := by simpa using congrArg List.length he
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have hi : i < l.length := by omega
  have := congrArg (fun x => x[i]?) he
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h1,
    Option.map_some, Option.some.injEq] at this
  obtain ⟨a, ha, hv⟩ := sf_hash.1 this
  rw [List.getElem_map, h5val, hH (iv, BitVec.ofNat 32 l[i].2, l[i].1) a ha, hv]

theorem sf_seed {uh iv i} {r : C.Key}
    (hu : ∀ r', (C.leafCommit uh iv i r').2 = (C.leafCommit uh iv i r).2 →
      (C.leafCommit uh iv i r').1 = (C.leafCommit uh iv i r).1) :
    C.seedOf uh iv i (C.leafCommit uh iv i r).2 = (C.leafCommit uh iv i r).1 := by
  have h : ∃ r', (C.leafCommit uh iv i r').2 = (C.leafCommit uh iv i r).2 := ⟨r, rfl⟩
  unfold seedOf
  rw [dite_eq_left h]
  exact hu _ (Classical.choose_spec h)

theorem unsound_bad (hC : C.OK) (top) (pk) {c : Cache C.P.M} (hk : KeysNodup c) (hu : C.Unsound pk c)
    {G H} (hG : Consistent C.enc04 c G) (hH : Consistent C.enc5 c H) : BadIn (C.bad top pk G H) c := by
  apply Classical.byContradiction; intro hb
  obtain ⟨msg, σ, hv, hamb, hext⟩ := hu
  obtain ⟨mu, iv, uh, rc, ch1, ch2, e0, e4, hg, eu, er, e1, e2, e3⟩ := sf_verify hv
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
  have hT : C.IsTree c com T := ⟨shaped_openedComs uh iv δ σ.coms ks, ec⟩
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
  obtain ⟨c1, s1⟩ := exists_suffix_of_mem (mem_of_lookup l1)
  obtain ⟨c2, s2⟩ := exists_suffix_of_mem (mem_of_lookup l2)
  obtain ⟨c3, s3⟩ := exists_suffix_of_mem (mem_of_lookup l3)
  have b1 := notBad_at hb s1
  have b2 := notBad_at hb s2
  have b3 := notBad_at hb s3
  simp only [bad, not_or] at b1 b2 b3
  have o12 := (suffix_order s1 s2 (by simp)).resolve_right fun h =>
    b1.2.1 ⟨_, h.subset (List.mem_cons_self ..), rfl, by rw [v1]; exact (isPrefixOf_z2 ..).2 rfl⟩
  have o23 := (suffix_order s2 s3 (by simp)).resolve_right fun h =>
    b2.2.1 ⟨_, h.subset (List.mem_cons_self ..), rfl, by rw [v2]; exact (isPrefixOf_z3 ..).2 rfl⟩
  have t1 : c1 <:+ c := (List.suffix_cons _ _).trans s1
  have t2 : c2 <:+ c := (List.suffix_cons _ _).trans s2
  have t3 : c3 <:+ c := (List.suffix_cons _ _).trans s3
  have t23 : c2 <:+ c3 := (List.suffix_cons _ _).trans o23
  have hT1 : C.IsTree c1 com T := by
    obtain ⟨T', hT'⟩ := hasTree_back (z := z) hb s1 (List.mem_cons_self ..) ⟨T, hT⟩
    have hT' := hT'.of_cons (by simp)
    have := (hT'.ext (hk.suffix t1).2).unique hC.params (guard_of_notBad hb).1 hT
    exact this ▸ hT'
  have t12 : c1 <:+ c2 := (List.suffix_cons _ _).trans o12
  have k2 := (hk.suffix t2).1
  have k3 := (hk.suffix t3).1
  have L2 : C.Link1 c2 ch1 z T :=
    ⟨⟨a1, o12.subset (List.mem_cons_self ..), v1⟩, hT1.ext (k2.suffix t12).2⟩
  have L3 : C.Link1 c3 ch1 z T :=
    ⟨⟨a1, (o12.trans t23).subset (List.mem_cons_self ..), v1⟩, L2.2.ext (k3.suffix t23).2⟩
  have g1 : C.Good1 ((C.famOf G z T).resp H) ch1 := Classical.byContradiction fun hn =>
    b1.2.2 ⟨(guard_of_notBad (notBad_suffix hb t1)).1, z, T, rfl, hT1, by rw [v1]; exact hn⟩
  have g2 : C.Good2 top pk ((C.famOf G z T).resp H) y ch2 := Classical.byContradiction fun hn =>
    b2.2.2 ⟨guard_of_notBad (notBad_suffix hb t2), y, z, T, rfl, L2, by rw [v2]; exact hn⟩
  refine b3 ⟨guard_of_notBad (notBad_suffix hb t3), x, y, z, T, rfl,
    ⟨a2, o23.subset (List.mem_cons_self ..), v2⟩, L3, g1, g2, by rw [v3]; exact hg, ?_, ?_⟩
  · rw [v3, hδ]
    refine ⟨Bool.eq_false_iff.2 fun h => hext (Or.inl h), fun e X a he hm => Bool.eq_false_iff.2 fun h => ?_⟩
    refine hext (Or.inr ⟨mu, iv, C.leaves uh iv ks, ?_, e, X, a, he, hFiv ▸ t3.subset hm, ?_⟩)
    · unfold reopen
      simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq]
      exact ⟨mu, e0, iv, e4, uh, eu, by rw [hδ, hks]⟩
    · rw [hδ, ← hY]; exact h
  · rw [v3, hδ]
    exact ⟨by unfold InA; rw [hresp], by rw [hresp]⟩

end Ctx
end Faest
