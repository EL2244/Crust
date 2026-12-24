import Model.AS.GDefs
import Model.AB.Truth
import Model.AB.Eng
import Model.PH.Guess
/-! Spare corruptions, and the share of a place from f others. -/
namespace E2E.AS.Gu
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL E2E.AB
open E2E.PB (PH Tb lz ex hk)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab

theorem from_set {F : Type} [Field F] {pt : Id → F} {f : Nat} {L C : List Id} {K : Id → F} {a : F} (h : Fit pt f L K a) (sub : C ⊆ L)
    (d : Distinct pt C) (z : ∀ c, pt c ≠ 0) (l : f ≤ C.length) {i : Id} (hi : i ∈ L) :
    K i = interp pt C K (pt i) - interp pt C K 0 * ell pt C (pt i) + a * ell pt C (pt i) := by
  obtain ⟨g, g1, g2, g3⟩ := h
  rw [g2 i hi]
  refine IsPoly.eq_of_zero_pts (g' := fun x => interp pt C K x - interp pt C K 0 * ell pt C x + a * ell pt C x) (g1.mono (Nat.succ_le_succ l))
    ((((interp_isPoly d.nodup K).mono (Nat.le_succ _)).sub ((ell_isPoly pt C).smul _)).add ((ell_isPoly pt C).smul _)) d (fun c _ => z c)
    (Nat.le_refl _) ?_ (fun c hc => ?_) _
  · simp only [ell_zero fun c _ => z c, g3]; grind
  · simp only [ell_pt pt hc, interp_pt d K hc, g2 c (sub hc)]; grind
theorem list_eq {α : Type} {a b : List α} {n : Nat} (z : α) (ha : a.length = n) (hb : b.length = n) (h : ∀ m, m < n → a.getD m z = b.getD m z) :
    a = b := List.ext_getElem (ha.trans hb.symm) fun m h1 h2 => by
  have := h m (ha ▸ h1)
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
theorem ar_u {F : Type} [Field F] (a b l h e : F) : a - b * l + (h + e) * l = a - b * l + e * l + h * l := by grind
theorem disk_plus {k : FKey} {f : Nat} {C : List Id} {K K' : Id → Sec} {e : Nat → Fq} (h : FitS f olds K (kap k e)) (n : C.Nodup)
    (lt : ∀ c ∈ C, c.val < 128) (l : f ≤ C.length) (eq : ∀ c ∈ C, K' c = K c) {i : Id} (hi : i.val < 128) {v : Vec} (hv : v.Len (2944, 1280))
    (ev : v.sec = K i) : v = ((least C K' i).add ((shiftS e).at C i)).vec.plus (hk k).vec C i := by
  have p := PB.plus_sec (v := ((least C K i).add ((shiftS e).at C i)).vec) ⟨PB.Alg.tab_len .., PB.Alg.tab_len ..⟩ k C i
  have sub : C ⊆ olds := fun c m => mem_olds.2 (lt c m)
  rw [least_congr eq]
  refine PB.Alg.vec_ext (list_eq 0 hv.1 p.2.1 fun m hm => ?_) (list_eq 0 hv.2 p.2.2 fun m hm => ?_)
  · refine (congrArg (·.p m) ev).trans (Eq.trans ?_ (congrArg (·.p m) p.1).symm)
    rw [from_set (h.1 m) sub (placePt_distinct (by decide) n (.inl lt)) (placePt_ne (by decide)) l (mem_olds.2 hi)]
    simp only [Sec.add, Vec.sec, Sec.vec, PB.Alg.tab_getD, if_pos hm, least, extS, secOf, Sec.sub, Sec.at, kap]
    exact ar_u ..
  · refine (congrArg (·.q m) ev).trans (Eq.trans ?_ (congrArg (·.q m) p.1).symm)
    rw [from_set (h.2 m) sub (placePt_distinct (by decide) n (.inl lt)) (placePt_ne (by decide)) l (mem_olds.2 hi)]
    simp only [Sec.add, Vec.sec, Sec.vec, PB.Alg.tab_getD, if_pos hm, least, extS, secOf, Sec.sub, Sec.at, kap]
    exact ar_u ..
theorem olds_nodup : olds.Nodup := (List.nodup_finRange 256).sublist List.filter_sublist
theorem room (i : Id) (C : List Id) : 128 ≤ (olds.filter fun c => c ≠ i ∧ c ∉ C).length + (C.length + 1) := by
  have := olds_nodup.length_le_of_subset (l₂ := (olds.filter fun c => c ≠ i ∧ c ∉ C) ++ i :: C) fun c m => by
    by_cases q : c ≠ i ∧ c ∉ C
    · exact List.mem_append_left _ (List.mem_filter.2 ⟨m, _root_.decide_eq_true q⟩)
    · exact List.mem_append_right _ (List.mem_cons.2 (by grind))
  rwa [olds_len, List.length_append] at this
variable {N : Nat} {E : Env} {k : FKey} {n m : Nat} {τ : Tb} {F : AW.Fam}
theorem run_spare : ∀ (l : List Id) (σ : SE) (z : ZF N), z.1.shs[m]? = some F → (∀ b, b < z.1.h.bats.length → z.1.rd b ≠ none) →
    σ.C m = z.1.C m → (∀ c ∈ σ.C m, σ.sh m c = tru k z m c) → l.Nodup → (∀ c ∈ l, c.val < 128 ∧ c ∉ σ.C m) → l.length ≤ F.f - (σ.C m).length →
    ∃ σ' z', (∀ G, exF E k n (spare m l σ) z τ G = G σ' z' τ) ∧ σ'.C m = l.reverse ++ σ.C m ∧ (∀ c ∈ σ'.C m, σ'.sh m c = tru k z m c) ∧
      σ'.e = σ.e ∧ z'.1.h = z.1.h
  | [], σ, z, _, _, _, s, _, _, _ => ⟨σ, z, fun _ => exF_ret .., rfl, s, rfl, rfl⟩
  | c :: l, σ, z, a, b, e, s, nd, h, len => by
    have hc := h c List.mem_cons_self
    have u : ∀ (C : Nat → List Id) x, E2E.upd C m x m = x := fun _ _ => if_pos rfl
    rw [List.length_cons] at len
    obtain ⟨σ', z', r1, r2, r3, r4, r5⟩ := run_spare l { σ with C := E2E.upd σ.C m (c :: σ.C m), sh := upd2 σ.sh m c (tru k z m c) }
      ({ z.1 with C := E2E.upd z.1.C m (c :: z.1.C m) }, z.2) a b (by simp only [u, e]) (fun x hx => by
        simp only [u] at hx
        show upd2 σ.sh m c _ m x = tru k z m x
        by_cases q : x = c
        · subst q; simp [upd2, E2E.upd]
        · rw [← s x ((List.mem_cons.1 hx).resolve_left q)]; simp [upd2, E2E.upd, q]) (List.nodup_cons.1 nd).2
      (fun x hx => ⟨(h x (List.mem_cons_of_mem _ hx)).1, by
        simp only [u]
        exact fun y => (List.mem_cons.1 y).elim (fun q => (List.nodup_cons.1 nd).1 (q ▸ hx)) (h x (List.mem_cons_of_mem _ hx)).2⟩)
      (by simp only [u, List.length_cons]; omega)
    refine ⟨σ', z', fun G => ?_, by rw [r2]; simp only [u, List.reverse_cons, List.append_assoc, List.singleton_append], r3, r4, r5⟩
    rw [← r1 G, spare, exF_ask]
    simp only [funZ, AW.funS, AW.funG, a]
    rw [if_neg (not_not_intro ⟨hc.1, e ▸ hc.2, by rw [← e]; omega, b⟩), PB.ex_map, PB.ex_ret]
    rfl
/-- A disk of the line holds the stored true share. -/
theorem disk_true {c : Cx} {h s σ} {z : c.Z} (A : AB.At c h s σ z τ) {m i p k' d} {r : VS} (hm : m ∈ σ.lin) (st : (flat h).Stored m i p k' d)
    (e : s.runs[m]? = some r) : ∃ x, σ.ix m = some x ∧ Shr c.k σ z x r ∧ let y := if i.val < 128 then i else i - 128
      y.val = i.val % 128 ∧ upS r.1.R y = i ∧ s.v.disk p = stored (kindOf x) (tru c.k z x y) d := by
  obtain ⟨R, cs, a1, a2, a3⟩ := A.hs.sto m i p k' d st
  obtain rfl : r.1.R = R := Option.some.inj ((A.par e).symm.trans a1)
  have ok := A.hs.ok m _ a1
  have ro := A.base.run m r e
  obtain ⟨b1, b2, -⟩ := A.r.has m hm r e
  obtain ⟨mem, -, pa⟩ := ro.pass i cs a2
  have cs1 : r.1.cs.isSome := by
    have := (pa.resolve_left b1).2
    split at this
    · exact this.1
    · rw [this]; rfl
  have ix := b2 cs1
  rw [if_neg a3] at ix
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ix
  obtain ⟨-, ⟨r', e', sh⟩, -⟩ := A.r.ix m x hx
  obtain rfl : r = r' := Option.some.inj (e.symm.trans e')
  have o : outV r i = r.2.O i := by unfold outV; split; rfl; rw [(ro.low i).2.2 a3]; exact AW.sz _
  have y : (if i.val < 128 then i else i - 128).val = i.val % 128 ∧ upS r.1.R (if i.val < 128 then i else i - 128) = i := by
    unfold upS; split at mem
    · next q =>
      have l : 128 ≤ i.val := (ok.N_ok q).2.2.1 i mem
      rw [if_neg (by omega), if_pos q]
      exact ⟨by rw [Fin.sub_def]; have := i.isLt; show (256 - 128 + i.val) % 256 = _; omega, by grind⟩
    · next q =>
      have l : i.val < 128 := ok.S_old i mem
      rw [if_pos l, if_neg q]; exact ⟨by omega, rfl⟩
  refine ⟨x, hx, sh, y.1, y.2, ?_⟩
  rw [(ro.store i p k' d st).resolve_left b1, o, sh.kind, ← sh.O _ (by omega), y.2]

end E2E.AS.Gu
