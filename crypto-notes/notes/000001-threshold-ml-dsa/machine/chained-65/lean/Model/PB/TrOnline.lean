import Model.PB.TrForms
import Model.PB.EngKey
namespace E2E.PB.Tr
open Lean.Grind MM Fields Classical Skel E2E.PB
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab pickPts selOf

theorem inX_at {R : Par} {cs : List Common} {I : List Nat} (h : phNo I < R.nph cs) {e : Nat} (he : e < 10 + 60 * R.S.length)
    (h8 : e < 8192) : R.inX (xb + (8192 * phNo I + e)) = true := by
  unfold Par.nph at h
  unfold Par.inX
  refine decide_eq_true ⟨by omega, ?_, ?_⟩
  · rw [show xb + (8192 * phNo I + e) - xb = 8192 * phNo I + e by omega]; omega
  · rw [show xb + (8192 * phNo I + e) - xb = 8192 * phNo I + e by omega]; omega
theorem late_split {R : Par} {J : Join} {i : Id} (hi : R.C i = false) (hl : ∀ j ∈ R.hon R.S, j ≠ i → J.link j = true)
    (lt : Ix → FP) (b : (Ix → Fq) × (Bx → Fin (2 ^ 128))) {j : Id} (hj : j ∈ R.S) (ne : j ≠ i) (m : Nat) :
    ((view R.C (lt, b) i J).s.p .late i j m - (view R.C (fun _ => 0, b) i J).s.p .late i j m =
      if (!R.C j) = true then rdS lt (.inl ()) .late i j m else 0) ∧
    ((view R.C (lt, b) i J).s.p .late j i m - (view R.C (fun _ => 0, b) i J).s.p .late j i m =
      if (!R.C j) = true then rdS lt (.inl ()) .late j i m else 0) := by
  have z : ∀ u a b, rdS (fun _ : Ix => (0 : FP)) u .late a b m = 0 := fun u a b => by unfold rdS; split <;> rfl
  by_cases c : R.C j = true
  · simp only [view, mix, ne, c, if_true, if_false, ne_eq, not_true_eq_false, not_false_eq_true, false_and, and_false,
      Bool.not_true, Bool.false_eq_true]
    exact ⟨by grind, by grind⟩
  · have c' : R.C j = false := by simpa using c
    have l := hl j (mem_hon.2 ⟨hj, c'⟩) ne
    simp only [view, mix, ne, c', l, z, if_true, if_false, ne_eq, not_true_eq_false, not_false_eq_true, false_and, and_false,
      Bool.not_false, Bool.false_eq_true]
    exact ⟨by grind, by grind⟩
theorem dpr_eq {R : Par} (c : R.kind = .batch) {ω : Om} {t : RunSt} {J : Join} {i : Id} (e : t.join i = some J) (hi : R.C i = false)
    (hl : ∀ j ∈ R.hon R.S, j ≠ i → J.link j = true) (lt : Ix → FP) {m : Nat} (hm : m < 262144) :
    (dpr R ω t lt i).p (pv + m) = if m % 8192 < 7680 then padAt (rdS lt (.inl ())) .late (R.hon R.S) i m
      else keyAmong (rdS lt (.inl ())) (R.hon R.S) i m := by
  have k : R.kind = .batch ∧ pv ≤ pv + m ∧ pv + m < pv + 262144 := ⟨c, by omega, by omega⟩
  unfold dpr Sec.sub Par.priv
  simp only [viewAt_some e, if_pos k, Nat.add_sub_cancel_left]
  split
  · unfold padAt pad Par.hon
    rw [← MM.lsum_sub, MM.lsum_filter]
    refine MM.lsum_congr fun j hj => ?_
    by_cases q : j = i
    · subst q; simp only [Nat.lt_irrefl, if_false]; split <;> grind
    · obtain ⟨a, b⟩ := late_split hi hl lt ω.2 hj q m
      by_cases o : i.val < j.val
      · simp only [o, if_true]; exact a
      · have o' : j.val < i.val := by have : j.val ≠ i.val := fun x => q (Fin.ext x); omega
        simp only [o, o', if_true, if_false]
        generalize (view R.C (lt, ω.2) i J).s.p .late j i m = x1 at b ⊢
        generalize (view R.C (fun _ => 0, ω.2) i J).s.p .late j i m = x2 at b ⊢
        by_cases u : (!R.C j) = true
        · rw [if_pos u] at b ⊢; grind
        · rw [if_neg u] at b ⊢; grind
  · unfold keyAmong Par.hon
    rw [← MM.lsum_sub, MM.lsum_filter]
    refine MM.lsum_congr fun j hj => ?_
    by_cases q : j = i
    · subst q; simp only [Fin.lt_irrefl, if_false]; split <;> grind
    · by_cases o : i < j
      · simp only [o, if_true]; exact (late_split hi hl lt ω.2 hj q _).1
      · have o' : j < i := by
          have : j.val ≠ i.val := fun x => q (Fin.ext x)
          have : ¬ i.val < j.val := o
          show j.val < i.val; omega
        simp only [o, o', if_true, if_false]; exact (late_split hi hl lt ω.2 hj q _).2
theorem dpr_low (R : Par) (ω : Om) (t : RunSt) (lt : Ix → FP) (i : Id) :
    (∀ m, m < pv → (dpr R ω t lt i).p m = 0) ∧ ∀ m, (dpr R ω t lt i).q m = 0 :=
  ⟨fun m hm => by show _ - _ = _; rw [(priv_low R _ i).1 m hm, (priv_low R _ i).1 m hm]; grind,
   fun m => by show _ - _ = _; rw [(priv_low R _ i).2 m, (priv_low R _ i).2 m]; grind⟩

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} (hI : Inv E cap k j (h, g))
variable {n : Nat} {R : Par} {x : Fix} (hb : IsBat g n R x)
include hI hb

theorem v' {i st I L} (hw : WL E cap h n i (.v st I L)) :
    st = (tab 2816 fun m => ((g.d n).sh m : FP)) ∧ ∃ i' M v tr μ k', ∃ (o : List (Sig.NP Int × Sig.NP Int)) (τ0 : Tb), KeyAt E k h g k' ∧
      h.Formed n i' (.psi I M) v ∧ (∀ b y, look τ0 b = some y → (.hash b, .y y) ∈ h) ∧
      look τ0 k'.pk = some tr ∧ look τ0 (bytesOf tr ++ M) = some μ ∧
      SeedT E τ0 (E.xa k.rho) μ (psiOf (g.bat R n) I) (wTrue E k g R x.cs n I) (o.map some) ∧
      L = rowsOf R x.cs I (flatP o) := by
  obtain ⟨ω, t, h', cs, r, hR, s, tk, c, ⟨ρ, e, al, op⟩, m, k', d, M, e0, e2, wh, ψ, tr, μ, o, p, al0, op0, al2, op2, l1, l2,
    ⟨ol, pk⟩, rfl⟩ := run_bat hI hb hw
  have ka0 := parent_key hI hb s p
  have e1 := keyAt_rho ka0
  rw [e1] at al0 ol pk
  obtain ⟨a, ka, -, a2, z, ft⟩ := entries_fit hI hb.1 r
  obtain rfl := a2 c
  obtain ⟨v1, v2, -, -⟩ := vis_forms E R.K (g.s.yk n) (g.d n).sh ka z
  obtain ⟨i0, hi0⟩ := hon_ne hR
  have f0 := formed_mono s (al2 i0 hi0)
  obtain rfl := (load' hI hb (.inr ⟨_, formed_mono s (al i0 hi0)⟩)).1
  obtain ⟨-, pn, lt, -, -⟩ := psi' hI hb (.inr ⟨_, f0⟩)
  have hl := hid_load E k (g.bat R n) (liveOf R x.cs) R.inX
  have hbt : g.hid k n = hidB k (g.bat R n).f (g.bat R n).K (liveOf R x.cs) R.inX (g.bat R n).xk (g.bat R n).d := hid_bat r c
  have eψ : ψ = psiOf (g.bat R n) I := by
    obtain ⟨l, v⟩ := short_true hR (fun u => (ft _ e2 (all_mono s al2) rfl u).1) op2
    unfold psiOf
    refine ext_getD 0 (by rw [l, tab_len]) fun u hu => ?_
    rw [l] at hu
    have fp : (form E (g.hid k n) (hk k) (.psi I M)).p = tab 10 fun e => (g.hid k n).p (xb + 8192 * phNo I + e) := rfl
    rw [v u hu, v2, vadd_p (by rw [tab_len]; exact hu) (by rw [fp, tab_len]; exact hu), fp]
    simp only [tab_getD, if_pos hu]
    rw [hbt, Nat.add_assoc, hid_ex k _ _ _ (inX_at pn (by omega) (by omega))]; grind
  refine ⟨?_, i0, M, _, tr, μ, k', o, VH.tbl h', ka0, f0, fun b y e => s.subset (tbl_mem e), l1, l2, ⟨?_, fun u w y hw hy => ?_⟩, ?_⟩
  · obtain ⟨l, v⟩ := longP_true hR (fun u => (ft _ e (all_mono s al) rfl u).1) op
    refine ext_getD 0 (by rw [l, tab_len]) fun u hu => ?_
    rw [l] at hu
    rw [v u hu, hbt, show What.load k.rho R.K = .load k.rho (g.bat R n).K from rfl, hl, show (g.bat R n).K = R.K from rfl, v1,
      vadd_p (by rw [tab_len]; exact hu) (by rw [tab_len]; exact hu)]
    simp only [tab_getD, if_pos hu]; grind
  · unfold wTrue; rw [List.length_map, ol, List.length_map, List.length_map]
  · unfold wTrue at hw
    rw [List.getElem?_map] at hw hy
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hw
    obtain ⟨y0, hy0, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨dd, ys, d1, d2, d3⟩ := pk u _ y0 (by rw [List.getElem?_map, ha]; rfl) hy0
    refine ⟨dd, ys, eψ ▸ d1, ?_⟩
    rw [pickPts_congr (wt' := wShift (E.xa k.rho) (wFull (E.xa k.rho) R cs wh a) dd) _ _ fun i' j' hi' hj' => ?_]
    · exact ⟨d2, d3⟩
    obtain ⟨l, v⟩ := longQ_true hR (fun u => (ft _ e0 (all_mono s al0) rfl u).2) op0
    have aK := lt a (List.mem_of_getElem? ha)
    have hm : 256 * i' + j' < 1536 := by omega
    have hu : 1536 * a + (256 * i' + j') < 1536 * R.K := by
      have := Nat.mul_le_mul_left 1536 (show a + 1 ≤ R.K from aK); omega
    have ia : (List.range R.K)[a]? = some a := by rw [List.getElem?_range aK]
    have ks : g.s.rho = k.rho := sd_rho k (hI.2.ka (List.ne_nil_of_mem hb.1))
    unfold wShift
    refine congrArg (fun y : Fq => Sig.Pack.rd ((y + _).val : Int)) ?_
    unfold wFull knAt
    rw [v _ hu, ks, hbt, show What.load k.rho R.K = .load k.rho (g.bat R n).K from rfl, hl, show (g.bat R n).K = R.K from rfl, v1]
    unfold wsOf
    rw [show (g.bat R n).K = R.K from rfl, vadd_q (by rw [flat_len, List.length_range]; exact hu) (by rw [flat_len, List.length_range]; exact hu),
      flat_getD 1536 _ 0 _ ia hm, flat_getD 1536 _ 0 _ ia hm, ← wpub_take (cs := cs), tk]
    grind
  · rw [← tk]; unfold rowsOf; rw [kits_take]

theorem gate' {i I lam pos m L} (hw : WL E cap h n i (.gate I lam pos m L)) :
    lam = lag ptP R.S i 0 ∧ pos = R.S.idxOf i ∧ m = R.S.length ∧ ∃ st L₀ e, h.All R n (.v st I L₀) e ∧
      ∀ o, L₀ = rowsOf R x.cs I o → o.length = 2 * (nonces I).length → L = opened E k (g.bat R n) (rowsOf R x.cs I o) := by
  obtain ⟨ω, t, h', cs, r, hR, s, tk, c, e1, e2, e3, st, L₀, e, vs, al, op, rfl⟩ := run_bat hI hb hw
  refine ⟨e1, e2, e3, st, L₀, e, all_mono s al, fun o ho hl => ?_⟩
  obtain ⟨i0, hi0⟩ := hon_ne hR
  have f0 := formed_mono s (al i0 hi0)
  obtain ⟨rfl, i1, M, v1, -, -, -, -, -, -, f1, -⟩ := v' hI hb (.inr ⟨_, f0⟩)
  obtain ⟨sh, pn, lt, -, -⟩ := psi' hI hb (.inr ⟨_, f1⟩)
  obtain ⟨a, ka, -, a2, z, ft⟩ := entries_fit hI hb.1 r
  obtain rfl := a2 c
  obtain ⟨-, -, v3, -⟩ := vis_forms E R.K (g.s.yk n) (g.d n).sh ka z
  obtain ⟨l, v⟩ := short_true hR (fun u => (ft _ e (all_mono s al) rfl u).1) op
  have hbt : g.hid k n = hidB k (g.bat R n).f (g.bat R n).K (liveOf R x.cs) R.inX (g.bat R n).xk (g.bat R n).d := hid_bat r c
  have TK := T_le hR c
  subst ho
  have hv := hid_v E k (g.bat R n) (liveOf R x.cs) R.inX I (rowsOf R x.cs I o) fun y hy => by
    have m1 := mem_rows sh pn hl hy
    have m2 := mem_kits m1.2
    have := lt _ m1.1
    exact ⟨this, by omega, by omega, m2.2⟩
  have : vs = (rowsOf R x.cs I o).map fun y => (g.bat R n).v k y.1 y.2.1 y.2.2 :=
    ext_getD 0 (by rw [l, List.length_map]) fun u hu => by
    rw [l] at hu
    rw [v u hu, hbt, v3]
    rw [show (fun m => (((g.d n).sh m : Nat) : FP)) = fun m => (((g.bat R n).d.sh m : Nat) : FP) from rfl, hv,
      vadd_p (by rw [List.length_map]; exact hu) (by rw [List.length_map]; exact hu), map_getD _ _ hu]
    grind
  rw [this, List.zip_map']; rfl

theorem vis' (hp : ∀ i ∈ R.hon R.S, ∃ cs, h.Passed n i cs) :
    (∃ fam, FitS R.f (R.hon R.S) fam (visB R.K (g.s.yk n) (g.d n).sh) ∧
      ∀ i ∈ R.hon R.S, ∀ m, m < pv → (g.s.v.out n i).p m = (fam i).p m) ∧
    ∀ i ∈ R.hon R.S, (∀ m, m < pv → (g.tout k n i).p m = (g.s.v.out n i).p m + (g.hid k n).p m * ell ptP R.cOld (ptP i)) ∧
      (∀ m, (g.tout k n i).q m = (g.s.v.out n i).q m + (g.hid k n).q m * ell ptQ R.cOld (ptQ i)) ∧
      (∀ m, (g.tkey k n i).q m = (g.s.v.key n i).sec.q m + (hk k).q m * ell ptQ R.cOld (ptQ i)) ∧
      ∀ m, m < 262144 → (g.tout k n i).p (pv + m) = (g.s.v.out n i).p (pv + m) +
        if m % 8192 < 7680 then padAt (g.bat R n).st .late (R.hon R.S) i m else keyAmong (g.bat R n).st (R.hon R.S) i m := by
  obtain ⟨hn, c, ω, t, r⟩ := hb
  have hB := hI.1
  have hR := ok_of_run hB r
  obtain ⟨o1, -, a, fa, -, a2⟩ := hI.2.kb n hn R ω t x r
  refine ⟨⟨famKB R ω t x, (a2 c).1 ▸ fa, fun i hi m hm => ?_⟩, fun i hi => ?_⟩
  · obtain ⟨cs, p⟩ := hp i hi
    rw [o1 i cs p]; show _ + _ = _; rw [(priv_low R _ i).1 m hm]; grind
  have to : g.tout k n i = ((g.s.v.out n i).add ((g.hid k n).at R.cOld i)).add (dpr R ω t (g.lt n) i) := by
    unfold G2.tout; simp only [r, hn, if_true]
  have tk : g.tkey k n i = (g.s.v.key n i).sec.add ((hk k).at R.cOld i) := by unfold G2.tkey; simp only [r, hn, if_true]
  have lw := dpr_low R ω t (g.lt n) i
  refine ⟨fun m hm => ?_, fun m => ?_, fun m => by rw [tk]; rfl, fun m hm => ?_⟩
  · rw [to]; show _ + _ * _ + _ = _; rw [lw.1 m hm]; grind
  · rw [to]; show _ + _ * _ + _ = _; rw [lw.2 m]; grind
  · obtain ⟨cs, p⟩ := hp i hi
    obtain ⟨js, -, ln, -⟩ := (hB.pass n R ω t _ r i cs).1 p
    obtain ⟨J, eJ⟩ := Option.isSome_iff_exists.1 js
    have lk := (hB.eng n R ω t _ r).link i (mem_hon.1 hi).1 J eJ c (by have := stop_ge R i; omega)
    have z : (g.hid k n).p (pv + m) = 0 := by
      have TK := T_le hR c
      have ni : ¬ R.inX (pv + m) = true := fun u => by
        have := (_root_.of_decide_eq_true u).2.1
        unfold pv xb nPh at this; omega
      rw [hid_bat r c]
      unfold hidB newB
      simp only []
      rw [if_neg (by unfold pv; omega), if_neg (by unfold pv; omega), if_pos (by unfold pv xb; omega), if_neg ni]
    rw [to]; show _ + _ * _ + _ = _
    rw [dpr_eq c eJ (mem_hon.1 hi).2 lk _ hm, z]
    show _ = _ + if _ then padAt (rdS (g.lt n) (.inl ())) _ _ _ _ else keyAmong (rdS (g.lt n) (.inl ())) _ _ _
    grind

end E2E.PB.Tr
