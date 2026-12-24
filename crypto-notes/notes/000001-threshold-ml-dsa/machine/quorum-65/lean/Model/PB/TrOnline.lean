import Model.PB.TrForms
import Model.PB.EngKey
namespace E2E.PB.Tr
open Lean.Grind MM Fields Classical Skel E2E.PB
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab pickPts selOf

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
    (hl : ∀ j ∈ R.hon R.S, j ≠ i → J.link j = true) (lt : Ix → FP) (n : Nat) :
    (dpr R ω t lt i).p n = privAt (rdS lt (.inl ())) (R.hon R.S) i n := by
  unfold dpr Sec.sub Par.priv privAt
  simp only [viewAt_some e, if_pos c]
  generalize n - pd = m
  generalize (Fin.ofNat 256 (m % 8192 / 60) : Id) = l
  generalize m % 262144 / 8192 = p
  generalize m % 8192 % 60 = u
  generalize n - pv = m'
  by_cases c1 : n < pv
  · simp only [if_pos c1]; grind
  simp only [if_neg c1]
  by_cases c2 : n < pd
  · simp only [if_pos c2]
    unfold keyAmong Par.hon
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
  simp only [if_neg c2]
  by_cases c3 : m < 524288 ∧ l ∈ R.S ∧ l ≠ i
  · have b := late_split hi hl lt ω.2 c3.2.1 c3.2.2
    simp only [if_pos c3]
    by_cases c4 : R.C l = true
    · have no : ¬ (m < 524288 ∧ l ∈ R.hon R.S ∧ l ≠ i) := fun z => by rw [(mem_hon.1 z.2.1).2] at c4; cases c4
      simp only [c4, Bool.not_true, Bool.false_eq_true, if_false] at b
      rw [if_neg no]
      unfold rowAt
      split <;> split <;> first | exact (b _).1 | exact (b _).2
    · have c5 : R.C l = false := by simpa using c4
      simp only [c5, Bool.not_false, if_true] at b
      rw [if_pos (show m < 524288 ∧ l ∈ R.hon R.S ∧ l ≠ i from ⟨c3.1, mem_hon.2 ⟨c3.2.1, c5⟩, c3.2.2⟩)]
      unfold rowAt
      split <;> split <;> first | exact (b _).1 | exact (b _).2
  · rw [if_neg c3, if_neg c3, if_neg fun z => c3 ⟨z.1, (mem_hon.1 z.2.1).1, z.2.2⟩]; grind
/-- On the table 0, rows between honest places are 0. -/
theorem row_zero {R : Par} (b : (Ix → Fq) × (Bx → Fin (2 ^ 128))) (J : Join) {i l : Id} (hl : R.C l = false) (G : List Id) {m : Nat}
    (e : m % 8192 / 60 = l.val) : privAt (view R.C (fun _ => 0, b) i J).s.p G i (pd + m) = 0 := by
  have z : ∀ u a b n, rdS (fun _ : Ix => (0 : FP)) u .late a b n = 0 := fun u a b n => by unfold rdS; split <;> rfl
  have el : (Fin.ofNat 256 l.val : Id) = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
  unfold privAt
  simp only [Nat.add_sub_cancel_left, e, el]
  rw [if_neg (by unfold pd pv; omega), if_neg (by omega)]
  split
  · rename_i c
    have y : ∀ n, (view R.C (fun _ => 0, b) i J).s.p .late i l n = 0 ∧ (view R.C (fun _ => 0, b) i J).s.p .late l i n = 0 := fun n => by
      simp only [view, mix, c.2.2, hl, z, if_true, if_false, ne_eq, not_true_eq_false, not_false_eq_true, false_and, and_false,
        Bool.false_eq_true, and_self]
    unfold rowAt
    split <;> split <;> first | exact (y _).1 | exact (y _).2
  · rfl
theorem ins_facts (R : Par) : (∀ p e, p < nPh → e < 10 → R.inX (xb + (8192 * p + e)) = true) ∧ ∀ m, pv ≤ m → R.inX m = false := by
  refine ⟨fun p e hp he => ?_, fun m hm => ?_⟩
  · unfold Par.inX
    rw [Nat.add_sub_cancel_left]
    exact decide_eq_true ⟨Nat.le_add_right _ _, by omega, by omega⟩
  · refine decide_eq_false fun u => ?_
    have := u.2.1
    unfold pv at hm; unfold xb nPh at this; omega
theorem mem_cOld {R : Par} {i : Id} : i ∈ R.cOld ↔ i.val < 128 ∧ R.C i = true := by
  simp only [Par.cOld, Par.cor, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
theorem set_facts {R : Par} (hR : R.Ok) : R.S.Nodup ∧ R.cOld.Nodup ∧ (∀ i ∈ R.S ++ R.cOld, i.val < 128) ∧ 2 * R.f < R.S.length ∧
    R.cOld.length ≤ R.f ∧ R.hon R.S = R.S.filter (· ∉ R.cOld) := by
  refine ⟨nodup_of_lt hR.S_sorted, ((List.nodup_finRange 256).filter _).filter _,
    fun i hi => (List.mem_append.1 hi).elim (hR.S_old i) fun m => (mem_cOld.1 m).1, hR.S_len, hR.S_cor, ?_⟩
  unfold Par.hon
  refine List.filter_congr fun i hi => ?_
  have := hR.S_old i hi
  cases c : R.C i
  · exact (decide_eq_true (p := i ∉ R.cOld) fun m => by rw [(mem_cOld.1 m).2] at c; cases c).symm
  · exact (decide_eq_false fun m => m (mem_cOld.2 ⟨this, c⟩)).symm
theorem out_high {R : Par} (c : R.kind = .batch) (ω : Om) (t : RunSt) (cs : List Common) (i : Id) {m : Nat} (hm : pv ≤ m) :
    (R.outAt ω t cs i).p m = 0 := by
  have z := (ins_facts R).2 m hm
  unfold Par.outAt
  simp only [c]
  unfold Par.outP
  simp only [z]
  rw [if_neg (by unfold pv at hm; omega), if_pos (by unfold pv at hm; unfold xb; omega)]; rfl

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} (hI : Inv E cap k j (h, g))
variable {n : Nat} {R : Par} {x : Fix} (hb : IsBat g n R x)
include hI hb

theorem loaded' {h' : VH} (s : h' <:+ h) {st} (ld : Loaded h' R n st) :
    st = (tab 2816 fun m => ((g.d n).sh m : FP)) ∧ AllPassed h R n := by
  obtain ⟨ρ, e, al, op⟩ := ld
  obtain ⟨hn, c, ω, t, r⟩ := id hb
  have hR := ok_of_run hI.1 r
  obtain ⟨a, ka, -, a2, z, ft⟩ := entries_fit hI hn r
  obtain rfl := a2 c
  obtain ⟨v1, -⟩ := vis_forms E R.K (g.s.yk n) (g.d n).sh ka z
  obtain ⟨i0, hi0⟩ := hon_ne hR
  obtain rfl := (load' hI hb (.inr ⟨_, formed_mono s (al i0 hi0)⟩)).1
  have hl := hid_load E k (g.bat R n) (liveOf R x.cs) R.inX
  have hbt : g.hid k n = hidB k (g.bat R n).f (g.bat R n).K (liveOf R x.cs) R.inX (g.bat R n).xk (g.bat R n).d := hid_bat r c
  refine ⟨?_, fun i hi => ?_⟩
  · obtain ⟨l, v⟩ := longP_true hR (fun u => (ft _ e (all_mono s al) rfl u).1) op
    refine ext_getD 0 (by rw [l, tab_len]) fun u hu => ?_
    rw [l] at hu
    rw [v u hu, hbt, show What.load k.rho R.K = .load k.rho (g.bat R n).K from rfl, hl, show (g.bat R n).K = R.K from rfl, v1,
      vadd_p (by rw [tab_len]; exact hu) (by rw [tab_len]; exact hu)]
    simp only [tab_getD, if_pos hu]; grind
  · obtain ⟨h2, R2, cs, s2, -, p, -⟩ := formed_facts hI.1.legal (formed_mono s (al i hi))
    exact ⟨cs, passed_mono s2 p⟩

/-- Values that are read on more than f honest entries of the form w are the true ones. -/
theorem some' {h' : VH} (s : h' <:+ h) {ok : What → Prop} {out : List FP} (c : Some h' R n ok out) :
    (∃ i w v, ok w ∧ h.Formed n i w v) ∧ ∀ w : What, w.flat → (∀ i w' v, ok w' → h.Formed n i w' v → w' = w) → ∃ ka : Sec, (∀ m, ka.p m = 0) ∧
      ∀ u, u < out.length → out.getD u 0 =
        (vadd (form E (visB R.K (g.s.yk n) (g.d n).sh) ka w) (form E (g.hid k n) (hk k) w)).p.getD u 0 := by
  obtain ⟨e, H, nd, sub, len, al, op⟩ := c
  obtain ⟨hn, kb, ω, t, r⟩ := id hb
  obtain ⟨a, ka, -, a2, z, ft⟩ := entries_on hI hn r
  obtain rfl := a2 kb
  refine ⟨?_, fun w hw one => ⟨ka, z, fun u hu => ?_⟩⟩
  · obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (show 0 < H.length by omega)
    obtain ⟨w, a, f⟩ := al i hi
    exact ⟨i, w, _, a, formed_mono s f⟩
  · refine Fit.unique ((hon_distP (ok_of_run hI.1 r)).subset nd sub) len (op u hu) (ft H w e sub (fun i hi => ?_) hw u).1
    obtain ⟨w', a, f⟩ := al i hi
    exact one i w' _ a (formed_mono s f) ▸ formed_mono s f

theorem v' {i st I L} (hw : WL E cap h n i (.v st I L)) :
    st = (tab 2816 fun m => ((g.d n).sh m : FP)) ∧ ∃ i' M v tr μ k', ∃ (o : List (Sig.NP Int × Sig.NP Int)) (τ0 : Tb), KeyAt E k h g k' ∧
      h.Formed n i' (.psi I M) v ∧ (∀ b y, look τ0 b = some y → (.hash b, .y y) ∈ h) ∧
      look τ0 k'.pk = some tr ∧ look τ0 (bytesOf tr ++ M) = some μ ∧
      SeedT E τ0 (E.xa k.rho) μ (psiOf (g.bat R n) I) (wTrue E k g R x.cs n I) (o.map some) ∧
      L = (viewsOf E g.s R x.cs n).rows I (flatP o) := by
  obtain ⟨ω, t, h', cs, r, hR, s, tk, c, ld, m, k', d, M, e0, wh, tr, μ, o, ψ, p, al0, op0, ⟨l8, sm⟩, l1, l2, ⟨ol, pk⟩, rfl⟩ :=
    run_bat hI hb hw
  obtain ⟨⟨i0, _, v0, rfl, f0⟩, tru⟩ := some' hI hb s sm
  have ka0 := parent_key hI hb s p
  have e1 := keyAt_rho ka0
  rw [e1] at al0 ol pk
  obtain ⟨a, ka, -, a2, z, ft⟩ := entries_fit hI hb.1 r
  obtain rfl := a2 c
  obtain ⟨v1, -⟩ := vis_forms E R.K (g.s.yk n) (g.d n).sh ka z
  obtain ⟨-, pn, -⟩ := psi' hI hb (.inr ⟨_, f0⟩)
  have hl := hid_load E k (g.bat R n) (liveOf R x.cs) R.inX
  have hbt : g.hid k n = hidB k (g.bat R n).f (g.bat R n).K (liveOf R x.cs) R.inX (g.bat R n).xk (g.bat R n).d := hid_bat r c
  have eψ : ψ = psiOf (g.bat R n) I := by
    obtain ⟨kz, z', v⟩ := tru (.psi I M) rfl fun _ _ _ a _ => a
    unfold psiOf
    refine ext_getD 0 (by rw [l8, tab_len]) fun u hu => ?_
    have fp : (form E (g.hid k n) (hk k) (.psi I M)).p = tab 10 fun e => (g.hid k n).p (xb + 8192 * phNo I + e) := rfl
    rw [v u hu, (vis_forms E R.K (g.s.yk n) (g.d n).sh kz z').2.1]
    rw [l8] at hu
    rw [vadd_p (by rw [tab_len]; exact hu) (by rw [fp, tab_len]; exact hu), fp]
    simp only [tab_getD, if_pos hu]
    rw [hbt, Nat.add_assoc, hid_ex k _ _ _ ((ins_facts R).1 _ _ (by unfold Par.nph at pn; omega) hu)]; grind
  refine ⟨(loaded' hI hb s ld).1, i0, M, _, tr, μ, k', o, VH.tbl h', ka0, f0, fun b y e => s.subset (tbl_mem e), l1, l2,
    ⟨?_, fun u w y hw hy => ?_⟩, ?_⟩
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
    have aK : a < R.K := by rw [(hR.K_ok c).1]; exact nonce_lt (List.mem_of_getElem? ha)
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
  · show _ = withKits I (R.kits x.cs I) _
    rw [← tk, kits_take]

omit hI hb in
theorem tested_mono {h' : VH} (s : h' <:+ h) {I} (c : Tested (h'.Formed n) I) : Tested (h.Formed n) I :=
  let ⟨i, st, L, v, f⟩ := c; ⟨i, st, L, v, formed_mono s f⟩
theorem row' {i G I L} (hw : WL E cap h n i (.row G I L)) : G = R.partySlot i ∧ Tested (h.Formed n) I ∧
    ∀ o, (∀ j st L' v, h.Formed n j (.v st I L') v → L' = (viewsOf E g.s R x.cs n).rows I o) →
      L = (viewsOf E g.s R x.cs n).opens k (g.bat R n) I o := by
  obtain ⟨ω, t, h', cs, r, hR, s, tk, c, e, vs, l, sm, rfl⟩ := run_bat hI hb hw
  obtain ⟨⟨i0, _, v0, ⟨st0, L0, rfl⟩, f0⟩, tru⟩ := some' hI hb s sm
  refine ⟨e, ⟨i0, st0, L0, v0, f0⟩, fun o one => ?_⟩
  obtain ⟨-, i1, M, v1, -, -, -, o1, -, -, f1, -, -, -, ⟨ol, -⟩, e1⟩ := v' hI hb (.inr ⟨_, f0⟩)
  obtain ⟨sh, pn, -⟩ := psi' hI hb (.inr ⟨_, f1⟩)
  have rw0 : ∀ o, (viewsOf E g.s R x.cs n).rows I o = withKits I (R.kits x.cs I) o := fun _ => rfl
  have hl : o.length = 2 * (nonces I).length := by
    have := congrArg List.length ((one _ _ _ _ f0).symm.trans e1)
    rw [rw0, rw0, with_len, with_len, pairs_len] at this
    unfold wTrue at ol
    rw [List.length_map, List.length_map] at ol
    rw [this, ol]
  obtain ⟨kz, z, v⟩ := tru (.v (tab 2816 fun m => ((g.d n).sh m : FP)) I (withKits I (R.kits x.cs I) o)) rfl
    fun j _ v ⟨st, L', a⟩ f => by subst a; rw [one _ _ _ _ f, (v' hI hb (.inr ⟨_, f⟩)).1]; rfl
  have hbt : g.hid k n = hidB k (g.bat R n).f (g.bat R n).K (liveOf R x.cs) R.inX (g.bat R n).xk (g.bat R n).d := hid_bat r c
  have TK := T_le hR c
  have hv := hid_v E k (g.bat R n) (liveOf R x.cs) R.inX I (withKits I (R.kits x.cs I) o) fun y hy => by
    have m1 := mem_rows sh pn hl hy
    have m2 := mem_kits m1.2
    have := nonce_lt m1.1
    exact ⟨by show y.1 < R.K; rw [(hR.K_ok c).1]; exact this, by omega, by omega, m2.2⟩
  have : vs = (withKits I (R.kits x.cs I) o).map fun y => (g.bat R n).v k y.1 y.2.1 y.2.2 :=
    ext_getD 0 (by rw [l, List.length_map, with_len, hl]) fun u hu => by
    rw [v u hu, hbt, (vis_forms E R.K (g.s.yk n) (g.d n).sh kz z).2.2.1]
    rw [l, ← hl, ← with_len I (R.kits x.cs I) o] at hu
    rw [show (fun m => (((g.d n).sh m : Nat) : FP)) = fun m => (((g.bat R n).d.sh m : Nat) : FP) from rfl, hv,
      vadd_p (by rw [List.length_map]; exact hu) (by rw [List.length_map]; exact hu), map_getD _ _ hu]
    grind
  rw [← kits_take, tk, ← with_sides (I := I) (c := o) (by rw [hl, kits_length sh pn]), this, List.zip_map']; rfl
theorem chk' {i G I l ys} (hw : WL E cap h n i (.chk G I l ys)) : G = R.partySlot i ∧ l < (nonces I).length ∧ Tested (h.Formed n) I := by
  obtain ⟨ω, t, h', cs, r, hR, s, tk, c, e, lt, f⟩ := run_bat hI hb hw
  exact ⟨e, lt, tested_mono s f⟩
theorem key' {i I l y} (hw : WL E cap h n i (.key I l y)) : l < 2 * (nonces I).length ∧ Tested (h.Formed n) I := by
  obtain ⟨ω, t, h', cs, r, hR, s, tk, c, lt, f⟩ := run_bat hI hb hw
  exact ⟨lt, tested_mono s f⟩
theorem ready' {i w} (hw : WL E cap h n i w) (nl : w.lin = false) : i ∈ R.hon R.S ∧ AllPassed h R n := by
  have fv : ∀ {i st I L}, WL E cap h n i (.v st I L) → AllPassed h R n := fun hw => by
    obtain ⟨ω, t, h', cs, r, hR, s, tk, c, ld, -⟩ := run_bat hI hb hw
    exact (loaded' hI hb s ld).2
  have ft : ∀ {I}, Tested (h.Formed n) I → AllPassed h R n := fun ⟨_, _, _, v, f⟩ => fv (.inr ⟨v, f⟩)
  refine ⟨?_, ?_⟩
  · obtain ⟨h', R', cs, -, -, p, -⟩ := hw.elim hI.1.legal
    obtain ⟨-, c, ω, t, r⟩ := hb
    have := passed_hon hI.1 r p
    rwa [if_neg (by rw [c]; decide)] at this
  · cases w with
    | psi I M =>
      obtain ⟨ω, t, h', cs, r, hR, s, tk, ⟨c, st, ld⟩, -⟩ := run_bat hI hb hw
      exact (loaded' hI hb s ld).2
    | v => exact fv hw
    | row => exact ft (row' hI hb hw).2.1
    | chk => exact ft (chk' hI hb hw).2.2
    | key => exact ft (key' hI hb hw).2
    | _ => cases nl

theorem vis' (hp : AllPassed h R n) : (viewsOf E g.s R x.cs n).Ok (g.bat R n) ∧ ∀ i ∈ R.hon R.S,
    g.tout k n i = (viewsOf E g.s R x.cs n).out k (g.bat R n) i ∧ g.tkey k n i = (viewsOf E g.s R x.cs n).key k i := by
  obtain ⟨hn, c, ω, t, r⟩ := hb
  have hB := hI.1
  have hR := ok_of_run hB r
  obtain ⟨o1, -, a, fa, -, a2⟩ := hI.2.kb n hn R ω t x r
  have js : ∀ i ∈ R.hon R.S, (t.join i).isSome ∧ (t.tr i).length = R.stop i := fun i hi =>
    let ⟨cs, p⟩ := hp i hi; let ⟨a, _, b, _⟩ := (hB.pass n R ω t _ r i cs).1 p; ⟨a, b⟩
  have z : ∀ m, 2816 ≤ m → a.p m = 0 := fun m m1 => by rw [(a2 c).1]; exact if_neg (by omega)
  have hi0 : ∀ i ∈ R.hon R.S, ∀ l ∈ R.hon R.S, ∀ m, m % 8192 / 60 = l.val → (g.s.v.out n i).p (pd + m) = 0 := fun i hi l hl m e => by
    have hm : pv ≤ pd + m := by unfold pv pd; omega
    have mv : x.mv.p (pd + m) = 0 := by
      refine Fit.unique (hon_distP hR) (hon_len hR) (((fitS_at hR.S_cor (R.hon R.S) x.mv).1 _).congr fun i _ => ?_)
        (z (pd + m) (by unfold pd; omega) ▸ fa.1 (pd + m))
      show _ + _ = _
      rw [out_high c ω t x.cs i hm]; grind
    obtain ⟨cs, p⟩ := hp i hi
    obtain ⟨J, eJ⟩ := Option.isSome_iff_exists.1 (js i hi).1
    rw [o1 i cs p]
    show (R.outAt ω t x.cs i).p _ + x.mv.p _ * _ + (if R.kind = .batch then _ else 0) = 0
    rw [out_high c ω t x.cs i hm, mv, if_pos c, viewAt_some eJ, row_zero _ J (mem_hon.1 hl).2 _ e]; grind
  refine ⟨⟨set_facts hR, ⟨List.nodup_range.filter _, fun u m => ⟨List.mem_range.1 (List.mem_filter.1 m).1, (List.mem_filter.1 m).2⟩⟩,
    ins_facts R, fun m m1 m2 => ?_, fun i hi l hl p u hp hu => ?_⟩, fun i hi => ⟨?_, ?_⟩⟩
  · refine (z m m1 ▸ fa.1 m).congr fun i hi => ?_
    obtain ⟨cs, p⟩ := hp i hi
    show (g.s.v.out n i).p m = _
    rw [o1 i cs p]; show _ + _ = _; rw [(priv_low R _ i).1 m m2]; grind
  · have := hR.S_old l (mem_hon.1 hl).1
    have q : ∀ a, (8192 * a + (60 * l.val + u)) % 8192 / 60 = l.val := fun a => by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    exact ⟨hi0 i hi l hl _ (by rw [Nat.add_assoc]; exact q p),
      hi0 i hi l hl _ (by rw [show 262144 + 8192 * p + 60 * l.val + u = 8192 * (32 + p) + (60 * l.val + u) by omega]; exact q _)⟩
  · obtain ⟨J, eJ⟩ := Option.isSome_iff_exists.1 (js i hi).1
    have lk := (hB.eng n R ω t _ r).link i (mem_hon.1 hi).1 J eJ c (by have := stop_ge R i; have := (js i hi).2; omega)
    have e : dpr R ω t (g.lt n) i = ⟨privAt (g.bat R n).st (g.bat R n).H i, fun _ => 0⟩ :=
      Sec.ext' (dpr_eq c eJ (mem_hon.1 hi).2 lk _) (dpr_low R ω t _ i).2
    unfold G2.tout
    simp only [r, hn, if_true]
    rw [e, hid_bat r c]; rfl
  · unfold G2.tkey; simp only [r, hn, if_true]; rfl

end E2E.PB.Tr
