import Model.AB.Kit
/-! Openings in a batch of the line are true. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast
open E2E.PB.Tr (tab_len tab_getD ext_getD vadd_p vadd_q longP_true longQ_true hon_ne hon_distP flat_len flat_getD map_getD nonce_lt)
attribute [local irreducible] tab

theorem wc_pub (R : Par) (C : Id → Bool) : (withC R C).valid = R.valid ∧ ∀ A, wpub A (withC R C) = wpub A R := ⟨rfl, fun _ => rfl⟩
theorem wc_kit (R : Par) (C : Id → Bool) : (withC R C).kits = R.kits ∧ (withC R C).nph = R.nph := ⟨rfl, rfl⟩
variable {c : Cx} {h : VHA} {s : S1} {σ : SE} {z : c.Z} {τ : Tb}
abbrev WB (c : Cx) (g : VH) (n : Nat) (i : Id) (w : What) : Prop := Legal c.E g c.cap (.form n i w) ∨ ∃ v, g.Formed n i w v
/-- What the batch n has loaded. -/
def Ld (c : Cx) (g : VH) (s : S1) (σ : SE) (z : c.Z) (n : Nat) (r : VS) : Prop := ∃ m k' x, g.Parent n m k' (σ.par n).2 ∧
  z.1.h.kr.e = some x ∧ k' = c.k.key c.E x ∧ FitS r.1.R.f olds (sto c.k z (σ.par n)) (kap c.k x) ∧
  ∀ i ∈ r.1.R.S, ∀ src, g.Joined n i src → (s.v.key n i).sec = sto c.k z (σ.par n) i
variable (A : At c h s σ z τ) {n b : Nat} {r : VS} {c0 B V} (e : s.runs[n]? = some r) (hB : Bat c.E c.k σ z n b r c0 B V)
include A e hB
theorem tb_pass {i cs} (p : (flat h).Passed n i cs) : i ∈ r.1.R.S ∧ (∃ src, (flat h).Joined n i src) ∧
    s.v.out n i = (r.2.O i).add (r.2.W i) ∧ cs.take (r.1.R.k + 6) = c0 := by
  have nr : r.1.R.kind ≠ .reshare := by rw [hB.kind]; decide
  have ro := A.base.run n r e
  obtain ⟨a, a', d⟩ := ro.pass i cs p
  rw [if_neg nr] at a
  rcases d with d | ⟨d, d'⟩
  · rw [ro.md.1 nr] at d; cases d
  · rw [if_neg nr, hB.cs] at d'
    exact ⟨a, a', by rw [d, outV, if_neg nr], (Option.some.inj d').symm⟩
theorem tb_run {i w} (hw : WB c (flat h) n i w) : ∃ g' C cs, Le g' (flat h) ∧ (withC r.1.R C).Ok ∧ (flat h).Passed n i cs ∧
    cs.take (r.1.R.k + 6) = c0 ∧ LegalForm c.E g' (withC r.1.R C) n i cs w := by
  have pr : (flat h).pars[n]? = some r.1.R := by rw [← A.base.pars, List.getElem?_map, e]; rfl
  rcases hw with ⟨-, -, -, R, cs, a, p, l⟩ | ⟨v, f⟩
  · rw [pr] at a; cases a
    exact ⟨_, r.1.R.C, cs, .refl _, A.hs.ok n _ pr, p, (tb_pass A e hB p).2.2.2, l⟩
  · obtain ⟨g', R', R, cs, le, a, w, ok, p, l⟩ := A.hs.formed n i _ v f
    rw [pr] at a; cases a
    have : R' = withC r.1.R R'.C := by rw [w.1]; rfl
    rw [this] at ok l
    exact ⟨g', _, cs, le, ok, p, (tb_pass A e hB p).2.2.2, l⟩
theorem tb_psi {i I M} (hw : WB c (flat h) n i (.psi I M)) : Shape I ∧ phNo I < r.1.R.nph c0 ∧ Fresh ((flat h).Formed n) I M := by
  obtain ⟨g', C, cs, -, -, -, tk, -, sh, pn, -⟩ := tb_run A e hB hw
  refine ⟨sh, by rw [← tk, PB.Tr.nph_take, ← (wc_kit _ C).2]; exact pn, ?_⟩
  rcases hw with ⟨-, -, -, _, _, -, -, -, -, -, u⟩ | ⟨v, f⟩
  · exact u
  · exact A.hs.fresh n i I M v f
omit A e in
theorem tb_partySlot (C i) : (withC r.1.R C).partySlot i = V.partySlot B i := by unfold Par.partySlot Views.partySlot; rw [hB.dim.1, hB.pub.1]; rfl
omit A e hB in
theorem tb_tested {g' g : VH} (le : Le g' g) {I} (t : Tested (g'.Formed n) I) : Tested (g.Formed n) I :=
  let ⟨i, st, L, v, f⟩ := t; ⟨i, st, L, v, le.formed f⟩
theorem tb_chk {i G I l ys} (hw : WB c (flat h) n i (.chk G I l ys)) : G = V.partySlot B i ∧ l < (nonces I).length ∧ Tested ((flat h).Formed n) I := by
  obtain ⟨g', C, cs, le, -, -, -, -, a, lt, f⟩ := tb_run A e hB hw
  exact ⟨a.trans (tb_partySlot hB C i), lt, tb_tested le f⟩
theorem tb_gate {i I l y} (hw : WB c (flat h) n i (.key I l y)) : l < 2 * (nonces I).length ∧ Tested ((flat h).Formed n) I := by
  obtain ⟨g', C, cs, le, -, -, -, -, lt, f⟩ := tb_run A e hB hw
  exact ⟨lt, tb_tested le f⟩
variable (ld : Ld c (flat h) s σ z n r)
include ld
omit e hB in
theorem tb_key {g' m k' d} (le : Le g' (flat h)) (p : g'.Parent n m k' d) : ∃ x, z.1.h.kr.e = some x ∧ k' = c.k.key c.E x :=
  let ⟨_, _, x, q, a, a', _⟩ := ld; ⟨x, a, (A.hs.par1 _ _ _ _ _ _ _ (le.parent p) q).2.1.trans a'⟩
theorem tb_load {i ρ K} (hw : WB c (flat h) n i (.load ρ K)) : ρ = c.k.rho ∧ K = 32 := by
  obtain ⟨g', C, cs, le, ok, -, -, kb, a, m, k', d, p, rfl⟩ := tb_run A e hB hw
  obtain ⟨x, -, rfl⟩ := tb_key A ld le p
  exact ⟨rfl, a.trans (ok.K_ok kb).1⟩
/-- Entries at any places fit the form on the secrets. -/
theorem tb_fit : ∃ yk ka, V.kn = knOf (c.E.xa c.k.rho) yk r.1.R c0 ∧ (∀ m, Sec.p ka m = 0) ∧ ∀ (H : List Id) w (en : Id → Vec),
    (∀ i ∈ H, (flat h).Formed n i w (en i)) → w.flat → ∀ u,
      Fit ptP r.1.R.f H (fun i => (en i).p.getD u 0)
        ((vadd (form c.E (visB 32 yk B.d.sh) ka w) (form c.E (hidB c.k B.f B.K V.live V.ins B.xk B.d) (hk c.k) w)).p.getD u 0) ∧
      Fit ptQ r.1.R.f H (fun i => (en i).q.getD u 0)
        ((vadd (form c.E (visB 32 yk B.d.sh) ka w) (form c.E (hidB c.k B.f B.K V.live V.ins B.xk B.d) (hk c.k) w)).q.getD u 0) := by
  obtain ⟨yk, kn, fo⟩ := hB.fit
  obtain ⟨-, -, x, -, -, -, fk, ks⟩ := ld
  refine ⟨yk, shiftS x, kn, fun _ => rfl, fun H w en he hf u => ?_⟩
  have key : ∀ i ∈ H, i ∈ olds ∧ en i = form c.E (r.2.O i) (sto c.k z (σ.par n) i) w := fun i hi => by
    obtain ⟨g', C, cs, -, ok, p, -, l⟩ := tb_run A e hB (.inr ⟨_, he i hi⟩)
    obtain ⟨iS, ⟨src, jn⟩, o, -⟩ := tb_pass A e hB p
    have lw := (A.base.run n r e).low i
    refine ⟨by have := ok.S_old i iS; simp [olds, this], ?_⟩
    rw [A.base.form n i w _ (he i hi), o, ks i iS src jn]
    exact PB.form_low c.E _ (fun m hm => by show _ + _ = _; rw [lw.1 m hm]; grind)
      (funext fun m => by show _ + _ = _; rw [lw.2.1 m]; grind) w hf (PB.low_of_legal ok l)
  have := PB.form_fit c.E fo fk w hf u
  rw [show kap c.k x = (shiftS x).add (hk c.k) from PB.Tr.Sec.ext' (fun _ => by show _ + _ = _ + _; grind) fun _ => by show _ + _ = _ + _; grind,
    PB.form_add _ _ _ _ _ _ hf] at this
  have sub : H ⊆ olds := fun i hi => (key i hi).1
  exact ⟨(this.1.subset sub).congr fun i hi => by rw [(key i hi).2], (this.2.subset sub).congr fun i hi => by rw [(key i hi).2]⟩
theorem tb_loaded {g' C st} (le : Le g' (flat h)) (ok : (withC r.1.R C).Ok) (l : Loaded g' (withC r.1.R C) n st) :
    st = tab 2816 fun m => (B.d.sh m : FP) := by
  obtain ⟨ρ, en, al, op⟩ := l
  obtain ⟨yk, ka, -, z0, ft⟩ := tb_fit A e hB ld
  obtain ⟨v1, -⟩ := PB.vis_forms c.E 32 yk B.d.sh ka z0
  obtain ⟨i0, hi0⟩ := hon_ne ok
  obtain ⟨rfl, eK⟩ := tb_load A e hB ld (.inr ⟨_, le.formed (al i0 hi0)⟩)
  have hl := PB.hid_load c.E c.k B V.live V.ins
  obtain ⟨l, v⟩ := longP_true ok (fun u => (ft _ _ en (fun i hi => le.formed (al i hi)) rfl u).1) op
  refine ext_getD 0 (by rw [l, tab_len]) fun u hu => ?_
  rw [l] at hu
  rw [v u hu, eK, v1, show What.load c.k.rho 32 = .load c.k.rho B.K by rw [hB.dim.2.1], hl,
    vadd_p (by rw [tab_len]; exact hu) (by rw [tab_len]; exact hu)]
  simp only [tab_getD, if_pos hu]; grind
/-- Values that are read on more than f entries of the form w are the true ones. -/
theorem tb_some {g' C} (le : Le g' (flat h)) (ok : (withC r.1.R C).Ok) {P : What → Prop} {out : List FP} (x : Some g' (withC r.1.R C) n P out) :
    (∃ i w v, P w ∧ (flat h).Formed n i w v) ∧ ∀ w : What, w.flat → (∀ i w' v, P w' → (flat h).Formed n i w' v → w' = w) →
      ∃ yk, ∃ ka : Sec, (∀ m, ka.p m = 0) ∧ ∀ u, u < out.length → out.getD u 0 =
        (vadd (form c.E (visB 32 yk B.d.sh) ka w) (form c.E (hidB c.k B.f B.K V.live V.ins B.xk B.d) (hk c.k) w)).p.getD u 0 := by
  obtain ⟨en, H, nd, sub, len, al, op⟩ := x
  obtain ⟨yk, ka, -, z0, ft⟩ := tb_fit A e hB ld
  refine ⟨?_, fun w hw one => ⟨yk, ka, z0, fun u hu => ?_⟩⟩
  · obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (show 0 < H.length by omega)
    obtain ⟨w, a, f⟩ := al i hi
    exact ⟨i, w, _, a, le.formed f⟩
  · refine Fit.unique ((hon_distP ok).subset nd sub) len (op u hu) (ft H w en (fun i hi => ?_) hw u).1
    obtain ⟨w', a, f⟩ := al i hi
    exact one i w' _ a (le.formed f) ▸ le.formed f
omit A e ld in
theorem tb_rows (I o) : V.rows I o = withKits I (r.1.R.kits c0 I) o := by unfold Views.rows Par.kits; rw [hB.pub.2.1]
theorem tb_v {i st I L} (hw : WB c (flat h) n i (.v st I L)) :
    st = (tab 2816 fun m => (B.d.sh m : FP)) ∧ ∃ i' M v tr μ x, ∃ o : List (Sig.NP Int × Sig.NP Int), z.1.h.kr.e = some x ∧
      (flat h).Formed n i' (.psi I M) v ∧ look τ (c.k.key c.E x).pk = some tr ∧ look τ (bytesOf tr ++ M) = some μ ∧
      SeedT c.E τ (c.E.xa c.k.rho) μ (psiOf B I) ((nonces I).map fun a m => B.w c.E c.k a m + V.kn a m) (o.map some) ∧
      L = V.rows I (flatP o) := by
  obtain ⟨g', C, cs, le, ok, -, tk, kb, lo, m, k', d, M, e0, wh, tr, μ, o, ψ, p, al0, op0, ⟨l8, sm⟩, l1, l2, ⟨ol, pk⟩, rfl⟩ :=
    tb_run A e hB hw
  obtain ⟨⟨i0, _, v0, rfl, f0⟩, tru⟩ := tb_some A e hB ld le ok sm
  obtain ⟨x, kx, rfl⟩ := tb_key A ld le p
  have e1 : (c.k.key c.E x).ρ = c.k.rho := rfl
  have eK : (withC r.1.R C).K = 32 := (ok.K_ok kb).1
  rw [e1] at al0 ol pk
  rw [eK] at al0 op0
  have ext : PB.Rf.Ext g'.tbl τ := fun b y q => A.f.tbl b y (le.mem _ _ nofun (PB.tbl_mem q))
  obtain ⟨yk, ka, kn, z0, ft⟩ := tb_fit A e hB ld
  obtain ⟨v1, -⟩ := PB.vis_forms c.E 32 yk B.d.sh ka z0
  obtain ⟨-, pn, -⟩ := tb_psi A e hB (.inr ⟨_, f0⟩)
  have hl := PB.hid_load c.E c.k B V.live V.ins
  have eψ : ψ = psiOf B I := by
    obtain ⟨yz, kz, z', v⟩ := tru (.psi I M) rfl fun _ _ _ a _ => a
    unfold psiOf
    refine ext_getD 0 (by rw [l8, tab_len]) fun u hu => ?_
    have fp : ∀ y : Sec, (form c.E y (hk c.k) (.psi I M)).p = tab 10 fun e => y.p (xb + 8192 * phNo I + e) := fun _ => rfl
    rw [v u hu, (PB.vis_forms c.E 32 yz B.d.sh kz z').2.1]
    rw [l8] at hu
    rw [vadd_p (by rw [tab_len]; exact hu) (by rw [fp, tab_len]; exact hu), fp]
    simp only [tab_getD, if_pos hu]
    rw [Nat.add_assoc, PB.hid_ex c.k _ _ _ (by
      rw [hB.pub.2.2.2]; exact (PB.Tr.ins_facts r.1.R).1 _ _ (by unfold Par.nph at pn; omega) hu)]; grind
  refine ⟨tb_loaded A e hB ld le ok lo, i0, M, _, tr, μ, x, o, kx, f0, ext _ _ l1, ext _ _ l2,
    PB.Rf.SeedT.ext ext ⟨?_, fun u w y hw hy => ?_⟩, ?_⟩
  · rw [List.length_map, ol, List.length_map, List.length_map]
  · rw [List.getElem?_map] at hw hy
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hw
    obtain ⟨y0, hy0, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨dd, ys, d1, d2, d3⟩ := pk u _ y0 (by rw [List.getElem?_map, ha]; rfl) hy0
    refine ⟨dd, ys, eψ ▸ d1, ?_⟩
    rw [PB.Tr.pickPts_congr (wt' := wShift (c.E.xa c.k.rho) (wFull (c.E.xa c.k.rho) (withC r.1.R C) cs wh a) dd) _ _ fun i' j' hi' hj' => ?_]
    · exact ⟨d2, d3⟩
    obtain ⟨l, v⟩ := longQ_true ok (fun u => (ft _ _ e0 (fun i hi => le.formed (al0 i hi)) rfl u).2) op0
    have aK : a < 32 := nonce_lt (List.mem_of_getElem? ha)
    have hm : 256 * i' + j' < 1536 := by omega
    have hu : 1536 * a + (256 * i' + j') < 1536 * 32 := by omega
    have ia : (List.range 32)[a]? = some a := by rw [List.getElem?_range aK]
    unfold wShift
    refine congrArg (fun y : Fq => Sig.Pack.rd ((y + _).val : Int)) ?_
    rw [kn]
    unfold wFull knOf
    rw [v _ hu, v1, show What.load c.k.rho 32 = .load c.k.rho B.K by rw [hB.dim.2.1], hl]
    unfold wsOf
    rw [hB.dim.2.1, vadd_q (by rw [flat_len, List.length_range]; exact hu) (by rw [flat_len, List.length_range]; exact hu),
      flat_getD 1536 _ 0 _ ia hm, flat_getD 1536 _ 0 _ ia hm, (wc_pub _ C).2, ← PB.Tr.wpub_take (cs := cs), tk]
    grind
  · rw [tb_rows hB, ← tk, PB.Tr.kits_take, (wc_kit _ C).1]
theorem tb_row {i G I L} (hw : WB c (flat h) n i (.row G I L)) : G = V.partySlot B i ∧ Tested ((flat h).Formed n) I ∧
    ∀ o, (∀ j st L' v, (flat h).Formed n j (.v st I L') v → L' = V.rows I o) → L = V.opens c.k B I o := by
  obtain ⟨g', C, cs, le, ok, -, tk, kb, a, vs, l, sm, rfl⟩ := tb_run A e hB hw
  obtain ⟨⟨i0, _, v0, ⟨st0, L0, rfl⟩, f0⟩, tru⟩ := tb_some A e hB ld le ok sm
  refine ⟨a.trans (tb_partySlot hB C i), ⟨i0, st0, L0, v0, f0⟩, fun o one => ?_⟩
  obtain ⟨-, i1, M, v1, -, -, -, o1, -, f1, -, -, ⟨ol, -⟩, e1⟩ := tb_v A e hB ld (.inr ⟨_, f0⟩)
  obtain ⟨sh, pn, -⟩ := tb_psi A e hB (.inr ⟨_, f1⟩)
  have hl : o.length = 2 * (nonces I).length := by
    have := congrArg List.length ((one _ _ _ _ f0).symm.trans e1)
    rw [tb_rows hB, tb_rows hB, PB.Tr.with_len, PB.Tr.with_len, PB.Tr.pairs_len] at this
    rw [List.length_map, List.length_map] at ol
    rw [this, ol]
  obtain ⟨yz, kz, z0, v⟩ := tru (.v (tab 2816 fun m => (B.d.sh m : FP)) I (withKits I (r.1.R.kits c0 I) o)) rfl
    fun j _ v ⟨st, L', a⟩ f => by subst a; rw [one _ _ _ _ f, (tb_v A e hB ld (.inr ⟨_, f⟩)).1, tb_rows hB]
  have TK : r.1.R.T ≤ 80 := (PB.Tr.T_le ok kb).2
  have hv := PB.hid_v c.E c.k B V.live V.ins I (withKits I (r.1.R.kits c0 I) o) fun y hy => by
    have m1 := PB.Tr.mem_rows sh pn hl hy
    have m2 := PB.Tr.mem_kits m1.2
    have := nonce_lt m1.1
    exact ⟨by rw [hB.dim.2.1]; exact this, by omega, by omega, by rw [hB.pub.2.2.1]; exact m2.2⟩
  have : vs = (withKits I (r.1.R.kits c0 I) o).map fun y => B.v c.k y.1 y.2.1 y.2.2 :=
    ext_getD 0 (by rw [l, List.length_map, PB.Tr.with_len, hl]) fun u hu => by
    rw [v u hu, (PB.vis_forms c.E 32 yz B.d.sh kz z0).2.2.1]
    rw [l, ← hl, ← PB.Tr.with_len I (r.1.R.kits c0 I) o] at hu
    rw [hv, vadd_p (by rw [List.length_map]; exact hu) (by rw [List.length_map]; exact hu), map_getD _ _ hu]
    grind
  rw [(wc_kit _ C).1, ← PB.Tr.kits_take, tk, ← PB.Tr.with_sides (I := I) (c := o) (by rw [hl, PB.Tr.kits_length sh pn]), this,
    List.zip_map', Views.opens, tb_rows hB]

end E2E.AB
