import Sylvanite.Proof.Impl.NizkPkMath
import Sylvanite.Proof.Impl.NizkPkForm
import Sylvanite.Proof.Impl.NizkDecsBase
/-! `pk_forms` returns the batched forms of the key proof. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Math.PkCert KeyLayout
variable {P : Params} {z : zq.Zq} {t : ntt.Ntt} {p : nizk_pk.ParamsPk}

theorem pk_forms_loop_spec (st : nizk_pk.PkStmt) (zv : Slice U64) (xs g0 : alloc.vec.Vec VecU)
    (Q : ℕ → VecU → U64 → Prop) (hx : xs.val.length = p.b.rho.val) (hg : g0.val.length = p.b.rho.val)
    (hf : ∀ j < p.b.rho.val, nizk_pk.pk_form z t p st xs.val[j]!.deref g0.val[j]!.deref zv ⦃ co tv => Q j co tv ⦄)
    (co : alloc.vec.Vec VecU) (ts : VecU) (h1 : co.val = []) (h2 : ts.val = []) :
    nizk_pk.pk_forms_loop z t p.b.decs p.b.k p.b.m p.b.rho p.b.dq1 p.b.nq p.b.tk p.b.tq p.b.kinv p.b.quad
      p.guard p.deg p.s p.n p.m p.tau p.nel p.bo p.nc p.groups p.cos p.bd p.hinv st zv xs g0 co ts 0#usize
      ⦃ co ts => co.val.length = p.b.rho.val ∧ ts.val.length = p.b.rho.val ∧
        ∀ j < p.b.rho.val, Q j co.val[j]! ts.val[j]! ⦄ := by
  unfold nizk_pk.pk_forms_loop
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec VecU × VecU × Usize) => p.b.rho.val - x.2.2.val)
    (fun x => x.2.2.val ≤ p.b.rho.val ∧ x.1.val.length = x.2.2.val ∧ x.2.1.val.length = x.2.2.val ∧
      ∀ j < x.2.2.val, Q j x.1.val[j]! x.2.1.val[j]!)
  · rintro ⟨c, s, j⟩ ⟨i1, i2, i3, i4⟩
    dsimp only at i1 i2 i3 i4 ⊢
    unfold nizk_pk.pk_forms_loop.body
    split
    · have hj : j.val < p.b.rho.val := by scalar_tac
      step with vidx_spec as ⟨a, ha⟩
      step with vidx_spec as ⟨b, hb⟩
      subst ha hb
      have := hf j hj
      step with this as ⟨c1, t1, hq⟩
      step as ⟨c2, hc⟩
      step as ⟨s2, hs⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by simp [hc, hj1, i2], by simp [hs, hj1, i3], fun k hk => ?_, by omega⟩
      rw [hc, hs]
      by_cases e : k < j.val
      · have := i4 k e
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_append_left, i2, i3, e] using this
      · have : k = j.val := by omega
        subst this
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_append_right, i2, i3] using hq
    · have : j.val = p.b.rho.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨by omega, by omega, this ▸ i4⟩
  · simp [h1, h2]

theorem pkFormsOk {c : KeyCfg P} (h : Zq.WF z P.q) (ht : Ntt.Does t z P.q c.C.logN c.ψ) (hp : ParamsPk.Rep z p c)
    {St : Type} {key : St → P.FullKey} {s : St} {st : nizk_pk.PkStmt} (hs : KeyRepPk c.toKeyLayout st (key s))
    {T : TailB (ZMod P.q) St (Raw c.B) (Fin c.nc) (Fin c.nr) c.nr c.k c.l c.η (c.J + 0) c.ρ c.nb c.dq}
    (hf : T.front = Front.ofProj c.guard c.noProj) (hqd : T.quad = c.quad key)
    (hd : T.decβ = Raw.mat P.q c.bits c.ρ finSumFinEquiv) : PkFormsOk z t p st T s := by
  intro hh r zv x₁ zf hr hz
  obtain ⟨logq, ψq, hb⟩ := hp.b
  have hl := hp.lay
  have hρ := hp.tail.1
  have hnc := hl.nc
  have hB := hp.blocks
  have um := usize_max_ge
  unfold nizk_pk.pk_forms
  step with dtag_spec hb.decs as ⟨tg, htg⟩
  · simp [tags.N_CHAL]
  have hm : p.b.rho.val * p.nc.val ≤ Usize.max := by rw [hρ, hnc]; omega
  step as ⟨n, hn⟩
  rw [hρ, hnc] at hn
  have e5 : tags.N_CHAL.val = 5 := by simp [tags.N_CHAL]
  rw [e5] at htg
  have hx : chalX c.B (Decs.dom p.b.decs) 2 (digestV hh) = rawChal (Decs.dom p.b.decs) c.B 2 (digestV hh) :=
    oracle_chal _ _ (by norm_num) hb.decs.blocks.2.2
  step with uniform_chal_spec h tg hh n (B := c.B) htg (by norm_num) (by rw [hn]; exact hB.1) hb.decs.blocks.2.2
    as ⟨o, ho⟩
  rw [hx, hd]
  simp only [Raw.mat]
  rw [hp.bits] at ho
  have hn' : n.val = c.ρ * (c.J + 0 + c.nc) := hn
  generalize rawChal (Decs.dom p.b.decs) c.B 2 (digestV hh) = X at ho
  have ho' : Option.Rel (fun (v : VecU) f => IsVec P.q (c.ρ * (c.J + 0 + c.nc)) v.val (ext0 f)) o
      (X.unif P.q c.bits (c.ρ * (c.J + 0 + c.nc))) := by rw [← hn']; exact ho
  clear ho
  generalize X.unif P.q c.bits (c.ρ * (c.J + 0 + c.nc)) = U at ho'
  cases ho' with
  | none => simp
  | @some v f hv =>
    simp only [Option.map_some]
    step with cut_spec (q := P.q) v.deref 0#usize p.b.rho p.nc (by simpa using hv) (by rw [hρ, hnc]; simp)
      as ⟨xs, hxs⟩
    rw [hρ, hnc] at hxs
    replace hxs : IsMat P.q c.ρ (c.J + c.nc) xs.val fun i j => ext0 f (i * (c.J + c.nc) + j) :=
      hxs.congr fun i _ j _ => by simp
    have hJ := hl.small
    step with transposed_spec h p.guard r xs.deref 0#usize hp.guard hr (by rw [val_deref]; exact hxs)
      (by have := hb.rho; omega) (by rw [hl.guard.1]; simp) (by rw [hl.guard.1]; simp; omega) as ⟨g0, hg⟩
    rw [hl.guard.1, hl.guard.2.1] at hg
    have hform := fun j (hj : j < p.b.rho.val) => pk_form_spec h ht hl hs xs.val[j]!.deref g0.val[j]!.deref zv
      (by rw [val_deref]; exact hxs.row j (by omega)) (by rw [val_deref]; exact hg.row j (by omega)) hz
    have hloop := pk_forms_loop_spec st zv xs g0 _ (hxs.len.trans hρ.symm) (hg.len.trans hρ.symm) hform
      (alloc.vec.Vec.with_capacity _ p.b.rho) (alloc.vec.Vec.with_capacity _ p.b.rho) rfl rfl
    obtain ⟨⟨co, ts⟩, e1, l1, l2, hq⟩ := WP.spec_imp_exists hloop
    simp only [e1, bind_tc_ok, WP.spec_ok]
    choose! cf hcf using hq
    have hql : p.b.quad.val.length = (quadTerms c.toKeyLayout).length := by rw [← hl.quad, List.length_map]
    have hβ : ∀ j : Fin c.ρ, ∀ u : Fin (c.J + 0) ⊕ Fin c.nc, f (finProdFinEquiv (j, finSumFinEquiv u)) =
        (fun i => ext0 f (j.val * (c.J + c.nc) + i)) (finSumFinEquiv u).val := fun j u => by
      have e : j.val * (c.J + c.nc) + (finSumFinEquiv u).val = (finProdFinEquiv (j, finSumFinEquiv u)).val := by
        simp only [finProdFinEquiv_apply_val, add_zero]; ring
      dsimp only
      rw [e, ext0, dif_pos (Fin.isLt _)]
    refine ⟨co, ts, cf, rfl, ⟨l1.trans hρ, fun j hj => by rw [hql]; exact (hcf j (by omega)).1⟩,
      ⟨l2.trans hρ, fun j hj => (hcf j (by omega)).2.1, fun j hj => ?_⟩, fun j R => ?_⟩
    · rw [ext0, dif_pos hj, formT_eq (xf := fun i => ext0 f (j * (c.J + c.nc) + i)) hf hqd (hβ ⟨j, hj⟩)]
      exact (hcf j (by omega)).2.2.2.2
    · obtain ⟨-, -, h3, h4, -⟩ := hcf j (by omega)
      rw [body_eq (xf := fun i => ext0 f (j.val * (c.J + c.nc) + i)) hl.ok hqd (hβ j) (cf := cf j)
        (formA_eq (xf := fun i => ext0 f (j.val * (c.J + c.nc) + i)) hf hqd (hβ j) h3) h4, hql]
      refine congrArg₂ (· + ·) rfl (sum_congr rfl fun u hu => congrArg₂ (· * ·) rfl ?_)
      have hu' : u < p.b.quad.val.length := by rw [hql]; exact mem_range.1 hu
      rw [← hl.quad]
      rw [getElem!_pos _ u (by simpa using hu'), getElem!_pos p.b.quad.val u hu', List.getElem_map, List.map_map]
      rfl

end Sylvanite.Impl
