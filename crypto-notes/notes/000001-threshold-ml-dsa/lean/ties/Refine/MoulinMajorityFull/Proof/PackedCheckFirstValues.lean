import Refine.MoulinMajorityFull.Proof.PackedCheckFirstCl
import Refine.MoulinMajorityFull.Proof.PackedCheckFirstLoops
import Refine.MoulinMajorityFull.Proof.PackedCheckFirstStep
import Refine.MoulinMajorityFull.Proof.PackedCheckOmega
import Refine.MoulinMajorityFull.Proof.PackedCheckWeightsAt
open moulin_majority_full.field
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

variable {Self : Type} {I : packed.claims.Reveals Self} {s : Self} {V : View}

theorem values_loop (hS : ShowsLaw I s V) {ρ σ : MoulinMajority.Check.Kp} {matrix : Array (Array U64 8#usize) 8#usize} (hm : MatrixOf matrix ρ)
    {k : ℕ} {c : Usize} (hc : 0 < c.val) {sh count pairs : Usize} (hsh : sh.val < V.shows)
    (hcount : count.val = V.values sh.val) (hcnt : count.val < 2 ^ 31) (hpairs : pairs.val = V.pairs sh.val) {kind : Kind}
    (hkind : kdOf kind = V.kind sh.val) (hsq : V.kind sh.val = .square → 0 < V.pairs sh.val) {q0 : Run} {x : secret.Secret (alloc.vec.Vec Kp)}
    {y : secret.Secret (alloc.vec.Vec field.Fp)} {rest weight unit : Kp} {claims : U64}
    {mixes : secret.Secret (alloc.vec.Vec Kp)} {mixed : Usize}
    (h0 : RunIs c.val ρ q0 x y rest weight unit claims mixes mixed)
    (hb : ∀ j ≤ count.val, (ValuesAt c.val ρ σ V k sh.val q0 j).x.length < 2 ^ 31 ∧
      (ValuesAt c.val ρ σ V k sh.val q0 j).y.length < 2 ^ 31 ∧ (ValuesAt c.val ρ σ V k sh.val q0 j).claims < 2 ^ 62 ∧
      (ValuesAt c.val ρ σ V k sh.val q0 j).mixed < 2 ^ 31) :
    packed.claims.first_part_loop0_loop1 I ⟨0#usize, count⟩ s c x y rest weight claims mixes mixed unit matrix sh kind count
      pairs ⦃ o => RunIs c.val ρ (ValuesAt c.val ρ σ V k sh.val q0 count.val) o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2.2.2.2
        o.2.2.2.2.1 o.2.2.2.2.2.1 o.2.2.2.2.2.2.1 ⦄ := by
  unfold packed.claims.first_part_loop0_loop1
  refine Check.span_loop _ (fun j (st : secret.Secret (alloc.vec.Vec Kp) × secret.Secret (alloc.vec.Vec field.Fp) ×
      Kp × Kp × U64 × secret.Secret (alloc.vec.Vec Kp) × Usize × Kp × Kind) =>
      st.2.2.2.2.2.2.2.2 = kind ∧ RunIs c.val ρ (ValuesAt c.val ρ σ V k sh.val q0 j) st.1 st.2.1 st.2.2.1 st.2.2.2.1
        st.2.2.2.2.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1) _ _ _ _ (by scalar_tac)
    ⟨rfl, by simpa [ValuesAt] using h0⟩ ?_ ?_
  · rintro i it it' ⟨xa, ya, ra, wa, ca, ma, na, ua, ka⟩ - hlt e1 ⟨hk, hR⟩
    dsimp only at hk hR
    subst hk
    have hi : i.val < V.values sh.val := by omega
    simp only [packed.claims.first_part_loop0_loop1.body, e1, bind_tc_ok]
    step with hS.v sh i hsh hi as ⟨v, hv⟩
    rw [valuesAt_succ]
    obtain ⟨bx, by', bc, bn⟩ := hb (i.val + 1) (by omega)
    rw [valuesAt_succ] at bx by' bc bn
    set q := ValuesAt c.val ρ σ V k sh.val q0 i.val with hq
    cases ka with
    | Masked =>
      have hK : V.kind sh.val = .masked := by rw [← hkind]; rfl
      rw [cl_masked hK] at bx by' bc bn ⊢
      simp only [List.foldl_cons, List.foldl_nil] at bx by' bc bn ⊢
      set cl : Cl := ⟨.masked, V.prods sh.val i.val, V.v sh.val i.val - V.out sh.val i.val, 0, V.out sh.val i.val⟩ with hcl
      have hpl : cl.pairs.length = V.pairs sh.val := by simp [hcl, View.prods]
      have bx' : q.x.length + V.pairs sh.val < 2 ^ 32 := by rw [step_x, List.length_append, List.length_map, hpl] at bx; omega
      have by'' : q.y.length + V.pairs sh.val < 2 ^ 32 := by rw [step_y, List.length_append, List.length_map, hpl] at by'; omega
      obtain ⟨⟨x1, y1⟩, exy, hxy⟩ := spec_imp_exists (pairs_loop0 hS hR.weight hsh hi hpairs (nx := q.x.length) (ny := q.y.length)
        (FX := fun e => (Run.step k c.val ρ (fun s => σ ^ (s + 1)) q cl).x.getD e 0)
        (FY := fun e => (Run.step k c.val ρ (fun s => σ ^ (s + 1)) q cl).y.getD e 0)
        (by rw [step_x]; exact tab_extend hR.x) (by rw [step_y]; exact tab_extend hR.y)
        (fun p hp => by rw [step_x]; exact prods_getD V sh.val i.val _ 0 hp q.x)
        (fun p hp => by rw [step_y]; exact prods_getD V sh.val i.val _ 0 hp q.y) bx' by'')
      obtain ⟨hx1, hy1⟩ := hxy
      simp only [exy, bind_tc_ok]
      step with hS.out sh i hsh as ⟨o, ho⟩
      step with fp_sub_spec v o hv.1 ho.1 as ⟨les, hles, eles⟩
      step with kp_scale_spec wa les hR.weight.1 hles as ⟨f1, hf1, ef1⟩
      step with kp_add_spec ra f1 hR.rest.1 hf1 as ⟨r1, hr1, er1⟩
      obtain ⟨w1, ew1, hw1⟩ := spec_imp_exists (under_mul hm hR.weight)
      simp only [ew1, bind_tc_ok]
      have hca : ca.val + 1 ≤ U64.max := by
        have h1 := hR.claims; rw [step_claims] at bc; have : U64.max = 2 ^ 64 - 1 := by scalar_tac
        omega
      step as ⟨c1, ec1⟩
      have hr1' : Check.Is4 r1 (q.rest + cl.add • ρ ^ (q.claims + 1)) := by
        refine ⟨hr1, ?_⟩
        rw [er1, ef1, eles, hR.rest.2, hv.2, ho.2, hR.weight.2]
      rw [← hpl] at hx1 hy1
      have hpv := plain_value (k := k) (f := fun s => σ ^ (s + 1)) (y := cl) (by simp [hcl]) hR hx1 hy1 hr1' hw1 ec1
      exact ⟨_, rfl, rfl, hpv⟩
    | Nx =>
      have hK : V.kind sh.val = .nx := by rw [← hkind]; rfl
      rw [cl_other (by rw [hK]; decide) (by rw [hK]; decide), hK] at bx by' bc bn ⊢
      simp only [List.foldl_cons, List.foldl_nil] at bx by' bc bn ⊢
      set cl : Cl := ⟨.nx, V.prods sh.val i.val, V.v sh.val i.val, V.zOf k sh.val i.val, V.out sh.val i.val⟩ with hcl
      have hpl : cl.pairs.length = V.pairs sh.val := by simp [hcl, View.prods]
      have bx' : q.x.length + V.pairs sh.val < 2 ^ 32 := by rw [step_x, List.length_append, List.length_map, hpl] at bx; omega
      have by'' : q.y.length + V.pairs sh.val < 2 ^ 32 := by rw [step_y, List.length_append, List.length_map, hpl] at by'; omega
      rw [loop2_eq]
      obtain ⟨⟨x1, y1⟩, exy, hxy⟩ := spec_imp_exists (pairs_loop0 hS hR.weight hsh hi hpairs (nx := q.x.length) (ny := q.y.length)
        (FX := fun e => (Run.step k c.val ρ (fun s => σ ^ (s + 1)) q cl).x.getD e 0)
        (FY := fun e => (Run.step k c.val ρ (fun s => σ ^ (s + 1)) q cl).y.getD e 0)
        (by rw [step_x]; exact tab_extend hR.x) (by rw [step_y]; exact tab_extend hR.y)
        (fun p hp => by rw [step_x]; exact prods_getD V sh.val i.val _ 0 hp q.x)
        (fun p hp => by rw [step_y]; exact prods_getD V sh.val i.val _ 0 hp q.y) bx' by'')
      obtain ⟨hx1, hy1⟩ := hxy
      simp only [exy, bind_tc_ok]
      step with kp_scale_spec wa v hR.weight.1 hv.1 as ⟨f1, hf1, ef1⟩
      step with kp_add_spec ra f1 hR.rest.1 hf1 as ⟨r1, hr1, er1⟩
      obtain ⟨w1, ew1, hw1⟩ := spec_imp_exists (under_mul hm hR.weight)
      simp only [ew1, bind_tc_ok]
      have hca : ca.val + 1 ≤ U64.max := by
        have h1 := hR.claims; rw [step_claims] at bc; have : U64.max = 2 ^ 64 - 1 := by scalar_tac
        omega
      step as ⟨c1, ec1⟩
      have hr1' : Check.Is4 r1 (q.rest + cl.add • ρ ^ (q.claims + 1)) := by
        refine ⟨hr1, ?_⟩
        rw [er1, ef1, hR.rest.2, hv.2, hR.weight.2]
      rw [← hpl] at hx1 hy1
      have hpv := plain_value (k := k) (f := fun s => σ ^ (s + 1)) (y := cl) (by simp [hcl]) hR hx1 hy1 hr1' hw1 ec1
      exact ⟨_, rfl, rfl, hpv⟩
    | Tie =>
      have hK : V.kind sh.val = .tie := by rw [← hkind]; rfl
      rw [cl_other (by rw [hK]; decide) (by rw [hK]; decide), hK] at bx by' bc bn ⊢
      simp only [List.foldl_cons, List.foldl_nil] at bx by' bc bn ⊢
      set cl : Cl := ⟨.tie, V.prods sh.val i.val, V.v sh.val i.val, V.zOf k sh.val i.val, V.out sh.val i.val⟩ with hcl
      have hpl : cl.pairs.length = V.pairs sh.val := by simp [hcl, View.prods]
      have bx' : q.x.length + V.pairs sh.val < 2 ^ 32 := by rw [step_x, List.length_append, List.length_map, hpl] at bx; omega
      have by'' : q.y.length + V.pairs sh.val < 2 ^ 32 := by rw [step_y, List.length_append, List.length_map, hpl] at by'; omega
      rw [loop3_eq]
      obtain ⟨⟨x1, y1⟩, exy, hxy⟩ := spec_imp_exists (pairs_loop0 hS hR.weight hsh hi hpairs (nx := q.x.length) (ny := q.y.length)
        (FX := fun e => (Run.step k c.val ρ (fun s => σ ^ (s + 1)) q cl).x.getD e 0)
        (FY := fun e => (Run.step k c.val ρ (fun s => σ ^ (s + 1)) q cl).y.getD e 0)
        (by rw [step_x]; exact tab_extend hR.x) (by rw [step_y]; exact tab_extend hR.y)
        (fun p hp => by rw [step_x]; exact prods_getD V sh.val i.val _ 0 hp q.x)
        (fun p hp => by rw [step_y]; exact prods_getD V sh.val i.val _ 0 hp q.y) bx' by'')
      obtain ⟨hx1, hy1⟩ := hxy
      simp only [exy, bind_tc_ok]
      step with kp_scale_spec wa v hR.weight.1 hv.1 as ⟨f1, hf1, ef1⟩
      step with kp_add_spec ra f1 hR.rest.1 hf1 as ⟨r1, hr1, er1⟩
      obtain ⟨w1, ew1, hw1⟩ := spec_imp_exists (under_mul hm hR.weight)
      simp only [ew1, bind_tc_ok]
      have hca : ca.val + 1 ≤ U64.max := by
        have h1 := hR.claims; rw [step_claims] at bc; have : U64.max = 2 ^ 64 - 1 := by scalar_tac
        omega
      step as ⟨c1, ec1⟩
      have hr1' : Check.Is4 r1 (q.rest + cl.add • ρ ^ (q.claims + 1)) := by
        refine ⟨hr1, ?_⟩
        rw [er1, ef1, hR.rest.2, hv.2, hR.weight.2]
      rw [← hpl] at hx1 hy1
      have hpv := plain_value (k := k) (f := fun s => σ ^ (s + 1)) (y := cl) (by simp [hcl]) hR hx1 hy1 hr1' hw1 ec1
      exact ⟨_, rfl, rfl, hpv⟩
    | Good =>
      have hK : V.kind sh.val = .good := by rw [← hkind]; rfl
      rw [cl_other (by rw [hK]; decide) (by rw [hK]; decide), hK] at bx by' bc bn ⊢
      simp only [List.foldl_cons, List.foldl_nil] at bx by' bc bn ⊢
      set cl : Cl := ⟨.good, V.prods sh.val i.val, V.v sh.val i.val, V.zOf k sh.val i.val, V.out sh.val i.val⟩ with hcl
      have hpl : cl.pairs.length = V.pairs sh.val := by simp [hcl, View.prods]
      have bx' : q.x.length + V.pairs sh.val < 2 ^ 32 := by rw [step_x, List.length_append, List.length_map, hpl] at bx; omega
      have by'' : q.y.length + V.pairs sh.val < 2 ^ 32 := by rw [step_y, List.length_append, List.length_map, hpl] at by'; omega
      rw [loop4_eq]
      obtain ⟨⟨x1, y1⟩, exy, hxy⟩ := spec_imp_exists (pairs_loop0 hS hR.weight hsh hi hpairs (nx := q.x.length) (ny := q.y.length)
        (FX := fun e => (Run.step k c.val ρ (fun s => σ ^ (s + 1)) q cl).x.getD e 0)
        (FY := fun e => (Run.step k c.val ρ (fun s => σ ^ (s + 1)) q cl).y.getD e 0)
        (by rw [step_x]; exact tab_extend hR.x) (by rw [step_y]; exact tab_extend hR.y)
        (fun p hp => by rw [step_x]; exact prods_getD V sh.val i.val _ 0 hp q.x)
        (fun p hp => by rw [step_y]; exact prods_getD V sh.val i.val _ 0 hp q.y) bx' by'')
      obtain ⟨hx1, hy1⟩ := hxy
      simp only [exy, bind_tc_ok]
      step with kp_scale_spec wa v hR.weight.1 hv.1 as ⟨f1, hf1, ef1⟩
      step with kp_add_spec ra f1 hR.rest.1 hf1 as ⟨r1, hr1, er1⟩
      obtain ⟨w1, ew1, hw1⟩ := spec_imp_exists (under_mul hm hR.weight)
      simp only [ew1, bind_tc_ok]
      have hca : ca.val + 1 ≤ U64.max := by
        have h1 := hR.claims; rw [step_claims] at bc; have : U64.max = 2 ^ 64 - 1 := by scalar_tac
        omega
      step as ⟨c1, ec1⟩
      have hr1' : Check.Is4 r1 (q.rest + cl.add • ρ ^ (q.claims + 1)) := by
        refine ⟨hr1, ?_⟩
        rw [er1, ef1, hR.rest.2, hv.2, hR.weight.2]
      rw [← hpl] at hx1 hy1
      have hpv := plain_value (k := k) (f := fun s => σ ^ (s + 1)) (y := cl) (by simp [hcl]) hR hx1 hy1 hr1' hw1 ec1
      exact ⟨_, rfl, rfl, hpv⟩
    | Mixed =>
      have hK : V.kind sh.val = .mixed := by rw [← hkind]; rfl
      rw [cl_other (by rw [hK]; decide) (by rw [hK]; decide), hK] at bx by' bc bn ⊢
      simp only [List.foldl_cons, List.foldl_nil] at bx by' bc bn ⊢
      set cl : Cl := ⟨.mixed, V.prods sh.val i.val, V.v sh.val i.val, V.zOf k sh.val i.val, V.out sh.val i.val⟩ with hcl
      have hpl : cl.pairs.length = V.pairs sh.val := by simp [hcl, View.prods]
      have bx' : q.x.length + V.pairs sh.val < 2 ^ 32 := by rw [step_x, List.length_append, List.length_map, hpl] at bx; omega
      have by'' : q.y.length + V.pairs sh.val < 2 ^ 32 := by rw [step_y, List.length_append, List.length_map, hpl] at by'; omega
      rw [loop1_eq]
      obtain ⟨⟨x1, y1⟩, exy, hxy⟩ := spec_imp_exists (pairs_loop0 hS hR.weight hsh hi hpairs (nx := q.x.length) (ny := q.y.length)
        (FX := fun e => (Run.step k c.val ρ (fun s => σ ^ (s + 1)) q cl).x.getD e 0)
        (FY := fun e => (Run.step k c.val ρ (fun s => σ ^ (s + 1)) q cl).y.getD e 0)
        (by rw [step_x]; exact tab_extend hR.x) (by rw [step_y]; exact tab_extend hR.y)
        (fun p hp => by rw [step_x]; exact prods_getD V sh.val i.val _ 0 hp q.x)
        (fun p hp => by rw [step_y]; exact prods_getD V sh.val i.val _ 0 hp q.y) bx' by'')
      obtain ⟨hx1, hy1⟩ := hxy
      simp only [exy, bind_tc_ok]
      step with kp_scale_spec wa v hR.weight.1 hv.1 as ⟨f1, hf1, ef1⟩
      step with kp_add_spec ra f1 hR.rest.1 hf1 as ⟨r1, hr1, er1⟩
      have hmod : (na.val % c.val) < c.val := Nat.mod_lt _ hc
      step as ⟨i1, ei1⟩
      have hu : ∃ u1, (if i1 = 0#usize then ok wa else ok ua) = ok u1 ∧
          Check.Is4 u1 (if q.mixed % c.val = 0 then ρ ^ (q.claims + 1) else q.unit) := by
        by_cases h0 : q.mixed % c.val = 0
        · have : i1 = 0#usize := UScalar.eq_of_val_eq (by rw [ei1, hR.mixed, h0]; rfl)
          exact ⟨wa, by simp [this], by rw [if_pos h0]; exact hR.weight⟩
        · have : i1 ≠ 0#usize := fun e => h0 (by rw [← hR.mixed, ← ei1, e]; rfl)
          exact ⟨ua, by simp [this], by rw [if_neg h0]; exact hR.unit⟩
      obtain ⟨u1, eu1, hu1⟩ := hu
      simp only [eu1, bind_tc_ok]
      simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      step as ⟨i2, ei2⟩
      have hml : ma.val.length = c.val := hR.mixes.len
      step with tab_vec_usize ma i2 hR.mixes (by rw [ei2]; exact hmod) as ⟨g1, hg1⟩
      step with hS.out sh i hsh as ⟨o, ho⟩
      step with kp_scale_spec u1 o hu1.1 ho.1 as ⟨g3, hg3, eg3⟩
      step with kp_sub_spec g1 g3 hg1.1 hg3 as ⟨g4, hg4, eg4⟩
      simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
      step as ⟨i3, ei3⟩
      step as ⟨old, back, eold, eback⟩
      have hnb : na.val + 1 ≤ Usize.max := by
        have h1 := hR.mixed; have := Audit.usize_big
        have hk' : cl.kind = .mixed := rfl
        simp only [Run.step, hk', if_true] at bn; omega
      step as ⟨n1, en1⟩
      obtain ⟨w1, ew1, hw1⟩ := spec_imp_exists (under_mul hm hR.weight)
      simp only [ew1, bind_tc_ok]
      have hca : ca.val + 1 ≤ U64.max := by
        have h1 := hR.claims; rw [step_claims] at bc; have : U64.max = 2 ^ 64 - 1 := by scalar_tac
        omega
      step as ⟨c1, ec1⟩
      have hr1' : Check.Is4 r1 (q.rest + cl.add • ρ ^ (q.claims + 1)) := by
        refine ⟨hr1, ?_⟩
        rw [er1, ef1, hR.rest.2, hv.2, hR.weight.2]
      have hm1 : Check.Tab Check.Is4 (show alloc.vec.Vec Kp from back g4).val c.val
          (Function.update q.mixes (q.mixed % c.val)
            (q.mixes (q.mixed % c.val) - cl.out • (if q.mixed % c.val = 0 then ρ ^ (q.claims + 1) else q.unit))) := by
        rw [eback, alloc.vec.Vec.set_val_eq, ei3, hR.mixed]
        refine hR.mixes.set ⟨hg4, ?_⟩ fun j _ hj => ?_
        · rw [Function.update_self, eg4, hg1.2, eg3, ho.2, hu1.2, ei2, hR.mixed]
        · rw [Function.update_of_ne hj]
      rw [← hpl] at hx1 hy1
      have hpv := mixed_value (k := k) (f := fun s => σ ^ (s + 1)) (y := cl) (by simp [hcl]) hR hx1 hy1 hr1' hw1 ec1 hu1 hm1 en1
      exact ⟨_, rfl, rfl, hpv⟩
    | Square =>
      have hK : V.kind sh.val = .square := by rw [← hkind]; rfl
      have hp0 : 0 < V.pairs sh.val := hsq hK
      unfold View.cl at bx by' bc bn ⊢
      rw [hK] at bx by' bc bn ⊢
      simp only [List.foldl_cons, List.foldl_nil] at bx by' bc bn ⊢
      set cl1 : Cl := ⟨.square, [(V.pair sh.val 0 0 i.val - V.out sh.val i.val, V.pair sh.val 0 0 i.val + V.out sh.val i.val)],
        V.v sh.val i.val, 0, V.out sh.val i.val⟩ with hcl1
      set cl2 : Cl := ⟨.square, [(V.out sh.val (V.values sh.val + i.val), V.out sh.val i.val)], V.v sh.val i.val - 1, 0,
        V.out sh.val (V.values sh.val + i.val)⟩ with hcl2
      set q1 := Run.step k c.val ρ (fun s => σ ^ (s + 1)) q cl1 with hq1
      have hxl1 : q1.x.length = q.x.length + 1 := by simp [hq1, step_x, hcl1]
      have hyl1 : q1.y.length = q.y.length + 1 := by simp [hq1, step_y, hcl1]
      have hxl2 : (Run.step k c.val ρ (fun s => σ ^ (s + 1)) q1 cl2).x.length = q1.x.length + 1 := by simp [step_x, hcl2]
      have hyl2 : (Run.step k c.val ρ (fun s => σ ^ (s + 1)) q1 cl2).y.length = q1.y.length + 1 := by simp [step_y, hcl2]
      step with hS.pair sh 0#usize 0#usize i hsh hp0 (by decide) hi as ⟨a, ha⟩
      step with hS.out sh i hsh as ⟨root, hroot⟩
      have hci : count.val + i.val ≤ Usize.max := by have := Audit.usize_big; omega
      step as ⟨i1, ei1⟩
      step with hS.out sh i1 hsh as ⟨ov, hov⟩
      simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
      step with fp_sub_spec a root ha.1 hroot.1 as ⟨f, hf, ef⟩
      step with fp_add_spec a root ha.1 hroot.1 as ⟨f1, hf1, ef1⟩
      have hxa : xa.val.length = q.x.length := hR.x.len
      have hya : ya.val.length = q.y.length := hR.y.len
      have bx1 : xa.val.length < Usize.max := by have := Audit.usize_big; omega
      have by1 : ya.val.length < Usize.max := by have := Audit.usize_big; omega
      obtain ⟨⟨v3, v4, rest1⟩, eac1, e1a, e1b, ex3, he1a, ey4, he1b, hrest1⟩ :=
        spec_imp_exists (add_claim_spec (x := xa) (y := ya) (pair := Array.make 2#usize [f, f1] (by simp)) hR.rest hR.weight (p0 := fpOf f) (p1 := fpOf f1) rfl ⟨hf, rfl⟩ ⟨hf1, rfl⟩ hv bx1 by1)
      simp only [eac1, bind_tc_ok]
      obtain ⟨w1, ew1, hw1⟩ := spec_imp_exists (under_mul hm hR.weight)
      simp only [ew1, bind_tc_ok]
      step with fp_sub_spec v field.Fp.ONE hv.1 fp_one.1 as ⟨f2, hf2, ef2⟩
      have bx2 : v3.val.length < Usize.max := by rw [ex3]; simp; have := Audit.usize_big; omega
      have by2 : v4.val.length < Usize.max := by rw [ey4]; simp; have := Audit.usize_big; omega
      obtain ⟨⟨v7, v8, rest2⟩, eac2, e2a, e2b, ex7, he2a, ey8, he2b, hrest2⟩ :=
        spec_imp_exists (add_claim_spec (pair := Array.make 2#usize [ov, root] (by simp)) hrest1 hw1 (p0 := fpOf ov) (p1 := fpOf root) rfl ⟨hov.1, rfl⟩ ⟨hroot.1, rfl⟩ ⟨hf2, rfl⟩ bx2 by2)
      simp only [eac2, bind_tc_ok]
      have hq1c : q1.claims = q.claims + 1 := by rw [hq1, step_claims]
      have hca : ca.val + 2 ≤ U64.max := by
        have h1 := hR.claims; simp only [step_claims] at bc; have : U64.max = 2 ^ 64 - 1 := by scalar_tac
        omega
      step as ⟨c1, ec1⟩
      obtain ⟨w2, ew2, hw2⟩ := spec_imp_exists (under_mul hm hw1)
      simp only [ew2, bind_tc_ok]
      step as ⟨c2, ec2⟩
      have hR1 : RunIs c.val ρ q1 v3 v4 rest1 w1 ua c1 ma na := by
        refine plain_value (k := k) (f := fun s => σ ^ (s + 1)) (y := cl1) (by simp [hcl1]) hR ?_ ?_ ?_ hw1 ec1
        · rw [show (show alloc.vec.Vec Kp from v3).val = xa.val ++ [e1a] from ex3, show cl1.pairs.length = 1 from rfl]
          refine (tab_extend (M := cl1.pairs.map fun p => p.1 • ρ ^ (q.claims + 1)) hR.x).push ⟨he1a.1, ?_⟩
          rw [he1a.2, ef, ha.2, hroot.2, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
        · rw [show (show alloc.vec.Vec field.Fp from v4).val = ya.val ++ [e1b] from ey4, show cl1.pairs.length = 1 from rfl]
          refine (tab_extend (M := cl1.pairs.map (·.2)) hR.y).push ⟨he1b.1, ?_⟩
          rw [he1b.2, ef1, ha.2, hroot.2, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
        · exact hrest1
      have hR2 : RunIs c.val ρ (Run.step k c.val ρ (fun s => σ ^ (s + 1)) q1 cl2) v7 v8 rest2 w2 ua c2 ma na := by
        have hw2' : Check.Is4 w2 (ρ * ρ ^ (q1.claims + 1)) := by rw [hq1c]; refine ⟨hw2.1, ?_⟩; rw [hw2.2]; ring
        refine plain_value (k := k) (f := fun s => σ ^ (s + 1)) (y := cl2) (by simp [hcl2]) hR1 ?_ ?_ ?_ hw2' ec2
        · rw [show (show alloc.vec.Vec Kp from v7).val = v3.val ++ [e2a] from ex7, show cl2.pairs.length = 1 from rfl]
          refine (tab_extend (M := cl2.pairs.map fun p => p.1 • ρ ^ (q1.claims + 1)) hR1.x).push ⟨he2a.1, ?_⟩
          rw [he2a.2, hov.2, ei1, hcount, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, hq1c]; simp [hcl2]; ring_nf
        · rw [show (show alloc.vec.Vec field.Fp from v8).val = v4.val ++ [e2b] from ey8, show cl2.pairs.length = 1 from rfl]
          refine (tab_extend (M := cl2.pairs.map (·.2)) hR1.y).push ⟨he2b.1, ?_⟩
          rw [he2b.2, hroot.2, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
        · refine ⟨hrest2.1, ?_⟩
          rw [hrest2.2, ef2, hv.2, fp_one.2, hq1c]; simp only [hq1, step_rest, hcl1, hcl2]; ring_nf
      exact ⟨_, rfl, rfl, hR2⟩

  · rintro it it' ⟨xa, ya, ra, wa, ca, ma, na, ua, ka⟩ e1 ⟨hk, hR⟩
    simp only [packed.claims.first_part_loop0_loop1.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hR⟩
theorem values_loop2_eq {c : Usize} (it : core.ops.range.Range Usize) (x : secret.Secret (alloc.vec.Vec Kp))
    (y : secret.Secret (alloc.vec.Vec field.Fp)) (rest weight : Kp) (claims : U64)
    (mixes : secret.Secret (alloc.vec.Vec Kp)) (mixed : Usize) (unit : Kp)
    (matrix : Array (Array U64 8#usize) 8#usize) (sh : Usize) (kind : Kind) (count pairs : Usize) :
    packed.claims.first_part_loop0_loop2 I it s c x y rest weight claims mixes mixed unit matrix sh kind count pairs =
      packed.claims.first_part_loop0_loop1 I it s c x y rest weight claims mixes mixed unit matrix sh kind count pairs := by
  unfold packed.claims.first_part_loop0_loop2 packed.claims.first_part_loop0_loop1
  rfl
end Refine.MoulinMajorityFull.Packed
