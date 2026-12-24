import Refine.MoulinMajorityFull.Proof.PackedCheckFirstShows
import Refine.MoulinMajorityFull.Proof.PackedCheckFirstValues
open MoulinMajority.Check moulin_majority_full.field
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

variable {Self : Type} {I : packed.claims.Reveals Self} {s : Self} {V : View}

theorem kind_side_spec (kd : Kind) : Kind.side kd ⦃ n => n.val = (kdOf kd).side ⦄ := by
  cases kd <;> simp [Kind.side, kdOf, Kd.side]

theorem range_split {β : Type} (g : ℕ → List β) {j n : ℕ} (h : j ≤ n) :
    ∃ L, (List.range n).flatMap g = (List.range j).flatMap g ++ L := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, by rw [List.range_add, List.flatMap_append]⟩

theorem valuesAt_le {c k sh : ℕ} {ρ σ : MoulinMajority.Check.Kp} (q : Run) {j n : ℕ} (h : j ≤ n) :
    (ValuesAt c ρ σ V k sh q j).x.length ≤ (ValuesAt c ρ σ V k sh q n).x.length ∧
    (ValuesAt c ρ σ V k sh q j).y.length ≤ (ValuesAt c ρ σ V k sh q n).y.length ∧
    (ValuesAt c ρ σ V k sh q j).claims ≤ (ValuesAt c ρ σ V k sh q n).claims ∧
    (ValuesAt c ρ σ V k sh q j).mixed ≤ (ValuesAt c ρ σ V k sh q n).mixed := by
  obtain ⟨L, e⟩ := range_split (V.cl k sh) h
  unfold ValuesAt; rw [e, List.foldl_append]
  exact fold_grow L _

theorem showsAt_le {c k : ℕ} {ρ σ : MoulinMajority.Check.Kp} {j n : ℕ} (h : j ≤ n) :
    (ShowsAt k c ρ σ V j).x.length ≤ (ShowsAt k c ρ σ V n).x.length ∧
    (ShowsAt k c ρ σ V j).y.length ≤ (ShowsAt k c ρ σ V n).y.length ∧
    (ShowsAt k c ρ σ V j).claims ≤ (ShowsAt k c ρ σ V n).claims ∧
    (ShowsAt k c ρ σ V j).mixed ≤ (ShowsAt k c ρ σ V n).mixed := by
  obtain ⟨L, e⟩ := range_split (V.showCl k) h
  unfold ShowsAt; rw [e, List.foldl_append]
  exact fold_grow L _

theorem fold_mixed_le {k c : ℕ} {ρ : MoulinMajority.Check.Kp} {f : ℕ → MoulinMajority.Check.Kp} (L : List Cl) (q : Run) (h : q.mixed ≤ q.claims) :
    (L.foldl (Run.step k c ρ f) q).mixed ≤ (L.foldl (Run.step k c ρ f) q).claims := by
  induction L generalizing q with
  | nil => simpa using h
  | cons a L ih => rw [List.foldl_cons]; exact ih _ (by simp only [Run.step]; split_ifs <;> omega)

theorem shows_loop (hS : ShowsLaw I s V) {r : field.Kp} {ρ σ : MoulinMajority.Check.Kp} (hr : Check.Is4 r ρ) {factors : Slice field.Kp} {k : ℕ}
    (hk : 0 < k) (hf : Check.Tab Check.Is4 factors.val k fun s => σ ^ (s + 1)) {kU : Usize} (hkU : kU.val = k)
    {c : Usize} (hc : 0 < c.val) {matrix : Array (Array U64 8#usize) 8#usize} (hm : MatrixOf matrix ρ)
    (hsq : ∀ sh < V.shows, V.kind sh = .square → 0 < V.pairs sh)
    (hbx : (Run.of k c.val ρ σ V).x.length < 2 ^ 31) (hby : (Run.of k c.val ρ σ V).y.length < 2 ^ 31)
    (hbc : (Run.of k c.val ρ σ V).claims < 2 ^ 31) (hkb : k * (Run.of k c.val ρ σ V).claims < 2 ^ 31)
    {x : secret.Secret (alloc.vec.Vec field.Kp)} {y : secret.Secret (alloc.vec.Vec field.Fp)} {zero : field.Kp}
    (hz0 : Check.Is4 zero 0) {mixes : secret.Secret (alloc.vec.Vec field.Kp)}
    (h0 : RunIs c.val ρ Run.init x y zero r zero 0#u64 mixes 0#usize) {shows : Usize} (hsh : shows.val = V.shows) :
    packed.claims.first_part_loop0 I ⟨0#usize, shows⟩ s r factors kU c x y zero zero r 0#u64 mixes 0#usize zero matrix ⦃ o =>
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from o.1).val (Run.of k c.val ρ σ V).x.length
        (fun e => (Run.of k c.val ρ σ V).x.getD e 0) ∧
      Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from o.2.1).val (Run.of k c.val ρ σ V).y.length
        (fun e => (Run.of k c.val ρ σ V).y.getD e 0) ∧
      Check.Is4 o.2.2.1 (Run.of k c.val ρ σ V).rest ∧ Check.Is4 o.2.2.2.1 (Run.of k c.val ρ σ V).z ∧
      o.2.2.2.2.1.val = (Run.of k c.val ρ σ V).claims ∧
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from o.2.2.2.2.2).val c.val (Run.of k c.val ρ σ V).mixes ⦄ := by
  unfold packed.claims.first_part_loop0
  have hbig := Audit.usize_big
  refine Check.span_loop _ (fun j (st : secret.Secret (alloc.vec.Vec field.Kp) × secret.Secret (alloc.vec.Vec field.Fp) ×
      field.Kp × field.Kp × field.Kp × U64 × secret.Secret (alloc.vec.Vec field.Kp) × Usize × field.Kp) =>
      RunIs c.val ρ (ShowsAt k c.val ρ σ V j) st.1 st.2.1 st.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.2.2.2 st.2.2.2.2.2.1
        st.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.1 ∧ Check.Is4 st.2.2.2.1 (ShowsAt k c.val ρ σ V j).z) _ _ _ _ (by scalar_tac)
    ⟨by simpa [ShowsAt] using h0, by simpa [ShowsAt, Run.init] using hz0⟩ ?_ ?_
  · rintro sh it it' ⟨xa, ya, ra, za, wa, ca, ma, na, ua⟩ - hlt e1 ⟨hR, hz⟩
    dsimp only at hR hz
    have hsh' : sh.val < V.shows := by omega
    obtain ⟨g1, g2, g3, g4⟩ := showsAt_le (V := V) (c := c.val) (k := k) (ρ := ρ) (σ := σ) (show sh.val + 1 ≤ V.shows by omega)
    rw [showsAt_succ] at g1 g2 g3 g4
    simp only [packed.claims.first_part_loop0.body, e1, bind_tc_ok]
    step with hS.kind sh hsh' as ⟨kd, hkd⟩
    step with hS.values sh hsh' as ⟨cnt, hcnt⟩
    step with hS.pairs sh hsh' as ⟨prs, hprs⟩
    step with kind_side_spec kd as ⟨sd, hsd⟩
    have hcl : V.values sh.val ≤ (ShowsAt k c.val ρ σ V (sh.val + 1)).claims - (ShowsAt k c.val ρ σ V sh.val).claims := by
      rw [showsAt_succ]
      have e : ValuesAt c.val ρ σ V k sh.val (ShowsAt k c.val ρ σ V sh.val) (V.values sh.val) =
          (V.showCl k sh.val).foldl (Run.step k c.val ρ fun s => σ ^ (s + 1)) (ShowsAt k c.val ρ σ V sh.val) := rfl
      rw [e, fold_claims]; have := showCl_length (V := V) k sh.val; omega
    have hall := showsAt_le (V := V) (c := c.val) (k := k) (ρ := ρ) (σ := σ) (show sh.val + 1 ≤ V.shows by omega)
    rw [showsAt_all] at hall
    have hcnt' : cnt.val < 2 ^ 31 := by rw [hcnt]; omega
    have hbv : ∀ j ≤ cnt.val, (ValuesAt c.val ρ σ V k sh.val (ShowsAt k c.val ρ σ V sh.val) j).x.length < 2 ^ 31 ∧
        (ValuesAt c.val ρ σ V k sh.val (ShowsAt k c.val ρ σ V sh.val) j).y.length < 2 ^ 31 ∧
        (ValuesAt c.val ρ σ V k sh.val (ShowsAt k c.val ρ σ V sh.val) j).claims < 2 ^ 62 ∧
        (ValuesAt c.val ρ σ V k sh.val (ShowsAt k c.val ρ σ V sh.val) j).mixed < 2 ^ 31 := by
      intro j hj
      obtain ⟨v1, v2, v3, v4⟩ := valuesAt_le (V := V) (c := c.val) (k := k) (sh := sh.val) (ρ := ρ) (σ := σ)
        (ShowsAt k c.val ρ σ V sh.val) (show j ≤ V.values sh.val by omega)
      rw [← showsAt_succ] at v1 v2 v3 v4
      have m4 : (Run.of k c.val ρ σ V).mixed ≤ (Run.of k c.val ρ σ V).claims :=
        fold_mixed_le _ _ (by simp [Run.init])
      refine ⟨by omega, by omega, by omega, by omega⟩
    have hkind : kdOf kd = V.kind sh.val := hkd
    have hcU : cnt.val = V.values sh.val := hcnt
    have hpU : prs.val = V.pairs sh.val := hprs
    rw [showsAt_succ]
    split_ifs with hpos
    · have hside : 0 < (V.kind sh.val).side := by rw [← hkind, ← hsd]; simpa using hpos
      have hkc : k * cnt.val < 2 ^ 31 := by
        have : cnt.val ≤ (Run.of k c.val ρ σ V).claims := by rw [hcU]; omega
        have := Nat.mul_le_mul_left k this; omega
      step as ⟨i1, ei1⟩
      simp only [secret.Secret.new, bind_tc_ok]
      step as ⟨i2, ei2⟩
      step with outs_loop hS (sh := sh) (e := i2) hsh' (by rw [ei2, hkU]; omega) i1 as ⟨outs, houts⟩
      have hca1 : ca.val + 1 ≤ U64.max := by
        have h1 := hR.claims; have : U64.max = 2 ^ 64 - 1 := by scalar_tac
        have hle := (showsAt_le (V := V) (c := c.val) (k := k) (ρ := ρ) (σ := σ) (show sh.val ≤ sh.val + 1 by omega)).2.2.1
        omega
      step as ⟨i3, ei3⟩
      simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      obtain ⟨fz, efz, hfz⟩ := spec_imp_exists (by_slots_spec hr i3 hf (values := alloc.vec.Vec.deref outs) (Check.Tab.deref houts))
      simp only [efz, bind_tc_ok]
      step with kp_add_spec za fz hz.1 hfz.1 as ⟨z1, hz1, ez1⟩
      obtain ⟨o, eo, ho⟩ := spec_imp_exists (values_loop (σ := σ) (k := k) hS hm hc hsh' hcU hcnt' hpU hkind
        (hsq sh.val hsh') hR hbv)
      simp only [eo, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_, ⟨hz1, ?_⟩⟩
      · rw [hcU] at ho; exact ho
      · rw [ez1, hfz.2, hz.2, show_z, if_pos hside, ei2, hkU, ei3, hR.claims, if_neg hk.ne', hcU,
          Nat.mul_div_cancel_left _ hk]
    · have hside : (V.kind sh.val).side = 0 := by
        rw [← hkind, ← hsd]; simpa using hpos
      rw [values_loop2_eq]
      obtain ⟨o, eo, ho⟩ := spec_imp_exists (values_loop (σ := σ) (k := k) hS hm hc hsh' hcU hcnt' hpU hkind
        (hsq sh.val hsh') hR hbv)
      simp only [eo, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_, ⟨hz.1, ?_⟩⟩
      · rw [hcU] at ho; exact ho
      · rw [hz.2, show_z, if_neg (by omega), add_zero]
  · rintro it it' ⟨xa, ya, ra, za, wa, ca, ma, na, ua⟩ e1 ⟨hR, hz⟩
    simp only [packed.claims.first_part_loop0.body, e1, bind_tc_ok]
    rw [hsh, showsAt_all] at hR hz
    exact (spec_ok _).2 ⟨_, rfl, hR.x, hR.y, hR.rest, hz, hR.claims, hR.mixes⟩
end Refine.MoulinMajorityFull.Packed
