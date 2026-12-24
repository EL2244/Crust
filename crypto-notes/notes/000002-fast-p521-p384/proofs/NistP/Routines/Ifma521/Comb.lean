import NistP.Routines.Ifma521.CombDefs
import NistP.Models.P521Ifma256.Base
import NistP.Cores.P521Ifma256.BaseScalar
import NistP.Cores.P521Ifma256.MulLink
import NistP.Cert.Field.Cores521
/-! # [k]G on P-521 in four lanes: from the steps to the point -/
namespace NistP.Routines.Ifma521
open NistP.Sched NistP.Link NistP.Arith.Net NistP.Models.P521Ifma256

theorem hom_of_pred {Q : P521.Point} : ∀ {l : List P521.F}, (E.hom P521).pred [] Q l → Rep.hom Q (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)
  | [_, _, _], h => h
  | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => h.elim

theorem has_tab (B : Comb) (k : Nat) (hl : B.tabs.length ≤ 900) {t : Table × Nat} {i : Nat} (h : B.tabs[i]? = some t) :
    Has (interp (ext B k)) (E.tab (100 + i) t.1 B.entry) := by
  have hi : i < 900 := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 h).1 hl
  have := find_tabs B.entry B.tabs 0 i t h
  rw [Nat.zero_add] at this
  show (find (([E.eq _, E.nz _, E.pnz _, E.hom _] ++ _) ++ _) (100 + i)).pred = _
  rw [find_append, this]
  simp only [List.cons_append, List.nil_append, List.all_cons, List.all_nil, E.eq, E.nz, E.pnz, E.num, E.pick, E.csign,
    E.pickAt, E.scalar, E.hom, E.jac, E.jacN, E.jacUVF, E.tw, twId, Bool.and_eq_true, bne_iff_ne, and_true]
  omega

theorem rules_sound {S : Stages} {B : Comb} {R} {k : Nat} (hS : S.Meet (· + B.c) R) (hl : B.tabs.length ≤ 900)
    (hB : B.lane.Sound (interp (ext B k)) (k + B.c) R) :
    (cfg S B).Sound (interp (ext B k)) (k + B.c) R := by
  have he : Has (interp (ext B k)) B.entry := by unfold Comb.entry; split <;> rfl
  have hw : Has (interp (ext B k)) (E.tw B.entry) := by unfold Comb.entry; split <;> rfl
  refine ⟨?_, hS.progs⟩
  simp only [cfg, baseCfg, baseRules, List.forall_mem_append, List.forall_mem_map, B.entry_id]
  refine ⟨⟨⟨⟨⟨List.forall_iff_forall_mem.1 ⟨digitSpec_sound hS (k := k) (fun _ _ _ _ => rfl), rawSigns_sound, rawSign1_sound,
    resignBy_sound B.entry_odd (hw := hw), resignBy_sound B.entry_odd (hw := hw), ofTw_sound he hw, ofTw_sound he hw, hB,
    Specs.jacN_nz.sound _ _ _, Specs.jacN_jacUVF.sound _ _ _, Specs.dbl_uvf_frame.sound _ _ _,
    Specs.madd_uvf_frame.sound _ _ _, Specs.jacN_jac.sound _ _ _⟩,
    fun t ht => Spec.Sound.mono (pickStage_sound (by have := List.mem_range.1 ht; omega)) hS.pick⟩,
    fun t _ => rawPick_sound⟩, fun t _ => rawSigned_sound⟩, fun e h => ?_⟩,
    List.forall_iff_forall_mem.1 ⟨Specs.jacUVF_turn.sound _ _ _, Specs.jacN_hom.sound _ _ _⟩⟩
  exact lookBy_sound rfl (has_tab B k hl (List.mem_zipIdx_iff_getElem?.1 h)) hw

/-- If the stages meet their relations and the steps pass `check`, the results are homogeneous coordinates of `k G`. -/
theorem sound {S : Stages} {B : Comb} {A ls fs res R} (h : check S B A ls fs res = true)
    (hS : S.Meet (· + B.c) R) (hB : ∀ k, B.lane.Sound (interp (ext B k)) (k + B.c) R)
    {a b : List P521.F} (ha : a.length = 1) (hab : Rel R fs res a b) (h0 : 0 < (a.getD 0 0).val)
    (hk : (a.getD 0 0).val < P521.n) : Rep.hom ((a.getD 0 0).val • P521.G) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  obtain ⟨v, hv, hs, rfl⟩ := hab
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨H, T, -, hG, hT, -, ht⟩ := Curve.isTables_sound (C := P521) (S := ⟨B.tabs.map Prod.fst, [], 0⟩) (D := 2) (A := A) (ls := ls) h1
  have hH : H ≠ 0 := by rintro rfl; exact P521.G_ne_zero (by rw [← hG]; exact zsmul_zero 2)
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 ha
  obtain rfl : u = v 0 := by simpa using hv
  set k := (v 0).val
  change 0 < k at h0
  change k < params521.n at hk
  have := Job.passes_sound (x := k + B.c) h5 (laws (ext B k) rfl rfl rfl) (rules_sound hS h4 (hB k)) hs
    (P521.addOrderOf_eq hH) hH (fun f hf => ?_) (by omega) (by omega) List.not_mem_nil
  · have e : (2 * ((k + B.c : ℕ) : ℤ) + (1 - 2 ^ B.bits)) • H = k • P521.G := by
      have hn : params521.n % 2 = 1 := by decide +kernel
      have h1 : 1 ≤ B.bits := by
        rcases Nat.eq_zero_or_pos B.bits with h | h
        · rw [h] at h3; omega
        · exact h
      have hp : 2 ^ B.bits % 2 = 0 := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' h1
        rw [hj, pow_succ]; omega
      have hc : 2 * B.c + 1 + params521.n = 2 ^ B.bits := by unfold Comb.c; omega
      have hc' : (2 : ℤ) ^ B.bits = 2 * B.c + 1 + params521.n := by exact_mod_cast hc.symm
      have hz : (params521.n : ℤ) • H = 0 := by rw [natCast_zsmul]; exact P521.n_smul H
      rw [← hG, hc']
      generalize params521.n = n at hz
      generalize B.c = c
      push_cast
      linear_combination (norm := module) (-1 : ℤ) • hz
    rw [e] at this
    exact hom_of_pred this
  · rcases List.mem_cons.1 hf with rfl | hf
    · exact rfl
    · obtain ⟨⟨t, i⟩, he, rfl⟩ := List.mem_map.1 hf
      have hi := List.mem_zipIdx_iff_getElem?.1 he
      have hi' : i < (B.tabs.map (·.1)).length := by simpa using (List.getElem?_eq_some_iff.1 hi).1
      have et : (B.tabs.map (·.1)).getD i default = t.1 := by
        simp only at hi
        simp [List.getD_eq_getElem?_getD, hi]
      obtain ⟨l1, l2⟩ := ht i hi'
      simp only [et] at l1
      refine (has_tab B k h4 hi).intro (Q' := H) (by simp [Sched.Lin.eval]) rfl (stored_holds ?_ l1 (fun j hj => ?_) _ _)
      · have := List.all_eq_true.1 h2 t (List.mem_of_getElem? hi)
        exact fun h => (bne_iff_ne.1 this) (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 h))
      · rw [← l2 j hj, hT i hi' j (by simp only [et]; omega), et]

theorem comb_lane (R) (k x : Nat) : comb.lane.Sound (interp (ext comb k)) x R := Specs.p521_ifma256_comb_lane_22.sound _ _ _

open Isa NistP.Arith NistP.Cores Shell Shell.P521 in
theorem scalar_of {x : List W} (h1 : wv (sub x 0 9) < C.n) :
    (((baseIn params521.n fmt521).res params521.p x).getD 0 0).val • P521.G = sc (sub x 0 9) • C.G := by
  rw [Side.res_runs [(64, 0, 9)] (by decide +kernel)]
  exact scalar_val C h1 _

open Isa NistP.Arith NistP.Arith.Glue NistP.Cores NistP.Cores.P521Ifma256 Shell Shell.P521 in
theorem base_of {specs progs steps res} {g : List W → List W} {c : Nat}
    (hm : Meets params521.p (baseIn params521.n fmt521) (looseOut 3 fmt521) g (Net.Rel (withPick (stageRel
      (fun a b => b = specs.map fun l => (bitsNum ((a.getD 0 0).val + c) l : ZMod params521.p)) progs)) steps res))
    (hB : c = comb.c) (hl : progs.length < 2 ^ 20)
    (hc : check (stagesOf (pickId 0 64) specs progs) comb halfG comb.entries steps res = true) : Shell.P521.CoreBaseHom g := fun x h1 h2 => by
  have hx := baseIn_range h1 h2
  obtain ⟨e, lo, hi⟩ := baseIn_val hx
  generalize hb : comb = B at hB hc
  have lane : ∀ R k x, B.lane.Sound (interp (ext B k)) x R := hb ▸ comb_lane
  subst hB
  have j := sound hc (meet_stages (X := (· + B.c)) hl) (fun k => lane _ k _) rfl (hm x hx).2 (e ▸ lo) (e ▸ hi)
  have a := (hm x hx).1
  have b := Side.res_runs (d := looseOut 3 fmt521) [(58, 0, 9), (58, 9, 9), (58, 18, 9)] (by decide +kernel) params521.p (g x)
  rw [b] at j
  erw [scalar_of h1] at j
  exact ⟨looseOut_cls a _ (by decide +kernel), looseOut_cls a _ (by decide +kernel), looseOut_cls a _ (by decide +kernel), j⟩

end NistP.Routines.Ifma521
