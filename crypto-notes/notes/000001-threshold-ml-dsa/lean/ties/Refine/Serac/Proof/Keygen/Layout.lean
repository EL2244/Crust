import Refine.Serac.Proof.Keygen.Loops
import Refine.Serac.Proof.Blank
import Refine.Serac.Proof.Keys.Write
/-! # The layout of key generation -/
noncomputable section
namespace Refine.Serac.Proof.Scripts.OnKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Script item lists weight Gate.xor Gate.and Gate.flip Gate.keep Gate.add Gate.addFrom)
open Refine.NunatakCores.Proof (bind_ok run_bind run_pure run_map run_bind_ok item_ok vec_val add_runs)
open Refine.NunatakCores.Proof.Lay
open Refine.NunatakCores.Proof.Sim (single_vec)
open seed_engine.program (Plan Program Wire Public Form Family)
open Refine.SeedEngine.Batch (Ring)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open Refine.NunatakCores (word32 Serves)
open Refine.Serac.Keygen
open serac.keygen (program.Turns)
theorem ones_spec (n : Usize) (h : n.val ≤ 31) {β : Type} {g : U32 → Result β} {post : β → Prop}
    (hf : g (word32 (2 ^ n.val - 1)) ⦃ post ⦄) : (do let i ← 1#u32 <<< n; let j ← i - 1#u32; g j) ⦃ post ⦄ := by
  have lt : 2 ^ n.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have pos : 0 < 2 ^ n.val := by positivity
  rw [shl_one (by omega), bind_tc_ok]
  have v : (word32 (2 ^ n.val)).val = 2 ^ n.val := set_val lt
  step as ⟨j, hj⟩
  rwa [show j = word32 (2 ^ n.val - 1) from set_eq (by omega)]
theorem at_zero (a b : Wire) : (Array.make 2#usize [a, b]).index_usize 0#usize = ok a := (two_at (b := b) rfl).1
theorem at_one (a b : Wire) : (Array.make 2#usize [a, b]).index_usize 1#usize = ok b := (two_at (a := a) rfl).2
theorem new_runs (W : Words64) (p t r) (e : program p t = ok r) :
    keygen.program.Layout.new p t ⦃ x => x = r ∧ ∀ a, x = .Ok a → Row p ∧ Serves t p.cores ∧ Shaped p a.1 ⦄ := by
  unfold keygen.program.Layout.new
  unfold program at e
  step with valid_spec W p as ⟨b, hb⟩
  split
  swap
  · rw [if_neg fun a => ‹¬ _› (hb.2 a.1)] at e
    obtain rfl := Result.ok_injective e
    simp
  have hp := hb.1 ‹_›
  step as ⟨b1, hb1⟩
  split
  swap
  · rw [if_neg fun a => ‹¬ _› (hb1.2 a.2)] at e
    obtain rfl := Result.ok_injective e
    simp
  have sv := hb1.1 ‹_›
  have z := hp.fields
  have nn : N p = p.cores.n.val := rfl
  have mx := NunatakCores.Proof.Sim.max_eq W
  have nv := nonce_val
  have cv := core_val
  rw [if_pos ⟨hp, sv⟩] at e
  replace e := bind_ok e
  obtain ⟨start, u0, e⟩ := e
  replace e := bind_ok e
  obtain ⟨⟨L, c⟩, u, e⟩ := e
  replace e := bind_ok e
  obtain ⟨a, uf, e⟩ := e
  unfold calls at u
  replace u := run_bind_ok u
  obtain ⟨tp, c1, u1, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨tq, c2, u2, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨aw, c3, u3, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨sq, c4, u4, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨tags, c5, u5, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨mask, c6, u6, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨moves, c7, u7, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨z0, c8, u8, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨z1, c9, u9, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨s1, c10, u10, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨rest, c11, u11, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨ga, c12, u12, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨y2, c13, u13, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨t1, c14, u14, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨un, c15, u15, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨su, c16, u16, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨t2, c17, u17, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨i0, c18, u18, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨i1, c19, u19, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨pa, c20, u20, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨dr, c21, u21, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨rho, c22, u22, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨fa, c23, u23, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨sg, c24, u24, u⟩ := u
  replace u := run_bind_ok u
  obtain ⟨tt, c25, u25, u⟩ := u
  obtain ⟨rfl, rfl⟩ := pure_ok u
  have one : (t.slots = 1#usize) = (slots p = 1) := by rw [sv.2.2]; apply propext; scalar_tac
  rw [sv.1, sv.2.1]
  refine ones_spec _ (by omega) ?_
  step as ⟨f1, hf1⟩
  refine ones_spec _ (by omega) ?_
  simp only [one, hf1]
  simp only [everyone, N, f] at u0
  rw [blank_code, u0, bind_tc_ok, show (⟨start, p.cores.n, p.cores.f, 0#usize⟩ : program.Turns) = tr p (start, 0) by rw [tr, ← word_eq (x := 0#usize) (n := 0) rfl]]
  step as ⟨n1, h1⟩
  refine spec_bind (trits_runs (c := (start, 0)) W hp (by simp) .P n1 (by omega) ((show n1.val = 2560 by omega) ▸ u1)) ?_
  rintro ⟨v1, _⟩ ⟨rfl, rfl, k1, l1⟩
  simp only [unc]
  step as ⟨n2, h2⟩
  refine spec_bind (trits_runs W hp (by omega) .Residue n2 (by omega) ((show n2.val = 3072 by omega) ▸ u2)) ?_
  rintro ⟨v2, _⟩ ⟨rfl, rfl, k2, l2⟩
  simp only [unc, seed_engine.roots.SPARES]
  step with bits_spec as ⟨n3, h3⟩
  step as ⟨n4, h4⟩
  obtain ⟨g3, k3⟩ := source_eq (p := p) n4 (by omega) u3
  obtain ⟨g4, k4⟩ := open_eq W hp (c := c3) (by omega) 0#usize rfl u4
  simp only [g3, product_eq', tr_with k3, g4, bind_tc_ok, unc]
  step with tagged_spec hp as ⟨n5, h5⟩
  have t25 : tagged p ≤ 25 := by unfold tagged; split <;> omega
  refine spec_bind (tags_runs n5 (by omega) (h5 ▸ u5)) ?_
  rintro ⟨v5, _⟩ ⟨rfl, rfl, k5⟩
  have l5 : v5.val.length = tagged p := by simpa using mapM_length u5
  obtain ⟨g6, k6⟩ := call_ok' u6
  have g6 : Program.source_small (tr p c5).program profile.NONCE = ok (mask, c6.1) := by rw [profile.NONCE]; exact g6
  simp only [g6, tr_with k6, bind_tc_ok, unc]
  have cu : keygen.program.after.CUBES.val = 2 := by simp [keygen.program.after.CUBES]
  have jo : keygen.program.after.JOIN.val = 0 := by simp [keygen.program.after.JOIN]
  have ca : keygen.program.CANDIDATES.val = 12 := by simp [keygen.program.CANDIDATES]
  refine spec_bind (runs_runs W hp (c := c6) (by omega) .P _ _ nv cu (by omega) u7) ?_
  rintro ⟨v7, _⟩ ⟨rfl, rfl, k7, l7⟩
  obtain ⟨g8, k8⟩ := givenP_eq (p := p) deposits.GAMMA _ (by simp [deposits.GAMMA]) jo u8
  obtain ⟨g9, k9⟩ := givenP_eq (p := p) 1#usize _ rfl jo u9
  obtain ⟨g10, k10⟩ := givenP_eq (p := p) _ _ nv cu u10
  obtain ⟨g11, k11⟩ := givenP_eq (p := p) 256#usize keygen.program.after.MOVE rfl (by simp [keygen.program.after.MOVE]) u11
  obtain ⟨g12, k12⟩ := star_eq W hp (c := c11) (by omega) u12
  obtain ⟨g13, k13⟩ := star_eq W hp (c := c12) (by omega) u13
  obtain ⟨g14, k14, a14, b14⟩ := tree_eq W hp (c := c13) (by omega) _ keygen.program.TOP_DIGITS keygen.program.after.SQUARES ca
    (by simp [keygen.program.TOP_DIGITS]) (by simp [keygen.program.after.SQUARES]) (by simp) u14
  obtain ⟨g15, k15⟩ := shows_eq W hp (c := c14) (by omega) _ 5#usize ca rfl u15
  obtain ⟨g16, k16⟩ := shows_eq W hp (c := c15) (by omega) 2#usize 6#usize rfl rfl u16
  obtain ⟨g17, k17, a17, b17⟩ := tree_eq W hp (c := c16) (by omega) 4#usize keygen.program.DIGITS 7#usize rfl
    (by simp [keygen.program.DIGITS]) rfl (by simp) u17
  obtain ⟨g18, k18⟩ := givenP_eq (p := p) 1#usize 13#usize rfl rfl u18
  obtain ⟨g19, k19⟩ := givenP_eq (p := p) 1#usize 13#usize rfl rfl u19
  obtain ⟨g20, k20⟩ := open_eq W hp (c := c19) (by omega) 0#usize rfl u20
  obtain ⟨g21, k21⟩ := source_eq (p := p) 256#usize rfl u21
  obtain ⟨g22, k22⟩ := open_eq W hp (c := c21) (by omega) 14#usize rfl u22
  simp only [g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, tr_with k21, at_zero, at_one,
    candidates_eq, under_eq, sums_eq, masks_eq, test_eq, rho_eq, product_eq', linear_eq,
    bind_tc_ok, unc]
  rw [← deref_val v5] at u23 u24
  refine spec_bind (sigmas_runs W hp (c := c22) (by omega) v5.deref (by rw [deref_val]; omega) u23 u24) ?_
  rintro ⟨⟨_, v24⟩, _⟩ ⟨rfl, h24, rfl, k24, l24⟩
  simp only [unc]
  refine spec_bind (runs_runs W hp (c := c24) (by omega) .Residue _ 15#usize cv rfl (by omega) u25) ?_
  rintro ⟨v25, _⟩ ⟨rfl, rfl, -, l25⟩
  rw [← h24] at e l24
  simp only [vec_eq' (v := v1) rfl, vec_eq' (v := v2) rfl, vec_eq' (v := v5) rfl, vec_eq' (v := v7) rfl, vec_eq' (v := v24) rfl,
    vec_eq' (v := v25) rfl] at e
  simp only [unc, show (tr p c25).program = c25.1 from rfl, uf, bind_tc_ok]
  cases a <;> obtain rfl := Result.ok_injective e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, true_and]
    rintro _ ⟨⟩
    exact ⟨hp, sv, ⟨l1, l2, l7, l25⟩, ⟨l5, by rw [l24, deref_val, l5]⟩, by simp [a14, b14, a17, b17]; decide⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

end Refine.Serac.Proof.Scripts.OnKeys
