import Refine.Glaze.Statement.Taken
import Refine.Glaze.Proof.Listed.Check
import Refine.Glaze.Proof.KeyCheck.Design
/-! # from_dealer and passes -/
noncomputable section
namespace Refine.Glaze.Taken
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Mldsa (read_spec)
open Listed (rowOf verdict designed told design_spec)

theorem unlike_spec (κ : Ints) (h : Std.Array I64 128#usize) :
    key.unlike κ h ⦃ r => r = true ↔ (ip κ).toList.take 128 ≠ ints h.val ⦄ := by
  have hN := N_val
  unfold key.unlike
  step as ⟨n, en⟩
  have hn : n.val = 128 := by rw [en, hN]
  have loop : key.unlike_loop ⟨0#usize, n⟩ κ h 0#i64 ⦃ r => r = 0#i64 ↔ ∀ i < 128, κ.val[i]! = h.val[i]! ⦄ := by
    unfold key.unlike_loop
    refine index_loop _ (fun u (x : I64) => x = 0#i64 ↔ ∀ i < u, κ.val[i]! = h.val[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' o hi e g
      have hi : i.val < 128 := hn ▸ hi
      simp only [key.unlike_loop.body, e, bind_tc_ok, lift]
      step with read_spec κ i (by show _ < 256; omega) as ⟨x, ex⟩
      step with read_spec h i hi as ⟨y, ey⟩
      refine ⟨_, rfl, ?_⟩
      rw [Nat.forall_lt_succ_right, ← g, ← ex, ← ey]
      simp only [IScalar.eq_equiv_bv_eq, IScalar.bv_or, IScalar.bv_xor]
      exact BitVec.or_eq_zero_iff.trans (and_congr_right fun _ => BitVec.xor_eq_zero_iff)
    · intro it it' o e g
      simp only [key.unlike_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [hn] at g⟩
  refine spec_bind loop fun o g => (spec_ok _).2 ?_
  rw [bne_iff_ne, ne_eq, g]
  have get (i) (hi : i < 128) (h1 h2) : ((ip κ).toList.take 128)[i]'h1 = (ints h.val)[i]'h2 ↔ κ.val[i]! = h.val[i]! := by
    rw [List.getElem_take, Vector.getElem_toList, ← getElem!_pos (ip κ) i (by omega), ip_get! _ _ (by omega), IScalar.eq_equiv,
      getElem!_pos h.val i (by simpa using hi)]
    simp [ints]
  exact not_congr ⟨fun g => List.ext_getElem (by simp) fun i h1 h2 => (get i (by simpa using h2) h1 h2).2 (g i (by simpa using h2)),
    fun g i hi => (get i hi (by simpa using hi) (by simpa using hi)).1 (by simp only [g])⟩

theorem told_ok (κ g) : told (.Ok (κ, g)) = .ok (ip κ, Nonce.wideOf g) := rfl
theorem fromDealer : FromDealer := by
  intro _ row d rest h v b ver hd
  have ev : (ver != list.VERSION) = true ↔ ver.val ≠ 1 := by simp [UScalar.eq_equiv, list.VERSION]
  obtain ⟨c, e, s⟩ := spec_imp_exists (KeyCheck.named_spec row d rest v b hd.plain)
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (KeyCheck.blank_spec rest.x.deref)
  rw [deref_val] at hz
  obtain ⟨r, er, t⟩ := spec_imp_exists (design_spec row d hd rest)
  dsimp only
  unfold key.from_dealer
  by_cases one : ver.val = 1
  swap
  · rw [if_neg fun n => one n.1, if_pos (ev.2 one)]
  rw [if_neg fun x => ev.1 x one]
  simp only [one, true_and]
  split
  · rename_i n
    obtain rfl := s.2 n
    split
    · rename_i some
      have z0 : z = false := Bool.eq_false_iff.2 fun c => hz.1 c some
      rw [designed, if_pos n.1] at t
      generalize verdict d rest = V at t
      match r, V, t with
      | .Ok (κ, g), .ok y, t =>
        have ek : ip κ = y.1 := by rw [told_ok, Except.ok.injEq] at t; rw [← t]
        obtain ⟨u, eu, hu⟩ := spec_imp_exists (unlike_spec κ h)
        rw [ek] at hu
        dsimp only
        by_cases same : y.1.toList.take 128 = ints h.val
        · have : u = false := Bool.eq_false_iff.2 fun c => hu.1 c same
          rw [if_pos same]
          exact ⟨κ, ek, by simp [e, ez, z0, er, eu, this, ct.open, core.result.Result.Insts.CoreOpsTry.branch, pure]⟩
        · rw [if_neg same]
          simp [e, ez, z0, er, eu, hu.2 same, ct.open, core.result.Result.Insts.CoreOpsTry.branch]
      | .Err x, .error y, t =>
        obtain rfl : x = y := Except.error.inj t
        simp [e, ez, z0, er, ct.open, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · rename_i none
      simp [e, ez, hz.2 none, ct.open]
  · rename_i n
    have : c = false := Bool.eq_false_iff.2 fun x => n (s.1 x)
    simp [e, this]
theorem passes : Passes := by
  intro _ row d rest h
  obtain ⟨r, e, t⟩ := spec_imp_exists (design_spec row d h rest)
  rw [← t]
  unfold key.passes
  rw [e]
  match r with
  | .Ok (κ, g) => simp [told, core.result.Result.Insts.CoreOpsTry.branch]
  | .Err _ => simp [told, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.Glaze.Taken
