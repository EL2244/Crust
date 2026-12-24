import Refine.GlazeJoined.Proof.Steer.Rate
/-! # Install -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val Runs Words64 cshake stream digest two)
open Glaze.Centred (noise noise_runs row_test up64)
open Glaze.Steer.Tab (Each snoc_get fill_row)
open Glaze.Steer (Upto cells_get cells_length abs_spec)
open Fips204 (highBits useHint)
open Mldsa (read r2)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

theorem v0_le (b : Bytes) (i : ℕ) : |(Glaze.Centred.decode b).v0 i| ≤ 2 ^ 23 := by
  simp only [Glaze.Centred.decode, Glaze.Centred.signed, Glaze.Steering.sgn, abs_le]
  omega
theorem row_is (rows : RowsHold) {l : keys.List} {n r} (e : l.row n = .ok (some r)) : IsRow r ∧ r.core.number = n := by
  have c8 : core.slice.Slice.contains core.cmp.PartialEqU8 l.rows.deref n = ok (decide (n ∈ l.rows.deref.val)) := by
    convert contains_eq core.cmp.PartialEqU8 (fun x y => by simp [core.cmp.impls.PartialEqU8.eq]) l.rows.deref n
  simp only [keys.List.row, c8, bind_tc_ok] at e
  split at e
  · have := rows.1 n l.form
    rw [e, spec_ok] at this
    exact ⟨(this.1 r rfl).1, (this.1 r rfl).2.1⟩
  · simp at e
attribute [local irreducible] Glaze.Runs rate
theorem install_runs (rows : RowsHold) : Installs := by
  intro hw p A l n b kept row hb er hk
  unfold install.install install
  refine Runs.step (spec_mono (Glaze.Centred.reads hw b) fun o ho => ?_)
  rw [bytes_length]
  by_cases lb : b.length = 619072
  swap
  · rw [if_neg lb] at ho
    rw [ho, if_pos lb]
    exact Runs.some (by simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  rw [if_pos lb] at ho
  obtain ⟨f, rfl, hf⟩ := ho
  rw [if_neg (not_not.2 lb)]
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, er]
  rcases row with _ | r
  · exact Runs.some (by simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  obtain ⟨hr, rfl⟩ := row_is rows er
  have hc := (rows.2.1 r hr).2
  simp only [bind_tc_ok]
  refine Runs.step (spec_mono (key_fits_spec r p) fun fits hfit => ?_)
  by_cases z : KeyFits r p
  swap
  · rw [if_neg (mt hfit.1 z), if_pos z]; exact Runs.ok rfl
  rw [if_pos (hfit.2 z), if_neg (not_not.2 z)]
  refine Runs.step (spec_mono (?_ : WP.spec _ fun a : Std.Array U8 64#usize => bytes a.val = Glaze.Centred.basis (bytes p.rho.val) (bytes b.val))
    fun bd ebd => ?_)
  · unfold glaze.centred.digest
    simp only [lift, bind_tc_ok]
    refine spec_bind (Glaze.labelled_fed (Glaze.named "glaze/basis" (by simp)) _ (by simpa using hb)) fun x hx => spec_mono (Glaze.fed_digest hx) fun a ea => ?_
    simpa [parts, Glaze.Centred.basis] using ea
  have lt : p.t0.length = (par (setOf p.format)).k := z.1 ▸ z.2.2.1
  refine Runs.step (spec_mono (new_spec r (facts hr) p A (hk r rfl z).matrix ⟨lt, z.2.2.2⟩ f _ ⟨hf, fun i _ => v0_le _ i⟩) fun T ⟨_, g⟩ => ?_)
  refine Runs.step (spec_mono (kept_spec hc bd) fun held eh => ?_)
  rw [← ebd, ← eh]
  have cl : alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize core.clone.CloneI64) p.t0 = ok p.t0 := by
    obtain ⟨w, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := p.t0.slice) fun x _ => clone_array core.clone.CloneI64 (fun _ => rfl) x)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  have fresh : Runs (do
      let (o2, table1) ← install.rate T r bd
      let r2 ← core.option.Option.ok_or o2 glaze.centred.Refused.Rate
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (_, pd) := val2
        let table2 ← steer.Table.set_t0 table1 p.t0.deref
        let nm ← install.name r bd pd
        let v ← alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize core.clone.CloneI64) p.t0
        ok (core.result.Result.Ok ({ tr := p.tr, t0 := v, table := table2, «name» := nm, form := r.form, passed := { row := r.core.number, bd := held, pd } } : install.Installed))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual install.Installed
          (core.convert.FromSame glaze.centred.Refused) residual)
      ((rate (steerKey r p A) (Glaze.Centred.decode (bytes b.val)) r (bytes bd.val)).map
        (·.elim (Except.error glaze.centred.Refused.Rate) fun pd => Except.ok (bytes bd.val, pd)))
      fun x y => match x, y with
        | .Err e, .error e' => e = e'
        | .Ok x, .ok (bd, pd) => ∃ r' ∈ some r, InstalledAs x r' p A (bytes b.val) bd pd
        | _, _ => False := by
    refine Runs.map (rate_runs hw r g.1 (facts hr) hc (by rw [← z.1]; rfl) bd) ?_
    rintro ⟨x, T'⟩ _ - ⟨rfl, g'⟩
    rcases x with _ | ⟨k, pd⟩
    · simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    simp only [uncurry_apply_pair, bind_tc_ok, cl, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    step with set_t0_spec T' p.t0.deref (by rw [deref_val]; exact z.2.2.2) as ⟨T2, e2, l2⟩
    rw [deref_val, show p.t0.val.length = _ from lt] at l2
    step with name_spec hc bd pd as ⟨a, ea⟩
    have g2 : Frame T2 (steerKey r p A) (Glaze.Centred.decode (bytes b.val)) r.core.signers.val := by rw [e2]; exact g'.t0 _ _
    exact ⟨r, rfl, rfl, rfl, rfl, ea, by rw [eh], steer_spec ⟨g2, l2⟩⟩
  rcases kept with _ | x
  · exact fresh
  simp only [Option.map_some, Option.filter_some, array_eq, bind_tc_ok, Glaze.Start.array_inj, ← UScalar.eq_equiv, decide_eq_true_eq]
  by_cases a : x.row = r.core.number
  swap
  · rw [if_neg a, if_neg fun w => a w.1]; exact fresh
  by_cases c : x.bd = held
  swap
  · rw [if_pos a, if_neg c, if_neg fun w => c w.2]; exact fresh
  rw [if_pos a, if_pos c, if_pos ⟨a, c⟩, cl]
  refine Runs.some ?_
  step with name_spec hc bd x.pd as ⟨a, ea⟩
  exact ⟨r, rfl, rfl, rfl, rfl, ea, by rw [eh], steer_spec g⟩

end Refine.GlazeJoined.Steers
