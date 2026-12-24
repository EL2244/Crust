import Refine.Glaze.Proof.Centred.Rate
import Refine.Glaze.Proof.Wide
/-! # Rate and Install -/
noncomputable section
namespace Refine.Glaze.Centred
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering Steer Steer.Tab
open Common (Bytes Fq q)
open Fips204 (R Rq highBits useHint)
open Mldsa (par read intProduct Gives Poly rq ri r2 Red)
open Ans (q_eq)
open Comb (vec_read format_set)

attribute [local irreducible] rate
theorem row_in {r d} (h1 : Derives r d) (h2 : Sized r d) : RowIn r ∧ (0 ≤ r.dev2.val ∧ r.dev2.val < 2 ^ 17) ∧
    0 ≤ d.cell.val ∧ d.cell.val < 2 ^ 14 := by
  have s1 := h2.signers
  have s2 := h2.sizes
  have c : 0 ≤ d.cell.val ∧ d.cell.val < 2 ^ 14 := by rw [h1.format.2.2]; rcases s2.1 with e | e <;> rw [e] <;> decide
  have v1 := (h2.draw.2 (d.var1.1.val, d.var1.2.val) (by simp [pairs])).2.2.2
  have v0 := h2.wide.2.2.2.2.1
  have e1 := h1.variances
  have e0 := h1.wide
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at e1 e0 v1
  have sq {x : ℤ} (h : x ^ 2 < 2 ^ 40) : |x| < 2 ^ 20 := abs_lt_of_sq_lt_sq (by omega) (by decide)
  refine ⟨⟨by omega, by omega, sq (by omega), by rw [abs_lt]; omega, ?_⟩, by omega, c⟩
  by_cases z : r.dev0.val = 0
  · rw [z]; decide
  · rw [if_neg z] at e0
    have : (r.signers.val : ℤ) * d.cell.val ^ 2 ≤ 25 * (2 ^ 14) ^ 2 :=
      mul_le_mul (by omega) (pow_le_pow_left₀ c.1 c.2.le 2) (by positivity) (by decide)
    exact sq (by omega)
theorem rates : Rates := by
  intro hw p A r d f F ef h1 h2 hT hF T e bd
  have g := table_centred_spec p A _ _ hT f F hF
  rw [e, spec_ok] at g
  replace g := g.2
  exact (rate_runs hw (S := Steering.keyOf p.format A [] r.dev2.val d.cell.val (some F)) ⟨_, g⟩ r (row_in h1 h2).1 (by rw [ef]; rfl) bd).mono
    fun _ _ _ h => h.1

theorem installs : Installs := by
  intro hw p A hT l n b kept row hb er
  unfold centred.install install
  refine Runs.step (spec_mono (reads hw b) fun o ho => ?_)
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
  have hr := Wide.row_spec n
  rw [er, spec_ok] at hr
  obtain ⟨listed, rfl⟩ := (hr r).1 rfl
  obtain ⟨d, ed, h1, h2⟩ := spec_imp_exists (Wide.rowsHold.1 r listed)
  obtain ⟨i1, i2, i3⟩ := row_in h1 h2
  have c8 (s : Slice U8) (x) : core.slice.Slice.contains core.cmp.PartialEqU8 s x = ok (decide (x ∈ s.val)) := by
    convert contains_eq core.cmp.PartialEqU8 (fun x y => by simp [core.cmp.impls.PartialEqU8.eq]) s x
  have fe : core.cmp.PartialEq.ne.trait_default params.Format.Insts.CoreCmpPartialEqFormat r.format p.format =
      ok (decide (r.format ≠ p.format)) := by
    have e : params.Format.Insts.CoreCmpPartialEqFormat.eq r.format p.format = ok (decide (r.format = p.format)) := by
      cases r.format <;> cases p.format <;>
        simp [params.Format.Insts.CoreCmpPartialEqFormat.eq, read_discriminant, params.Format.read_discriminant]
    rw [ne_of_eq params.Format.Insts.CoreCmpPartialEqFormat e]; simp
  simp only [params.Row.centred, list.List.impl.rows, c8, fe, bind_tc_ok, deref_val, Start.mem_nats, ed]
  by_cases z0 : r.dev0.val = 0
  · rw [if_neg (by simp [IScalar.eq_equiv, z0]), if_pos (.inl z0)]; exact Runs.ok rfl
  rw [if_pos (by simpa [IScalar.eq_equiv] using z0)]
  by_cases z1 : r.number ∈ l.rows.val
  swap
  · rw [if_neg (by simpa using z1), if_pos (.inr (.inl z1))]; exact Runs.ok rfl
  rw [if_pos (by simpa using z1)]
  by_cases ef : r.format = p.format
  swap
  · rw [if_pos (by simpa using ef), if_pos (.inr (.inr ef))]; exact Runs.ok rfl
  rw [if_neg (by simpa using ef), if_neg (by simp [z0, z1, ef])]
  refine Runs.step (spec_mono (?_ : WP.spec _ fun a : Std.Array U8 64#usize => bytes a.val = basis (bytes p.rho.val) (bytes b.val))
    fun bd ebd => ?_)
  · unfold centred.digest
    simp only [lift, bind_tc_ok]
    refine spec_bind (labelled_fed (named "glaze/basis" (by simp)) _ (by simpa using hb)) fun x hx => spec_mono (fed_digest hx) fun a ea => ?_
    simpa [parts, basis] using ea
  refine Runs.step (spec_mono (table_centred_spec p A _ _ (hT _ _ i2 i3) f _ hf) fun T ⟨_, g⟩ => ?_)
  rw [← ebd]
  refine Runs.step (spec_mono (?_ : WP.spec _ fun o : Option (Std.Array U8 64#usize) => (o.map fun a => bytes a.val) =
    ((kept.map fun x => (x.row.val, bytes x.bd.val, bytes x.pd.val)).filter fun x => x.1 = r.number.val ∧ x.2.1 = bytes bd.val).map (·.2.2))
    fun o ho => ?_)
  · unfold centred.kept_for
    cases kept with
    | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    | some x =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, array_eq, Option.map_some, Option.filter_some,
        Start.array_inj, ← UScalar.eq_equiv, decide_eq_true_eq]
      by_cases a : x.row = r.number <;> by_cases b : x.bd = bd <;> simp [a, b]
  generalize (kept.map fun x => (x.row.val, bytes x.bd.val, bytes x.pd.val)).filter _ = K at ho
  rcases o with _ | pd <;> rcases K with _ | K <;> try cases ho
  · dsimp only
    rw [← show d.cell.val = ((q - 1) / 2 ^ r.cell_bits.val : ℤ) from h1.format.2.2]
    refine Runs.map (rate_runs hw (S := Steering.keyOf p.format A [] r.dev2.val d.cell.val (some (decode (bytes b.val)))) ⟨_, g⟩ r i1
      (by rw [ef]; rfl) bd) ?_
    rintro ⟨x, T'⟩ _ - ⟨rfl, t0, g'⟩
    rcases x with _ | ⟨k, pd⟩
    · simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    have cl : alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize core.clone.CloneI64) p.t0 = ok p.t0 := by
      obtain ⟨w, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := p.t0.slice) fun x _ => clone_array core.clone.CloneI64 (fun _ => rfl) x)
      simp [alloc.vec.CloneVec.clone, e, ← h]
    simp only [uncurry_apply_pair, bind_tc_ok, cl, steer.Table.set_t0]
    step with name_spec r d ed h2 bd pd as ⟨a, ea⟩
    exact ⟨r, rfl, d, ed, rfl, rfl, ea, rfl, rfl, rfl, steer_spec (Serves.t0 g' p.t0 (hT _ _ i2 i3).t0.1 (hT _ _ i2 i3).t0.2)⟩
  · refine Runs.some ?_
    step with name_spec r d ed h2 bd pd as ⟨a, ea⟩
    have e : bytes pd.val = K.2.2 := Option.some.inj ho
    exact ⟨r, rfl, d, ed, e ▸ ea, e, steer_spec g⟩
theorem claim : Claim := ⟨reads, centres, names, rates, counts, installs⟩

end Refine.Glaze.Centred
