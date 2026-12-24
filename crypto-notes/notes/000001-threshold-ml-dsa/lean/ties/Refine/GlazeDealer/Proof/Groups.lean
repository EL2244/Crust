import Refine.GlazeDealer.Statement
import Refine.GlazeDealer.Proof.Groups.Tests
import Refine.Glaze.Proof.Joined
import Refine.Glaze.Proof.KeyCheck.OfKey
import Refine.Glaze.Witness.Listed
/-! # The groups -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real)
open Mldsa (par)

theorem small_mono {a b : ℕ} (h : a ≤ b) {x : R} (hx : Small a x) : Small b x :=
  fun v hv => (hx v hv).trans_le (pow_le_pow_right₀ (by norm_num) h)
/-- The samplers of a row are made, with two or three variances. -/
theorem samplers_ok (hw : Words64) {r d} (hr : IsRow r ∨ IsListed r) (ed : params.derive r = ok d) : ∃ s, nonce.Samplers.new d = ok s := by
  have l : Argument.level192 ∈ Argument.levels := by simp [Argument.levels]
  let _ := Witness.zeros
  rcases hr with hr | hr
  · obtain ⟨g, A, K, w⟩ := Witness.world r hr _ l
    exact ⟨_, ok_inj ((w.row.1 ▸ w.made.derived).symm.trans ed) ▸ w.made.samplers⟩
  · obtain ⟨g, A, f, K, w⟩ := Witness.listing hw r hr _ l
    exact ⟨_, ok_inj ((w.row.1 ▸ w.made.derived).symm.trans ed) ▸ w.made.samplers⟩
theorem Low.wide {f p} (h : Low f p) : (par (setOf f)).k ≤ p.t0.length ∧ ∀ x ∈ p.t0.val, Small 40 (ip x) :=
  ⟨h.1, fun x hx => small_mono (by decide) (h.small.2 x hx)⟩
theorem publicIs {r p A} (k : KeyIs r.format p A) (π) (u : Option (Vec Ints)) (s : Suits r p (u.map (·.val))) (d t z tag) :
    PublicIs (group r π p u d t z tag) A ∧ (setting (group r π p u d t z tag)).k ≤ p.t0.length ∧ ∀ x ∈ p.t0.val, Small 40 (ip x) :=
  ⟨⟨s.1.1, k.pk, k.matrix, k.t1, k.tr, fun x hx => by
    cases hx
    exact ⟨(Nat.le_add_right _ _).trans (s.2.2 _ rfl).1.ge, fun y hy => small_mono (by decide) ((s.2.2 _ rfl).2 y hy)⟩, k.rho⟩,
    s.1.2.wide⟩
/-- group on a row whose numbers are in range. -/
theorem group_any [Ext] (hw : Words64) {r d} (hr : IsRow r ∨ IsListed r) (ed : params.derive r = ok d) (D : Derives r d) (S : Sized r d) (π p) (u : Option (Vec Ints)) (A) (x)
    (h : Given r p A) : dealer.group r π p u x ⦃ y => if Suits r p (u.map (·.val)) ∧ Proved π then
      ∃ t s, y = .Ok (group r π p u d t s (x.map (·.«name»))) ∧ nonce.Samplers.new d = ok s ∧
        match (generalizing := false) x with | some i => t = i.table | none => steer.Table.new p r.dev2 d.cell = ok t
      else y = .Err .Unsupported ⦄ := by
  obtain ⟨s, es⟩ := samplers_ok hw hr ed
  unfold dealer.group
  have e : (u.map (·.deref)).map (·.val) = u.map (·.val) := by cases u <;> simp
  have fits := centre_fits_spec r (u.map (·.deref))
  rw [e] at fits
  refine spec_bind (by cases u <;> exact fits : WP.spec _ fun b => b = true ↔ ((u.map (·.val)).isSome ↔ r.t.val < r.n.val ∧ 13 ≤ r.t.val) ∧
    ∀ x ∈ u.map (·.val), x.length = polys r ∧ ∀ a ∈ x, Small 36 (ip a)) fun b eb => ?_
  split
  swap
  · rename_i c
    exact (spec_ok _).2 (by rw [if_neg fun z => c (eb.2 z.1.2)])
  rename_i c
  step with proved_spec π as ⟨b1, e1⟩
  split
  swap
  · rename_i c1
    exact (spec_ok _).2 (by rw [if_neg fun z => c1 (e1.2 z.2)])
  rename_i c1
  step with key_fits_spec r p fun z => (h.1 z).t1.1.1 as ⟨b2, e2⟩
  split
  swap
  · rename_i c2
    exact (spec_ok _).2 (by rw [if_neg fun z => c2 (e2.2 z.1.1)])
  rename_i c2
  obtain ⟨ef, low⟩ := e2.1 c2
  have yes : Suits r p (u.map (·.val)) ∧ Proved π := ⟨⟨⟨ef, low⟩, eb.1 c⟩, e1.1 c1⟩
  simp only [ed, es, bind_tc_ok, yes, and_self, if_true]
  cases x with
  | some i => exact (spec_ok _).2 ⟨_, _, rfl, rfl, rfl⟩
  | none =>
    have k := h.1 ef
    have sz := S.sizes
    have cell : 0 ≤ d.cell.val ∧ d.cell.val < 2 ^ 14 := by
      have h := D.format.2.2
      rcases S.sizes.1 with c | c <;> rw [c] at h <;> rw [h] <;> decide
    obtain ⟨T, eT, -⟩ := spec_imp_exists (steers_at p r.format ef _ r.dev2 d.cell k.matrix
      low.wide ⟨by omega, by omega⟩ cell)
    simp only [eT, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, _, rfl, rfl, rfl⟩
/-- The group with no file, on a row of the crate. -/
theorem group_spec [Ext] (hw : Words64) {r} (hr : IsRow r) (π p) (u : Option (Vec Ints)) (A) (h : Given r p A) :
    dealer.group r π p u none ⦃ y => if Suits r p (u.map (·.val)) ∧ Proved π then
      ∃ d t s L, y = .Ok (group r π p u d t s none) ∧ Made (group r π p u d t s none) A L else y = .Err .Unsupported ⦄ := by
  obtain ⟨d, ed, D, S⟩ := spec_imp_exists (rowsHold.1 r hr)
  refine spec_mono (group_any hw (.inl hr) ed D S π p u A none h) fun y hy => ?_
  split_ifs at hy ⊢ with c
  · obtain ⟨t, s, e, es, et⟩ := hy
    obtain ⟨su, L, hL⟩ := c
    have := S.sizes
    exact ⟨d, t, s, L, e, hr, ed, publicIs (h.1 su.1.1) π u su d t s none, et, es, hL, by show r.per_block.val ≤ _; omega, rfl⟩
  · exact hy
theorem groupsPlain : GroupsPlain := by
  intro _ r π p u A hw h
  unfold dealer.group_plain
  by_cases hx : IsRow r
  swap
  · simp [tabled_no hx, hx]
  · rw [tabled_yes hx, bind_tc_ok, if_pos rfl]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (group_spec hw hx π p u A h) fun y hy => ?_
    simp only [hx, true_and]
    split_ifs at hy ⊢
    · obtain ⟨d, t, s, L, rfl, m⟩ := hy
      simp only [alloc.sync.Arc.new, bind_tc_ok]
      exact (spec_ok _).2 ⟨d, t, s, L, rfl, m⟩
    · subst hy
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem groupsListed : GroupsListed := by
  intro _ n π p u x hw
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (Wide.row_spec n)
  refine ⟨fun none => ?_, fun r A hr en h => ⟨fun b hb => ?_, ?_⟩⟩
  · cases o with
    | some r => exact (none r ((ho r).1 rfl).1 ((ho r).1 rfl).2).elim
    | none => simp [dealer.group_listed, eo, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · cases x with
    | none => exact hb.elim
    | some i => obtain ⟨-, l, kept, e⟩ := hb; exact install_keeps e
  obtain rfl := (ho r).2 ⟨hr, en⟩
  obtain ⟨d, ed, D, S⟩ := spec_imp_exists (Wide.rowsHold.1 r hr)
  unfold dealer.group_listed
  simp only [eo, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with tables_fit_spec r p x as ⟨b, eb⟩
  split
  swap
  · rename_i c
    exact (spec_ok _).2 (by rw [if_neg fun z => c (eb.2 z.1)])
  rename_i c
  refine spec_bind (group_any hw (.inr hr) ed D S π p u A x h) fun y hy => ?_
  simp only [eb.1 c, true_and]
  split_ifs at hy ⊢ with c2
  · obtain ⟨t, s, rfl, es, et⟩ := hy
    obtain ⟨su, L, hL⟩ := c2
    have := S.sizes
    simp only [alloc.sync.Arc.new, bind_tc_ok]
    refine (spec_ok _).2 ⟨d, t, s, L, rfl, ed, es, et, fun file hf => ⟨hr, ed, publicIs (h.1 su.1.1) π u su d t s _, ?_, es, hL,
      by show r.per_block.val ≤ _; omega⟩⟩
    cases file <;> cases x
    · exact ⟨et, rfl⟩
    · exact hf.elim
    · exact hf.elim
    · obtain ⟨lb, l, kept, e⟩ := hf
      exact ⟨lb, l, kept, _, e, et, rfl⟩
  · subst hy
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
/-- A public part of some group. -/
theorem keyIs_of (f) (p : fips.Public) (rho) (h : ∀ g : session.Group, g.public = p → g.row.format = f →
      (∀ u ∈ g.centre, (setting g).l ≤ u.length ∧ ∀ x ∈ u.val, Small 40 (ip x)) → PublicIs g (Mldsa.matrixOf _ real Mldsa.used rho)) :
    KeyIs f p (Mldsa.matrixOf _ real Mldsa.used rho) := by
  obtain ⟨a, ea, -⟩ := spec_imp_exists tabled.1
  obtain ⟨r, hr⟩ : ∃ r, IsRow r := by
    have t := tabled.1
    rw [ea, spec_ok] at t
    obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos (l := a.val) (by simp)
    exact ⟨r, .inl ⟨a, ea, hr⟩⟩
  obtain ⟨g, -⟩ := Witness.world r hr Argument.level192 (by simp [Argument.levels])
  have k := h { g with «public» := p, row := { g.row with format := f }, centre := none } rfl rfl nofun
  exact ⟨k.pk, k.matrix, k.t1, k.tr, k.rho⟩
theorem publics : Publics := by
  intro hw f rho P A
  refine ⟨fun s ls hs => spec_mono (KeyCheck.ofKey hw f rho s ls hs) fun p ⟨e1, e2, e3, _, e5, e6⟩ =>
    ⟨e1, keyIs_of f p _ e6, ⟨?_, fun x hx v hv => ?_⟩, e5.2, e2, e3⟩, fun t1 t0 l1 h1 =>
      spec_mono (Glaze.publics f rho t1 t0 l1.ge h1) fun p ⟨e1, e2, e3, e4, e5⟩ => ⟨e1, keyIs_of f p _ e5, e4.2, e2, e3⟩⟩
  · have := congrArg List.length e3
    simp only [List.length_map, Vector.length_toList] at this
    exact this.ge
  · have m := e3 ▸ List.mem_map_of_mem (f := ip) hx
    obtain ⟨w, -, e⟩ := Vector.mem_map.1 (Vector.mem_toList_iff.1 m)
    obtain ⟨a, -, rfl⟩ := Vector.mem_map.1 (e ▸ hv)
    have := Fips204.power2Round_spec a
    rw [abs_le]; constructor <;> omega

end Refine.Glaze.Dealer
