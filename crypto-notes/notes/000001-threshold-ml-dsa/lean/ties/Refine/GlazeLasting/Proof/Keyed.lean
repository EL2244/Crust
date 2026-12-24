import Refine.GlazeLasting.Proof.Keyed.Tests
import Refine.GlazeLasting.Statement.Met
import Refine.GlazeJoined.Proof.Keys.Starts
/-! # load, checked and group in the plain and the tossed form

The proofs are those of Refine.GlazeJoined, where the plain kind serves only to show that the grid has no bits. -/
noncomputable section
namespace Refine.GlazeLasting.Keyed
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset GlazeJoined
open GlazeJoined.Held hiding sized_spec centre_fits_spec tested_spec open_spec
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Glaze (ip_get ip_get! small_iff rounded pairs)
open Glaze.Play.Steps (shape_spec)
open Glaze.Nonce (wideOf restOf KeyIn)
open _root_.Glaze.Game (Starts)
variable {r : rows.Row} {f : rows.Follows}

theorem open_spec [Ext] (hw : Words64) {reciprocal root} (ans : Answers reciprocal root) (st : Starts reciprocal root) (g) (l : keys.List) (e : keys.Entry)
    (er : l.row e.row = ok (some r)) (hp : Bare r.form) (hf : Follows r f) (sealed : Bool) :
    keys.open_entry g l e sealed ⦃ y => Told (Is reciprocal root r f g e) y.1 (loaded r l f.check (bytes g.val) e (sealed = true)) ⦄ := by
  have hN := N_val
  have hr := (row_at er).2.1
  have pl := polys_le r.core
  have sz := (row_sizes hr).signers
  obtain ⟨b1, e1, h1⟩ := spec_imp_exists (serves_spec l r e.set.deref)
  obtain ⟨b2, e2, h2⟩ := spec_imp_exists (sized_spec hr hp e.set.deref e.id e.share.len e.rest.len e.pairs.len e.scale (by simp) (share := e.share.val)
    (rest := e.rest.val) (n := e.pairs.length) (by simp) (by simp) (by simp))
  obtain ⟨i, ei, hi⟩ := spec_imp_exists (group_read r)
  obtain ⟨m, em, hm⟩ := spec_imp_exists stored
  have g0 := group_nonneg hr
  rw [deref_val] at h1 h2
  unfold keys.open_entry loaded
  simp only [er, core.option.Option.ok_or, br_ok, bind_tc_ok, ne_of_eq form.Form.Insts.CoreCmpPartialEqForm (form_eq _ _), e1, e2, ei, em, ct.open,
    show @keys.open_entry_loop3 = keys.open_entry_loop1 from rfl]
  by_cases A : e.form = r.form ∧ (sealed = true → groupSize r = 0) ∧ b1 = true ∧ b2 = true
  swap
  · rw [if_pos (show ¬ (_ ∧ _ ∧ Serves l r _ ∧ _) by rwa [← h1, ← h2])]
    have : i > 0#i64 ↔ ¬ groupSize r = 0 := by rw [gt_iff_lt, IScalar.lt_equiv, hi]; simp; omega
    by_cases c1 : e.form = r.form <;> cases sealed <;> by_cases c2 : groupSize r = 0 <;> cases b1 <;> cases b2 <;> simp_all [Told]
  obtain ⟨A1, A2, rfl, rfl⟩ := A
  have sv := h1.1 rfl
  have sd := h2.1 rfl
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sd
  rw [if_neg (show ¬ ¬ (_ ∧ _ ∧ Serves l r _ ∧ _) from not_not.2 ⟨A1, A2, sv, h2.1 rfl⟩), if_neg (by simpa using A1)]
  have below (j) (hj : j ∈ e.set.val) : j.val < r.core.n.val := s3 _ (mem_nats.1 hj)
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (digest_spec hw g r hr e (by omega) (by omega) (by have := sv.2.2.1; rw [nats_length] at this; omega)
    fun j hj => (below j hj).trans_eq s6.symm)
  obtain ⟨b3, e3, h3⟩ := spec_imp_exists (bad_share_spec r e.share.deref e.rest.deref m (by simp; omega) (by omega))
  obtain ⟨b4, e4, h4⟩ := spec_imp_exists (keys_apart_spec e.pairs.deref e.set.deref e.id (by have := s3 _ s1; simp; change e.pairs.val.length = _ at s6; omega))
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (tested_spec ans st hr hp hf ⟨e.rest, e.scale⟩)
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (same_spec e.digest d)
  obtain ⟨_, eu, -⟩ := spec_imp_exists (idle_spec e.digest d)
  simp only [deref_val, hm] at h3 h4
  simp only [ed, e3, e4, ez, eu, bind_tc_ok, if_true, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, uncurry_apply_pair, ey, clone_set]
  have nz : sealed = true → ¬ i > 0#i64 := fun q => by have := A2 q; scalar_tac
  by_cases c : sealed = true → stamp r (bytes g.val) e = bytes e.digest.val
  swap
  · obtain ⟨rfl, c'⟩ := Classical.not_imp.1 c
    rw [if_pos rfl, if_neg (nz rfl), if_pos (by rw [hz, hd]; exact c'), if_pos (And.intro rfl c')]; simp [Told]
  rw [if_neg (show ¬ (sealed = true ∧ _ ≠ _) from fun z => z.2 (c z.1))]
  cases sealed <;> [rw [if_neg Bool.false_ne_true]; rw [if_pos rfl, if_neg (nz rfl), if_neg (by rw [hz, hd]; exact not_not.2 (c rfl))]]
  all_goals
    cases b3
    swap
    · rw [if_pos rfl, if_neg fun z => by simpa using h3.2 z.1]; simp [Told]
    cases b4
    · rw [if_neg (by simp), if_neg (by simp), if_neg fun z => by simpa using h4.2 z.2]; simp [Told]
    rw [if_neg (by simp), if_pos rfl, if_pos ⟨h3.1 rfl, h4.1 rfl⟩]
    obtain T | err := y <;> rcases hv : passed r f.check ⟨e.rest, e.scale⟩ with e' | κ <;> rw [hv] at hy <;>
      simp only [Told] at hy <;> simp only [core.result.Result.map_err, bind_tc_ok, br_ok, br_err, pass_err,
        keys.open_entry.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckLoad.call_once]
    swap
    · simp [Told]
    obtain ⟨eκ, wid, sm, ki⟩ := hy
    step as ⟨n, en⟩
    step with match_spec e.kappa T n (by rw [en, hN]) as ⟨T', o, eT, ho⟩
    subst eT
    rw [eκ] at ho
    split <;> rename_i c
    · rw [if_neg (ho.1 c)]; simp [Told]
    rw [if_pos (not_not.1 (mt ho.2 c)), spec_ok]
    obtain ⟨T₀, sh, eT, -⟩ := id wid
    obtain ⟨c1, -, -, -, c5⟩ := sh.copied
    refine ⟨rfl, eκ, wid, ⟨s2, below⟩, ⟨s4, fun x hx v hv => ((h3.1 rfl).1 x hx v hv).trans_lt (by norm_num)⟩, eκ ▸ sm, ⟨s7, by rw [eT, c1], ?_⟩, ?_, ki⟩
    · rw [eT, ← hf.check.1.1]; exact c5
    · rw [eT, ← hf.check.1.2.2.2.2.2.2.2.2.1]; exact sh.variances
attribute [local irreducible] Glaze.Centred.decode InstalledAs CentreFits IsRow in
theorem group_spec [Ext] {p A u x file bd pd} (hk : KeyIs p.format p A) (hr : IsRow r) (hp : Bare r.form) (fits : KeyFits r p) (h : InstalledAs x r p A file bd pd)
    (centre : CentreFits r (Option.map (·.val) u)) : keys.group p u x ⦃ y => ∃ g : keys.Group, y = .Ok g ∧ g.row = r ∧
      ∀ e : g.public = p, Built g (e ▸ A) (Glaze.Centred.decode file) ⦄ := by
  unfold InstalledAs at h
  unfold keys.group
  step with read_spec x.«name» 0#usize (by simp) as ⟨n, en⟩
  have named : RowAt x.form n.val r := by
    refine ⟨hr, ?_, h.2.2.1.symm⟩
    have := congrArg (·[0]!) h.2.2.2.1
    simp only [steeringName, le_one, List.singleton_append, List.cons_append, List.getElem!_cons_zero] at this
    rw [bytes, getElem!_pos _ _ (by simp), List.getElem_map, ← getElem!_pos x.«name».val 0 (by simp)] at this
    rw [en]; exact (congrArg Fin.val this).symm
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (formed_at n x.form)
  obtain rfl := (ho r).2 named
  simp only [eo, core.option.Option.ok_or, br_ok, bind_tc_ok, array_ne, rows_ne]
  rw [if_neg (by simp [h.1]), if_neg (by simp [h.2.1])]
  step with Steers.key_fits_spec r p as ⟨b, hb⟩
  rw [if_pos (hb.2 fits)]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ CentreFits r (u.map (·.val))) ?_ fun b' hb' => ?_
  · cases u
    · exact centre_fits_spec hr hp none
    · simpa only [keys.given_fits, Option.map_some, deref_val] using centre_fits_spec hr hp (some (alloc.vec.Vec.deref _))
  rw [if_pos (hb'.2 centre)]
  step with (rowsHold.2.1 r hr).1 as ⟨f, hf⟩
  step with key_name_spec p hk as ⟨g, eg⟩
  obtain ⟨s, es⟩ := samplers_any hr hf
  rw [es, bind_tc_ok, boxed_eq, bind_tc_ok, spec_ok]
  exact ⟨_, rfl, rfl, fun _ => ⟨⟨hr, hp⟩, hf, ⟨hk, fits⟩, eg, h.2.2.2.2.2, es, centre⟩⟩
theorem opened [Ext] (hw : Words64) {reciprocal root} (ans : Answers reciprocal root) (st : Starts reciprocal root) {g} {l : keys.List} {e K sealed z} (hp : Bare l.form)
    (h : keys.open_entry g l e sealed = ok (.Ok K, z)) : ∃ r, RowAt K.form K.row.val r ∧ K.id ∈ K.set.val ∧ Tested r K := by
  obtain ⟨o, ho, row⟩ := spec_imp_exists (((Held.lists hw).2 l).1 e.row)
  obtain _ | r := o
  · simp [keys.open_entry, ho, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h
  obtain ⟨-, isRow, num, frm⟩ := (row r).1 rfl
  obtain ⟨f, -, fol⟩ := spec_imp_exists (rowsHold.2.1 r isRow).1
  have a := open_spec hw ans st g l e ho (frm ▸ hp) fol sealed
  rw [h, spec_ok] at a
  cases hl : loaded r l f.check (bytes g.val) e (sealed = true) <;> rw [hl] at a <;> simp only [Told, Is, Prod.mk.injEq] at a
  unfold loaded at hl
  have sized := not_not.1 fun c => by rw [if_pos c] at hl; cases hl
  obtain ⟨⟨a1, -, -, a4, a5, -, a7, -⟩, -, -, t⟩ := a
  exact ⟨r, ⟨isRow, a4 ▸ num, a5.symm⟩, by rw [a1, a7]; exact mem_nats.2 sized.2.2.2.1, t⟩
end Keyed

theorem Sign.delivers : Sign.Delivers := by
  refine fun hw => ⟨fun p A u x r file bd pd hk hr hp fits h c => ?_, fun g A Φ named l e K built hp h => ?_⟩
  · obtain ⟨_, e, g, rfl, h⟩ := Aeneas.Std.WP.spec_imp_exists (Keyed.group_spec hk hr hp fits h c)
    exact ⟨g, e, h⟩
  obtain ⟨r, at', mem, tested⟩ : ∃ r, GlazeJoined.RowAt K.form K.row.val r ∧ K.id ∈ K.set.val ∧ GlazeJoined.Tested r K := by
    rcases h with h | h <;> [unfold glaze_joined.keys.load at h; unfold glaze_joined.keys.checked at h] <;>
    · obtain ⟨⟨y, z⟩, e1, e2⟩ := Glaze.Dealer.bind_ok h
      obtain rfl : y = .Ok K := Glaze.Dealer.ok_inj e2
      exact Keyed.opened hw GlazeJoined.answers GlazeJoined.starts hp e1
  refine ⟨built, fun _ => mem, fun s => ?_⟩
  have f1 : GlazeJoined.formOf K.form = GlazeJoined.formOf g.row.form := s.2.1
  have n1 : K.row.val = g.row.core.number.val := s.2.2.1
  simp only [GlazeJoined.formOf, Prod.mk.injEq] at f1
  have f2 : g.row.form = K.form := by
    generalize g.row.form = a, K.form = b at f1
    cases a; cases b
    exact congrArg₂ _ (Aeneas.Std.UScalar.eq_of_val_eq f1.1.symm) (Aeneas.Std.UScalar.eq_of_val_eq f1.2.symm)
  exact at'.unique ⟨built.row.1, n1.symm, f2⟩ ▸ tested

end Refine.GlazeLasting
