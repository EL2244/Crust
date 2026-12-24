import Refine.GlazeDealer.Proof.Groups
import Refine.GlazeDealer.Proof.Entries.Checked
import Refine.Glaze.Game
/-! # entries and assemble -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq modq ntt)
open Mldsa (par read_spec set_get Poly Red AllRed rq vq ri vi IsMatrix)
open Listed (slice_read)
open List (range Forall₂)


/-! ## entries -/

theorem narrow_spec (κ : Ints) (h : KeyCheck.K1 (ip κ)) (n : Usize) (hn : n.val = 128) (s) :
    list.entry_loop ⟨0#usize, n⟩ κ s ⦃ r => ints r.val = (ip κ).toList.take 128 ⦄ := by
  unfold list.entry_loop
  refine spec_mono (fill_loop _ (fun t (v : I32) => v.val = (κ.val[t]!).val) _ _ _ (by simp) (by simp [hn]) ?_ ?_) ?_
  · intro t it it' y _ ht e _ _
    have ht : t.val < 128 := hn ▸ ht
    simp only [list.entry_loop.body, e, bind_tc_ok, lift]
    step with read_spec κ t (by show _ < 256; omega) as ⟨x, ex⟩
    step as ⟨y', ey⟩
    have b : |x.val| ≤ 29524 := by
      rw [ex, ← ip_get _ _ (by omega)]
      by_cases z : t.val = 0
      · simpa only [z] using h.1
      · exact (h.2 ⟨t.val, by omega⟩ fun c => z (congrArg Fin.val c)).trans (by norm_num)
    rw [abs_le] at b
    refine ⟨IScalar.cast .I32 x, ?_, by rw [ey]⟩
    rw [← ex, IScalar.cast_val_eq]
    exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  · intro it it' y e; simp [list.entry_loop.body, e]
  · refine fun r h => List.ext_getElem (by simp) fun t h1 h2 => ?_
    have ht : t < 128 := by simpa using h1
    have := h.1 t (Nat.zero_le _) (hn ▸ ht)
    rw [getElem!_pos _ t (by simpa using ht)] at this
    rw [List.getElem_take, Vector.getElem_toList, ip_get, ← this]
    simp [ints]

theorem entry_of_spec [Ext] (hw : Words64) {r d} (hr : IsListed r) (D : Derives r d) (z : Sized r d) {p A u M} (w : Whole r p A u M)
    (n : M.length = r.signers.val) (g) (eg : bytes g.val = nameOf p) (set : Slice Usize) (es : nats set.val = ids M) (m) (hm : m ∈ M) :
    dealer.entry_of r d g set m ⦃ One (IsEntry r p M) (Listed.verdict d) m ⦄ := by
  obtain ⟨rin, n1, n2, -⟩ := Listed.atRows r d (.inr hr) D
  obtain ⟨l1, l2, l3⟩ := w.sized m hm
  have sc := scale_le z
  have em := (w.apart m hm).1
  have sg := z.signers
  have lk : polys r ≤ 15 := by unfold polys; cases r.format <;> decide
  have num : r.number.val ≠ 0 := by
    obtain ⟨a, ea, ma⟩ := hr
    have t := Wide.tabled
    rw [Wide.Tabled, ea, spec_ok] at t
    have : ∀ c ∈ a.val.map Wide.shown, c.2[0]! ≠ 0 := by rw [t]; decide +kernel
    exact fun z => this _ (List.mem_map_of_mem ma) (by simp [Wide.shown, z])
  obtain ⟨y, ey, hy⟩ := spec_imp_exists ((Listed.computes d (restOf m) rin).2.2 r)
  rw [if_pos ⟨l2, D.format.1.symm, by show 1 ≤ m.scale.val; omega⟩] at hy
  unfold dealer.entry_of
  simp only [clone_arrays core.clone.CloneI64 fun _ => rfl, bind_tc_ok, show key.design r d ⟨m.rest, m.scale⟩ = _ from ey,
    core.result.Result.Insts.CoreOpsTry.branch]
  match y with
  | .Err e =>
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
    exact hy.symm
  | .Ok (κ, gm) =>
    have ok := hy.symm
    rw [Listed.verdict] at ok
    split at ok
    swap
    · cases ok
    rename_i sz
    obtain ⟨k1, -⟩ := Listed.passes _ _ _ _ _ (realScale d) rin (by simpa using sz.1) (by have := sz.2.1; omega) ok n1 n2
    simp only [bind_tc_ok, list.entry, clone_arrays core.clone.CloneI64 fun _ => rfl, clone_arrays core.clone.CloneU8 fun _ => rfl]
    step with copy_set set as ⟨s, e1⟩
    step as ⟨h, eh⟩
    step with narrow_spec κ k1 h (by rw [eh, N_val]) as ⟨a, ea⟩
    have ls : s.val.length = M.length := by simpa [ids, e1] using congrArg List.length es
    step with Listed.digest_spec hw g ⟨list.VERSION, m.id, r.number, s, m.share, m.rest, m.scale, a, m.pairs, Array.repeat 64#usize 0#u8⟩
      (l1.trans_le lk) (l2.trans_le lk) (by dsimp only; omega) (fun j hj => by
        have := w.placed.2 j.val (by rw [← es, ← e1]; exact List.mem_map_of_mem hj)
        exact this.trans_eq l3.symm) as ⟨x, ex⟩
    exact ⟨_, hy.symm, rfl, rfl, e1 ▸ es, ea, eg ▸ ex, Listed.version_val⟩

theorem entries_of_spec [Ext] (r d g set) (M : Slice dealer.Member) {S v} (h : ∀ m ∈ M.val, dealer.entry_of r d g set m ⦃ One S v m ⦄) :
    dealer.entries_of r d g set M ⦃ y => Told (fun E κ => Forall₂ S E.val (M.val.zip κ)) y (checked v M.val) ⦄ := by
  have := M.property
  have loop : dealer.entries_of_loop ⟨0#usize, M.len⟩ r d g set M (alloc.vec.Vec.with_capacity _ M.len) none ⦃ out failed =>
      Sofar S v M.val out.val failed ⦄ := by
    unfold dealer.entries_of_loop
    refine index_loop _ (fun k (s : Vec list.Entry × Option key.KeyCheck) => Sofar S v (M.val.take k) s.1.val s.2) _ _ _ _ (by simp)
      ⟨[], rfl, rfl, .nil⟩ ?_ ?_
    · rintro i it it' ⟨out, failed⟩ hi e a
      have hi : i.val < M.val.length := by simpa using hi
      simp only [dealer.entries_of_loop.body, e, bind_tc_ok, take_step _ _ hi]
      cases failed with
      | some x => exact (spec_ok _).2 ⟨_, rfl, a.stay⟩
      | none =>
        have lo : out.val.length = i.val := by simpa [hi.le] using a.length
        simp only [core.option.Option.is_none, Option.isNone_none, if_true]
        step as ⟨m, em⟩
        subst em
        refine spec_bind (h _ (List.getElem_mem hi)) fun y hy => ?_
        match y with
        | .Err x => exact (spec_ok _).2 ⟨_, rfl, a.fail hy⟩
        | .Ok x =>
          step as ⟨o, eo⟩
          exact ⟨_, rfl, eo ▸ a.push hy⟩
    · rintro it it' ⟨out, failed⟩ e a
      simp only [dealer.entries_of_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using a⟩
  unfold dealer.entries_of
  refine spec_bind loop ?_
  rintro ⟨out, _ | x⟩ a
  · obtain ⟨κ, e, -, f⟩ := a
    rw [e]; exact (spec_ok _).2 f
  · rw [show checked v M.val = _ from a]; exact (spec_ok _).2 rfl

theorem entries_holds : Entries := by
  intro _ l n p u M hw
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (Wide.row_spec n)
  refine ⟨fun no => ?_, fun r d A hr hn ed h => ?_⟩
  · cases o with
    | none => simp [dealer.entries, eo, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | some r => exact absurd ((ho r).1 rfl).2 (no r ((ho r).1 rfl).1)
  obtain rfl := (ho r).2 ⟨hr, hn⟩
  have D := spec_imp_exists (Wide.rowsHold.1 r hr)
  simp only [ed, ok.injEq, exists_eq_left'] at D
  unfold dealer.entries
  simp only [eo, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, ed]
  refine spec_bind (key_name_spec p h.2) fun g eg => spec_bind (ids_spec M) fun set es => ?_
  refine spec_bind (Start.serves_spec l r set.deref) fun b eb => ?_
  have ls : set.val.length = M.val.length := by simpa [ids] using congrArg List.length es
  rw [deref_val, Start.mem_nats, show nats l.sets.val = [] ↔ l.sets.val = [] from List.map_eq_nil_iff, es, ls] at eb
  unfold entries
  split <;> rename_i c
  swap
  · rw [if_neg fun x => c (eb.2 x.1)]; exact (spec_ok _).2 rfl
  refine spec_bind (key_fits_spec r p fun z => (h.1 z).t1.1.1) fun b1 e1 => ?_
  split <;> rename_i c1
  swap
  · rw [if_neg fun x => c1 (e1.2 x.2.1.1)]; exact (spec_ok _).2 rfl
  refine spec_bind (centre_fits_spec r u) fun b2 e2 => ?_
  split <;> rename_i c2
  swap
  · rw [if_neg fun x => c2 (e2.2 x.2.1.2)]; exact (spec_ok _).2 rfl
  have s : Suits r p (u.map (·.val)) := ⟨e1.1 c1, e2.1 c2⟩
  refine spec_bind (whole_spec hw D.2 p A u set.deref M h s (by rwa [deref_val]) (eb.1 c).2.1) fun b3 e3 => ?_
  split <;> rename_i c3
  swap
  · rw [if_neg fun x => c3 (e3.2 x.2.2)]; exact (spec_ok _).2 rfl
  rw [if_pos ⟨eb.1 c, s, e3.1 c3⟩]
  exact entries_of_spec r d g _ M fun m hm => entry_of_spec hw hr D.1 D.2 (e3.1 c3) (eb.1 c).2.1 g eg _ (by rwa [deref_val]) m hm

/-! ## assemble -/

theorem key_of_spec [Ext] (hw : Words64) {r d} (hr : IsRow r) (D : Derives r d) (p M g) (eg : bytes g.val = nameOf p)
    (set : Slice Usize) (es : nats set.val = ids M) (m : dealer.Member) :
    dealer.key_of r d g set m ⦃ y _ => One (IsKey r d p M) (Listed.designed r d) m y ⦄ := by
  have t := Listed.tests r d (restOf m) (Listed.atRows r d (.inl hr) D).1
  unfold dealer.key_of
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
  cases e : Listed.designed r d (restOf m) with
  | error x =>
    rw [e] at t
    simp only [show key.test r d ⟨m.rest, m.scale⟩ = _ from t, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
    exact e
  | ok y =>
    rw [e] at t
    obtain ⟨κ, eκ, -⟩ := t
    obtain ⟨y, γ⟩ := y
    obtain rfl : ip κ = y := eκ
    obtain ⟨T, eT, keeps, -⟩ := shaped.2.1 r d (restOf m) κ γ hw hr D e
    simp only [show key.test r d ⟨m.rest, m.scale⟩ = _ from eT, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with copy_set set as ⟨s, e1⟩
    exact ⟨_, e, rfl, e1 ▸ es, eg, rfl, congrArg ip keeps.copied.2.1, keeps.copied.2.1 ▸ keeps⟩

theorem keys_of_spec [Ext] (r d g set) (M : Slice dealer.Member) {S v} (h : ∀ m ∈ M.val, dealer.key_of r d g set m ⦃ y _ => One S v m y ⦄) :
    dealer.keys_of r d g set M ⦃ y _ => Told (fun K κ => Forall₂ S K.val (M.val.zip κ)) y (checked v M.val) ⦄ := by
  have := M.property
  have loop : dealer.keys_of_loop ⟨0#usize, M.len⟩ r d g set M (alloc.vec.Vec.with_capacity _ M.len) none ⦃ _ out failed =>
      Sofar S v M.val out.val failed ⦄ := by
    unfold dealer.keys_of_loop
    refine index_loop _ (fun k (s : Slice dealer.Member × Vec session.Key × Option key.KeyCheck) =>
      (∀ j, k ≤ j → s.1.val[j]? = M.val[j]?) ∧ Sofar S v (M.val.take k) s.2.1.val s.2.2) _ _ _ _ (by simp)
      ⟨fun _ _ => rfl, [], rfl, rfl, .nil⟩ ?_ ?_
    · rintro i it it' ⟨N, out, failed⟩ hi e ⟨b, a⟩
      have hi : i.val < M.val.length := by simpa using hi
      simp only [dealer.keys_of_loop.body, e, bind_tc_ok, take_step _ _ hi]
      cases failed with
      | some x => exact (spec_ok _).2 ⟨_, rfl, fun j hj => b j (by omega), a.stay⟩
      | none =>
        have lo : out.val.length = i.val := by simpa [hi.le] using a.length
        obtain ⟨hi', here⟩ := List.getElem?_eq_some_iff.1 ((b _ le_rfl).trans (List.getElem?_eq_getElem hi))
        simp only [core.option.Option.is_none, Option.isNone_none, if_true]
        step as ⟨m, back, em, eb⟩
        obtain rfl : m = M.val[i.val] := em.trans here
        have rest (x j) (hj : i.val + 1 ≤ j) : (back x).val[j]? = M.val[j]? := by
          rw [eb, Slice.set_val_eq, List.getElem?_set_ne (by omega)]; exact b j (by omega)
        refine spec_bind (h _ (List.getElem_mem hi)) ?_
        rintro ⟨y, m'⟩ hy
        match y with
        | .Err x => exact (spec_ok _).2 ⟨_, rfl, rest _, a.fail hy⟩
        | .Ok x =>
          simp only [uncurry_apply_pair]
          step as ⟨o, eo⟩
          exact ⟨_, rfl, rest _, eo ▸ a.push hy⟩
    · rintro it it' ⟨N, out, failed⟩ e ⟨-, a⟩
      simp only [dealer.keys_of_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using a⟩
  unfold dealer.keys_of
  refine spec_bind loop ?_
  rintro ⟨N, out, _ | x⟩ a
  · obtain ⟨κ, e, -, f⟩ := a
    rw [e]; exact (spec_ok _).2 f
  · rw [show checked v M.val = _ from a]; exact (spec_ok _).2 rfl

theorem assembles : Assembles := by
  intro _ r π p u M
  refine ⟨fun no => ?_, fun d A hw hr ed h => ?_⟩
  · by_cases hr : IsRow r
    swap
    · simp [dealer.assemble, tabled_no hr]
    unfold dealer.assemble dealer.assemble_on dealer.check_members
    simp only [tabled_yes hr, lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair, ↓reduceIte]
    have n : ¬ M.slice.val.length = r.signers.val := no.resolve_right (not_not.2 hr)
    rw [if_pos (by simpa [UScalar.eq_equiv] using n)]
    simp
  have D := spec_imp_exists (rowsHold.1 r hr)
  simp only [ed, ok.injEq, exists_eq_left'] at D
  have n0 := Wide.rowsHold.2 r hr
  unfold dealer.assemble dealer.assemble_on dealer.check_members params.Row.centred assembled
  simp only [tabled_yes hr, lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair, ↓reduceIte]
  by_cases n : M.slice.val.length = r.signers.val
  swap
  · rw [if_pos (by simpa [UScalar.eq_equiv] using n), if_neg fun x => n x.1]; simp [Told]
  rw [if_neg (by simpa [UScalar.eq_equiv] using n), if_neg (by simpa [UScalar.eq_equiv] using n0.1),
    if_neg (by simpa [IScalar.eq_equiv] using n0.2)]
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (group_spec hw hr π p u A h)
  simp only [ey, bind_tc_ok, bind_assoc]
  split at hy <;> rename_i c
  swap
  · rw [hy, if_neg fun x => c ⟨x.2.1, x.2.2.1⟩]
    simp [Told, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨d', t, s, L, rfl, made⟩ := hy
  obtain rfl : d = d' := by simpa using ed.symm.trans made.derived
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_assoc]
  refine spec_bind (key_name_spec p h.2) fun g eg => spec_bind (ids_spec M.slice) fun set es => ?_
  have e : (u.map (·.deref)).map (·.val) = u.map (·.val) := by cases u <;> simp
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (whole_spec hw D.2 p A (u.map (·.deref)) set.deref M.slice h (e ▸ c.1)
    (by rwa [deref_val]) n)
  rw [e] at hb
  refine spec_bind (Pₘ := fun x : Option (Vec Ints) × Bool => x = (u, b)) (by cases u <;> simp_all) ?_
  rintro _ rfl
  simp only [uncurry_apply_pair]
  split <;> rename_i c'
  swap
  · rw [if_neg fun x => c' (hb.2 x.2.2.2)]; simp [Told]
  have w := hb.1 c'
  rw [if_pos ⟨n, c.1, c.2, w⟩]
  obtain ⟨⟨k, N⟩, ek, hk⟩ := spec_imp_exists (keys_of_spec r d g set.deref M.slice fun m _ =>
    key_of_spec hw hr D.1 p M.val g eg _ (by rwa [deref_val]) m)
  simp only [ek, bind_tc_ok, uncurry_apply_pair]
  change Told _ k (checked _ M.val) at hk
  generalize checked _ M.val = x at hk ⊢
  match k, x, hk with
  | .Ok K, .ok κ, hk =>
    simp only [bind_tc_ok, alloc.sync.Arc.new, uncurry_apply_pair, spec_ok]
    exact ⟨⟨t, s, L, rfl, made⟩, hk⟩
  | .Err a, .error a', hk =>
    simpa [Told, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using hk

end Refine.Glaze.Dealer
