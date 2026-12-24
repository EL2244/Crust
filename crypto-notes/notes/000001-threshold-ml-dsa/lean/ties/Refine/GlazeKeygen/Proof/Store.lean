import Refine.GlazeKeygen.Proof.Store.Derive
import Refine.Glaze.Kept
/-! # Records, stores and keys -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Glaze.Start (reciprocal root)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (run_bind run_need run_map run_pure run_orElse run_take run_done run_num run_within branch_ok branch_err residual_err)
open ControlFlow

theorem Does.out {α β : Type} {x : Result (core.result.Result α Abort)} {p : P β} {b R a} (h : Does x p b R) (e : x = ok (.Ok a)) :
    ∃ y, (p b).run = some (.ok y) ∧ R a y.1 := by
  subst e
  unfold Does at h
  rcases q : (p b).run with _ | _ | y <;> rw [q] at h
  · simp [Runs] at h
  · simp only [Runs, spec_ok] at h; exact h.elim
  · simp only [Runs, spec_ok] at h; exact ⟨y, rfl, h⟩
section
variable [pingo.Keys]
variable (hw : Words64)
include hw
theorem record_read {x s} (h : IsSetup x s) (b : Slice U8) : Doing IsRecord (store.read x b) (s.read (bytes b.val)) := fun m => by
  refine (Sto.read_more hw h b m).mono ?_
  rintro (u | e) (e' | y) - hy <;> first | exact hy | exact ⟨hy.1.1, hy.2⟩
theorem public_spec {r x} (h : IsRecord r x) : r.public ⦃ p => IsPublic p x ⦄ := Sto.public_more hw h
theorem group_spec {r x p} (h : IsRecord r x) (hp : r.public = ok p) (n tables) : r.group n tables ⦃ y =>
    if ∃ ρ ∈ x.s.c.rows, ρ.1.number = n ∧ Glaze.Dealer.Tables ρ.1 p tables then
      ∃ g, y = .Ok ⟨g⟩ ∧ g.public = p ∧ ∃ ρ ∈ x.s.c.rows, ρ.1.number = n ∧ IsGroup g x ρ.1 tables
    else y = .Err .Refused ⦄ := Sto.group_more hw h hp n tables
theorem keys_does {s st} (h : IsStore s st) (asked : Slice (U8 × Slice Usize)) {W} {I : Workers W} {w}
    (hl : asked.length ≤ 2 ^ 30) (hI : Returns I w) :
    Does (s.keys I asked w) (st.keys (asks asked.val)) [] fun K y => List.Forall₂ (fun K y => IsKey reciprocal root st K y ∧
      Glaze.Nonce.KeyIn st.c.par.l st.c.par.k (Glaze.Nonce.restOf K.tested)) K.val y := by
  refine (Sto.keys_full hw h asked hl hI).mono ?_
  rintro (u | e) (e' | y) - hy <;> first | exact hy | exact List.Forall₂.imp (fun _ _ z => ⟨z.is, z.within⟩) hy
/-- The group that a record gave, with its row. -/
theorem group_out {r x n tables g} (h : IsRecord r x) (e : r.group n tables = ok (.Ok ⟨g⟩)) : ∃ ρ ∈ x.s.c.rows, ρ.1.number = n ∧
    IsGroup g x ρ.1 tables ∧ g.derived = ρ.2 ∧ Glaze.Dealer.Tables ρ.1 g.public tables := by
  obtain ⟨p, ep, -⟩ := spec_imp_exists (public_spec hw h)
  have a := group_spec hw h ep n tables
  rw [e, spec_ok] at a
  split at a
  swap
  · cases a
  rename_i c
  obtain ⟨ρ', m', n', t⟩ := c
  obtain ⟨_, ⟨⟩, rfl, ρ, m, en, ig⟩ := a
  have f := h.setup.cls.facts
  refine ⟨ρ, m, en, ig, ?_, Sto.row_one f m' m (n'.trans en.symm) ▸ t⟩
  have := ig.derived.1
  rw [(f.rows ρ m).2.1] at this
  simpa using this.symm
omit hw in
/-- A key of the store fits the group of its row. -/
theorem Sto.Full.fits {reciprocal root st K y g tables} (h : Sto.Full reciprocal root st K y) (f : Facts st.c) (ig : IsGroup g st.x y.row.1 tables)
    (ed : g.derived = y.row.2) (tag : (setting g).tag.isSome = (setting g).centred) :
    Glaze.Nonce.KeyIn (setting g).l (setting g).k (Glaze.Nonce.restOf K.tested) ∧
    (∀ O : Glaze.Outside, O.H = cshake → (keyOf K).Fits O (setting g)) ∧ ((keyOf K).apart = true → (keyOf K).Sound (setting g)) := by
  obtain ⟨li, de, e1, e2, e3, -⟩ := f.rows _ h.admitted.row.1
  obtain ⟨er, pub, -⟩ := ig.parts
  have D := Glaze.Wide.rowsHold.1 _ li
  rw [de, spec_ok] at D
  obtain ⟨n1, n2, n3, n4⟩ := h.is.names
  obtain ⟨v1, v2, v3, v4, v5⟩ := h.is.values
  obtain ⟨c1, -, c3, c4, c5⟩ := h.is.tested.2.copied
  have v := h.is.tested.2.variances
  obtain ⟨p, p', ap⟩ := List.length_eq_two.1 (show K.tested.variances.val.length = 2 by simp)
  simp only [ap, Glaze.pairs, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, and_true] at v
  have N := f.sizes
  have lk : (setting g).l = st.c.par.l ∧ (setting g).k = st.c.par.k := by simp only [setting, er, e1]; exact ⟨trivial, trivial⟩
  refine ⟨by rw [lk.1, lk.2]; exact h.within, fun O e0 => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, tag, ?_⟩, fun a => ⟨?_, a⟩⟩
  · rw [e0]; exact n3.trans (congrArg (Glaze.digest cshake "glaze/pool-group" [·]) pub.2.2.2.1.symm)
  · simp only [keyOf, setting, ap, Glaze.pairs, List.map_cons, List.map_nil, v.1, v.2.1, ed]
  · simp only [keyOf, setting, c4, ed]
  · exact c5.trans (by rw [D.1.format.1, lk.1, e1])
  · rw [lk.1, lk.2]; exact (List.length_map _).symm.trans ((congrArg List.length v2).trans (Sto.polys_length ..))
  · rw [lk.1, lk.2, v1, Sto.polys_length]; rfl
  · show (strs K.pairs.val).length = g.row.n.val
    rw [v5, er, e3]; simp [Class.N]
  · simp only [keyOf, v4]
  · show 0 < K.scale.val; rw [v3]; exact_mod_cast N.2.2.2.2.1
  · show K.scale.val < _; rw [v3, Glaze.Ans.q_eq]; omega
  · simp only [Glaze.Key.Serves, n4]
    have a := h.admitted
    refine ⟨by show g.row.number.val ∈ _; rw [er]; exact List.mem_map_of_mem a.row.1, by show (nats K.set.val).length = _; rw [n2, a.set.2.2.1, ← er]; rfl, ?_⟩
    have s := a.set.2.2.2.2
    split at s
    · exact .inl ‹_›
    · refine .inr ?_
      show Glaze.setMask (nats K.set.val) ∈ _
      rwa [n2, Sto.mask_word _ fun x hx => (a.below x hx).trans_le (by omega)]
  · simp only [keyOf, setting, c3, er]
  · simp only [keyOf, setting, ed]; exact v.2.2
  · show K.scale.val = _; rw [v3]; simp only [setting, er, e2, e3]; rfl
theorem group_tag {g x r tables file} (ig : IsGroup g x r tables) (t : Glaze.Dealer.Tables r g.public tables)
    (hf : Glaze.Dealer.Installed g.row g.public file tables) : (setting g).tag.isSome = (setting g).centred := by
  obtain ⟨A, L, -, m⟩ := ig.made file (ig.parts.1 ▸ hf)
  cases file <;> cases tables
  · simp only [setting, ig.steering.1, ig.parts.1, show r.dev0.val = 0 from t]; rfl
  · exact hf.elim
  · exact hf.elim
  · simp [setting, ig.steering.1, (Glaze.listedParts.2 g A L _ hw m).1]
variable {C} (hC : Obeys C)
include hC
theorem verify_does (desc record cert : Slice U8) (kid) : Does (store.verify desc kid record cert)
    (verified C (bytes desc.val) (bytes kid.val) (bytes record.val) (bytes cert.val)) [] IsRecord := Sto.verify_more hw hC desc record cert kid
theorem load_does (desc stored cert : Slice U8) (kid) (i : Usize) : Does (store.load desc (kid, i) stored cert)
    (loaded C (bytes desc.val) (bytes kid.val) i.val (bytes cert.val)) (bytes stored.val) IsStore := Sto.load_more hw hC desc stored cert kid i
end
theorem describes : Describes := fun _ hC hw =>
  ⟨enrol_spec hC, fun l c h => ⟨new_spec l c h, fun level keys hk => describe_does hC hw l c level keys h hk⟩, kid_spec, Sto.name_does hw hC⟩
theorem loads : Loads := fun _ hC hw => ⟨IsRecord, IsStore, verify_does hw hC, load_does hw hC, fun r x h => ⟨(spec_ok _).2 h.names.1,
    (spec_ok _).2 h.setup.cls.names, by
      obtain ⟨p, e, hp⟩ := spec_imp_exists (public_spec hw h)
      rw [e]; exact (spec_ok _).2 ⟨hp, group_spec hw h e⟩⟩,
  fun s st h => ⟨(spec_ok _).2 h.record, fun asked _ I w hl hI => ⟨by
      refine (keys_does hw h asked hl hI).mono ?_
      rintro (u | e) (e' | y) - hy <;> first | exact hy | exact List.Forall₂.imp (fun _ _ z => z.1) hy,
    fun record body tag rows b e l1 _ l3 => Sto.keys_changed hw h asked I w hl record body tag rows b e l1 l3⟩⟩⟩
theorem takes : Takes := by
  intro _ K n
  have zero {ty} (z : IScalar ty) (h : z.val = 0) : (Vector.ofFn fun j : Fin 256 => ((Array.repeat 256#usize z).val[j.val]!).val) = 0 :=
    Vector.ext fun i hi => by
      rw [Vector.getElem_ofFn, Array.repeat_val, getElem!_pos _ i (by rw [List.length_replicate]; exact hi), List.getElem_replicate, h, Vector.getElem_zero]
  unfold store.Keys.take
  by_cases c : n.val < K.val.length
  swap
  · rw [if_pos (by scalar_tac), spec_ok]
    exact ⟨(List.getElem?_eq_none (by omega)).symm, fun _ => rfl, nofun⟩
  rw [if_neg (by scalar_tac)]
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index, store.empty, bind_tc_ok, core.mem.replace]
  step as ⟨k, ek⟩
  step as ⟨k', back, ek', eb⟩
  refine ⟨by rw [ek', List.getElem?_eq_getElem c], nofun, fun _ _ => ⟨_, by rw [eb]; exact alloc.vec.Vec.set_val_eq .., rfl, rfl, rfl, ?_, ?_, ?_, fun O g z => ?_⟩⟩
  · exact zero 0#i64 rfl
  · exact zero 0#i128 rfl
  · exact zero 0#i128 rfl
  · have := z.2.2.2.2.1
    simp only [keyOf, setting] at this
    revert this
    cases g.row.format <;> decide
theorem feeds : Feeds := by
  intro _ C desc ⟨kid, i⟩ stored cert s asked W I w K n tables g file hC hw hl hI e1 e2 e3 hf
  obtain ⟨⟨st, _⟩, -, h⟩ := (load_does hw hC desc stored cert kid i).out e1
  obtain ⟨⟨ys, _⟩, -, hk⟩ := (Sto.keys_full hw h asked hl hI).out e2
  obtain ⟨ρ, m, en, ig, ed, t⟩ := group_out hw h.record e3
  obtain ⟨A, L, -, made⟩ := ig.made file (ig.parts.1 ▸ hf)
  refine ⟨A, L, made, fun k hk' ek => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk'
  have y := (List.forall₂_iff_get.1 hk).2 j hj (hk.length_eq ▸ hj)
  have f := h.record.setup.cls.facts
  obtain rfl := Sto.row_one f m y.admitted.row.1 (en.trans (ek.symm.trans y.is.tested.2.copied.2.2.1))
  exact ⟨y.ok, y.fits f ig ed (group_tag hw ig t hf)⟩

end Refine.GlazeKeygen
