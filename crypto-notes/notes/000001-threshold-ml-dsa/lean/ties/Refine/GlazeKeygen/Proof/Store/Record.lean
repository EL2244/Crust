import Refine.GlazeKeygen.Proof.Setup
import Refine.GlazeDealer.Proof.Groups
import Refine.GlazeDealer.Proof.Entries.Checked
/-! # The record -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (run_bind run_need run_map run_pure run_orElse run_take run_done run_num run_within branch_ok branch_err residual_err)
open ControlFlow
set_option maxRecDepth 8000
namespace Sto
theorem packed_val : store.PACKED.val = 736 := by simp [store.PACKED]
theorem names_val : store.NAMES.val = 288 := by simp [store.NAMES]
theorem refuse {T δ : Type} {Q : T → δ → Prop} (e : Abort) : Runs (ok (.Err e : core.result.Result T Abort)) (some (.error e)) (Res Q) := Glaze.Runs.ok rfl
theorem arr_ok {r s} (h : Left r s) (N : Usize) (c : N.val ≤ s.length) : pingo.wire.Reader.array N r ⦃ x r' =>
    ∃ a, x = .Ok a ∧ bytes a.val = s.take N.val ∧ Left r' (s.drop N.val) ⦄ := by
  refine spec_mono (Pingo.array_spec h N) ?_
  rintro ⟨x, r'⟩ ⟨-, hy⟩
  rw [if_pos c] at hy
  cases x with
  | Ok a => exact ⟨a, rfl, hy.1, hy.2⟩
  | Err e => exact hy.1.elim
theorem take_ok {r s} (h : Left r s) (N : Usize) (c : N.val ≤ s.length) : pingo.wire.Reader.take r N ⦃ x r' =>
    ∃ a, x = .Ok a ∧ bytes a.val = s.take N.val ∧ Left r' (s.drop N.val) ⦄ := by
  refine spec_mono (Pingo.take_spec h N) ?_
  rintro ⟨x, r'⟩ ⟨-, hy⟩
  rw [if_pos c] at hy
  cases x with
  | Ok a => exact ⟨a, rfl, hy.1, hy.2⟩
  | Err e => exact hy.1.elim
theorem arr_inj {N : Usize} {a b : Std.Array U8 N} : bytes a.val = bytes b.val ↔ a = b :=
  bytes_inj.trans ⟨Aeneas.Std.Array.ext _ _, fun e => e ▸ rfl⟩
theorem centred_le {c : Class} (f : Facts c) : c.centred ≤ 15 ∧ c.polys ≤ 15 ∧ c.par.k ≤ 8 ∧ 11 ≤ c.polys := by
  have := f.sizes
  unfold Class.centred Class.polys
  split <;> omega
theorem modpm_val (x : Fq) : Fips204.modpm x.val q = x.valMinAbs := by
  have := ZMod.val_lt x
  rw [ZMod.valMinAbs_def_pos]
  simp only [Fips204.modpm, q] at this ⊢
  split_ifs <;> omega
theorem min_abs_lt (x : Fq) : |x.valMinAbs| < 2 ^ 23 := by
  have := ZMod.natAbs_valMinAbs_le x
  rw [Int.abs_eq_natAbs]
  simp only [q] at this
  omega
theorem ip_at (a : Ints) (i : ℕ) (h : i < 256) : (ip a)[i] = (a.val[i]!).val := by simp only [ip, Vector.getElem_ofFn]
theorem polys_small {n f e} (h : ∀ x, |f x| < 2 ^ e) : ∀ p ∈ polysOf n f, Glaze.Small e p := by
  intro p hp v hv
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
  obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
  rw [Vector.getElem_ofFn]; exact h _
theorem polys_length (n f) : (polysOf n f).length = n := by simp [polysOf]
theorem polys_snoc (n f) : polysOf (n + 1) f = polysOf n f ++ [.ofFn fun i => f (256 * n + i)] := by simp [polysOf, List.range_succ]
variable [pingo.Keys]
theorem widened_spec (x : Short) : store.widened x ⦃ r => ip r = Mldsa.si x ⦄ := by
  unfold store.widened store.widened_loop
  refine spec_mono (fill_loop _ (fun j (v : I64) => v.val = (x.val[j]!).val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' y _ hj e _ _
    simp only [store.widened_loop.body, e, bind_tc_ok, lift]
    step with Pingo.Sto.aget x j hj as ⟨a, ea⟩
    step as ⟨b, eb⟩
    exact ⟨IScalar.cast .I64 a, by rw [← ea]; scalar_tac, by rw [eb]⟩
  · intro it it' y e
    simp [store.widened_loop.body, e]
  · intro r h
    exact Vector.ext fun i hi => by rw [ip_at _ _ hi, h.1 i (by simp) (by simpa using hi), Mldsa.si, Vector.getElem_ofFn]
theorem plain_spec (x : Poly) : store.plain x ⦃ r => ip r = Mldsa.ri x ⦄ := by
  unfold store.plain store.plain_loop
  refine spec_mono (fill_loop _ (fun j (v : I64) => v.val = (x.val[j]!).val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' y _ hj e _ _
    simp only [store.plain_loop.body, e, bind_tc_ok, lift]
    step with Pingo.Sto.aget x j hj as ⟨a, ea⟩
    step as ⟨b, eb⟩
    exact ⟨_, by rw [← ea]; exact Pingo.Sto.hcast32 a, by rw [eb]⟩
  · intro it it' y e
    simp [store.plain_loop.body, e]
  · intro r h
    exact Vector.ext fun i hi => by rw [ip_at _ _ hi, h.1 i (by simp) (by simpa using hi), Mldsa.ri, Vector.getElem_ofFn]
omit [pingo.Keys] in
theorem rq_row {v n g} (h : Has v n g) {j : ℕ} (hj : j < n) : Mldsa.rq v[j]! = .ofFn fun i => g (256 * j + i) :=
  Vector.ext fun i hi => by rw [Pingo.Kg.rq_at _ _ hi, Vector.getElem_ofFn]; exact (h.at hj hi).2
theorem centred_spec {x c} (h : IsClass x c) (v : Slice Poly) {g} (hv : Has v.val c.centred g) : store.centred x v ⦃ o =>
    o.map (·.val.map ip) = if c.Recentred then some (polysOf c.polys fun e => (g e).valMinAbs) else none ⦄ := by
  have f := centred_le h.facts
  unfold store.centred
  by_cases r : c.Recentred
  swap
  · have : x.centre = none := by simpa [r] using h.centre
    simp [this, r]
  obtain ⟨y, ey⟩ : ∃ y, x.centre = some y := by
    have := h.centre
    rw [if_pos r] at this
    cases e : x.centre with
    | none => simp [e] at this
    | some y => exact ⟨y, rfl⟩
  have ec : c.centred = c.polys := if_pos r
  rw [ec] at hv
  have l : v.val.length = c.polys := hv.1
  simp only [ey, branch_some, bind_tc_ok, if_pos r]
  have : store.centred_loop ⟨0#usize, v.len⟩ v (alloc.vec.Vec.with_capacity _ v.len) ⦃ o => o.val.map ip = polysOf c.polys fun e => (g e).valMinAbs ⦄ := by
    unfold store.centred_loop
    refine index_loop _ (fun k (o : Vec Ints) => o.val.map ip = polysOf k fun e => (g e).valMinAbs) _ _ _ _ (by simp) (by simp [polysOf]) ?_ ?_
    · intro j it it' o hj e ho
      have hj : j.val < c.polys := by simpa [l] using hj
      have lo : o.val.length = j.val := by simpa [polys_length] using congrArg List.length ho
      simp only [store.centred_loop.body, e, bind_tc_ok]
      step with Pingo.Sto.sget v j (by omega) as ⟨a, ea⟩
      step with Mldsa.centred_spec a (ea ▸ hv.red hj) as ⟨b, eb⟩
      step with widened_spec b as ⟨w, ew⟩
      refine spec_bind (alloc.vec.Vec.push_spec o w (by have := usize_big; omega)) fun o' eo => (spec_ok _).2 ?_
      refine ⟨_, rfl, ?_⟩
      rw [eo, List.map_append, ho, polys_snoc, List.map_singleton, ew, eb, ea, rq_row hv hj]
      exact congrArg (_ ++ [·]) <| Vector.ext fun i hi => by simp only [Mldsa.centre1, Vector.getElem_map, Vector.getElem_ofFn, modpm_val]
    · intro it it' o e ho
      simp only [store.centred_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [l] using ho⟩
  step with this as ⟨o, ho⟩
  simp [ho]
variable (hw : Words64)
include hw
theorem read_more {x s} (h : IsSetup x s) (b : Slice U8) :
    Doing (fun r y => IsRecord r y ∧ r.s = x ∧ y.s = s ∧ y.bytes = bytes b.val) (store.read x b) (s.read (bytes b.val)) := by
  intro m
  have f := centred_le h.cls.facts; have pv := packed_val; have nv := names_val
  obtain ⟨o, eo, ho⟩ := spec_imp_exists h.opened
  have op : s.opening = 736 * (s.c.centred + s.c.par.k) + 32 := rfl
  unfold store.read Setup.read
  simp only [run_bind, run_need, Option.bind_eq_bind, Option.bind_some, bytes_length, eo, bind_tc_ok]
  refine Glaze.Runs.step ?_; step as ⟨i2, e2⟩
  refine Glaze.Runs.step ?_; step as ⟨i3, e3⟩
  have e3 : i3.val = 256 + s.opening := by rw [e3, e2, ho, pv, nv, op]; omega
  by_cases c : b.val.length = 256 + s.opening
  swap
  · rw [if_pos (by simp; scalar_tac), if_neg c]; exact refuse _
  rw [if_neg (by simp; scalar_tac), if_pos c]
  dsimp only
  refine Glaze.Runs.step ?_; step with Pingo.reader_new_spec b as ⟨r, _, hr⟩
  refine Glaze.Runs.step (spec_mono (arr_ok hr 64#usize (by simp; omega)) ?_)
  rintro ⟨_, r2⟩ ⟨did, rfl, ed, h2⟩
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono (take_ok h2 192#usize (by simp; omega)) ?_)
  rintro ⟨_, r4⟩ ⟨_, rfl, -, h4⟩
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono (arr_ok h4 32#usize (by simp; omega)) ?_)
  rintro ⟨_, r5⟩ ⟨rho, rfl, er, -⟩
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono h.cls.parts ?_)
  rintro ⟨l, k⟩ ⟨-, ek⟩
  dsimp only at ek
  simp only [uncurry_apply_pair]
  refine Glaze.Runs.step ?_; step as ⟨i6, e6⟩
  refine Glaze.Runs.step ?_; step as ⟨im, eim⟩
  have eim : im.val = 288 + 736 * s.c.centred := by rw [eim, e6, ek, pv]; simp; omega
  refine Glaze.Runs.step ?_; step as ⟨s1, es1, ls1⟩
  have split : (bytes b.val).drop 288 = bytes s1.val ++ ((bytes b.val).drop im.val ++ []) := by
    rw [es1, List.slice, bytes_take, bytes_drop, nv, List.append_nil, show im.val = 288 + (im.val - 288) by omega, ← List.drop_drop]
    simp
  rw [run_within, split, run_bind, Option.bind_eq_bind, Option.map_bind, Option.bind_assoc]
  refine Glaze.Runs.bind (unpack_spec hw s1 s.c.centred (by rw [ls1, nv]; omega) (by omega) _) ?_
  rintro (u | e) (e' | ⟨y, t⟩) - hy
  · exact hy.elim
  rotate_left
  · cases (show e = e' from hy); simp only [branch_err, bind_tc_ok, residual_err]; exact refuse _
  · exact hy.elim
  obtain ⟨hu, rfl⟩ := hy
  simp only [branch_ok, bind_tc_ok, Function.comp]
  refine Glaze.Runs.step ?_; step as ⟨s2, es2⟩
  rw [← bytes_drop, ← es2, run_bind, Option.bind_eq_bind, Option.map_bind, Option.bind_assoc]
  refine Glaze.Runs.bind (unpack_spec hw s2 s.c.par.k (by rw [Slice.length, es2, List.length_drop]; omega) (by omega) _) ?_
  rintro (w | e) (e' | ⟨z, t⟩) - hz
  · exact hz.elim
  rotate_left
  · cases (show e = e' from hz); simp only [branch_err, bind_tc_ok, residual_err]; exact refuse _
  · exact hz.elim
  obtain ⟨hz, rfl⟩ := hz
  simp only [branch_ok, bind_tc_ok, Function.comp, run_pure, Pingo.Sto.run_pure', Option.map_some, if_true, Option.bind_some, run_bind, run_need, array_ne,
    Option.bind_eq_bind]
  have ed : bytes did.val = (bytes b.val).take 64 := ed
  have iff : (bytes b.val).take 64 = s.did ↔ x.did = did := by rw [← ed, ← h.did, eq_comm, arr_inj]
  by_cases d : x.did = did
  swap
  · rw [if_pos (by simpa using d), if_neg (iff.not.2 d)]; exact refuse _
  rw [if_neg (by simpa using d), if_pos (iff.2 d)]
  refine Glaze.Runs.step ?_; step with centred_spec h.cls u.deref (by rwa [deref_val]) as ⟨ce, hce⟩
  refine Glaze.Runs.step ?_; step with kid_spec b as ⟨a, ha⟩
  refine Glaze.Runs.ok ⟨⟨h, ⟨ha, ?_, by simpa using c⟩, hz, hce⟩, rfl, rfl, rfl, rfl⟩
  rw [er, List.drop_drop]; rfl
theorem public_more {r x} (h : IsRecord r x) : r.public ⦃ p => IsPublic p x ⦄ := by
  have f := h.setup.cls.facts
  have fl := centred_le f
  have ht := h.values.1
  have l : r.t.val.length = x.s.c.par.k := ht.1
  unfold store.Record.public
  have : store.Record.public_loop ⟨0#usize, r.t.len⟩ r.t (.new _) (.new _) ⦃ a b =>
      a.val.map ip = polysOf x.s.c.par.k (fun e => (Fips204.power2Round (x.t e)).1) ∧ b.val.map ip = x.t0 ∧
      (∀ p ∈ a.val, ∀ v ∈ ip p, 0 ≤ v ∧ v < 2 ^ 10) ∧ ∀ p ∈ b.val, Glaze.Small 13 (ip p) ⦄ := by
    unfold store.Record.public_loop
    refine index_loop _ (fun k (o : Vec Ints × Vec Ints) => o.1.val.map ip = polysOf k (fun e => (Fips204.power2Round (x.t e)).1) ∧
      o.2.val.map ip = polysOf k (fun e => (Fips204.power2Round (x.t e)).2) ∧ (∀ p ∈ o.1.val, ∀ v ∈ ip p, 0 ≤ v ∧ v < 2 ^ 10) ∧
      ∀ p ∈ o.2.val, Glaze.Small 13 (ip p)) _ _ _ _ (by simp) (by simp [polysOf]) ?_ ?_
    · rintro j it it' ⟨a, b⟩ hj e ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      have hj : j.val < x.s.c.par.k := by simpa [l] using hj
      have la : a.val.length = j.val := by simpa [polys_length] using congrArg List.length h1
      have lb : b.val.length = j.val := by simpa [polys_length] using congrArg List.length h2
      simp only [store.Record.public_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step with Pingo.Sto.uget r.t j (by omega) as ⟨p, ep⟩
      step with Mldsa.power2rounds_spec p (ep ▸ ht.red hj) as ⟨hi, lo, u1, u2, u3, u4⟩
      step with plain_spec hi as ⟨w, ew⟩
      refine spec_bind (alloc.vec.Vec.push_spec a w (by have := usize_big; omega)) fun a' ea => ?_
      step with widened_spec lo as ⟨z, ez⟩
      refine spec_bind (alloc.vec.Vec.push_spec b z (by have := usize_big; omega)) fun b' eb => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only
      · rw [ea, List.map_append, h1, polys_snoc, List.map_singleton, ew, u2, ep, rq_row ht hj, Vector.map_ofFn]; rfl
      · rw [eb, List.map_append, h2, polys_snoc, List.map_singleton, ez, u4, ep, rq_row ht hj, Vector.map_ofFn]; rfl
      · intro p' hp v hv
        rw [ea] at hp
        rcases List.mem_append.1 hp with m | m
        · exact h3 p' m v hv
        rw [List.mem_singleton.1 m, ew] at hv
        obtain ⟨i, hi', rfl⟩ := Vector.getElem_of_mem hv
        have := u1 i hi'
        simp only [Mldsa.ri, Vector.getElem_ofFn]; omega
      · intro p' hp v hv
        rw [eb] at hp
        rcases List.mem_append.1 hp with m | m
        · exact h4 p' m v hv
        rw [List.mem_singleton.1 m, ez] at hv
        obtain ⟨i, hi', rfl⟩ := Vector.getElem_of_mem hv
        have : ((Mldsa.si lo)[i]).natAbs ≤ 4096 := (Mldsa.norm1_le ..).1 u3 ⟨i, hi'⟩
        rw [Int.abs_eq_natAbs]; omega
    · rintro it it' ⟨a, b⟩ e h
      simp only [store.Record.public_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [l, Record.t0] using h⟩
  step with this as ⟨a, b, h1, h2, h3, h4⟩
  have first : r.s.class.rows.val[0]? = some x.s.c.first := by
    rw [h.setup.cls.rows.1, List.getElem?_map, ← List.head?_eq_getElem?]; exact f.first.1
  obtain ⟨l0, e0⟩ := List.getElem?_eq_some_iff.1 first
  step as ⟨row, er⟩
  obtain rfl : row = x.s.c.first := er.trans e0
  have la : a.val.length = x.s.c.par.k := by simpa [polys_length] using congrArg List.length h1
  have lb : b.val.length = x.s.c.par.k := by simpa [Record.t0, polys_length] using congrArg List.length h2
  refine spec_mono ((Glaze.Dealer.publics hw x.s.c.first.format r.rho).2 a.deref b.deref (by simpa using la)
    (by simpa using h3)) fun p ⟨p1, p2, p3, p4, p5⟩ => ⟨p1, ?_, by rw [p3, h.names.2.1], ?_, by rw [p4, deref_val, h2]⟩
  · rw [h.names.2.1] at p2; exact p2
  · rw [p5, h.names.2.1, Record.pk]
    refine congrArg (Fips204.pkEncode _ _) (congrArg Vector.ofFn (funext fun j => ?_))
    have lj : j.val < a.val.length := j.2.trans_eq la.symm
    have := congrArg (·[j.val]?) h1
    simp only [polysOf, List.getElem?_map, List.getElem?_range j.2, List.getElem?_eq_getElem lj,
      Option.map_some, Option.some.injEq] at this
    rw [deref_val, getElem!_pos a.val j.val lj, this]
omit hw in
theorem name_spec {p x} (h : IsPublic p x) : glaze.session.key_name p ⦃ g => bytes g.val = x.«name» ⦄ := by
  refine spec_mono (Glaze.Dealer.key_name_spec p ?_) fun g e => by rw [e, Glaze.Dealer.nameOf, h.2.2.2.1]; rfl
  rw [h.2.1.pk]; cases x.s.c.first.format <;> decide
omit hw [pingo.Keys] in
/-- A row of the class, as the dealer's claims ask it. -/
theorem given {r x p} (h : IsRecord r x) (hp : IsPublic p x) {ρ} (hρ : ρ ∈ x.s.c.rows) : ∃ A, HEq A (x.s.c.matrix x.rho) ∧
    Glaze.Dealer.Given ρ.1 p A ∧ Glaze.Dealer.Suits ρ.1 p (r.centre.map (·.val)) := by
  have f := h.setup.cls.facts
  obtain ⟨-, -, e1, e2, e3, -⟩ := f.rows ρ hρ
  have ce := h.values.2
  have key : ∃ A, HEq A (x.s.c.matrix x.rho) ∧ Glaze.Dealer.KeyIs ρ.1.format p A := by rw [e1]; exact ⟨_, HEq.rfl, hp.2.1⟩
  obtain ⟨A, a1, a2⟩ := key
  have tn : x.s.c.first.t.val < x.s.c.first.n.val := f.sizes.2.1
  have pl : Glaze.Dealer.polys ρ.1 = x.s.c.polys := by rw [Glaze.Dealer.polys, e1]; rfl
  have short : p.pk.length < 2 ^ 30 := by rw [hp.2.1.pk]; cases x.s.c.first.format <;> decide
  have low : Glaze.Dealer.Low ρ.1.format p := by
    refine ⟨?_, fun y hy v hv => ?_⟩
    · have := congrArg List.length hp.2.2.2.2
      simp only [List.length_map, Record.t0, polys_length] at this
      rw [e1]; exact this.ge
    · have m := hp.2.2.2.2 ▸ List.mem_map_of_mem (f := ip) hy
      obtain ⟨j, -, e⟩ := List.mem_map.1 m
      obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem (e ▸ hv)
      have := Fips204.power2Round_spec (x.t (256 * j + i))
      rw [Vector.getElem_ofFn, abs_le]; dsimp only; constructor <;> omega
  refine ⟨A, a1, ⟨fun _ => a2, short⟩, ⟨hp.1.trans e1.symm, low⟩, ?_, ?_⟩ <;>
    rw [Record.centre] at ce <;> by_cases c : x.s.c.Recentred <;> simp only [c, if_true, if_false] at ce
  · obtain ⟨u, eu, -⟩ := Option.map_eq_some_iff.1 ce
    rw [eu, e2, e3]; exact ⟨fun _ => ⟨tn, c⟩, fun _ => rfl⟩
  · rw [Option.map_eq_none_iff.1 ce, e2]; exact ⟨nofun, fun z => (c z.2).elim⟩
  · obtain ⟨u, eu, hu⟩ := Option.map_eq_some_iff.1 ce
    intro y hy
    rw [eu] at hy
    cases hy
    exact ⟨by simpa [polys_length, pl] using congrArg List.length hu, fun y hy =>
      Glaze.Dealer.small_mono (by decide) (polys_small (e := 23) (fun _ => min_abs_lt _) _ (hu ▸ List.mem_map_of_mem hy))⟩
  · simp [Option.map_eq_none_iff.1 ce]
omit hw [pingo.Keys] in
theorem c8 (s : Slice U8) (x) : core.slice.Slice.contains core.cmp.PartialEqU8 s x = ok (decide (x ∈ s.val)) := by
  convert contains_eq core.cmp.PartialEqU8 (fun x y => by simp [core.cmp.impls.PartialEqU8.eq]) s x
omit hw [pingo.Keys] in
theorem row_one {c : Class} (f : Facts c) {a b} (ha : a ∈ c.rows) (hb : b ∈ c.rows) (e : a.1.number = b.1.number) : a = b :=
  List.inj_on_of_nodup_map f.first.2 ha hb (congrArg (·.val) e)
theorem group_more {r x p} (h : IsRecord r x) (hp : r.public = ok p) (n tables) : r.group n tables ⦃ y =>
    if ∃ ρ ∈ x.s.c.rows, ρ.1.number = n ∧ Glaze.Dealer.Tables ρ.1 p tables then
      ∃ g, y = .Ok ⟨g⟩ ∧ g.public = p ∧ ∃ ρ ∈ x.s.c.rows, ρ.1.number = n ∧ IsGroup g x ρ.1 tables
    else y = .Err .Refused ⦄ := by
  have f := h.setup.cls.facts
  have pub := public_more hw h
  rw [hp, spec_ok] at pub
  have mem : n ∈ r.s.class.list.rows.val ↔ ∃ ρ ∈ x.s.c.rows, ρ.1.number = n := by
    rw [← Glaze.Start.mem_nats, h.setup.cls.names.1, Class.numbers, List.mem_map]
    exact exists_congr fun ρ => and_congr_right' ⟨UScalar.eq_of_val_eq, fun e => e ▸ rfl⟩
  unfold store.Record.group
  simp only [store.Record.list, glaze.list.List.impl.rows, c8, bind_tc_ok, deref_val, decide_eq_true_eq, mem, hp]
  split
  swap
  · rename_i c
    exact (spec_ok _).2 (by rw [if_neg fun ⟨ρ, a, b, _⟩ => c ⟨ρ, a, b⟩])
  rename_i c
  obtain ⟨ρ, hρ, en⟩ := c
  have cl : core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneallocvecVec (core.clone.CloneArray 256#usize core.clone.CloneI64)) r.centre
      = ok r.centre := by
    cases r.centre with
    | none => rfl
    | some u => simp [core.option.Option.Insts.CoreCloneClone.clone, Glaze.Dealer.clone_arrays core.clone.CloneI64 (fun _ => rfl) u]
  obtain ⟨A, a1, a2, a3⟩ := given h pub hρ
  obtain ⟨li, de, -⟩ := f.rows ρ hρ
  rw [cl, bind_tc_ok]
  refine spec_bind (((Glaze.Dealer.groupsListed n r.s.proof p r.centre tables hw).2 ρ.1 A li en a2).2) fun y hy => ?_
  by_cases t : Glaze.Dealer.Tables ρ.1 p tables
  swap
  · rw [if_neg fun z => t z.1] at hy
    subst hy
    exact (spec_ok _).2 (by rw [if_neg fun ⟨ρ', a, b, c⟩ => t (row_one f a hρ (b.trans en.symm) ▸ c)])
  rw [if_pos ⟨t, a3, h.setup.proof.1⟩] at hy
  obtain ⟨d, tb, sm, L, rfl, e1, e2, e3, e4⟩ := hy
  refine (spec_ok _).2 ?_
  rw [if_pos ⟨ρ, hρ, en, t⟩]
  refine ⟨_, rfl, rfl, ρ, hρ, en, ⟨rfl, pub, h.values.2, h.setup.proof.2, rfl⟩, ⟨e1, e2⟩, ⟨rfl, ?_⟩, fun file hf => ⟨A, L, a1, e4 file hf⟩⟩
  rintro t' rfl
  exact e3
variable {C} (hC : Obeys C)
include hC
theorem signed_spec {x s} (h : IsSetup x s) (kid : Digest) (cert : Slice U8) (c : cert.val.length = 4627 * s.c.N) : store.signed x kid cert ⦃ b =>
    (b = true ↔ ∀ j < s.c.N, C.verify (s.identity j) context (bytes kid.val ++ two j) (slice (bytes cert.val) 4627 j)) ⦄ := by
  have f := h.cls.facts.sizes
  unfold store.signed store.signed_loop
  refine spec_bind h.cls.n fun n hn => ?_
  refine span_scan stepsSize _ (fun n => ∀ j < n, C.verify (s.identity j) context (bytes kid.val ++ two j) (slice (bytes cert.val) 4627 j)) _ _ _ (by simp) ?_ ?_
  · rintro j it it' - hj e p
    rw [hn] at hj
    have : 4627 * (j.val + 1) ≤ 4627 * s.c.N := Nat.mul_le_mul_left _ hj
    simp only [store.signed_loop.body, e, bind_tc_ok, uncurry_apply_pair, pingo.ext.SIGNATURE]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw'⟩
    step as ⟨y, hy, _⟩
    have sb : store.signed_by x kid j y ⦃ r => r = C.verify (s.identity j.val) context (bytes kid.val ++ two j.val) (bytes y.val) ⦄ := by
      unfold store.signed_by
      refine spec_bind (h.identity j hj) fun a ha => spec_bind (certifies_spec kid j) fun v hv => ?_
      rw [hC.verify, ha, deref_val, context_eq, ← hv]; simp [text]
    refine spec_bind sb fun b hb => ?_
    rw [hy, Pingo.Kg.cut_slice _ 4627 j.val _ _ (by simpa using hu) (by simp [hw', hv]; ring)] at hb
    by_cases q : b = true
    · rw [if_pos q]; exact (spec_ok _).2 (.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨p, hb ▸ q⟩⟩)
    · rw [if_neg q]; exact (spec_ok _).2 (.inr ⟨_, rfl, ⟨nofun, fun z => (q (hb ▸ z _ hj)).elim⟩⟩)
  · rintro it it' e p
    simp only [store.signed_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ⟨fun _ => by simpa [hn] using p, fun _ => rfl⟩⟩
theorem certified_does {x s} (h : IsSetup x s) (kid : Digest) (b cert : Slice U8) :
    Doing (fun r y => IsRecord r y ∧ r.s = x ∧ y.s = s ∧ y.bytes = bytes b.val ∧ y.kid = bytes kid.val) (store.certified x kid b cert)
      (s.certified C (bytes kid.val) (bytes b.val) (bytes cert.val)) := by
  intro m
  have f := h.cls.facts.sizes
  unfold store.certified Setup.certified
  rw [run_bind]
  refine Pingo.An.doing_bind (read_more hw h b) m (fun r y ⟨hr, e1, e2, e3⟩ => ?_) fun e => by
    simp only [branch_err, bind_tc_ok, residual_err]; exact refuse _
  simp only [branch_ok, bind_tc_ok, run_bind, run_need, Option.bind_eq_bind, Option.bind_some, bytes_length, array_ne, e1]
  have iff : y.kid = bytes kid.val ↔ r.kid = kid := by rw [← hr.names.1, arr_inj]
  by_cases d : r.kid = kid
  swap
  · rw [if_pos (by simpa using d), if_neg (iff.not.2 d)]; exact refuse _
  rw [if_neg (by simpa using d), if_pos (iff.2 d)]
  dsimp only
  refine Glaze.Runs.step (spec_mono h.cls.n fun n hn => ?_)
  simp only [pingo.ext.SIGNATURE]
  refine Glaze.Runs.step ?_; step as ⟨a, ha⟩
  by_cases c : cert.val.length = 4627 * s.c.N
  swap
  · rw [if_pos (by simp; scalar_tac), if_neg c]; exact refuse _
  rw [if_neg (by simp; scalar_tac), if_pos c]
  dsimp only
  refine Glaze.Runs.step (spec_mono (signed_spec hw hC h r.kid cert c) fun g hg => ?_)
  rw [d] at hg
  by_cases q : g = true
  · rw [if_pos q, if_pos (hg.1 q)]; exact Glaze.Runs.ok ⟨hr, e1, e2, e3, iff.2 d, rfl⟩
  · rw [if_neg q, if_neg (hg.not.1 q)]; exact refuse _
theorem verify_more (desc record cert : Slice U8) (kid) : Does (store.verify desc kid record cert)
    (verified C (bytes desc.val) (bytes kid.val) (bytes record.val) (bytes cert.val)) [] IsRecord := by
  unfold Does store.verify verified
  rw [run_bind]
  refine Pingo.An.doing_bind (read_does hC hw desc) [] (fun x s h => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact refuse _
  simp only [branch_ok, bind_tc_ok]
  refine (certified_does hw hC h kid record cert []).mono ?_
  rintro (u | e) (e' | y) - hy <;> first | exact hy | exact hy.1.1
theorem name_does (desc record : Slice U8) : Does (store.«name» desc record) (named C (bytes desc.val) (bytes record.val)) [] fun r y => bytes r.val = y := by
  unfold Does store.«name» GlazeKeygen.named
  rw [run_bind]
  refine Pingo.An.doing_bind (read_does hC hw desc) [] (fun x s h => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact refuse _
  simp only [branch_ok, bind_tc_ok, run_map]
  refine Glaze.Runs.map (read_more hw h record []) ?_
  rintro (u | e) (e' | y) - hy
  · exact hy.elim
  · simp only [branch_ok, bind_tc_ok]
    exact spec_bind (public_more hw hy.1.1) fun p hp => spec_bind (name_spec hp) fun a ha => (spec_ok _).2 ha
  · cases (show e = e' from hy); simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 rfl
  · exact hy.elim
end Sto

end Refine.GlazeKeygen
