import Refine.OutsideTables.Statement.Met
import Refine.OutsideTables.Proof.Coordinator
import Refine.OutsideTables.Proof.Joined.Flows
import Refine.OutsideTables.Witness.Keys
import Refine.Frazil.Witness.Joined
/-! # A batch starts and takes a reply to Join, and a helper of key generation joins -/
noncomputable section
namespace Refine.OutsideTables.Proof.Entered
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open seed_engine (keys.Keys name.Salt name.Request)
open seed_engine.run (Run)
open seed_engine.program (Plan)
open Refine.SeedEngine.Batch (RunOk preparers Runs)
open Refine.Frazil.Joined (engine accepts plans keyPlans start_ok ends_ok ok_inj)
open Refine.Frazil.Joined.Witness (asked machine_takes no_publics)
open Refine.OutsideTables.Joined

/-- The bytes of a request, as a slice. -/
theorem encoded (W : Words64) {q : name.Request} (fq : SeedEngine.Formed q) : ∃ b : Slice U8, bytes b.val = requestBytes q ∧
    ∃ ex : ∃ r, SeedEngine.Formed r ∧ requestBytes r = bytes b.val, ex.choose = q := by
  obtain ⟨v, -, ev⟩ := spec_imp_exists ((engine.requests W).1 q (alloc.vec.Vec.new U8).deref fq.1 (by
    have c : (targets q).card ≤ 64 := (Finset.card_union_le _ _).trans (by
      have := Proof.Naming.members_le q.preparers.val; have := Proof.Naming.members_le q.outsiders.val; omega)
    rw [fq.2]; omega)).1
  have ev' : bytes v.deref.val = requestBytes q := by simpa using ev
  have ex : ∃ r, SeedEngine.Formed r ∧ requestBytes r = bytes v.deref.val := ⟨q, fq, ev'.symm⟩
  exact ⟨v.deref, ev', ex, ((engine.requests W).2.2.2 _ _ [] [] ex.choose_spec.1 fq (by rw [nameInput, nameInput, ex.choose_spec.2, ev'])).1⟩
theorem ordered (W : Words64) {p o} (row : Row p) (f : Fits p o) : orderOf p (orderBytes o ++ List.replicate (64 * p.t.val) 0) = .ok o := by
  have len : (orderBytes o).length = 16 := by simp [orderBytes]
  have ex : ∃ o', Fits p o' ∧ orderBytes o' = (orderBytes o ++ List.replicate (64 * p.t.val) 0).take 16 := ⟨o, f, by simp [← len]⟩
  rw [orderOf, if_neg, dif_pos ex, (orders_holds W p row).2.1 _ o ex.choose_spec.1 f (ex.choose_spec.2.trans (by simp [← len]))]
  rw [not_or, not_not, List.length_append, len, List.length_replicate]
  refine ⟨rfl, ?_⟩
  cases e : o.short <;> simp [orderBytes, le, e, List.range_succ]

variable [X : Ext]
/-- The first reply, on a run that has just joined. -/
theorem round_zero {aes} (A : Outside aes) {k : keys.Keys} (hk : Fit k) {s q held G x out} (R : RunOk G) (nl : G.link = none)
    (hs : SeedEngine.Batch.start k s q held G = .ok (x, out)) (B : batch.Batch) (h : Runs B.run x) :
    ∃ (y : Slice U8) (r : Run), WetReply aes k B y ∧ Run.take B.run k y = .ok (.Ok (), r) ∧ r.done.val = 0 ∧ ¬ Frazil.Batch.Refuses B.layout r := by
  obtain ⟨len, pG, x', tk⟩ := machine_takes aes hs nl
  obtain ⟨-, -, sj, d0⟩ := start_ok hs
  have pub : x'.mem.publics = (fun _ => .none) ∧ x'.done = 0 := by
    have px : x.mem.publics = fun _ => .none := by
      unfold SeedEngine.Batch.start at hs
      split at hs
      · cases hs; rfl
      · cases hs
    obtain ⟨⟨a, y⟩, e1, e2⟩ := ends_ok (f := fun a => (a.1, { a.2 with stage := .Ready })) tk
    cases e2
    split at e1
    · unfold SeedEngine.Batch.Party.joined at e1
      simp only [len, ne_eq, not_true_eq_false, if_false, pG, nl, Option.isSome_none, Bool.false_eq_true] at e1
      cases e1
      exact ⟨px, d0⟩
    · split at e1
      · rename_i c; rw [sj] at c; cases c.2
      · cases e1
  let v : alloc.vec.Vec U8 := .from (unbytes x.kept) (by simp [len]; scalar_tac)
  have ev : bytes v.deref.val = x.kept := by simp [v, alloc.vec.Vec.from_val]
  obtain ⟨⟨a, r'⟩, ea, ma, R'⟩ := spec_imp_exists (engine.takes A.1.words _ aes A.1.cipher A.2 B.run x k v.deref _ _ (pG ▸ R) h hk (ev ▸ tk))
  rcases a with _ | er
  swap
  · exact ma.elim
  have none (l : List frazil.batch.Lift) : ¬ Frazil.Batch.OddIn r' l := by
    rintro ⟨_, -, s, -, θ, hθ, -⟩
    rw [no_publics R' pub.1] at hθ
    simp [nats] at hθ
  refine ⟨v.deref, r', Frazil.Joined.Witness.wet_at_join aes k (Batch.asBatch B) _ (h.view.2.1.trans sj)
    (by show B.run.plan.link = _; rw [h.fixed.1, pG]; exact nl), ea, R'.view.2.2.1.trans pub.2, ?_⟩
  rintro (⟨-, c⟩ | ⟨_, -, c⟩ | ⟨_, -, c⟩) <;> exact none _ c

theorem batch_met {aes} (A : Outside aes) {p} (row : Row p) {o} (f : Fits p o) : ∃ H b out H' B, Running aes H ∧ pro H.share = p ∧
    helper.Helper.join H b = .ok (.Ok out, H') ∧ H'.work = some B ∧ B.order = o ∧
    (∃ (y : Slice U8) (r : Run), WetReply aes H.keys B y ∧ Run.take B.run H.keys y = .ok (.Ok (), r) ∧ r.done.val = 0 ∧
      ¬ Frazil.Batch.Refuses B.layout r) ∧
    ∃ c d R, Joined.Leading c d ∧ Desk.Small d ∧ c.record = H.share.record ∧ d.work = some (o, bytes B.run.rid.val, R) ∧ R.plan = B.run.plan := by
  have W := A.1.words
  have sz := sizes row
  obtain ⟨sh, k, x, fit, hk, hx, on, sv, rfl, -⟩ := ((keysMet_holds W).2.2 p row).1 0 (by omega)
  have L := row.base.1
  obtain ⟨y, -, hy⟩ := spec_imp_exists (helperStarts_holds W sh k x fit hk hx)
  obtain ⟨H₀, -, fH, rfl, rfl, -, -, w0, u0, -⟩ := (if_pos ⟨sv, on⟩).mp hy
  let s : name.Salt := ⟨H₀.share.record.kid, H₀.keys.«name», H₀.share.record.kid, none⟩
  let H : helper.Helper := { H₀ with salt := some s }
  have fit' : FitHelper H := ⟨fH.share, fH.keys, fH.layer, by rintro _ ⟨⟩; rfl⟩
  obtain ⟨⟨lay, G⟩, e⟩ := (accepts engine W _ H₀.keys.terms L sv).2 (inner o) 0#u64 (fits_admits W row f)
  have pl := plans engine W _ H₀.keys.terms (inner o) 0#u64 L.eleven
  rw [e] at pl
  obtain ⟨-, -, ⟨t, pr, ou, nl, R, -⟩, -⟩ := (spec_ok _).1 pl lay G rfl
  have len : (unbytes (orderBytes o ++ List.replicate (64 * (pro H₀.share).t.val) 0)).length = 16 + 64 * (pro H₀.share).t.val := by simp [orderBytes]; omega
  obtain ⟨q, -, body, fq, ⟨r, out⟩, st⟩ := asked W hk (s := s) rfl R t (by simpa [preparers, Frazil.everyone, sv.1] using pr) ou
    (.from _ (by rw [len]; scalar_tac)) (by rw [alloc.vec.Vec.from_val, len]; omega) (Frazil.Script.vec []).deref rfl
    (Frazil.Joined.Witness.unguarded W L e)
  obtain ⟨z, ez, mz⟩ := spec_imp_exists (engine.joins W H₀.keys s q (Frazil.Script.vec []).deref G hk R fq.1)
  cases ok_inj (ez.symm.trans st)
  rcases hs : SeedEngine.Batch.start H₀.keys s q (bytes (Frazil.Script.vec ([] : List U8)).deref.val) G with er | ⟨m, sent⟩
  · rw [hs] at mz; exact mz.elim
  rw [hs] at mz
  have adm : SeedEngine.Admits q H₀.keys s ∧ q.preparers.val = setOf (everyone (pro H₀.share)) := by
    unfold SeedEngine.Batch.start at hs
    split at hs
    · rename_i c
      refine ⟨c.1, ?_⟩
      rw [everyone, Helping.setOf_range, ← Helping.inner_n row, ← c.2.2.1]; exact pr
    · cases hs
  obtain ⟨b, -, ex, one⟩ := encoded W fq
  have ej : OutsideTables.joined H (bytes b.val) = .ok (q, o, s) := by
    have eo : orderOf (pro H₀.share) (bytes q.body.val) = .ok o := by rw [body, alloc.vec.Vec.from_val, bytes_unbytes]; exact ordered W row f
    simp only [OutsideTables.joined, H, w0, Option.filter_some, decide_true, if_true, orElse, Helping.ok_bind, dif_pos ex, one, need, if_pos adm.1, eo,
      if_pos adm.2]
    rfl
  have jn := Helping.join_spec W H fit' b
  have sb := starts_holds H₀.share H₀.keys s q o H₀.without
  rw [e, bind_tc_ok] at sb
  dsimp only at sb
  rw [st, bind_tc_ok] at sb
  rw [ej] at jn
  obtain ⟨⟨_, H'⟩, eJ, rfl, eH, -⟩ := spec_imp_exists (jn _ sb fun u hu => by
    have : u.val ∈ nats H₀.used.val := List.mem_map_of_mem hu
    rw [u0] at this; simp at this; omega)
  refine ⟨H, b, out, H', _, ⟨fit', fun B hB => by rw [show H.work = none from w0] at hB; cases hB⟩, rfl, eJ, by rw [show H' = _ from eH], rfl,
    round_zero A hk R nl hs _ mz.1, ?_⟩
  let sc : coordinator.Schedule := ⟨1#usize, false, 1#usize, 1#usize⟩
  obtain ⟨c, -, hc⟩ := spec_imp_exists ((fields_holds aes A.1).1 H₀.share.record H₀.keys.terms sc fit.record)
  rcases c with c | _
  swap
  · exact absurd ⟨sv, by simp [Desk.Suits, sc]⟩ hc.2
  obtain ⟨a, g0, t0⟩ := hc
  obtain ⟨k', hk', -⟩ := spec_imp_exists (Frazil.Tables.Proof.laws_holds (pro H₀.share).inner.row)
  have pe := (Frazil.Batch.Proof.layouts_holds W _ k' H₀.keys.terms (inner o) 0#u64 L hk').2.1
  rw [e, bind_tc_ok] at pe
  obtain ⟨v, -, co⟩ := spec_imp_exists ((engine.relays W G R.plain).1 r.rid)
  refine ⟨{ c with work := some (o, r.rid, v) }, { schedule := sc, work := some (o, bytes r.rid.val, v) },
    v, ⟨⟨a.fixed, ⟨a.plain.1, a.plain.2.1, a.plain.2.2.1, rfl, a.plain.2.2.2.2⟩, a.pools, a.batches, a.run,
      ⟨⟨a.fit.plain.1, a.fit.plain.2.1, a.fit.plain.2.2.1, ?_⟩, a.fit.pools, a.fit.batches, a.fit.items, a.fit.message, a.fit.run⟩⟩, ?_⟩,
    by simp [Desk.Small], g0, rfl, co.plan.trans (mz.1.fixed.1.trans (start_ok hs).1).symm⟩
  · rintro _ ⟨⟩; exact g0 ▸ f
  · rintro _ ⟨⟩; exact ⟨G, _, by dsimp only; rw [g0, t0]; exact pe, R.plain, co⟩

theorem makes_met {aes} (A : Outside aes) {p} (row : Row p) : (∃ k x K, Fit k ∧ FitPairs x ∧ x.profile = p ∧ Makes aes k x K ∧ K.inner.run.isSome) ∧
    ∃ H, Hosted H ∧ H.profile = p := by
  have W := A.1.words
  have sz := sizes row
  obtain ⟨sh, k₀, x₀, fit, hk₀, hx₀, on, sv, rfl, -⟩ := ((keysMet_holds W).2.2 p row).1 0 (by omega)
  have L := row.base.1
  let k : keys.Keys := { k₀ with origin := .Run, salt := Array.repeat 64#usize 0#u8 }
  have hk : Fit k := { hk₀ with named := by show bytes (Array.repeat 64#usize 0#u8).val = _; rw [Array.repeat_val]; decide }
  let x : OutsideTables.Pairs := { x₀ with helpers := k.terms.holders }
  have hx : FitPairs x := ⟨hx₀.row, hx₀.me, hx₀.keys⟩
  have ep : x.profile = pro sh := on.1.symm
  obtain ⟨⟨G, l⟩, e⟩ := (accepts engine W _ k.terms L sv).1
  refine ⟨?_, ?_⟩
  · have pl := keyPlans engine W (pro sh).inner k.terms
    rw [e] at pl
    obtain ⟨⟨t, pr, ou, -, R, -⟩, -⟩ := (spec_ok _).1 pl G l rfl
    obtain ⟨r, er, t'⟩ := spec_imp_exists (Frazil.Keygen.Proof.starts_holds W (pro sh).inner k (.repeat 64#usize 1#u8) _ (fun _ => L) hk e)
    dsimp only at t'
    rw [if_neg (by simp [k])] at t'
    obtain ⟨K₀, out₀, s₀, rfl, fits, same, pf, -, wt, rn, -⟩ := t'
    let kid : Digest := Rust.arr 64#usize (Rust.fix 64 (standIn x.profile k.terms (tie x)))
    have ek : bytes kid.val = standIn x.profile k.terms (tie x) :=
      (Rust.bytes_arr ..).trans (Rust.ofFn_fix _ _ (by simp [standIn, digest, Refine.Mldsa.read]))
    obtain ⟨_, en, s, out, rfl, -, su, sp, -⟩ := spec_imp_exists ((named_holds W).2.1 _ k kid _ _ er)
    have g := (generates_holds aes A.1 k x hk hx).1 (.repeat 64#usize 1#u8)
    rw [if_neg (by rw [not_or, not_not, not_not]; exact ⟨rfl, on.2.2.1.trans on.2.2.2.1.symm⟩)] at g
    obtain ⟨_, eK, st, rfl, -⟩ := spec_imp_exists (g kid _ ek (ep ▸ en))
    have mk := Makes.new (aes := aes) _ _ _ eK
    obtain ⟨q, -, body, fq, ⟨r, out'⟩, sr⟩ := asked W hk (su.2 Frazil.Keygen.Proof.ones_ne) R t (by simpa [preparers, Frazil.everyone, k, sv.1] using pr) ou (.new U8) (by simp)
      (alloc.vec.Vec.new U8).deref sp (Frazil.Joined.Witness.key_unguarded W e)
    obtain ⟨b, -, ex, one⟩ := encoded W fq
    have ro : Frazil.Keygen.requestOf (bytes b.val) = .ok q := by
      rw [Frazil.Keygen.requestOf, dif_pos ex, one, if_pos (by simp [body])]
    have sp := ((Frazil.Keygen.Proof.steps_holds aes A.1 { K₀ with waiting := K₀.waiting.map fun w => (s, w.2) } k b fits hk).2
      same (pf ▸ sv)).1 s G (by simp [wt])
    rw [ro] at sp
    obtain ⟨⟨y, K'⟩, ey, -, eK'⟩ := spec_imp_exists (sp (alloc.vec.Vec.new U8).deref _ (by simp) sr)
    have es := ((generates_holds aes A.1 k x hk hx).2 ⟨{ K₀ with waiting := K₀.waiting.map fun w => (s, w.2) }, st⟩ b).2.1
    rw [ey, Frazil.Joined.map_ok] at es
    exact ⟨k, x, _, hk, hx, ep, .step _ b _ _ mk (fun r₀ m => by simp [rn] at m) es, by show K'.run.isSome; rw [show K' = _ from eK']; rfl⟩
  · obtain ⟨r, er, t⟩ := spec_imp_exists ((Frazil.Keygen.Proof.hosts_holds W).1 _ k.terms k.«name» _ (fun _ => L) e)
    have S := (hosts_holds W).1 (pro sh) k.terms k.«name» k.«name»
    rw [if_pos ⟨row, sv⟩] at S
    obtain ⟨_, eH, kid, rfl, -⟩ := spec_imp_exists (S _ (t.1 ▸ er))
    exact ⟨_, .new _ _ _ _ _ eH, rfl⟩

end Refine.OutsideTables.Proof.Entered

namespace Refine.OutsideTables.Proof
theorem batchMet_holds [outside_tables.Ext] : BatchMet := fun _ A _ row => ⟨fun _ f => Entered.batch_met A row f, Entered.makes_met A row⟩
end Refine.OutsideTables.Proof
