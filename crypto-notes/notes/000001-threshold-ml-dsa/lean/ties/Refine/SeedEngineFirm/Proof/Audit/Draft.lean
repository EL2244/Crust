import Refine.SeedEngineFirm.Statement.Audit
import Refine.SeedEngineFirm.Proof.Mirror.Bent
import Refine.SeedEngineFirm.Proof.Builder.Imports
import Refine.SeedEngineFirm.Proof.Plans.Listed
import Refine.SeedEngineFirm.Proof.Plans.Reads
/-! # The draft of an audit -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word vec snoc)
open Builder (Copies copyWire importLine)
open seed_engine.program.audit (Taken)
open seed_engine.firm.audit (Draft)
namespace Audit

/-- No list grows by more than n. -/
def Grows (n : ℕ) (s s' : Program × Taken) : Prop := s'.1.plan.nodes.val.length ≤ s.1.plan.nodes.val.length + n ∧
  s'.1.plan.publics.val.length ≤ s.1.plan.publics.val.length + n ∧ s'.1.plan.lines.val.length ≤ s.1.plan.lines.val.length + n ∧
  s'.2.wires.val.length ≤ s.2.wires.val.length + n ∧ s'.2.publics.val.length ≤ s.2.publics.val.length + n
def Adds {α : Type} (n : ℕ) (x : Copies α) : Prop := ∀ s, Grows n s (x s).2
theorem snoc_le {α : Type} (v : alloc.vec.Vec α) (x : α) : (snoc v x).val.length ≤ v.val.length + 1 := by
  unfold snoc Build.vec; split <;> simp
theorem Adds.pure {α : Type} (a : α) : Adds 0 (pure a) := fun _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
theorem Adds.bind {α β : Type} {m n} {x : Copies α} {f : α → Copies β} (h : Adds m x) (h' : ∀ a, Adds n (f a)) : Adds (m + n) (x >>= f) := fun s => by
  have a := h s
  have b := h' (x s).1 (x s).2
  show Grows _ s (f (x s).1 (x s).2).2
  unfold Grows at *
  omega
theorem Adds.list {α β : Type} {n} {f : α → Copies β} (h : ∀ a, Adds n (f a)) (l : List α) : Adds (n * l.length) (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih =>
    rw [List.mapM_cons, List.length_cons, Nat.mul_succ, add_comm]
    exact (h a).bind fun b => ih.bind (n := 0) fun _ => .pure _
theorem Adds.option {α β : Type} {n} {f : α → Copies β} (h : ∀ a, Adds n (f a)) (o : Option α) : Adds (n * o.toList.length) (o.mapM f) := by
  cases o with
  | none => exact .pure _
  | some a => simpa [Option.mapM, map_eq_pure_bind, -bind_pure_comp] using (h a).bind (n := 0) fun b => .pure (some b)
theorem adds_wire (P w) : Adds 1 (copyWire P w) := fun (c, t) => by
  simp only [copyWire]
  split
  · simp [Grows]
  · exact ⟨snoc_le .., by simp, by simp, snoc_le .., by simp⟩
theorem adds_line (P i) : Adds ((readBy (line P i)).length + 2) (importLine P i) := fun s => by
  have two {γ : Type} (a b) (f : Wire → Wire → γ) : Adds 2 (do let x ← copyWire P a; let y ← copyWire P b; return f x y) :=
    (adds_wire P a).bind fun x => (adds_wire P b).bind (n := 0) fun y => .pure _
  have all : Adds _ (importLine P i) := (Adds.list (fun p => two _ _ _) _).bind fun _ => (Adds.option (adds_wire P) _).bind fun _ =>
    (Adds.option (adds_wire P) _).bind fun _ => (Adds.option (fun d => two _ _ _) _).bind fun _ => (Adds.list (adds_wire P) _).bind fun _ =>
    (Adds.option (n := 1) (fun u (c, t) => ⟨by simp [Build.addShown], snoc_le .., by simp [Build.addShown], by simp, snoc_le ..⟩) _).bind
      (n := 1) fun _ (c, t) => ⟨Nat.le_succ _, Nat.le_succ _, snoc_le .., Nat.le_succ _, Nat.le_succ _⟩
  have := all s
  have : (line P i).public.toList.length ≤ 1 := Option.length_toList_le
  simp only [Grows, readBy, nats_length, List.length_append, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, smul_eq_mul] at *
  omega
theorem import_spec (W : Words64) {P : Plan} (h : FirmOk P) (c : Program) (t : Taken) (lines : Slice Usize)
    (hl : ∀ i ∈ nats lines.val, i < P.lines.val.length) (room : ∀ k ∈ [c.plan.nodes.val.length, c.plan.publics.val.length, c.plan.lines.val.length,
      t.wires.val.length, t.publics.val.length], k + ((nats lines.val).map fun i => (readBy (line P i)).length + 2).sum < cap) :
    let plain := (nats lines.val).takeWhile fun i => (line P i).form.star = none
    firm.audit.import c P lines t ⦃ r c' t' => r = (if plain = nats lines.val then .Ok () else .Err .Order) ∧
      (c', t') = (plain.forM (importLine P) (c, t)).2 ⦄ := by
  unfold firm.audit.import firm.audit.import_loop
  refine span_loop stepsSize _ (fun k (s : Program × Taken) => (∀ i ∈ (nats lines.val).take k, (line P i).form.star = none) ∧
    s = (((nats lines.val).take k).forM (importLine P) (c, t)).2 ∧
    Grows ((((nats lines.val).take k).map fun i => (readBy (line P i)).length + 2).sum) (c, t) s) _ _ _ (c, t) (by simp [Grows]; rfl) ?_ ?_
  · rintro k it it' ⟨c1, t1⟩ - hk e ⟨k1, k2, k3⟩
    have hk : k.val < lines.val.length := by simpa using hk
    have hk' : k.val < (nats lines.val).length := by simpa using hk
    obtain ⟨i, ei, hi⟩ := spec_imp_exists (Slice.index_usize_spec lines k hk)
    have hi : (nats lines.val)[k.val] = i.val := by simp [nats, hi]
    have lt := hi ▸ hl _ (List.getElem_mem hk')
    have split : nats lines.val = (nats lines.val).take k.val ++ i.val :: (nats lines.val).drop (k.val + 1) := by
      rw [← hi, ← List.drop_eq_getElem_cons, List.take_append_drop]
    simp only [firm.audit.import_loop.body, e, ei, bind_tc_ok, uncurry_apply_pair]
    step with ((reads_holds P).2.2.2.2.2 i).2.2.2.2.2 lt as ⟨b, hb⟩
    split
    · have star : (line P i.val).form.star ≠ none := by simpa [hb, Option.isSome_iff_ne_none] using ‹b = true›
      have : (nats lines.val).takeWhile (fun i => (line P i).form.star = none) = (nats lines.val).take k.val := by
        conv_lhs => rw [split, List.takeWhile_append_of_pos (by simpa using k1), List.takeWhile_cons_of_neg (by simpa using star), List.append_nil]
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_, this ▸ k2⟩)
      rw [this, if_neg fun c => by have := congrArg List.length c; simp at this; omega]
    · have sum := congrArg (fun l => (l.map fun i => (readBy (line P i)).length + 2).sum) split
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.forall_mem_cons, Grows] at sum room k3
      rw [Builder.imports_holds W c1 P i t1 h.size.2.2.2 (fun x m => by
        obtain ⟨w, hw, rfl⟩ := List.getElem_of_mem m
        exact node_eq hw ▸ ⟨(h.nodes w hw).2.1, (h.nodes w hw).1⟩) lt (by simp only [List.forall_mem_cons]; simp; omega)]
      have more := adds_line P i.val (c1, t1)
      rw [bind_tc_ok]
      refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      rw [List.take_succ_eq_append_getElem hk', hi, List.forall_mem_append, List.forM_eq_forM, List.forM_append, List.map_append, List.sum_append]
      refine ⟨⟨k1, by simpa [hb] using ‹¬ b = true›⟩, by rw [k2]; simp; rfl, ?_⟩
      show Grows _ _ (importLine P i.val (c1, t1)).2
      simp only [Grows, List.map_singleton, List.sum_singleton] at more ⊢
      omega
  · rintro it it' ⟨c1, t1⟩ e ⟨k1, k2, -⟩
    simp only [firm.audit.import_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at k1 k2
    rw [List.takeWhile_eq_self_iff.2 (by simpa using k1)]
    exact (spec_ok _).2 ⟨_, rfl, by simp, k2⟩
theorem cost_eq {P : Plan} {i} (hi : i < P.lines.val.length) (c c' t) : (word i).val = i ∧
    (Builder.Call.copy P (word i) t).cost c = (Builder.Call.copy P (word i) ⟨vec [], vec []⟩).cost c' + t.wires.val.length + t.publics.val.length ∧
    (readBy (line P i)).length + 2 ≤ (Builder.Call.copy P (word i) t).adds c ∧
    (Builder.Call.copy P (word i) t).adds c ≤ (Builder.Call.copy P (word i) ⟨vec [], vec []⟩).cost c' := by
  have e : (word i).val = i := Mirror.word_val (hi.le.trans P.lines.property)
  simp only [Builder.Call.cost, Builder.Call.adds, e, Mirror.vec_val (l := []) (Nat.zero_le _), List.length_nil, true_and]
  omega
theorem terms_eq (a b : keys.Terms) : keys.Terms.Insts.CoreCmpPartialEqTerms.eq a b = ok (decide (a = b)) := by
  have e : keys.Long.Insts.CoreCmpPartialEqLong.eq a.long b.long = ok (decide (a.long = b.long)) := by
    cases a.long <;> cases b.long <;> simp [keys.Long.Insts.CoreCmpPartialEqLong.eq, read_discriminant, keys.Long.read_discriminant]
  cases a; cases b
  simp only [keys.Terms.Insts.CoreCmpPartialEqTerms.eq, array_eq, e, bind_tc_ok, keys.Terms.mk.injEq]
  split_ifs <;> simp_all
theorem take_spec (W : Words64) (d : Draft) (P : Plan) (r a : Usize) (h : Importable d.program P r.val a.val) (hr : r.val < cap) :
    firm.audit.Draft.take d P r a ⦃ x => x = (if (taking d P r.val a.val).1 then .Ok () else .Err .Order, (taking d P r.val a.val).2) ⦄ := by
  have five : firm.audit.MOST.val = 5 := by simp [firm.audit.MOST]
  obtain ⟨l, el, hl⟩ := spec_imp_exists ((listed_holds W P h.1.size.2.2.2).2.2 r a hr)
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (reads_holds P).2.1
  have sub : (nats l.val).Sublist (List.range P.lines.val.length) := hl ▸ List.filter_sublist
  have same : (if decide (P.terms = d.terms) = true then do
        let b1 : Bool ← if P.parties.preparers = d.online then ok (decide (¬ b = true)) else ok false
        ok (P.parties, b1)
      else ok (P.parties, false) : Result (Parties × Bool)) = ok (P.parties, decide (P.terms = d.terms ∧ P.parties.preparers = d.online ∧ ¬ b = true)) := by
    split_ifs <;> simp_all
  unfold firm.audit.Draft.take firm.audit.Draft.add taking
  simp only [el, eb, terms_eq, program.audit.Taken.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.is_empty, bind_tc_ok, ← hl, ← hb, same, uncurry_apply_pair]
  by_cases c : d.refused = false ∧ d.taken.val.length < 5 ∧ P.terms = d.terms ∧ P.parties.preparers = d.online ∧ ¬ b = true ∧ P.run = true ∧
    nats l.val ≠ []
  swap
  · rw [if_neg c]
    refine spec_bind (Pₘ := fun x => x = (.Err .Order, d)) ?_ (by rintro _ rfl; simp [core.result.Result.is_err])
    split_ifs with c1 c2 c3 c4 c5 <;> try exact (spec_ok _).2 rfl
    obtain ⟨k1, k2, k3⟩ := of_decide_eq_true c3
    exact absurd ⟨by simpa using c1, by scalar_tac, k1, k2, k3, c4, by simpa [nats] using c5⟩ c
  rw [if_pos c]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
  rw [if_neg (by simp [c1]), if_neg (by scalar_tac), if_pos (decide_eq_true ⟨c3, c4, c5⟩), if_pos c6, if_neg (by simpa [nats] using c7)]
  have sum : ((nats l.val).map fun i => (readBy (line P i)).length + 2).sum ≤ copying d.program P r.val a.val := by
    rw [copying, ← hl]
    refine List.sum_le_sum fun i m => ?_
    have := cost_eq (List.mem_range.1 (sub.subset m)) d.program d.program ⟨vec [], vec []⟩
    omega
  have room := h.2
  simp only [List.forall_mem_cons] at room
  simp only [bind_assoc]
  refine spec_bind (import_spec W h.1 d.program _ l.deref (fun i m => List.mem_range.1 (sub.subset (by simpa using m)))
    (by simp only [List.forall_mem_cons, deref_val, show (alloc.vec.Vec.new (Usize × Usize)).val.length = 0 from rfl,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]; omega)) ?_
  rintro ⟨x, c', t'⟩ ⟨rfl, e⟩
  rw [deref_val, Mirror.vec_eq (l := []) (v := alloc.vec.Vec.new (Wire × Wire)) rfl] at e
  rw [← e, deref_val]
  split
  · simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_assoc]
    step as ⟨v, hv⟩
    simp [core.result.Result.is_err, Mirror.vec_eq hv, snoc, c1]
  · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.is_err,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Audit
open Audit

theorem drafts_holds : Drafts := by
  refine fun W => ⟨fun P position c c' e e' => ?_, fun d => ⟨fun P r a h hr => ?_, ?_⟩⟩
  · simp only [firm.audit.Draft.new, e, e', bind_tc_ok, Mirror.vec_eq (l := []) (v := alloc.vec.Vec.new Taken) rfl]
  · obtain ⟨x, e, rfl⟩ := spec_imp_exists (take_spec W d P r a h hr); exact e
  · unfold firm.audit.Draft.finish
    split
    · rename_i c
      rcases c with c | c <;> simp [c, alloc.vec.Vec.is_empty]
    · rename_i c
      intro check p r c' e e'
      rw [not_or] at c
      cases r <;> simp [c, alloc.vec.Vec.is_empty, e, e', core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.SeedEngineFirm.Proof
