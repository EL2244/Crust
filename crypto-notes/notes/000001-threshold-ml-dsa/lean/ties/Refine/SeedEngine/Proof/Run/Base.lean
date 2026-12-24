import Refine.SeedEngine.Proof.Keys.Keyed
import Refine.SeedEngine.Statement.Run
import Refine.SeedEngine.Proof.Plan
import Refine.SeedEngine.Proof.Terms
import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Proof.Digits
import Refine.SeedEngine.Proof.Parts
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngine.Proof.Tags
import Refine.SeedEngine.Proof.Draw.Serves
/-! # A run: what a stop keeps, and the small tests -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof
variable {r : run.Run} {x : Party}

/-- The claims on draws, the check, the link and bundles. -/
structure Others : Prop where
  draws : DrawsAll
  checked : Check.Checked
  starts : LinkStarts
  weighs : LinkWeighs
  sums : LinkSums
  proves : LinkProves
  rows : LinkRows
  gaps : LinkGaps
  bundles : SendsBundles

theorem _root_.Refine.SeedEngine.Either.paired {k : keys.Keys} (h : Either k) : Paired k := ⟨h.keyed, h.fit.pairs, h.marks.1⟩
instance {k : keys.Keys} : Coe (Either k) (Paired k) := ⟨Either.paired⟩
instance {k : keys.Keys} : Coe (Fit k) (Paired k) := ⟨fun h => h.either.paired⟩
instance {k : keys.Keys} : Coe (Paired k) (Keyed k) := ⟨Paired.toKeyed⟩
/-- The rules that all plans of batches keep. -/
structure Basic (P : Plan) : Prop where
  plain : Regular P
  draw : DrawOk P
  readers : ReadersOk P
  batch : P.run = false
instance {P : Plan} : Coe (RunOk P) (Basic P) := ⟨fun h => ⟨h.plain.toRegular, h.draw, h.readers, h.batch⟩⟩

/-- The part of Runs that a stop does not erase. -/
structure Remains (r : run.Run) (x : Party) : Prop where
  fixed : r.plan = x.plan ∧ r.me.val = x.me ∧ bytes r.setup.val = x.setup ∧ bytes r.rid.val = x.rid ∧ IsSmall r.small (deg x.plan)
  view : bytes r.g.val = x.g ∧ r.done.val = x.done
  publics : Shows x.plan r.store.publics.val x.mem.publics
  coins : Option.Rel (fun s c => Gives s c.1 c.2) r.coins x.coins
  waiting : r.waiting.val.map (nats ·.val) = x.waiting ∧ x.waiting.length = rounds x.plan + 1 ∧
    ∀ l ∈ x.waiting, ∀ w ∈ l, w < x.plan.nodes.val.length ∧ Local (node x.plan w).op
  tables : r.dropped.val.map (nats ·.val) = (List.range (rounds x.plan + 1)).map (dropsAt x.plan) ∧ nats r.given.val = givens x.plan
  panels : (r.panels.val.map fun w => (w.panel, w.slot)).Nodup ∧
    ∀ w ∈ r.panels.val, w.slot.val < x.plan.terms.slots.val ∧ IsWeight x.plan.terms w.panel.val x.me w.slot.val w
  bounds : x.me ∈ allTargets x.plan ∧ x.done ≤ rounds x.plan
  unused : Powers x.plan r.z.val ∧ r.names.val = []
  seals : r.firm = none ∧ r.print.map (bytes ·.val.val) = x.print ∧ bytes r.sum.val.val = x.sum

theorem _root_.Refine.SeedEngine.Batch.Runs.remains (R : Runs r x) : Remains r x :=
  ⟨R.fixed, ⟨R.view.1, R.view.2.2.1⟩, R.store.publics, R.coins, R.waiting, R.tables, R.panels,
    ⟨R.bounds.1, R.bounds.2.1⟩, ⟨R.unused.1, R.unused.2.1⟩, R.seals⟩

/-- What the steps on places read, in a batch and in a run, firm or not. -/
structure Core (r : run.Run) (x : Party) : Prop where
  fixed : r.plan = x.plan ∧ r.me.val = x.me ∧ bytes r.setup.val = x.setup ∧ bytes r.rid.val = x.rid ∧ IsSmall r.small (deg x.plan)
  view : bytes r.g.val = x.g ∧ r.done.val = x.done ∧ bytes r.lists.val = x.lists
  store : Stands x.plan r.store x.mem
  panels : (r.panels.val.map fun w => (w.panel, w.slot)).Nodup ∧
    ∀ w ∈ r.panels.val, w.slot.val < x.plan.terms.slots.val ∧ IsWeight x.plan.terms w.panel.val x.me w.slot.val w
  me : x.me ∈ allTargets x.plan
theorem _root_.Refine.SeedEngine.Batch.Runs.core (R : Runs r x) : Core r x :=
  ⟨R.fixed, ⟨R.view.1, R.view.2.2.1, R.view.2.2.2.2⟩, R.store, R.panels, R.bounds.1⟩
/-- These steps change the store, the weights and the own lists alone. -/
def Frame (r r' : run.Run) : Prop := r' = { r with store := r'.store, panels := r'.panels, lists := r'.lists }
theorem Frame.refl (r : run.Run) : Frame r r := rfl
theorem Frame.trans {a b c : run.Run} (h : Frame a b) (h' : Frame b c) : Frame a c := by
  unfold Frame at *; rw [h', h]
theorem Core.me_lt (h : Framed x.plan) (C : Core r x) : x.me < x.plan.terms.n.val := h.target_lt C.me
theorem Core.me_lt32 (h : Framed x.plan) (C : Core r x) : r.me.val < 32 := by
  have := C.me_lt h; have := h.n_le; have := C.fixed.2.1; omega
theorem _root_.Refine.SeedEngine.Batch.Runs.remains_of (R : Runs r x) {r' : run.Run} (f : Frame r r') {m : Mem}
    (C : Core r' { x with mem := m }) (e : m.publics = x.mem.publics) : Remains r' x := by
  have := R.remains
  rw [f]
  exact ⟨this.fixed, this.view, e ▸ C.store.publics, this.coins, this.waiting, this.tables, C.panels, this.bounds, this.unused, this.seals⟩

/-- An inner step gives the answer and the state of the machine, or its refusal and what a stop keeps. -/
def Ends {α β : Type} (rel : α → β → Prop) (o : core.result.Result α Abort) (r : run.Run) (a : Move β) : Prop :=
  match o, a.1 with
  | .Ok u, .ok v => rel u v ∧ Runs r a.2
  | .Err e, .error e' => e = e' ∧ Remains r a.2
  | _, _ => False

theorem _root_.Refine.SeedEngine.Batch.Regular.sourced {P : Plan} (h : Regular P) : Sourced P := by
  have l : P.folds.val.length ≤ 6 := by simpa [checkRings] using h.rings_le
  exact ⟨h.terms, ⟨h.lengths.1, h.lengths.2.2.2.2.1, by rw [cap_eq]; omega⟩, h.nodes, checkBits_le P h,
    fun f hf n e => bits_of_fold P h (e ▸ List.mem_map_of_mem (f := (·.ring)) hf)⟩
theorem holding {P : Plan} (h : Plain P) {i : ℕ} (hi : i < P.folds.val.length) {l c σ} :
    Holding P P.folds.val[i]! l c σ ↔ Check.Claims P P.folds.val[i]! l c σ := by
  rw [Holding, if_pos (h.whole.2.2.1 _ (by rw [getElem!_pos P.folds.val _ hi]; exact List.getElem_mem hi)).1]
theorem me_lt (h : Framed x.plan) (R : Runs r x) : x.me < x.plan.terms.n.val := h.target_lt R.bounds.1
theorem me_lt32 (h : Framed x.plan) (R : Runs r x) : r.me.val < 32 := by
  have := me_lt h R; have := h.n_le; have := R.fixed.2.1; omega

@[step] theorem runHolds_spec (r : run.Run) (u : U64) : run.Run.holds r u ⦃ b => b = true ⦄ := by
  unfold run.Run.holds
  step as ⟨b, hb⟩
  simp [hb]

theorem termsEq_eq (a b : keys.Terms) : keys.Terms.Insts.CoreCmpPartialEqTerms.eq a b = ok (decide (a = b)) := by
  obtain ⟨n, f, h, l, s⟩ := a
  obtain ⟨n', f', h', l', s'⟩ := b
  have e : keys.Long.Insts.CoreCmpPartialEqLong.eq l l' = ok (decide (l = l')) := by
    cases l <;> cases l' <;> simp [keys.Long.Insts.CoreCmpPartialEqLong.eq, read_discriminant, keys.Long.read_discriminant]
  simp only [keys.Terms.Insts.CoreCmpPartialEqTerms.eq, array_eq, e, bind_tc_ok, keys.Terms.mk.injEq]
  split_ifs <;> simp_all

theorem serves_terms {P : Plan} {k : keys.Keys} (c : P.covered = false) (F : Either k) :
    program.covering.Plan.serves P k = ok (decide (P.terms = k.terms ∧ GuardedAs P k)) := by
  have a : k.tag.digest.val = [] := F.fit.tag.1
  have b : k.tag.signers.val = 0 := F.fit.tag.2.2.1
  simp [serves_eq, c, a, b, and_comm]
theorem empty_true {T : Type} {v : alloc.vec.Vec T} (e : v.val = []) : alloc.vec.Vec.is_empty Global v = ok true := by
  simp [alloc.vec.Vec.is_empty, e]
theorem Core.fits (W : Words64) (C : Core r x) (p : r.print.map (bytes ·.val.val) = x.print) (k : keys.Keys) :
    run.Run.fits r k ⦃ b => (b = true ↔ x.On k) ⦄ := by
  obtain ⟨h1, h2, h3, -⟩ := C.fixed
  obtain ⟨b, e, hb⟩ := spec_imp_exists (((tags_holds W).1 k).2 r.print)
  simp only [run.Run.fits, e, array_eq, termsEq_eq, bind_tc_ok, Party.On, ← h1, ← h2, ← h3, ← p, ← hb, bytes_inj]
  have e : k.«name».val = r.setup.val ↔ k.«name» = r.setup := ⟨Std.Array.ext _ _, fun h => by rw [h]⟩
  rw [e]
  split_ifs with a b <;> simp_all [nums]
theorem runFits_spec (W : Words64) (R : Runs r x) (k : keys.Keys) : run.Run.fits r k ⦃ b => (b = true ↔ x.On k) ⦄ :=
  R.core.fits W R.seals.2.1 k

theorem Core.prepares (h : Framed x.plan) (C : Core r x) : run.Run.prepares r ⦃ b => (b = true ↔ x.Prepares) ⦄ := by
  have := C.me_lt32 h
  unfold run.Run.prepares
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have c := bit_one ha hb
  rw [Party.Prepares, preparers, ← C.fixed.1, ← C.fixed.2.1]
  cases g : r.plan.parties.preparers.val.testBit r.me.val <;> simp_all [nums]
theorem prepares_spec (h : Framed x.plan) (R : Runs r x) : run.Run.prepares r ⦃ b => (b = true ↔ x.Prepares) ⦄ := R.core.prepares h

theorem stageEq_eq (a b : run.Stage) : run.Stage.Insts.CoreCmpPartialEqStage.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [run.Stage.Insts.CoreCmpPartialEqStage.eq, read_discriminant, run.Stage.read_discriminant]

theorem stageNe_eq (a b : run.Stage) :
    core.cmp.PartialEq.ne.trait_default run.Stage.Insts.CoreCmpPartialEqStage a b = ok (decide (a ≠ b)) := by
  rw [ne_of_eq _ (stageEq_eq a b)]; simp

theorem byte_low (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq]
  simp [le, Fin.ofNat]
theorem all_zero : ∀ l : List U8, zeroize.each (zeroize.Zeroize.Blanket.zeroize seed_engine.U8.Insts.ZeroizeDefaultIsZeroes) l =
    ok ⟨List.replicate l.length 0#u8, by simp⟩
  | [] => rfl
  | x :: l => by
    rw [zeroize.each, all_zero l]
    simp [zeroize.Zeroize.Blanket.zeroize, List.replicate_succ]
    rfl
theorem wipe_spec (v : alloc.vec.Vec U8) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) v ⦃ u => u.val = [] ⦄ := by
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, all_zero]

/-- What stop erases on a run that is not firm. -/
theorem stop_plain (r : run.Run) (f : r.firm = none) : run.Run.stop r ⦃ r' => r' = { r with
    stage := .Stopped, store := r'.store, link := none, claims := r'.claims, kept := r'.kept, lists := r'.lists, active := r'.active } ∧
    r'.claims.val = [] ∧ r'.kept.val = [] ∧ r'.lists.val = [] ∧ r'.active.val = [] ∧ ∀ m, Shows r.plan r.store.publics.val m →
      Stands r.plan r'.store ⟨fun _ => .none, fun _ => .none, m, fun _ => .none, []⟩ ⦄ := by
  unfold run.Run.stop
  step with helps_holds.1 as ⟨a, ha⟩
  step with helps_holds.1 as ⟨b, hb⟩
  step with helps_holds.1 as ⟨c, hc⟩
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  step with wipe_spec as ⟨d, hd⟩
  step with wipe_spec as ⟨l, hl⟩
  simp only [run.firm.Run.stop_firm, f, spec_ok]
  refine ⟨trivial, rfl, hd, hl, rfl, fun m hm => ⟨?_, ?_, hm, ?_, .nil, nofun⟩⟩ <;> simp [ha, hb, hc]
theorem stop_spec (R : Remains r x) : run.Run.stop r ⦃ r' => Runs r' x.stop ⦄ := by
  refine spec_mono (stop_plain r R.seals.1) fun r' ⟨e, a, b, c, d, S⟩ => ?_
  have e1 := R.fixed.1
  have S := e1 ▸ S _ (e1 ▸ R.publics)
  rw [e]
  exact ⟨R.fixed, ⟨R.view.1, rfl, R.view.2, by simp [b, Party.stop], by simp [c, Party.stop]⟩, S, ⟨.none, by simp [Party.stop]⟩,
    by simp [a, Party.stop], R.coins, R.waiting, R.tables, R.panels, ⟨R.bounds.1, R.bounds.2, nofun, nofun⟩, ⟨R.unused.1, R.unused.2, d⟩, R.seals⟩

theorem ends_spec {α β : Type} {rel : α → β → Prop} {o : core.result.Result α Abort} {a : Move β} (E : Ends rel o r a) :
    run.Run.ends r o ⦃ o' r' => Matches rel o' (Party.ends a).1 ∧ Runs r' (Party.ends a).2 ⦄ := by
  obtain ⟨e, x⟩ := a
  unfold run.Run.ends
  cases o <;> cases e <;> simp only [Ends] at E <;> simp only [core.result.Result.is_err, bind_tc_ok, Party.ends]
  · simpa [Matches] using E
  · rw [if_pos trivial]
    step with stop_spec E.2 as ⟨r', h⟩
    exact ⟨E.1, h⟩

theorem panels_le (h : Framed x.plan) (R : Core r x) : r.panels.val.length ≤ 2 ^ 32 * 16 := by
  generalize hn : 2 ^ 32 = n
  have nd : (r.panels.val.map fun w => (w.panel.val, w.slot.val)).Nodup := by
    have := R.panels.1.map (f := fun a : U32 × Usize => (a.1.val, a.2.val)) fun a b e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext (UScalar.eq_of_val_eq e1) (UScalar.eq_of_val_eq e2)
    simpa [List.map_map, Function.comp_def] using this
  have := Finset.card_le_card (s := (r.panels.val.map fun w => (w.panel.val, w.slot.val)).toFinset)
    (t := Finset.range n ×ˢ Finset.range 16) fun a ha => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
      have := (R.panels.2 w hw).1
      have := h.slots_bounds
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hn ▸ w.panel.bv.isLt, by omega⟩
  rwa [List.toFinset_card_of_nodup nd, List.length_map, Finset.card_product, Finset.card_range, Finset.card_range] at this

/-- The weight over a panel, from the list of those met so far or new. -/
theorem core_weight (W : Words64) (h : Framed x.plan) (R : Core r x) (panel : U32) (slot : Usize)
    (hp : panel.val < 2 ^ x.plan.terms.n.val) (hs : slot.val < x.plan.terms.slots.val) :
    run.Run.weight r panel slot ⦃ w r' => IsWeight x.plan.terms panel.val x.me slot.val w ∧ Core r' x ∧
      r' = { r with panels := r'.panels } ⦄ := by
  have len := panels_le h R
  have um := umax W
  have key : run.Run.weight_loop ⟨0#usize, r.panels.len⟩ r.plan r.me r.panels panel slot ⦃ w p v =>
      IsWeight x.plan.terms panel.val x.me slot.val w ∧ p = r.plan ∧ (v.val.map fun w => (w.panel, w.slot)).Nodup ∧
        ∀ w ∈ v.val, w.slot.val < x.plan.terms.slots.val ∧ IsWeight x.plan.terms w.panel.val x.me w.slot.val w ⦄ := by
    unfold run.Run.weight_loop
    refine span_scan stepsSize _ (fun k => (panel, slot) ∉ (r.panels.val.take k).map fun w => (w.panel, w.slot)) _ _ _ (by simp) ?_ ?_
    · intro i it it' _ hi e I
      have hi : i.val < r.panels.val.length := by simpa using hi
      have mem := R.panels.2 _ (List.getElem_mem hi)
      have more (c : ¬ (r.panels.val[i.val].panel = panel ∧ r.panels.val[i.val].slot = slot)) :
          (panel, slot) ∉ (r.panels.val.take (i.val + 1)).map fun w => (w.panel, w.slot) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, List.mem_append, not_or]
        exact ⟨I, by simpa [eq_comm] using c⟩
      simp only [run.Run.weight_loop.body, e, bind_tc_ok]
      step as ⟨w, hw⟩
      split
      · step as ⟨w1, hw1⟩
        split
        · step as ⟨w2, hw2⟩
          rename_i a b
          subst hw hw1 hw2
          exact .inr ⟨_, rfl, a ▸ b ▸ mem.2, rfl, R.panels⟩
        · rename_i b; exact (spec_ok _).2 (.inl ⟨rfl, more fun c => b (hw1 ▸ c.2)⟩)
      · rename_i a; exact (spec_ok _).2 (.inl ⟨rfl, more fun c => a (hw ▸ c.1)⟩)
    · intro it it' e I
      simp only [run.Run.weight_loop.body, e, bind_tc_ok]
      have e1 := R.fixed.1
      have e2 := R.fixed.2.1
      step with weighs_holds r.plan.terms panel r.me slot (e1 ▸ h.terms) (e1 ▸ hp) (e1 ▸ e2 ▸ R.me_lt h) (e1 ▸ hs) as ⟨w, hw⟩
      step as ⟨v, hv⟩
      rw [e1, e2] at hw
      obtain ⟨p1, p2, -⟩ := hw.place
      have p1 : w.panel = panel := UScalar.eq_of_val_eq p1
      have p2 : w.slot = slot := UScalar.eq_of_val_eq p2
      refine ⟨_, rfl, hw, rfl, ?_, ?_⟩
      · rw [hv, List.map_append, List.nodup_append]
        refine ⟨R.panels.1, by simp, fun a ha b hb c => I ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton, p1, p2] at hb
        simpa [← hb, ← c] using ha
      · intro u hu
        rcases List.mem_append.1 (hv ▸ hu) with c | c
        · exact R.panels.2 u c
        · rw [List.mem_singleton.1 c, p1, p2]; exact ⟨hs, hw⟩
  unfold run.Run.weight
  step with key as ⟨w, p, v, h1, h2, h3, h4⟩
  subst h2
  exact ⟨h1, ⟨R.fixed, R.view, R.store, ⟨h3, h4⟩, R.me⟩, rfl⟩
theorem weight_spec (W : Words64) (h : Framed x.plan) (R : Runs r x) (panel : U32) (slot : Usize)
    (hp : panel.val < 2 ^ x.plan.terms.n.val) (hs : slot.val < x.plan.terms.slots.val) :
    run.Run.weight r panel slot ⦃ w r' => IsWeight x.plan.terms panel.val x.me slot.val w ∧ Runs r' x ∧
      r' = { r with panels := r'.panels } ⦄ := by
  refine spec_mono (core_weight W h R.core panel slot hp hs) ?_
  rintro ⟨w, r'⟩ ⟨h1, C, e⟩
  refine ⟨h1, ?_, e⟩
  rw [e]
  exact ⟨R.fixed, R.view, R.store, R.link, R.claims, R.coins, R.waiting, R.tables, C.panels, R.bounds, R.unused, R.seals⟩

/-! ## Steps that may halt -/
theorem need_bind {β : Type} {p : Prop} {f : Unit → Halts β} {b : β} : (need p >>= f) = .ok b ↔ p ∧ f () = .ok b := by
  unfold need; split <;> simp [*, Bind.bind, Except.bind]
theorem draws_bind {α β : Type} {o : Option α} {f : α → Halts β} {b : β} :
    (draws o >>= f) = .ok b ↔ ∃ a, o = some a ∧ f a = .ok b := by
  cases o <;> simp [draws, Bind.bind, Except.bind]
theorem halts_bind {α β : Type} {m : Halts α} {f : α → Halts β} {b : β} : (m >>= f) = .ok b ↔ ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m <;> simp [Bind.bind, Except.bind]
theorem halts_map {α β : Type} {m : Halts α} {f : α → β} {b : β} : (f <$> m) = .ok b ↔ ∃ a, m = .ok a ∧ f a = b := by
  cases m <;> simp [Functor.map, Except.map]
theorem halts_pure {β : Type} {a b : β} : (pure a : Halts β) = .ok b ↔ a = b := by
  simp [pure, Except.pure]
theorem draws_ok {α : Type} {o : Option α} {a : α} : draws o = .ok a ↔ o = some a := by
  cases o <;> simp [draws]

end Refine.SeedEngine.Batch.Proof
