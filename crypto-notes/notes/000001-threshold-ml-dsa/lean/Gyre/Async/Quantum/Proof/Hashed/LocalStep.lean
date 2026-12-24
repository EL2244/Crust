import Gyre.Async.Quantum.Proof.Hashed.LocalKeep
open Gyre.Async.Game Gyre.Async.Luck Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Loc
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling.Luck Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {c : Ctx Fq (V L) ℕ} {h : In (V L) → Ans L}
  {U : In (V L) → Prop} {x : Proc ℕ (V L)} {way : Way (V L)} {au : ℕ → Signed ℕ (V L) → Bool} {r : Res ℕ (V L)}
  {b : Async.Local ℕ (V L)}
variable (k : Inv p c h U x)
include k
theorem Inv.add {fs} (h1 : ∀ y ∈ fs, Need p c h U x y) (h2 : ∀ y ∈ fs ++ x.mem, Luck.Mul.Needs (InM h U) { x with mem := fs ++ x.mem } y)
    (h3 : ∀ s j sh, .joined s j sh ∈ fs → ¬ J x s) : Inv p c h U { x with mem := fs ++ x.mem } :=
  ⟨k.logs, fun y hy => ((List.mem_append.1 hy).elim (h1 y) (k.need y)).move Alike.refl (fun _ _ => rfl) (fun _ => id) rfl
    (List.subset_append_right ..) (fun s j => by
      unfold Proc.joinedAt
      rw [List.findSome?_append, List.findSome?_eq_none_iff.2 fun y hy => ?_, Option.none_or]
      split
      · exact if_neg (by rintro rfl; exact h3 _ _ _ hy j)
      · rfl) fun _ _ _ _ => rfl, h2⟩
theorem Inv.calm {fs} (h1 : ∀ y ∈ fs, Need p c h U x y ∧ Basic.factKind y ∉ [16, 17, 23, 24])
    (h3 : ∀ s j sh, .joined s j sh ∈ fs → ¬ J x s) :
    Inv p c h U { x with mem := fs ++ x.mem } := k.add (fun y hy => (h1 y hy).1) (Mul.needs_append (c := c)
      (b := .join ⟨⟨0, .sign, ⟨[], 0, 0⟩, 0, 0, []⟩, []⟩) k.mul
      (fun y hy => Mul.why_of_kind fun e => (h1 y hy).2 (by simp at e ⊢; omega)) (fun _ _ _ _ _ _ e => nomatch e)
      fun _ _ _ _ _ _ _ e => absurd (by simp [Basic.factKind]) (h1 _ e).2) h3
theorem Inv.quiet {fs} (h1 : ∀ y ∈ fs, Need p c h U x y ∧ Basic.factKind y ∉ [2, 16, 17, 23, 24]) :
    Inv p c h U { x with mem := fs ++ x.mem } := k.calm (fun y hy => ⟨(h1 y hy).1, fun e => (h1 y hy).2 (List.mem_cons_of_mem _ e)⟩)
  fun _ _ _ e => absurd List.mem_cons_self (h1 _ e).2
theorem send_inv {s st salts} (e : mulSend (digs p h h) c x s st salts = some r) : Inv p c h U { x with mem := r.facts ++ x.mem } := by
  simp only [mulSend, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨y, -, pub, -, hv, rfl⟩ := e
  refine k.add (List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, ?_⟩⟩)
    (Mul.needs_append (c := c) (b := .arith (.mulSend s st salts)) k.mul (List.forall_mem_cons.2 ⟨fun _ =>
      ⟨rfl, by simpa using (Bool.and_eq_true_iff.1 hv).2, _, _, List.mem_cons_of_mem _ List.mem_cons_self⟩,
      List.forall_mem_cons.2 ⟨trivial, ?_⟩⟩) (fun _ _ _ _ _ _ e => nomatch e) fun _ _ _ _ _ _ _ hy => ?_) fun _ _ _ hy => ?_
  rotate_right
  · simp only [List.mem_cons, reduceCtorEq, false_or] at hy
    split at hy
    · split at hy <;> simp at hy
    · rcases List.mem_append.1 hy with hy | hy <;> rcases Opening.mem_toAll hy with e | ⟨_, e⟩ <;> cases e
  · split
    · split <;> simp [Need]
    · exact List.forall_mem_append.2 ⟨toAll_need fun _ => ⟨rfl, nofun⟩, toAll_need fun _ => ⟨rfl, nofun⟩⟩
  · split
    · split <;> simp [Mul.Why]
    · exact List.forall_mem_append.2 ⟨Mul.why_toAll, Mul.why_toAll⟩
  · simp only [List.mem_cons, reduceCtorEq, false_or] at hy
    split at hy
    · split at hy <;> simp at hy
    · rcases List.mem_append.1 hy with hy | hy <;> rcases Opening.mem_toAll hy with e | ⟨_, e⟩ <;> cases e
theorem king_inv {s st js m} (hU : ∀ y ∈ actPts p h c x way (.arith (.mulKing s st js m)), U y)
    (e : mulKing (digs p h h) c x s st js m = some r) : Inv p c h U { x with mem := r.facts ++ x.mem } := by
  simp only [mulKing, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
    decide_eq_true_eq] at e
  obtain ⟨y, hy, pub, hm, zs, hz, hv, rfl⟩ := e
  have each : ∀ z ∈ zs, Need p c h U x (.took s st z.1 y.1 pub.deals z.2.1 z.2.2) ∧ InM h U s pub.deals st z.1 z.2.1 := fun z hk => by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hk
    obtain ⟨j, hj, e0⟩ := (Basic.mapM_some hz).2 n z hn
    obtain ⟨w, e, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨pay, hf, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    swap
    · cases e
    obtain ⟨pf, hs, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ht, rfl⟩ := Basic.ite_some e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    refine ⟨⟨_, hU _ (vec_pts ?_), ht.1.2⟩, Mul.held_met k.mul (by decide) hm (Basic.filter_some hs)⟩
    simp only [vecs, hy, Option.map_some, Option.getD_some, List.take_of_length_le hv.2.le]
    exact List.mem_filterMap.2 ⟨j, List.mem_of_getElem? hj, by rw [hf]; rfl⟩
  refine k.add (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨trivial, List.forall_mem_map.2 fun z hz => (each z hz).1⟩,
    toAll_need fun _ => ⟨rfl, nofun⟩⟩) (Mul.needs_append (c := c) (b := .arith (.mulKing s st js m)) k.mul
    (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨trivial, List.forall_mem_map.2 fun _ _ => trivial⟩, Mul.why_toAll⟩)
    (fun _ _ _ _ _ _ e => nomatch e) fun _ _ _ _ _ _ _ hy => ?_) fun _ _ _ hy => ?_
  swap
  · rcases List.mem_append.1 hy with hy | hy
    · simp at hy
    · rcases Opening.mem_toAll hy with e | ⟨_, e⟩ <;> cases e
  rcases List.mem_append.1 hy with hy | hy
  · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_map, Fact.took.injEq] at hy
    obtain ⟨z, hz, rfl, rfl, rfl, -, rfl, rfl, -⟩ := hy
    exact (each z hz).2
  · rcases Opening.mem_toAll hy with e | ⟨_, e⟩ <;> cases e
theorem act_inv (hp : p.Ok) (hU : ∀ y ∈ actPts p h c x way b, U y) (e : act (digs p h h) c .none au x way b = some r) :
    Inv p c h U { x with mem := r.facts ++ x.mem } := by
  have same (hn : ¬ Changed b) (e : c.act .none au x b = some r) (h1 : ∀ y ∈ r.facts, Need p c h U x y)
      (h2 : ∀ s st j k ds pf xs, .took s st j k ds pf xs ∉ r.facts) (h3 : 2 ∉ Basic.actKinds b) : Inv p c h U { x with mem := r.facts ++ x.mem } :=
    k.add h1 (Mul.needs_append k.mul (Mul.act_why e) (fun s st run j pub pf hb n hm hf y hy => hU y (chain_pts (by
      obtain rfl := (k.mul _ (Opening.startedOn_mem (Basic.filter_some hm)) n).1
      simpa only [hb, chainPts, hm, hf, Option.bind_some, Option.map_some, Option.getD_some] using hy)))
      fun _ _ _ _ _ _ _ hy => (h2 _ _ _ _ _ _ _ hy).elim) fun _ _ _ hy => (h3 (Basic.act_kinds e _ hy)).elim
  have kinds (hn : ¬ Changed b) (e : c.act .none au x b = some r) (l : List ℕ) (hl : Basic.actKinds b = l)
      (h1 : ∀ n ∈ l, n ∉ [0, 2, 6, 7, 8, 15, 17, 24, 101, 208]) : Inv p c h U { x with mem := r.facts ++ x.mem } :=
    same hn e (fun y hy => need_of_kind (h1 _ (hl ▸ Basic.act_kinds e y hy)))
      (fun _ _ _ _ _ _ _ hy => h1 _ (hl ▸ Basic.act_kinds e _ hy) (by simp [Basic.factKind])) fun n => h1 _ (hl ▸ n) (by simp)
  cases b with
  | deal a => exact k.quiet (deal_need k hU rfl e)
  | arith a =>
    by_cases hn : Changed (.arith a : Async.Local ℕ (V L))
    swap
    · have e' : c.actCalc .none au x a = some r := by cases a <;> first | exact e | exact (hn trivial).elim
      exact same hn e' (calc_need k hU rfl hn e') (fun _ _ _ _ _ _ _ hy => no_took e' hn hy)
        (by simp [Basic.actKinds, Basic.calcKinds])
    cases a <;> try exact hn.elim
    case mulSend => exact send_inv k e
    case mulKing => exact king_inv k hU e
  | out a => cases a <;> exact kinds id e _ rfl (by simp [Basic.actKinds, Basic.outKinds])
  | attempts a => exact kinds id e _ rfl (by simp [Basic.actKinds, Basic.outKinds])
  | echo => exact kinds id e _ rfl (by simp [Basic.actKinds, Basic.outKinds])
  | send => exact kinds id e _ rfl (by simp [Basic.actKinds, Basic.outKinds])
  | hold s n =>
    obtain ⟨y, z, hy, hz, -, -, -, rfl⟩ := Basic.actHold_some e
    refine k.quiet (List.forall_mem_singleton.2 ⟨fun s' n' e' => ?_, by simp [Basic.factKind]⟩)
    have : z.dec = some (s, n) := by simpa using List.find?_some hz
    cases this.symm.trans e'
    exact (k.live hy).1
  | join s =>
    obtain ⟨j, sh, hj, -, h1, h2, h3, h5, rfl⟩ := Basic.actJoin_some e
    simp only [Basic.none_apply, Bool.false_eq_true, if_false, Bool.false_or, decide_eq_true_eq, Proc.approvesTask, Proc.has,
      Bool.and_eq_true, Bool.or_eq_true, current, Log.isOpen] at hj h1 h2 h3
    have hr : c.committeeOk s.committee = true := k.need _ h3.1.1
    refine k.calm (List.forall_mem_singleton.2 ⟨⟨by simp only [position, Rename.Mv.position, hj, Option.getD_some], ?_, hr,
      Coupling.Luck.ranges_of hr (fun n => k.need _ (h3.1.2.resolve_left n)) (Basic.openOk_spec (k.logs _ s h1.1.1)).2.2 (degree_le _).2 hp.2.1⟩,
      by simp [Basic.factKind]⟩) fun _ _ _ e ⟨_, _, w⟩ => by
        cases List.mem_singleton.1 e
        exact Dealing.aboveMark_fresh h5 _ _ w
    have := (Basic.openOk_spec (k.logs _ s h1.1.1)).2.1
    refine List.mem_filter.2 ⟨?_, by simp [h2]⟩
    unfold Sid.life at h2
    split at h2
    · cases h2
    · obtain ⟨_, h4, -⟩ := Option.bind_eq_some_iff.1 h2
      have := (List.getElem?_eq_some_iff.1 h4).1
      simp only [Sid.positions, List.mem_range'_1]
      omega
theorem take_inv {q m} (hU : ∀ y ∈ msgPts h m, U y) : Inv p c h U { x with mem := c.take .none au x q m ++ x.mem } := by
  refine k.quiet fun y hy => ⟨?_, fun e => by have := Basic.take_kinds y hy; simp at e; omega⟩
  cases m with
  | frame fr =>
    rcases Basic.takeFrame_kinds y hy with ⟨H, rfl⟩ | rfl
    · obtain ⟨_, e, -⟩ := (Basic.takeFrame_tests hy).1
      exact (k.live e).1
    · obtain ⟨s, j, a, l, b, pay⟩ := fr
      cases pay <;> first | exact hU | trivial
  | give s j v => rw [(Output.takeGive_mem hy).1]; trivial
  | obj => cases hy
omit k in
def stepPts (p : Game.Setup L) (h : In (V L) → Ans L) (c : Ctx Fq (V L) ℕ) (way : Way (V L)) (σ : State ℕ (V L)) :
    Act ℕ (V L) → List (In (V L))
  | .loc pid b => (σ.running pid).elim [] fun x => actPts p h c x way b
  | .arrive _ n => σ.net[n]?.elim [] fun y => msgPts h y.x.2
  | .inject _ _ m => msgPts h m
  | _ => []
omit k in
theorem step_inv (hp : p.Ok) {σ σ' : State ℕ (V L)} {a} (k : ∀ x ∈ σ.procs, Inv p c h U x)
    (hU : ∀ y ∈ stepPts p h c way σ a, U y) (e : step (digs p h h) c way a σ = some σ') : ∀ x ∈ σ'.procs, Inv p c h U x := by
  intro x' hx'
  by_cases ha : ∃ pid b, a = .loc pid b
  · obtain ⟨pid, b, rfl⟩ := ha
    simp only [step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨x, hx, r, e, rfl⟩ := e
    rcases List.mem_or_eq_of_mem_set hx' with hx' | rfl
    · exact k _ hx'
    · exact act_inv (k x (List.mem_of_getElem? (Basic.running_some.1 hx).1)) hp (by simpa [stepPts, hx] using hU) e
  have e : c.step .none a σ = some σ' := by cases a <;> first | exact e | exact (ha ⟨_, _, rfl⟩).elim
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx'
  cases hn : σ.procs[i]? with
  | none =>
    obtain ⟨-, -, h1, -, h2, -⟩ := Basic.step_new e hn hi
    exact ⟨by simp [h2], by simp [h1], by simp [h1]⟩
  | some x =>
    have hx := k x (List.mem_of_getElem? hn)
    have row {x' : Proc ℕ (V L)} (e1 : x'.party = x.party) (e2 : x'.mem = x.mem) (e3 : ∀ w s, Entry.opn s ∈ x'.logs w →
        openOk .none s = true) (e4 : ∀ y ∈ x'.mem, Luck.Mul.Needs (InM h U) x' y) : Inv p c h U x' :=
      ⟨e3, fun y hy => (hx.need y (e2 ▸ hy)).move Alike.refl (fun _ _ => rfl) (fun _ => id) e1 (e2 ▸ List.Subset.refl _)
        (fun _ _ => by rw [Proc.joinedAt, e2]; rfl) fun _ _ _ _ => rfl, e4⟩
    rcases Basic.step_row e hn hi with rfl | ⟨_, _, rfl⟩ | ⟨hup, fs, rfl, hA⟩ | ⟨w, y, _, _, hv, rfl⟩
    · exact hx
    · exact row rfl rfl hx.logs fun y hy => by have := hx.mul y hy; cases y <;> exact this
    · cases a with
      | approve q t =>
        obtain ⟨-, ht, rfl⟩ := hA
        refine hx.quiet (List.forall_mem_singleton.2 ⟨?_, by simp [Basic.factKind]⟩)
        cases t <;> trivial
      | loc q b => exact (ha ⟨_, _, rfl⟩).elim
      | arrive q n =>
        obtain ⟨-, m, hm, -, rfl⟩ := hA
        exact take_inv hx (by simpa [stepPts, hm] using hU)
      | inject q q' m =>
        obtain ⟨-, -, rfl⟩ := hA
        exact take_inv hx hU
      | _ => exact hA.elim
    · refine row rfl rfl (fun w' s hs => ?_) fun y hy => by have := hx.mul y hy; cases y <;> exact this
      dsimp only at hs
      split_ifs at hs with e0
      · rcases List.mem_append.1 hs with hs | hs
        · exact hx.logs _ s hs
        · obtain rfl := List.mem_singleton.1 hs
          simp only [Basic.none_apply, Bool.false_or, Ctx.valid, Bool.and_eq_true] at hv
          exact hv.2
      · exact hx.logs _ s hs
end Gyre.Async.Hashed.Loc
