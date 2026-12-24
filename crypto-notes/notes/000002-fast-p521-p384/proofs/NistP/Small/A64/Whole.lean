import NistP.Small.A64.Lanes
import NistP.Small.Judge
import NistP.Small.Over
import NistP.Small.Main
import NistP.Small.Macro
import NistP.Machine.Strict.Order
/-! # Whole calls of machine_aarch64.S -/
namespace NistP.Small.A64
variable [Routines]
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64
variable {env : Env} {p : Program}

/-- The machine with traps in place of the instructions that fail q. -/
def onlyEnv (q : Instr → Bool) (env : Env) : Env := { env with code := fun a => (env.code a).map fun x => (if q x.1 then x.1 else trap, x.2) }

/-- A run of that machine is a run of the true one, of instructions with q. -/
theorem only_run {q} : ∀ {n u s r}, Isa.Core.run (onlyEnv q env) n u s = some r → Isa.Core.run env n u s = some r ∧ ∀ i ∈ instrsOf env r.2, q i
  | 0, _, _, _, h => by cases h; exact ⟨rfl, by simp [instrsOf]⟩
  | n + 1, u, s, r, h => by
    simp only [Isa.Core.run, step, onlyEnv] at h ⊢
    cases c : env.code s.rip with
    | none => simp [c] at h
    | some x =>
      by_cases k : q x.1
      · simp only [c, Option.map_some, k, if_true] at h ⊢
        split at h
        · cases h
        rename_i s1 e h1
        split at h
        · cases h
        rename_i s2 es h2
        cases h
        obtain ⟨a, b⟩ := only_run h2
        refine ⟨by simp only [a], fun i hi => ?_⟩
        have : e.rip = s.rip := by
          split at h1
          · cases h1
          rename_i μ _
          simp only [Micro.step, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h1
          rw [← h1.2.2]; cases μ.acc <;> rfl
        simp only [instrsOf, List.filterMap_cons, this, c, Option.map_some, List.mem_cons] at hi
        exact hi.elim (· ▸ k) (b i)
      · simp only [c, Option.map_some, k] at h
        cases h

theorem only_loaded {q} (hl : Loaded env p) : Loaded (onlyEnv q env) (only q p) := fun i ins h => by
  simp only [only, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, e, rfl⟩ := h
  simp only [onlyEnv, hl i a e, Option.map_some]

theorem only_valid {q c f P} (h : Isa.Valid (onlyEnv q env) (only q p) c f P) : Isa.Valid env p c f P :=
  let ⟨T, h⟩ := h
  ⟨T, fun β x s u l a b => let ⟨n, s', r, k⟩ := h β x s u ⟨l.1, l.2, l.3, l.4⟩ ⟨a.1, a.2, a.3⟩ b; ⟨n, s', (only_run r).1, ⟨k.1.1, k.1.2, k.1.3, k.1.4⟩, k.2⟩⟩

theorem only_over {q c o i f} (h : ValidOver (onlyEnv q env) (only q p) c o i f) : ValidOver env p c o i f :=
  let ⟨T, h⟩ := h
  ⟨T, fun β x s u l l' a => let ⟨n, s', r, b, e⟩ := h β x s u ⟨l.1, l.2, l.3, l.4⟩ ⟨l'.1, l'.2, l'.3, l'.4⟩ ⟨a.1, a.2, a.3⟩; ⟨n, s', (only_run r).1, ⟨b.1, b.2, b.3, b.4⟩, e⟩⟩

theorem only_comm {a b} : onlyEnv a (onlyEnv b env) = onlyEnv b (onlyEnv a env) ∧ only a (only b p) = only b (only a p) := by
  refine ⟨congrArg (fun c => { env with code := c }) (funext fun x => ?_), congrArg (fun c => { p with code := c }) ?_⟩
  · simp only [onlyEnv, Option.map_map]
    exact congrArg (Option.map · _) (funext fun i => by simp only [Function.comp]; cases x : a i.1 <;> cases y : b i.1 <;> simp [x, y])
  · simp only [only, List.map_map]
    exact List.map_congr_left fun i _ => by simp only [Function.comp]; cases x : a i <;> cases y : b i <;> simp [x, y]

theorem only_sub {a b : Instr → Bool} (h : ∀ i, a i → b i) : onlyEnv a (onlyEnv b env) = onlyEnv a env ∧ only a (only b p) = only a p := by
  have e (i : Instr) : (if a (if b i then i else trap) then (if b i then i else trap) else trap) = if a i then i else trap := by
    cases x : a i
    · cases y : b i <;> simp [x]
    · simp [x, h i x]
  refine ⟨congrArg (fun c => { env with code := c }) (funext fun x => ?_), congrArg (fun c => { p with code := c }) ?_⟩
  · simp only [onlyEnv, Option.map_map]
    exact congrArg (Option.map · _) (funext fun i => by simp only [Function.comp, e])
  · simp only [only, List.map_map]
    exact List.map_congr_left fun i _ => e i

theorem only_all : onlyEnv (fun _ => true) env = env ∧ only (fun _ => true) p = p := by simp [onlyEnv, only]

/-- The call returns on a processor that has only the instructions offered in its mode. -/
def Offered (env : Env) (p : Program) (g : Call) (m : Mode) : Prop :=
  let (env', p') := (onlyEnv (offered m.1) env, only (offered m.1) p)
  ∃ c f, (ValidOver env' p' c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] f ∨ Isa.Valid env' p' c f fun _ => True) ∧ g.opens (aapcs m.2) p.data.length c ∧ g.returns (aapcs m.2) p.data.length c

/-- From the call, instructions that are early lead to a barrier with DIT set.  And from the call, instructions that write no other value to DIT lead, with DIT set
and (if wipe) all wiped, to the one that restores it, after which the saved registers are loaded and the call returns. -/
def UnderDit (env : Env) (p : Program) (A : Abi) (g : Call) (wipe : Bool) : Prop :=
  (∃ c f j, Isa.Valid (onlyEnv early env) (only early p) c f (fun _ => True) ∧ g.opens A p.data.length c ∧ (Place.reg ditLoc, Val.c 1) ∈ c.post ∧ c.exit = .code j ∧ barrier p j) ∧
  ∃ c f r, Isa.Valid (onlyEnv steady env) (only steady p) c f (fun _ => True) ∧ g.opens A p.data.length c ∧ (Place.reg ditLoc, Val.c 1) ∈ c.post ∧
    (wipe → g.wipes A p.data.length (deep g.toRun) c) ∧ c.exit = .code r ∧ leaves p r ∧ (Place.reg (xLoc 29), Val.ptr p.data.length (.ofNat 64 (g.stack - 16))) ∈ c.post

/-- The call ends, keeps to its regions, returns, keeps x18, FPCR and DIT, and relates inputs and results by spec.
On secrets it shows an observer addresses only and leaves nothing behind (the registers that need not be kept are zero), and out may lie on in0 and in1. -/
def Keeps (env : Env) (p : Program) (dit : W) (g : Call) (spec : List W → List W → Prop) : Prop :=
  ∃ c f, (if g.secret then ValidOver env p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] f ∧ g.wipes (aapcs dit) p.data.length (deep g.toRun) c ∧ zeroed (scratch (aapcs dit) false) c else Isa.Valid env p c f fun _ => True) ∧
    g.opens (aapcs dit) p.data.length c ∧ g.returns (aapcs dit) p.data.length c ∧ keeps dit c ∧ ∀ x, spec x (f x)

theorem lookup_mem {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l1, l2, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp

/-! ## From a lean precondition to that of the call -/

theorem shape {j : Job} {S hide r} (h : j.finish S hide = some r) : r.1 = { r.1 with entry := j.entry, regions := j.regions, aligns := j.aligns, pre := j.pre, pub := j.pub } := by
  unfold Job.finish at h
  split at h
  · cases h
  dsimp only at h
  split at h <;> cases h
  rfl

/-- The contract with the precondition and the public inputs of the call. -/
def full (g : Call) (A : Abi) (nD : ℕ) (c : Contract) : Contract := { c with pre := g.pre A nD, pub := g.pubs }

theorem lean_pre {g : Call} {A nD ks all n uses} : (∀ e ∈ (lean g A nD ks all n uses).pre, e ∈ g.pre A nD) ∧ ∀ i ∈ (lean g A nD ks all n uses).pub, i ∈ g.pubs := by
  refine ⟨fun e he => ?_, fun i hi => ?_⟩
  · simp only [lean, Call.pre, List.mem_cons, List.mem_append] at he ⊢
    rcases he with ((((h | h) | h) | h | h) | h) | h
    iterate 5 simp only [h, true_or, or_true]
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
      exact .inl (.inl (.inl (.inl (.inr (List.mem_map.2 ⟨k, by simpa using (List.mem_filter.1 hk).2, rfl⟩)))))
    · split at h
      · simp only [List.mem_append] at h
        rcases h with (((h | h) | h) | h) | h <;> simp only [h, true_or, or_true]
      · cases h
  · unfold lean at hi
    unfold Call.pubs
    dsimp only at hi
    split at hi <;> rename_i s
    · cases hi
    obtain ⟨⟨_, v⟩, -, e⟩ := List.mem_filterMap.1 hi
    rw [if_neg s]
    cases v <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e
    exact List.mem_range.2 (e.2 ▸ e.1)

theorem pub_map {a b : List ℕ} (h : ∀ i ∈ a, i ∈ b) (x : List W) : a.map (fun i => (b.map (x.getD · 0)).getD (b.idxOf i) 0) = a.map (x.getD · 0) :=
  List.map_congr_left fun i hi => by simp [List.idxOf_lt_length_iff.2 (h i hi)]

section
variable {g : Call} {A : Abi} {nD : ℕ} {c : Contract} {f : List W → List W} (a : ∀ e ∈ c.pre, e ∈ g.pre A nD) (b : ∀ i ∈ c.pub, i ∈ g.pubs)
include a b

theorem valid_full (h : Isa.Valid env p c f fun _ => True) : Isa.Valid env p (full g A nD c) f fun _ => True :=
  let ⟨T, h⟩ := h
  ⟨fun β l => T β (c.pub.map fun i => l.getD (g.pubs.idxOf i) 0), fun β x s u l q _ => by
    obtain ⟨n, s', r, k, z⟩ := h β x s u ⟨l.1, l.2, l.3, l.4⟩ ⟨q.1, q.2, fun e he => q.3 e (a e he)⟩ trivial
    simp only [full, pub_map b]
    exact ⟨n, s', r, ⟨k.1, k.2, k.3, k.4⟩, z⟩⟩

theorem over_full {o i} (h : ValidOver env p c o i f) : ValidOver env p (full g A nD c) o i f :=
  let ⟨T, h⟩ := h
  ⟨fun β l => T β (c.pub.map fun i => l.getD (g.pubs.idxOf i) 0), fun β x s u l l' q => by
    obtain ⟨n, s', r, k, z⟩ := h β x s u ⟨l.1, l.2, l.3, l.4⟩ ⟨l'.1, l'.2, l'.3, l'.4⟩ ⟨q.1, q.2, fun e he => q.3 e (a e he)⟩
    simp only [full, pub_map b]
    exact ⟨n, s', r, ⟨k.1, k.2, k.3, k.4⟩, z⟩⟩
end

theorem opens_full {g : Call} {A nD ks all n uses} {c : Contract} (h : c = { c with entry := g.entry, regions := g.regions A nD, aligns := g.aligns A nD, pre := (lean g A nD ks all n uses).pre, pub := (lean g A nD ks all n uses).pub }) :
    (∀ e ∈ c.pre, e ∈ g.pre A nD) ∧ (∀ i ∈ c.pub, i ∈ g.pubs) ∧ g.opens A nD (full g A nD c) := by
  rw [h]; exact ⟨(lean_pre (n := n) (uses := uses)).1, (lean_pre (n := n) (uses := uses)).2, by simp [Call.opens, full]⟩

theorem check_shape {j : Job} {c f} (h : check p j = some (c, f)) : c = { c with entry := j.entry, regions := j.regions, aligns := j.aligns, pre := j.pre, pub := j.pub } := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, rfl, -⟩ := check_parts (check_small h).1
  rfl

theorem reaches_sound (hl : Loaded env p) {g : Call} {A ks all uses j q} {F : Calls} (h : reaches p (lean g A p.data.length ks all 0 uses) j q) (hu : ∀ u ∈ uses, u.Valid env p F)
    (hq : ∀ r, q r → ∀ x, r.2.Pre F x) : ∃ c f, Isa.Valid env p (full g A p.data.length c) (Fn.eval F f) (fun _ => True) ∧ g.opens A p.data.length (full g A p.data.length c) ∧ c.exit = .code j ∧ q (c, f) := by
  unfold reaches at h
  obtain ⟨n, h⟩ := foundOk_elim h
  obtain ⟨⟨c, f⟩, e, k⟩ := Option.any_eq_true .. |>.1 h
  obtain ⟨x, k⟩ := Bool.and_eq_true_iff.1 k
  obtain ⟨a, b, o⟩ := opens_full (n := 0) (uses := uses) (check_shape e)
  exact ⟨c, f, valid_full a b ((check_sound hl e hu).mono (fun y _ => hq _ k y) fun _ _ => rfl), o, eq_of_beq x, k⟩

variable {C : Curve} {R : C.S} {X : Format C.p} {U : Setup} {d : Done} {dit : W}

def Sound (C : Curve) (R : C.S) (X : Format C.p) (U : Setup) : Prop := ∀ F, Gives F U.table → (∀ i, Means X (ideal C R) (F.fn i) (U.width i) (U.base i)) ∧
  ∀ f (s : Seek) x, s.eightOk U.T.limbs f → (s.lane U.T).Holds X (ideal C R) x ((List.range f.outs.length).map ((f.eval F x).getD · 0))

/-- The units of d are right. -/
def Planned (env : Env) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (d : Done) : Prop := ∃ F : Calls, (∀ i x, F.pre i x) ∧ d.Good X (ideal C R) F env p

theorem test_sound (s : Sound C R X U) (z : ∀ c < 9, X.rep c (.replicate U.F.limbs 0) 0) (F : Calls) (G : Gives F U.table) (j t f r) (ht : Inlines F t) (e : U.test j t f = some r) : Judged X (ideal C R) F f r := by
  have zeros {L M : Lane} {x y} (hM : M ∈ U.zeros L) (a : L.Holds X (ideal C R) x y) : M.Holds X (ideal C R) x y := by
    unfold Setup.zeros at hM
    split at hM
    case isFalse => exact List.mem_singleton.1 hM ▸ a
    rename_i k
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at k
    rcases List.mem_cons.1 hM with rfl | hM
    · exact a
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hM
    refine Lane.zeroed_at k.1 n (fun c pos q => ?_) a
    have := (List.mem_filter.1 hn).2
    simp only [q, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rw [List.map_const', this.2]; exact z c this.1
  have able {L : Lane} {i x y} (k : U.able L i) (a : L.Holds X (ideal C R) x y) : (L.zeroed i).Holds X (ideal C R) x y := by
    simp only [Setup.able, Bool.and_eq_true, beq_iff_eq] at k
    refine Lane.zeroed_at k.1 i (fun c pos q => ?_) a
    simp only [q, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at k
    rw [List.map_const', k.2.2]; exact z c (by omega)
  have both {L M : Lane} {x y} (hM : M ∈ U.both L) (a : L.Holds X (ideal C R) x y) : M.Holds X (ideal C R) x y := by
    unfold Setup.both at hM
    split at hM; swap; · cases hM
    obtain ⟨i, hi, hM⟩ := List.mem_flatMap.1 hM
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hM
    exact able (List.mem_filter.1 hj).2 (able (List.mem_filter.1 hi).2 a)
  have more (i) : Means X (ideal C R) (F.fn i) (U.width i) (U.more i) := fun x M hM =>
    let ⟨L, hL, hM⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hM); zeros hM ((s F G).1 i x L hL)
  unfold Setup.test at e
  split at e
  · split at e <;> cases e
    refine ⟨fun x L hL => ?_, fun _ => rfl⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hL
    exact (s F G).2 f a x (List.all_eq_true.1 ‹_› a ha)
  · obtain ⟨r', e', rfl⟩ := Option.map_eq_some_iff.1 e
    have k := Judge.test_core _ (fun _ q => Judge.noConfusion q) more t f r' ht e'
    exact ⟨fun x M hM => let ⟨L, hL, hM⟩ := List.mem_flatMap.1 hM; (List.mem_append.1 hM).elim (zeros · (k.1 x L hL)) (both · (k.1 x L hL)), k.2⟩
  rename_i no _
  exact Judge.test_core j (fun l q => absurd q (no l)) more t f r ht e

theorem planned (hl : Loaded env p) {rs l} (h : U.plan p rs l = some d) (ok : d.ok) (s : Sound C R X U) (z : ∀ c < 9, X.rep c (.replicate U.F.limbs 0) 0)
    (hr : ∀ r ∈ rs, r.Ok X (ideal C R) env p) : Planned env p C R X d :=
  plan_sound hl h ok hr (test_sound s z)

theorem good_all {q} {F : Calls} (G : d.Good X (ideal C R) F (onlyEnv q env) (only q p)) : d.Good X (ideal C R) F env p :=
  ⟨fun u hu => only_valid (G.uses u hu), G.same, G.lanes, G.opened⟩

theorem good_sub {a b : Instr → Bool} (h : ∀ i, a i → b i) {F : Calls} (G : d.Good X (ideal C R) F (onlyEnv a env) (only a p)) : d.Good X (ideal C R) F (onlyEnv b env) (only b p) :=
  good_all (q := a) (by rwa [(only_sub (p := p) h).1, (only_sub (env := env) h).2])

theorem offered_zero {m i} (h : offered 0 i) : offered m i ∧ steady i := by
  simp only [offered, steady, Nat.zero_testBit, Bool.false_or, Bool.and_eq_true] at h ⊢
  simp only [h, Bool.and_self, Bool.or_true, Bool.true_or, and_self]

theorem ditOk_sound (hl : Loaded env p) {F : Calls} (hp : ∀ i x, F.pre i x) (G : d.Good X (ideal C R) F (onlyEnv steady env) (only steady p)) {g ks e m wipe} (back : leaves p e)
    (h : ditOk p (only early p) (only steady p) d g ks e m wipe) : UnderDit env p (aapcs m.2) g wipe := by
  unfold ditOk at h
  obtain ⟨h, k⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨j, h⟩ := foundOk_elim h
  obtain ⟨bar, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨a, _, a1, a2, a3, ha⟩ := reaches_sound (F := F) (only_loaded hl) h nofun fun _ q => calls_pre hp (Bool.and_eq_true_iff.1 q).1
  obtain ⟨b, _, b1, b2, b3, hb⟩ := reaches_sound (only_loaded hl) k (fun u hu => G.uses u (List.mem_reverse.1 hu)) fun _ q => by
    simp only [Bool.and_eq_true] at q; exact calls_pre hp q.1.1.1
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at ha hb
  exact ⟨⟨_, _, _, a1, a2, lookup_mem ha.2, a3, bar⟩, _, _, _, b1, b2, lookup_mem hb.1.1.2, fun w => hb.1.2.resolve_left fun z => Bool.false_ne_true (z.symm.trans w), b3, back, lookup_mem hb.2⟩

/-- One more unit, which means nothing. -/
theorem extend_good (hl : Loaded env p) {F : Calls} (hp : ∀ i x, F.pre i x) (G : d.Good X (ideal C R) F env p) {j : Job} {r} (e : check p { j with uses := d.uses.reverse } = some r) (a : d.calls r.2)
    (b : callsBelow d.fns.size r.2.body) (c : (d.lanes.get d.fns.size).isNone) (u : d.uses.all (·.f != d.fns.size)) :
    ∃ F' : Calls, (∀ i x, F'.pre i x) ∧ (extend d r).Good X (ideal C R) F' env p ∧ (∀ x, F'.fn d.fns.size x = r.2.eval F' x) ∧ ∀ l, Inlines F' (inner d l) := by
  let F' : Calls := ⟨fun i => if i = d.fns.size then r.2.eval F else F.fn i, F.pre⟩
  have same (x) : F'.fn d.fns.size x = r.2.eval F' x := by
    rw [← (eval_congr (F := F) (G := F') b (fun g hg => ⟨(if_neg hg.ne).symm, rfl⟩) x).1]; exact congrFun (if_pos rfl) x
  have old (v) (hv : v ∈ d.uses) : v.Valid env p F' := by
    have := G.uses v hv
    rwa [Use.Valid, ← show F'.fn v.f = F.fn v.f from if_neg (by simpa using List.all_eq_true.1 u v hv)] at this
  refine ⟨F', hp, ⟨fun v hv => ?_, Inlines.nil _, fun i k l h => ?_, fun i hi => by simpa [extend] using (G.opened i hi).le.trans_lt (Nat.lt_succ_self _)⟩, same, fun l => ?_⟩; rotate_right
  · refine List.foldlRecOn l _ (Inlines.nil _) fun t ht i _ => ?_
    cases q : (d.same.get i).filter _ with
    | none => exact ht
    | some g =>
      obtain ⟨q, w⟩ := Option.filter_eq_some_iff.1 q
      simp only [Bool.and_eq_true, decide_eq_true_eq] at w
      intro k h z x
      rw [Option.elim_some, Trie.get_set] at z
      split at z; swap; · exact ht k h z x
      rename_i e; cases z; subst e
      rw [← (eval_congr (F := F) (G := F') w.2 (fun g hg => ⟨(if_neg hg.ne).symm, rfl⟩) x).1, ← G.same _ _ q]; exact congrFun (if_neg w.1.ne) x
  · rcases List.mem_cons.1 hv with rfl | hv
    · exact check_use hl e (fun v hv => old v (List.mem_reverse.1 hv)) same fun x _ => calls_pre (F := F') hp a x
    · exact old v hv
  · have h : d.lanes.get i = some (k, l) := h
    rw [show F'.fn i = F.fn i from if_neg fun z => by simp [← z, h] at c]; exact G.lanes i k l h

/-- The call in the mode m, with the function f. -/
def Runs (env : Env) (p : Program) (k : Kind) (g : Call) (m : Mode) (f : List W → List W) : Prop :=
  (∃ c, (if k.over then ValidOver env p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] f else Isa.Valid env p c f fun _ => True) ∧
    g.opens (aapcs m.2) p.data.length c ∧ g.returns (aapcs m.2) p.data.length c ∧ keeps m.2 c ∧ (k.wipes → g.wipes (aapcs m.2) p.data.length (deep g.toRun) c ∧ zeroed (scratch (aapcs m.2) false) c) ∧ (k.unwritten → confined p.data.length c k.also) ∧
    (k.bare → g.spares p.data.length c ∧ zeroed (scratch (aapcs m.2) false) c)) ∧
  (k.dit → m.1.testBit 3 → UnderDit env p (aapcs m.2) g k.wipes) ∧ Offered env p g m

theorem modeRuns_sound {q} (hl : Loaded env q) (e : q.data = p.data) {F : Calls} (hp : ∀ i x, F.pre i x) (G : d.Good X (ideal C R) F env q) {k x g} (h : modeRuns q p d k x g dit) :
    ∃ c, (if k.over then ValidOver env q c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] (x.fn.eval F) else Isa.Valid env q c (x.fn.eval F) fun _ => True) ∧
      g.opens (aapcs dit) p.data.length c ∧ g.returns (aapcs dit) p.data.length c ∧ keeps dit c ∧ (k.wipes → g.wipes (aapcs dit) p.data.length (deep g.toRun) c ∧ zeroed (scratch (aapcs dit) false) c) ∧
      (k.unwritten → confined p.data.length c k.also) ∧ (k.bare → g.spares p.data.length c ∧ zeroed (scratch (aapcs dit) false) c) := by
  unfold modeRuns at h
  obtain ⟨n, h⟩ := foundOk_elim h
  obtain ⟨⟨c, f⟩, w, h⟩ := Option.any_eq_true .. |>.1 h
  simp only [Kind.holds, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨calls, ret⟩, ⟨⟨a, b⟩, e⟩, y⟩, b'⟩, fx⟩ := h
  refine ⟨full g (aapcs dit) p.data.length c, ?_⟩
  have b (z : k.wipes = true) := And.intro (b.resolve_left (by simp [z])) (b'.resolve_left (by simp [z]))
  have e (z : k.unwritten = true) := e.resolve_left (by simp [z])
  have y (z : k.bare = true) := y.resolve_left (by simp [z])
  have hu (u) (hu : u ∈ d.uses.reverse) := G.uses u (List.mem_reverse.1 hu)
  rw [← fx]
  split at w <;> rename_i s
  · have v := check2_sound hl w hu (calls_pre hp calls)
    simp only [check2, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at w
    obtain ⟨_, -, _, -, _, -, _, -, _, ef, -, rfl⟩ := w
    obtain ⟨p1, p2, o⟩ := opens_full (shape ef)
    exact ⟨by rw [if_pos s]; exact over_full p1 p2 v, o, ret, a, b, e, y⟩
  · obtain ⟨p1, p2, o⟩ := opens_full (n := 0) (uses := d.uses.reverse) (check_shape w)
    exact ⟨by rw [if_neg s]; exact valid_full p1 p2 ((check_sound hl w hu).mono (fun y _ => calls_pre hp calls y) fun _ _ => rfl), o, ret, a, b, e, y⟩

theorem modePasses_sound (hl : Loaded env p) {F : Calls} (hp : ∀ i x, F.pre i x) (G : d.Good X (ideal C R) F (onlyEnv (offered 0) env) (only (offered 0) p)) {k x r m} (back : k.dit → leaves p x.back)
    (h : modePasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d k x r m) : Runs env p k (call p U.F r) m (x.fn.eval F) := by
  unfold modePasses at h
  obtain ⟨h, t⟩ := Bool.and_eq_true_iff.1 h
  replace h : modeRuns (only (offered m.1) p) p d k x (call p U.F r) m.2 := by
    have z (n : ℕ) (a : m.1.testBit 3 = n.testBit 3) (b : m.1.testBit 4 = n.testBit 4) : offered m.1 = offered n := funext fun i => by simp only [offered, a, b]
    cases a : m.1.testBit 3 <;> cases b : m.1.testBit 4 <;> simp only [a, b, if_true, Bool.false_eq_true, if_false] at h
    · rwa [z 0 a b]
    · rwa [z 16 a b]
    · rwa [z 8 a b]
    · rwa [show offered m.1 = fun _ => true from funext fun i => by simp [offered, a, b], (only_all (env := env)).2]
  obtain ⟨c, v, o, ret, rest⟩ := modeRuns_sound (only_loaded hl) rfl hp (good_sub (fun _ h => (offered_zero h).1) G) h
  refine ⟨⟨c, ?_, o, ret, rest⟩, fun u v => ditOk_sound hl hp (good_sub (fun _ h => (offered_zero (m := 0) h).2) G) (back u) ((Bool.or_eq_true_iff.1 t).resolve_left (by simp [u, v])), c, x.fn.eval F, ?_, o, ret⟩ <;> split at v <;> rename_i s
  · rw [if_pos s]; exact only_over v
  · rw [if_neg s]; exact only_valid v
  exacts [.inl v, .inr v]

/-- The calls of h mean what d says. -/
def Meant (C : Curve) (R : C.S) (X : Format C.p) (d : Done) (h : Fn) (F : Calls) : Prop := ∀ i args k, .app i args k ∈ h.body → Means X (ideal C R) (F.fn i) k (d.means i)

theorem runPasses_sound (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) {k run D ms h} (e : runPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d k run D ms h) :
    ∃ F, Meant C R X d h F ∧ ∀ m ∈ ms, Runs env p k (call p U.F (run (forMode D m.1))) m (h.eval F) := by
  obtain ⟨F, hp, G⟩ := P
  replace G : (k.units d).Good X (ideal C R) F (onlyEnv (offered 0) env) (only (offered 0) p) := by
    unfold Kind.units; split_ifs <;> first | exact G | exact ⟨fun u hu => G.uses u (List.mem_filter.1 hu).1, G.same, G.lanes, G.opened⟩
  unfold Meant
  rw [show d.means = (k.units d).means by unfold Kind.units; split_ifs <;> rfl]
  unfold runPasses at e
  generalize k.units d = d at G e ⊢
  obtain ⟨x, e⟩ := foundOk_elim e
  obtain ⟨r, e, t⟩ := Option.any_eq_true .. |>.1 e
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true (l := ms)] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨back, a⟩, b⟩, c⟩, u⟩, flat⟩, calls⟩, t⟩ := t
  obtain ⟨F', hp', G', same, inn⟩ := extend_good (only_loaded hl) hp G e a b c u
  obtain ⟨l, flat⟩ := foundOk_elim flat
  refine ⟨F', fun i args n hs => ?_, fun m hm => ?_⟩
  · have := List.all_eq_true.1 calls _ hs
    unfold Done.means
    cases e : d.lanes.get i with
    | none => exact fun _ _ h => nomatch h
    | some r => simp only [e, Option.all_some, Bool.and_eq_true, beq_iff_eq] at this; exact this.1 ▸ G'.lanes i r.1 r.2 e
  · rw [funext (flatten_sound (F := F') (fun i g z => by rw [Trie.get_set] at z; split at z; exacts [by simp_all, inn l i g z]) (beq_iff_eq.1 flat))]
    exact modePasses_sound hl hp' G' (fun z => by simpa [z] using back) (t m hm)

/-- The dump in the mode m, with any words CPU and PACE. -/
def inMode (D : Dump) (m cpu pace : ℕ) : Dump := { D with constants := ((D.constants.set 129 m).set 109 cpu).set 119 pace }

theorem constant_in (D : Dump) (m a b i : ℕ) : (inMode D m a b).constant i = D.constant i := by
  unfold Dump.constant inMode slot
  congr 1
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  · rfl

theorem run_with (D : Dump) (k : List ℕ) (i : ℕ) : Dump.run { D with constants := k } i = { D.run i with consts := k.zipIdx.map (·.swap) } := by
  have c : Dump.cells { D with constants := k } = D.cells := by funext x; cases x <;> rfl
  have l (l n) : Dump.places { D with constants := k } n l = D.places n l := by induction l generalizing n <;> simp only [Dump.places, *]
  have m (i a b j x y z s) : Dump.make { D with constants := k } i a b j x y z s = { D.make i a b j x y z s with consts := k.zipIdx.map (·.swap) } := by
    simp only [Dump.make, c, l]; rfl
  have b (j) : Dump.batch { D with constants := k } j = { D.batch j with consts := k.zipIdx.map (·.swap) } := by
    unfold Dump.batch; simp only [c, m]; split <;> rfl
  have t (j n) : Dump.lift { D with constants := k } j n = { D.lift j n with consts := k.zipIdx.map (·.swap) } := by simp only [Dump.lift, m]; rfl
  simp only [Dump.run, Dump.plain, Dump.idle, c, m, b, t, show Dump.has { D with constants := k } = D.has from rfl, show Dump.tabled { D with constants := k } = D.tabled from rfl, show Dump.sums { D with constants := k } = D.sums from rfl]
  split <;> first | rfl | (split_ifs <;> rfl)

theorem consts_in (D : Dump) (m a b : ℕ) (x) : (inMode D m a b).consts x = D.consts x := by simp only [Dump.consts, constant_in]; rfl
theorem judged_in (D : Dump) (m a b i : ℕ) (le means f x) : (inMode D m a b).judged i le means f x = D.judged i le means f x := by
  unfold Dump.judged Dump.spurns Dump.accepts; simp only [consts_in, constant_in]; simp only [inMode, run_with]
theorem ok_in {D : Dump} {R} (h : D.Ok C R) (m a b : ℕ) : (inMode D m a b).Ok C R := by
  unfold Dump.Ok Dump.Fine at *; simp only [consts_in]; simp only [inMode, run_with]; exact h

theorem filter_set {q : ℕ → Bool} {v} : ∀ (l : List ℕ) (n k : ℕ), q (n + k) = false →
    (((l.set k v).zipIdx n).map (·.swap)).filter (q ·.1) = ((l.zipIdx n).map (·.swap)).filter (q ·.1)
  | [], _, _, _ => rfl
  | _ :: _, _, 0, h => by simp at h; simp [h]
  | _ :: l, n, k + 1, h => by
    have := filter_set (v := v) l (n + 1) k (by rwa [Nat.add_right_comm])
    simp only [List.set_cons_succ, List.zipIdx_cons, List.map_cons, List.filter_cons, this]

/-- The call does not ask for CPU and PACE. -/
theorem call_in {F D m a b} (r : Run) : call p F { r with consts := (inMode D m a b).constants.zipIdx.map (·.swap) } = call p F { r with consts := (forMode D m).constants.zipIdx.map (·.swap) } := by
  have e : ((inMode D m a b).constants.zipIdx.map (·.swap)).filter (!(unasked r).contains ·.1) = ((forMode D m).constants.zipIdx.map (·.swap)).filter (!(unasked r).contains ·.1) :=
    (filter_set (q := (!(unasked r).contains ·)) _ 0 119 (by simp [unasked])).trans (filter_set (q := (!(unasked r).contains ·)) _ 0 109 (by simp [unasked]))
  simp only [call, show ∀ l, unasked { r with consts := l } = unasked r from fun _ => rfl, e]

theorem call_run {F D m a b i} : call p F ((inMode D m a b).run i) = call p F ((forMode D m).run i) := by
  rw [show (inMode D m a b).run i = _ from run_with D _ i, show (forMode D m).run i = _ from run_with D _ i]; exact call_in (D.run i)

theorem programPasses_sound {R : ℕ} {X : Format C.p} (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) {D ms i} (h : programPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms i) (le : U.le = X.le) (ok : D.Ok C R) :
    ∀ m ∈ ms, ∀ cpu pace, let E := inMode D m.1 cpu pace; let g := call p U.F (E.run i)
      Keeps env p m.2 g (Promise C E X i) ∧ (g.secret → m.1.testBit 3 → UnderDit env p (aapcs m.2) g true) ∧ (i < 100 → ∃ f, Runs env p (kind D i) g m f ∧ ∀ x, Computes C E R X i x (f x)) := fun m hm cpu pace => by
  intro E g
  unfold programPasses at h
  obtain ⟨h, e⟩ := foundOk_elim h
  obtain ⟨e, j⟩ := Bool.and_eq_true_iff.1 e
  obtain ⟨F, M, r⟩ := runPasses_sound hl P e
  have r : Runs env p (kind D i) g m (h.eval F) := by simp only [g, E, call_run]; exact r m hm
  have s : g.secret = (D.run i).secret := by simp only [g, E, call, inMode, run_with]
  have j : E.judged i X.le d.means h true := (judged_in ..).trans (le ▸ j)
  refine and_assoc.1 ⟨?_, fun lt => ⟨_, r, judged_computes lt j M⟩⟩
  obtain ⟨⟨c, v, o, t, k, w, -⟩, dit, -⟩ := r
  unfold kind at v w dit
  cases z : (D.run i).secret <;> simp only [z, secret, public', if_true, if_false, Bool.false_eq_true, forall_const] at v w dit
  · exact ⟨⟨c, _, by rw [if_neg (by simp [s, z])]; exact v, o, t, k, judged_sound (ok_in ok ..) j M⟩, by simp [s, z]⟩
  · exact ⟨⟨c, _, by rw [if_pos (s.trans z)]; exact ⟨v, w⟩, o, t, k, judged_sound (ok_in ok ..) j M⟩, fun _ => dit⟩

end NistP.Small.A64
