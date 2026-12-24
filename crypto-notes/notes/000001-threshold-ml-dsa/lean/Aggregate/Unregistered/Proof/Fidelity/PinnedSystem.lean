import Aggregate.Circuit.Proof.Fidelity.PinnedHosts
import Aggregate.Circuit.Proof.Fidelity.WalkMisc
import Aggregate.Unregistered.Proof.Fidelity.Pins
import Aggregate.Unregistered.Proof.Fidelity.Stack
import Aggregate.Unregistered.Proof.Games.InnerShape
import Aggregate.Unregistered.Statement.Fidelity.Pinned
open Aggregate.Circuit.Unregistered Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Any Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Inner.Any Aggregate.Iop.InnerGame Aggregate.Iop.InnerGame.Any

open Classical Finset

namespace Aggregate.Iop.Fidelity.Pinned.Any

open Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Shown (unit dry unfill)
open Aggregate.Iop.Fidelity.Shown.Any (sorts System Doms Ok)
open Aggregate.Iop.Fidelity.PinsTie.Any
open Aggregate.Iop.Fidelity.Tie (Cert Terms read mats layOf addrOf recorded placement)
open Aggregate.Iop.Compile (Cls)
open Aggregate.Iop.Inner.Any (pinnedClasses cols₁)
open Aggregate.Iop.InnerGame.Any (Head trees firstBoundary boundaryAt machineRounds)
open Aggregate.Iop.Mod.Compiled (pinOf)
open Aggregate.Iop.Fields (K E4)

section Gives
variable {R : Type} [Add R] [Mul R] (O : Ops R) {P G : Type} (salt ts : ℕ → Lc R) (p : Top.Pins) (Z : Top.Any.Parts R P G)

theorem gives_steps (com digest a : List (Lc R)) (b : Lc R) :
    GivesT (Top.Any.steps O salt p Z com digest a b) fun r => Vars O (16 * (p.clearWords / 16)) r.clear := by
  unfold Top.Any.steps
  dsimp only
  refine (gives_start O p _ _).bind fun _ h => ?_
  iterate 8 refine GivesT.skip fun _ => ?_
  exact GivesT.pure h

theorem gives_run (digest com : List (Lc R)) (cnt : Lc R) :
    Gives (Top.Any.run O salt ts p Z digest com cnt) fun r => Vars O (16 * (p.clearWords / 16)) r.1.clear := by
  unfold Top.Any.run
  refine Gives.skip fun _ => Gives.skip fun c => Gives.skip fun t => ?_
  have := gives_steps O ts p Z com digest c cnt t
  generalize Top.Any.steps O ts p Z com digest c cnt t = q at this
  exact Gives.bind (p := q) (Φ := fun r => Vars O (16 * (p.clearWords / 16)) r.1.clear) this
    fun _ h => Gives.skip fun _ => Gives.pure h

theorem gives_verify (digest com : List (Lc R)) (cnt : Lc R) :
    Gives (Top.Any.verify O salt ts p Z digest com cnt) fun o => Vars O (16 * (p.clearWords / 16)) o.rest.1.clear := by
  unfold Top.Any.verify
  exact (gives_run O salt ts p Z digest com cnt).bind fun _ h => Gives.pure h

theorem gives_root9 {γ δ : Type} (ts : List ℕ) (D : Dims)
    (verify : ℕ → (own digest com : List (Lc R)) → Lc R → M R (Left R γ))
    (fold : Lc R → List (Lc R) → List (Claim R) → M R δ) {Φ : Left R γ → Prop}
    (h : ∀ j o a b c, Gives (verify j o a b c) Φ) :
    Gives (Any.outerRows O ts D verify fold) fun r => ∀ l ∈ r.1, Φ l.left := by
  have hl : ∀ j, Gives (Any.innerRows O ts D verify j) fun l => Φ l.left := fun j =>
    Gives.skip fun _ => Gives.skip fun _ => Gives.skip fun _ => Gives.skip fun _ => (h _ _ _ _ _).bind fun _ h _ => h
  refine Gives.skip fun _ => Gives.bind (Φ := fun r => ∀ l ∈ r, Φ l.left) ?_ fun _ h => Gives.skip fun _ =>
      Gives.skip fun _ => Gives.skip fun _ => Gives.skip fun _ => Gives.skip fun _ _ => h
  exact (gives_seq (fun j => Gives.skip fun _ => hl j) _).bind fun _ h => Gives.skip fun _ _ => h

end Gives

theorem first_call (y : Shown.Any.Kind) (h : 17 ≤ y.atCap) (m : sorts.Msg) :
    (y.words 0 m).take 16 = m.2.1.reverse.headD [] := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
  have f : Full (dry y.steps (Ran.started limbs 0 0 (List.replicate y.atCap 0)
      (List.replicate (y.len - y.atCap) 0))) := Full.dry _ (hn ▸ full_started _ _ _ _)
  have key : y.cuts = [] ∨ ∃ c rest, y.cuts = (16 :: c) :: rest := by
    unfold Shown.Any.Kind.cuts
    generalize dry y.steps _ = d at f
    obtain ⟨r, hr, b, hb, e⟩ := f
    have : d.ended = [] ∨ d.ended.getLast? = some r := by
      unfold Transcript.Mach.ended
      split
      · exact .inr hr
      · cases hl : d.log with
        | nil => exact .inl rfl
        | cons a t =>
          cases t with
          | nil => exact .inl rfl
          | cons c t => exact .inr (by simpa [hl] using hr)
    rcases this with h | h
    · exact .inl (by simp [h])
    · obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 h
      obtain ⟨k, hk⟩ := List.getLast?_eq_some_iff.1 hb
      exact .inr ⟨_, _, by rw [hl, hk]; simp [e]; exact ⟨rfl, rfl⟩⟩
  have len : ∀ b ∈ m.2.1.reverse, b.length = 16 := fun b hb => m.2.2.2 b (List.mem_reverse.1 hb)
  unfold Shown.Any.Kind.words
  generalize m.2.1.reverse = u at len
  cases u with
  | nil => rcases key with k | ⟨c, rest, k⟩ <;> simp [k, unfill]
  | cons b u =>
    have := len b List.mem_cons_self
    rcases key with k | ⟨c, rest, k⟩ <;> simp [k, unfill, this, List.take_of_length_le]

noncomputable def bare (x : PinsTie.Any.Row) : Digested := (x.cls.head Top.clearAt 0 []).on [] 0 0

theorem machine_bare (T : Any.Pin.Tabs) (s s' : ℕ) :
    Any.machineRounds (T.rm Fields.β s) = Any.machineRounds (T.rm Fields.β s') := by
  unfold Any.machineRounds Any.Rm.lv1 Any.Rm.cut Any.Rm.hb Any.Rm.l3
  simp only [Any.Pin.Tabs.rm]

theorem first_bare (x : PinsTie.Any.Row) (s clear) (ρ : List FoldGame.Any.Pair) :
    Any.firstBoundary (((kind x).cls.head (kind x).clearAt s clear).on ρ 0 0) = Any.firstBoundary (bare x) := by
  simp only [Any.firstBoundary, bare, kind, Any.Head.on, Ran.Any.Class.head]
  rw [machine_bare]

theorem rounds_bare (x : PinsTie.Any.Row) (s clear) (ρ : List FoldGame.Any.Pair) :
    Any.innerRounds (((kind x).cls.head (kind x).clearAt s clear).on ρ 0 0) = Any.innerRounds (bare x) := by
  simp only [Any.innerRounds, Any.boundaryAt, first_bare]
  simp only [bare, kind, Any.Head.on, Ran.Any.Class.head]

theorem steps_sound : ∀ x ∈ classes, Sound (kind x).len (kind x).steps := by decide +kernel

theorem steps_lead : ∀ x ∈ classes, (lead (kind x).steps).1 = 0 := by decide +kernel

theorem rounds_at : ∀ x ∈ classes, Walk.rounds (kind x).steps = Any.innerRounds (bare x) := by decide +kernel

theorem sites_at : ∀ x ∈ classes, (sites 0 (kind x).len (kind x).steps).map (fun y => (y.1, y.2.1)) =
    (((outline x.pins (Any.firstBoundary (bare x))).map Prod.fst).zipIdx.drop 2).map fun t => (t.2, t.1) := by
  decide +kernel

theorem steps_rounds : ∀ x ∈ classes, ∀ s clear (ρ : List FoldGame.Any.Pair),

    Walk.rounds (kind x).steps = Any.innerRounds (((kind x).cls.head (kind x).clearAt s clear).on ρ 0 0) :=
  fun x hx s clear ρ => (rounds_at x hx).trans (rounds_bare x s clear ρ).symm

theorem steps_sites : ∀ x ∈ classes, ∀ s clear (ρ : List FoldGame.Any.Pair),
    ∀ b : Labels sorts,
    (sites 0 (kind x).len (kind x).steps).map (fun y => (y.1, y.2.1)) =
      ((Any.trees b (((kind x).cls.head (kind x).clearAt s clear).on ρ 0 0)).zipIdx.drop 2).map
        fun t => (t.2, t.1.round) := by
  intro x hx s clear ρ b
  have e := Any.outline_eq b (((kind x).cls.head (kind x).clearAt s clear).on ρ 0 0)
  rw [first_bare] at e
  have p : (((kind x).cls.head (kind x).clearAt s clear).on ρ 0 0).pins = x.pins := by
    simp only [kind, Any.Head.on, Ran.Any.Class.head, Row.cls]
  rw [p] at e
  rw [sites_at x hx, ← e, List.map_map, List.zipIdx_map, ← List.map_drop, List.map_map]
  rfl

def Sizes (y : All.Any.Circuit) (x : PinsTie.Any.Row) : Prop :=
  y.k ∈ [1, 4] ∧ y.c.n + 2 ≤ y.cz ∧ 20 ≤ y.cz ∧ y.cz ≤ y.S.mu ∧ 18 ≤ y.S.m ∧ y.cz + 24 ≤ 905 ∧ y.S.lty = 4 ∧
    y.payload = 36 + 4 * (y.S.mu + y.S.m + 6) ∧ x.pins.n = y.c.n ∧ y.c.coms = 1 + 7 * 2 ^ x.pins.capLog

instance (y : All.Any.Circuit) (x : PinsTie.Any.Row) : Decidable (Sizes y x) := by unfold Sizes; infer_instance

theorem bytes_eq : bytes = [109, 111, 13, 15, 29, 31, 141, 143, 169, 171] := by decide

theorem circuit_of (b : ℕ) (hb : b ∈ bytes) : ∃ y x, All.Any.circuitOf b = some y ∧
    classes.find? (fun x => x.c.n = y.c.n) = some x ∧ x.c = y.c ∧ Sizes y x := by
  rw [bytes_eq] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, rfl, rfl, rfl, by decide⟩

noncomputable def made (nm : sorts.Dig) (y : All.Any.Circuit) (x : PinsTie.Any.Row) (p : Pin) (L : Terms) :
    System Rest :=
  { pinned := ⟨nm, y.S.mu, y.S.m, y.cz, y.c.n, y.k, p.ly.mu, p.ly.sl, p.ly.cut,
      Stack.keyOf L, univ.filter fun k => zOf y.S.mu y.S.m y.cz k = none⟩
    kind := kind x, verify := fun ts => All.Any.verify ops Q.limb ts y 0
    ran := fun X σ o => Top.Any.runOf X embAlg σ (y.c.top y.S) (opened σ) o.rest }

structure Has (name : ℕ → sorts.Dig) (file : ℕ → List UInt8) (b : ℕ) (y : All.Any.Circuit) (x : PinsTie.Any.Row)
    (p : Pin) (L : Terms) : Prop where
  circuit : All.Any.circuitOf b = some y
  cls : x ∈ classes ∧ x.c = y.c ∧ Sizes y x
  pin : KPin.pins.find? (fun p => p.byte = b) = some p ∧ y.S.mu = p.MU ∧ y.S.m = p.M
  list : Tie.read (file b) = some L
  system : system name file b = some (made (name b) y x p L)
  stacked : ∀ (Z : Digested) s, Z.M = x.tabs.rm Fields.β s →
    Top.Any.Stacked Z y.S.mu y.S.m y.cz (Stack.keyOf L)
  key : MessageClaim.KeyOk y.S.mu y.c.n p.ly.mu p.ly.sl p.ly.cut (Stack.keyOf L)
  sum : ∀ gm st (P : ℕ → E4),
    (p.sys gm (mats L) st).tab P = entrySum p.MU p.M (Stack.keyOf L) fun i => P i

theorem class_of {x : PinsTie.Any.Row} (hx : x ∈ classes) {c} (hc : c ∈ Any.pinnedClasses) (h : c.1.n = x.pins.n) :
    c.2 = x.tabs := by
  simp only [Any.pinnedClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases mem_classes hx with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

theorem has_of_tables (name : ℕ → sorts.Dig) {file : ℕ → List UInt8}
    (hT : ∀ b ∈ bytes, ∃ c ∈ Any.pinnedClasses, Stack.Any.test (Stack.Any.wants c.2) c.1.n b (file b) = true)
    {b : ℕ} (hb : b ∈ bytes) : ∃ y x p L, Has name file b y x p L := by
  obtain ⟨y, x, h1, h2, hc, hs⟩ := circuit_of b hb
  have hx := List.mem_of_find?_eq_some h2
  obtain ⟨c, hc', ht⟩ := hT b hb
  obtain ⟨L, y', hL, h1', hn, ⟨p₀, hp₀, hpb⟩, all⟩ := Stack.Any.stack_sound c hc' b (file b) ht
  obtain rfl : y = y' := Option.some.inj (h1.symm.trans h1')
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨p₀, hp₀, decide_eq_true hpb⟩ :
    (KPin.pins.find? fun p => p.byte = b).isSome = true)
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := all p (List.mem_of_find?_eq_some hp)
    (by simpa using List.find?_some hp)
  rw [class_of hx hc' (hn.symm.trans hs.2.2.2.2.2.2.2.2.1.symm), ← a₁, ← a₂] at a₃
  rw [← a₁, ← hn] at a₄
  refine ⟨y, x, p, L, h1, ⟨hx, hc, hs⟩, ⟨hp, a₁, a₂⟩, hL, ?_, a₃, a₄, a₅⟩
  simp only [Pinned.Any.system, h1, Option.bind_some, h2, hp, hL, Option.map_some]
  rfl

theorem has_of (name : ℕ → sorts.Dig) {ts} {file : ℕ → List UInt8} {P : ℕ → Cert} (hP : Passed ts file P)
    {b : ℕ} (hb : b ∈ bytes) : ∃ y x p L, Has name file b y x p L := has_of_tables name (fun b hb => (hP b hb).2) hb

variable {name : ℕ → sorts.Dig} {file : ℕ → List UInt8} {b : ℕ} {y : All.Any.Circuit} {x : PinsTie.Any.Row} {p : Pin}
  {L : Terms}

theorem Has.whole (h : Has name file b y x p L) (ts) :
    (made (name b) y x p L).whole ts = All.Any.whole ops Q.limb ts y {} := by
  obtain ⟨-, hc, -, -, -, -, -, -, h4, hp, -, hm⟩ := h.cls
  have d : (made (name b) y x p L).dims = y.dims := by
    show (⟨0, 0, y.k, 1 + 7 * 2 ^ x.pins.capLog,
      36 + 4 * (y.S.mu + y.S.m + 6), x.c.descPre⟩ : Dims) = _
    rw [← hm, ← hp, hc]; rfl
  have s : (made (name b) y x p L).stack = y.S := by
    show (⟨y.S.mu, y.S.m, 4⟩ : Stack) = _
    rw [← h4]
  unfold Shown.Any.System.whole All.Any.whole
  rw [d, s]
  rfl

theorem Has.recording (h : Has name file b y x p L) (ts) :
    ((made (name b) y x p L).whole ts).2 = All.Any.recording ops Q.limb ts b := by
  rw [h.whole, All.Any.recording, h.circuit]

theorem whole_gives {β : Type} (y : System β) (ts) {Φ : Left Q β → Prop}
    (h : ∀ o a b c, Gives (y.verify ts o a b c) Φ) : ∀ l ∈ (y.whole ts).1.1, Φ l.left := by
  unfold Shown.Any.System.whole
  exact gives_root9 ops ts y.dims (fun _ => y.verify ts) (Fold.fold ops y.stack y.pinned.Cz) (fun _ => h) {}

theorem made_gives (nm y x p L ts) (o a b : List (Lc Q)) (c : Lc Q) : Gives ((made nm y x p L).verify ts o a b c)
    fun o => Vars ops (16 * (2928 / 16)) o.rest.1.clear := by
  unfold made
  dsimp only
  unfold All.Any.verify
  exact gives_verify ops _ _ (y.c.top y.S) _ a b c

theorem ran_clear (nm y x p L) (σ : ℕ → K) (o : Left Q Rest) :
    ((made nm y x p L).ran limbs σ o).clear = o.rest.1.clear.map (vk σ) := rfl

theorem pin_of : ∀ b : Cls, b.val ∈ bytes → KPin.pins.find? (fun p => p.byte = b.val) = some (pinOf Aggregate.More.pinned b) ∧
    ∀ y ∈ All.Any.circuitOf b.val, 36 + 4 * (y.S.mu + y.S.m + 6) + 23 * y.k ≤ 2 ^ (pinOf Aggregate.More.pinned b).ly.sl := by
  intro b hb
  obtain ⟨v, hv⟩ := b
  rw [bytes_eq] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, fun y hy => by obtain rfl := Option.some.inj (show some _ = some y from hy); exact Nat.le_of_ble_eq_true rfl⟩

theorem hosts : HostsStmt := by
  intro ts name file P b hP hm
  obtain ⟨y, x, p, L, h⟩ := has_of name hP hm
  obtain ⟨pin, room⟩ := pin_of b hm
  obtain rfl : p = pinOf Aggregate.More.pinned b := Option.some.inj (h.pin.1.symm.trans pin)
  refine ⟨_, h.system, y, h.circuit, ⟨rfl, h.pin.2.1, h.pin.2.2, rfl, rfl, rfl, room y h.circuit⟩, ?_⟩
  rintro cl kd rfl S
  have sys : S = (pinOf Aggregate.More.pinned cl.cls).sys kd.gm (mats L) (cl.stmt.map fun w => Fields.word w.val) := by
    show (pinOf Aggregate.More.pinned cl.cls).sys _ ((Tie.read (file cl.cls.val)).elim 0 mats) _ = _
    rw [h.list]; rfl
  clear_value S
  subst sys
  refine ⟨fun z => ?_, fun W h1 hW => ?_⟩
  · have := h.sum kd.gm (cl.stmt.map fun w => Fields.word w.val) z
    rw [← h.pin.2.1, ← h.pin.2.2] at this
    exact this
  intro σ
  have one : (cl.stmt.map fun w => Fields.word w.val).head? = some 1 := by
    rw [List.head?_map, h1]; exact congrArg some (limbs.one : Fields.word 1 = 1)
  have mem := List.mem_of_find?_eq_some h.pin.1
  have byte : (pinOf Aggregate.More.pinned cl.cls).byte = cl.cls.val := by simpa using List.find?_some h.pin.1
  obtain ⟨L', hL, -, t⟩ := Tie.Any.tie_sound _ _ _ _ (hP _ hm).1
  obtain rfl : L' = L := Option.some.inj (hL.symm.trans h.list)
  refine ⟨h.recording ts ▸ Tie.Any.tied _ _ _ _ _ (hP _ hm).1 hL _ mem byte _ _ W one hW, fun i hi => ?_,
    fun c l hl i hi => ?_⟩
  · have := (Placement.pull_back _ _ _ _ _ _ W (t _ mem byte kd.gm _).1 hW).stmt i hi
    refine this.trans ?_
    show (cl.stmt.map fun w => Fields.word w.val).getD i 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases cl.stmt[i]? <;> simp [Fields.word]
  · have v := whole_gives _ ts (made_gives _ _ _ _ _ ts) l (List.mem_of_getElem? hl)
    have lt : i < l.left.rest.1.clear.length := hi.trans_eq (show 2928 = _ from v.1.symm)
    obtain ⟨u, hu⟩ := v.2 _ (List.getElem_mem lt)
    rw [Option.mem_def, h.whole] at hl
    rw [ran_clear, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, hu, vk_var, clearAddr, h.circuit,
      Option.bind_some, hl, Option.map_some, Option.getD_some, List.getD_eq_getElem _ _ lt, hu]
    rfl

end Aggregate.Iop.Fidelity.Pinned.Any
