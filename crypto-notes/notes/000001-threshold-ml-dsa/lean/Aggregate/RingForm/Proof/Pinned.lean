import Aggregate.Circuit.Proof.Fidelity.PinnedHosts
import Aggregate.Circuit.Proof.Fidelity.Stack
import Aggregate.Circuit.Statement.Fidelity.InnerEnd
import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.RingForm.Proof.Keyed
import Aggregate.RingForm.Statement.Pinned
open Aggregate.Iop.ClaimFold Aggregate.Iop.CompileOuter Aggregate.Iop.Fidelity.All Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.KeyLists

/-!
# The ring form's pinned systems meet Ok, and each hosts its recording

The circuits are those of `Aggregate.RingForm.Rec`. Each has its own key in its class, and the layout, the stack and the
numbers of the listed circuit.
-/

open Classical Finset

namespace Aggregate.RingForm.Pinned
open Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.Fidelity.Tie Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter
open Aggregate.Iop.Fidelity.Pinned (Rest opened kind made Sizes rekey)
open Aggregate.Iop.Fields (K E4)

/-- Each system's rows stand in its matrices, at the relation of its class's own matrices. -/
def HostsStmt : Prop :=
  ∀ (Nw : ℕ) (F₀ : Fixed Nw) file P (sol : Solver) (b : Cls), Passed file P →
    let F₁ := atFiles file P F₀
    (KeyLists.each F₁).table.lookup b.val ≠ none → ∃ y ∈ system (Pinned.names F₀) file b.val,
      Hosts (KeyLists.pinned F₁ (KeyLists.each F₁) sol) b y (recorded (y.whole.2.map emb)) (placement (P b.val) y.whole.2)

/-- What each of the twelve bytes has: the circuit of this form, that of `All.circuitOf`, which differs in the key alone,
the class, the outer pin and the layout. -/
theorem circuit_of (b : ℕ) (hb : b ∈ Rec.bytes) : ∃ y y₀ x p, Rec.circuitOf b = some y ∧
    All.circuitOf b = some (true, y₀) ∧ x ∈ classes ∧ classes.find? (fun x => x.c.n = y.c.n) = some x ∧
    x.c = y₀.c ∧ y = { y₀ with c := (rekey x y.c.vk).c } ∧ y.c.vk.length = 7 ∧ (∀ a ∈ y.c.vk, a < 2 ^ 64) ∧
    Sizes y₀ x ∧ Sizes y x ∧ pins.find? (fun p => p.byte = b) = some p ∧
    Rec.lays.lookup b = some ⟨p.ly.mu, p.ly.lu, p.ly.nn, p.ly.nb, p.ly.na, p.ly.mi, p.ly.sl, p.ly.cut, p.MU, p.M, p.lty⟩ ∧
    Tie.lays.lookup b = Rec.lays.lookup b := by
  rw [show Rec.bytes = [17, 19, 21, 23, 113, 115, 117, 119, 25, 27, 121, 123] by decide] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, _, _, rfl, rfl, by simp [classes], rfl, rfl, rfl, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

theorem classOf_eq {y y₀ : All.Circuit} {x : Row} (hf : classes.find? (fun x => x.c.n = y.c.n) = some x)
    (hy : y = { y₀ with c := (rekey x y.c.vk).c }) : classOf y = some (rekey x y.c.vk) := by
  rw [classOf, hf, Option.map_some]
  refine congrArg some ?_
  rw [hy]

theorem stackTest_eq {b : ℕ} (hb : b ∈ Rec.bytes) (W : List Stack.Want) (ln : ℕ) (l : List UInt8) :
    Rec.stackTest W ln b l = Stack.test W ln b l := by
  obtain ⟨y, y₀, x, p, h1, h2, -, -, hc, hy, -, -, -, -, -, -, h3⟩ := circuit_of b hb
  have e3 : y.c.n = y₀.c.n := by rw [hy]; exact congrArg (·.n) hc
  have e1 : y.S = y₀.S := by rw [hy]
  have e2 : y.cz = y₀.cz := by simp only [All.Circuit.cz, e3]
  unfold Rec.stackTest Stack.test
  rw [h1, h2, h3]
  cases Rec.lays.lookup b <;> cases Tie.read l <;> simp only [e1, e2, e3]

theorem tie_eq {b : ℕ} (hb : b ∈ Rec.bytes) (l : List UInt8) (P : Cert) (s : Sh Q) : Rec.tie b l P s = Tie.tie b l P s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h3⟩ := circuit_of b hb
  unfold Rec.tie Tie.tie
  rw [h3]
  cases Rec.lays.lookup b <;> cases Tie.read l <;> rfl

variable (name : ℕ → Shown.sorts.Dig) (file : ℕ → List UInt8) (P : ℕ → Cert)

/-- What a byte that passed has. -/
structure Has (b : ℕ) (y y₀ : All.Circuit) (x : Row) (p : Pin) (L : Terms) : Prop where
  circuit : Rec.circuitOf b = some y ∧ All.circuitOf b = some (true, y₀) ∧ y = { y₀ with c := (rekey x y.c.vk).c }
  cls : x ∈ classes ∧ x.c = y₀.c ∧ Sizes y₀ x ∧ y.c.vk.length = 7 ∧ (∀ a ∈ y.c.vk, a < 2 ^ 64) ∧ Sizes y x ∧
    y.c = (rekey x y.c.vk).c
  pin : pins.find? (fun p => p.byte = b) = some p ∧ y.S.mu = p.MU ∧ y.S.m = p.M
  list : Tie.read (file b) = some L
  system : system name file b = some (made (name b) y (rekey x y.c.vk) p L)
  stacked : ∀ (Z : Statement) bm s, Z.M = x.tabs.rm β bm s →
    Top.Stacked Z y.S.mu y.S.m y.cz (Stack.keyOf L)
  key : MessageClaim.KeyOk y.S.mu y.c.n p.ly.mu p.ly.sl p.ly.cut (Stack.keyOf L)
  sum : ∀ gm st (P : ℕ → E4),
    (p.sys gm (mats L) st).tab P = entrySum p.MU p.M (Stack.keyOf L) fun i => P i

/-- The lists hold the tables of the inner proofs: the test on tables alone. -/
def Tabled : Prop := ∀ b ∈ Rec.bytes, ∃ c ∈ pinnedClasses, Rec.stackTest (Stack.wants c.2) c.1.n b (file b) = true

theorem tabled {P : ℕ → Cert} (hP : Passed file P) : Tabled file := fun b hb => (hP b hb).2.1

theorem has_of (hP : Tabled file) {b : ℕ} (hb : b ∈ Rec.bytes) :
    ∃ y y₀ x p L, Has name file b y y₀ x p L := by
  obtain ⟨y, y₀, x, p, h1, h2, hx, hf, hc, hy, hv, hw, hs₀, hs, hp, hl, h3⟩ := circuit_of b hb
  obtain ⟨c, hc', ht⟩ := hP b hb
  rw [stackTest_eq hb] at ht
  obtain ⟨L, y', e, hL, h1', hn, -, all⟩ := Stack.stack_sound c hc' b (file b) ht
  obtain ⟨-, rfl⟩ : true = e ∧ y₀ = y' := by simpa [h2] using h1'
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := all p (List.mem_of_find?_eq_some hp) (by simpa using List.find?_some hp)
  have ct := Pinned.class_of hx hc' (hn.symm.trans hs₀.2.2.2.2.2.2.2.1.symm)
  rw [ct] at a₃
  have e1 : y.S = y₀.S := by rw [hy]
  have e3 : y.c.n = y₀.c.n := by rw [hy]; exact congrArg (·.n) hc
  have e2 : y.cz = y₀.cz := by simp only [All.Circuit.cz, e3]
  refine ⟨y, y₀, x, p, L, ⟨h1, h2, hy⟩, ⟨hx, hc, hs₀, hv, hw, hs, by rw [hy]⟩, ⟨hp, e1 ▸ a₁, e1 ▸ a₂⟩, hL, ?_,
    fun Z bm s hZ => by rw [e1, e2, a₁, a₂]; exact a₃ Z bm s hZ, by rw [e1, e3, a₁, hn]; exact a₄, a₅⟩
  simp only [system, h1, Option.bind_some, classOf_eq hf hy, hl, hL, Option.map_some]
  rfl

variable {name file} {b : ℕ} {y y₀ : All.Circuit} {x : Row} {p : Pin} {L : Terms}

theorem Has.whole (h : Has name file b y y₀ x p L) :
    (made (name b) y (rekey x y.c.vk) p L).whole = wholeRing ops Q.limb y {} := by
  obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, h4, hp, hn, -, hm⟩, hc⟩ := h.cls
  have d : (made (name b) y (rekey x y.c.vk) p L).dims = y.dims := by
    show (⟨y.height, 2 ^ x.pins.n / 64, y.k, 1 + 7 * 2 ^ x.pins.capLog,
      36 + 4 * (y.S.mu + y.S.m + 6), (rekey x y.c.vk).c.descPre⟩ : Dims) = _
    rw [hn, ← hm, ← hp, ← hc]; rfl
  have s : (made (name b) y (rekey x y.c.vk) p L).stack = y.S := by
    show (⟨y.S.mu, y.S.m, 4⟩ : Stack) = _
    rw [← h4]
  unfold System.whole wholeRing
  rw [d, s]
  rfl

theorem Has.recording (h : Has name file b y y₀ x p L) :
    (made (name b) y (rekey x y.c.vk) p L).whole.2 = Rec.recording ops Q.limb b := by
  rw [h.whole, Rec.recording, h.circuit.1]; rfl

/-! ## The systems meet Ok -/

/-- The ring form's class for each size of inner proof. -/
def ringOf (n : ℕ) : Pins.Cls := if n = 8 then Rec.ring8 else if n = 10 then Rec.ring10 else Rec.ring12

theorem circuit_c {b : ℕ} (hb : b ∈ Rec.bytes) {y : All.Circuit} (h : Rec.circuitOf b = some y) :
    y.c = ringOf y.c.n ∧ y.c.n ∈ [8, 10, 12] := by
  rw [show Rec.bytes = [17, 19, 21, 23, 113, 115, 117, 119, 25, 27, 121, 123] by decide] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (obtain rfl := Option.some.inj h.symm; exact ⟨rfl, by decide⟩)

theorem head_inj : ∀ n ∈ [8, 10, 12], ∀ n' ∈ [8, 10, 12],
    (ringOf n).vk.headD 0 = (ringOf n').vk.headD 0 → n = n' := by decide

theorem row_eq {x x' : Row} (hx : x ∈ classes) (hx' : x' ∈ classes) (h : x.c.n = x'.c.n) : x = x' := by
  rcases mem_classes hx with rfl | rfl | rfl <;> rcases mem_classes hx' with rfl | rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

/-- The constants before com fill the first call. -/
theorem before_call {x : Row} {v : List ℕ} (hv : v.length = 7) {st}
    (h : (kind (rekey x v)).Admits st) :
    ((rekey x v).cls true).before.map Fields.word <+: st.msg.1.reverse.headD [] := by
  have l : (((rekey x v).cls true).before.map Fields.word).length = 16 := by
    rw [List.length_map]
    simp [Row.cls, hv, par]
  rw [← Pinned.first_call (kind (rekey x v)) (show 17 ≤ _ + 2928 + 4 by omega), ← l]
  obtain ⟨t, ht⟩ := h.2.1
  rw [← ht]
  exact ⟨[], (List.append_nil _).trans List.take_left.symm⟩

theorem head_of {x : Row} {v : List ℕ} (hv : v.length = 7) {w : List K}
    (h : ((rekey x v).cls true).before.map Fields.word <+: w) : w.head? = some (Fields.word (v.headD 0)) := by
  obtain ⟨t, rfl⟩ := h
  obtain _ | ⟨a, r⟩ := v
  · cases hv
  · rfl

theorem free_mem' {nm y x p L} (k : Fin (y.S.mu + y.S.m + 6))
    (hk : zOf y.S.mu y.S.m y.cz k = none) : k ∈ (made nm y x p L).pinned.S :=
  (@mem_filter _ _ (fun a => (zOf y.S.mu y.S.m y.cz a).decidableEqNone) _ _).2 ⟨mem_univ k, hk⟩

/-- **The systems meet Ok,** given the test on tables and keys that differ. -/
theorem ok_tabled (hT : PinnedTablesStmt) (name : ℕ → Shown.sorts.Dig) (file : ℕ → List UInt8) (hP : Tabled file)
    (inj : Set.InjOn name {b | b ∈ Rec.bytes}) : Ok (systems name file) doms ∧ ∀ b ∈ Rec.bytes, ∃ y ∈ system name file b,
      y ∈ systems name file ∧ y.whole.2 = Rec.recording ops Q.limb b := by
  have get : ∀ z ∈ systems name file, ∃ b ∈ Rec.bytes, ∃ y y₀ x p L, Has name file b y y₀ x p L ∧
      z = made (name b) y (rekey x y.c.vk) p L := fun z hz => by
    obtain ⟨b, hb, e⟩ := List.mem_filterMap.1 hz
    obtain ⟨y, y₀, x, p, L, h⟩ := has_of name file hP hb
    exact ⟨b, hb, y, y₀, x, p, L, h, Option.some.inj (e.symm.trans h.system)⟩
  refine ⟨⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun z hz z' hz' st a a' => ?_, apart_all.1⟩,
    fun b hb => ?_⟩
  · obtain ⟨b, -, y, y₀, x, p, L, h, rfl⟩ := get z hz
    obtain ⟨hx, -, -, hv, hw, hs, hc⟩ := h.cls
    obtain ⟨s₁, s₂, s₃, s₄, s₅, -, -, s₈, s₉, -⟩ := id hs
    exact ⟨⟨s₁, s₂, s₃, s₄, h.key, fun k hk => free_mem' k hk, s₉⟩, s₅, s₈.symm,
      Pinned.kind_ok_key hT hx hv, Pinned.forced_key hx hc.symm hv hw hs h.stacked⟩
  · obtain ⟨b, hb, y, y₀, x, p, L, h, rfl⟩ := get z hz
    obtain ⟨b', hb', y', y₀', x', p', L', h', rfl⟩ := get z' hz'
    obtain rfl : b = b' := inj hb hb' e
    exact congrArg System.pinned (Option.some.inj (h.system.symm.trans h'.system))
  · obtain ⟨b, hb, y, y₀, x, p, L, h, rfl⟩ := get z hz
    obtain ⟨b', hb', y', y₀', x', p', L', h', rfl⟩ := get z' hz'
    obtain ⟨hx, hc₀, -, hv, hw, -, -⟩ := h.cls
    obtain ⟨hx', hc₀', -, hv', hw', -, -⟩ := h'.cls
    have e := Option.some.inj ((head_of hv (before_call hv a)).symm.trans (head_of hv' (before_call hv' a')))
    obtain ⟨c1, n1⟩ := circuit_c hb h.circuit.1
    obtain ⟨c2, n2⟩ := circuit_c hb' h'.circuit.1
    have hm : ∀ v : List ℕ, v.length = 7 → v.headD 0 ∈ v := fun v hv => by
      cases v with
      | nil => cases hv
      | cons a r => exact List.mem_cons_self
    have hh : y.c.vk.headD 0 = y'.c.vk.headD 0 := word_injOn (hw _ (hm _ hv)) (hw' _ (hm _ hv')) e
    rw [c1, c2] at hh
    have hn := head_inj _ n1 _ n2 hh
    have hy : y.c = y'.c := by rw [c1, c2, hn]
    have hxx : x = x' := row_eq hx hx' (by
      have q1 : x.c.n = y.c.n := by rw [h.cls.2.2.2.2.2.2]
      have q2 : x'.c.n = y'.c.n := by rw [h'.cls.2.2.2.2.2.2]
      rw [q1, q2, hy])
    subst hxx
    show kind (rekey x y.c.vk) = kind (rekey x y'.c.vk)
    rw [hy]
  · obtain ⟨y, y₀, x, p, L, h⟩ := has_of name file hP hb
    exact ⟨_, h.system, List.mem_filterMap.2 ⟨b, hb, h.system⟩, h.recording⟩

/-! ## Each system hosts its recording -/

theorem mem_bytes {Nw : ℕ} {F : Fixed Nw} {b : Cls} (hb : (KeyLists.each F).table.lookup b.val ≠ none) : b.val ∈ Rec.bytes := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hb
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hv
  have : (KeyLists.each F).table.map Prod.fst = Rec.bytes := by
    show [17, 19, 21, 23, 113, 115, 117, 119, 25, 27, 121, 123] = Rec.bytes
    decide
  rw [← this, e]; simp

theorem hosts : HostsStmt := by
  intro Nw F₀ file P sol b hP F₁ hb
  have hm := mem_bytes hb
  obtain ⟨y, y₀, x, p, L, h⟩ := has_of (Pinned.names F₀) file (tabled file hP) hm
  obtain ⟨mt, dm⟩ := (circuit_all Nw F₁ b).2.2.2 y₀ h.circuit.2.1
  have e1 : y.dims = y₀.dims := by
    rw [h.circuit.2.2]
    show (⟨y₀.height, 2 ^ x.c.n / 64, y₀.k, x.c.coms, y₀.payload, x.c.descPre⟩ : Dims) =
      ⟨y₀.height, 2 ^ y₀.c.n / 64, y₀.k, y₀.c.coms, y₀.payload, y₀.c.descPre⟩
    rw [h.cls.2.1]
  have pin : pinOf b = p := by rw [pinOf, h.pin.1]; rfl
  have sys : ∀ st, sysOf (KeyLists.pinned F₁ (KeyLists.each F₁) sol) b st =
      p.sys ((CompileOuter.kindOf b).elim 0 Kind.gm) (mats L) (st.map fun w => Fields.word w.val) := fun st => by
    show (pinOf b).sys _ ((Tie.read (file b.val)).elim (F₀.Ms b) mats) _ = _
    rw [pin, h.list]; rfl
  obtain ⟨L', hL, -, t⟩ := Tie.tie_sound _ _ _ _ ((tie_eq hm _ _ _) ▸ (hP _ hm).1)
  obtain rfl : L' = L := Option.some.inj (hL.symm.trans h.list)
  have t := t p (List.mem_of_find?_eq_some h.pin.1) (by simpa using List.find?_some h.pin.1)
    ((CompileOuter.kindOf b).elim 0 Kind.gm) []
  rw [← h.recording] at t
  refine ⟨_, h.system, ?_, t.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sys]; exact t.1
  · show List.ofFn (Pinned.names F₀ b.val) = inK (List.ofFn (F₀.key b))
    rw [inK, List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => by
      simp only [Pinned.names, Fin.ofNat_val_eq_self, Function.comp])
  · have n : y.c.n = y₀.c.n := by rw [h.circuit.2.2]; exact congrArg (·.n) h.cls.2.1
    exact ⟨by rw [pin]; exact h.pin.2.1, by rw [pin]; exact h.pin.2.2,
      (congrArg Dims.k (dm.trans e1.symm)).symm, n.trans mt.2.2.2.2.2.1, (congrArg Dims.height (dm.trans e1.symm)).symm⟩
  · intro Pt
    rw [sys]
    have := h.sum ((CompileOuter.kindOf b).elim 0 Kind.gm) [] Pt
    rw [← h.pin.2.1, ← h.pin.2.2] at this
    exact this
  · intro W c l hl k hk i a ha
    have v := Pinned.whole_gives _ (Pinned.made_gives _ _ _ _ _) l (List.mem_of_getElem? hl)
    have lt : a < l.left.rest.1.clear.length :=
      (Pinned.clearAt_lt (k := k) (i := i) ha hk).trans_eq (show 2928 = _ from v.1.symm)
    obtain ⟨u, hu⟩ := v.2 _ (List.getElem_mem lt)
    have e : (KeyLists.pinned F₁ (KeyLists.each F₁) sol).clear b c k i =
        (pinOf b).ly.phys (addrOf (layOf (sysOf F₀ b [])) (P b.val) u) :=
      Pinned.place_eq h.system hl (oa := Top.clearAt k i) ha
        (fun v => (pinOf b).ly.phys (addrOf (layOf (sysOf F₀ b [])) (P b.val) v))
        ((List.getD_eq_getElem _ _ lt).trans hu)
    rw [e, Pinned.ran_clear, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, hu, Pinned.vk_var]
    exact Pinned.asg_eq _ _ _ _ _ _ _
  · intro k hk i hi
    show Top.clearAt k i ≠ none
    unfold Top.clearAt
    split_ifs with h₁ h₂
    · simp
    · simp
    · exact absurd (hi.resolve_left h₁) h₂

end Aggregate.RingForm.Pinned
