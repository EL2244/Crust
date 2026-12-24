import Isa.Seen
import Proof.Bridge.Rows
import Proof.Bridge.Told

/-!
# Steps at the rows of a code, and the events of a run

`trace` gives the events of a run of the shared model from those of the working model.
-/

namespace FrodoAsm.Bridge

open Isa Isa.Core trace_event

/-- The machine fetches what the reader reads. -/
structure Fetches (A : Arch) : Prop where
  dvd : A.c.align ∣ 2 ^ 64
  sym : ∀ m, (A.c.fetch m).sym = fun _ => 0
  code : ∀ {l n i} {m : Mem} {a : W}, A.read l = some (n, i) → m.bytes a l.length = l →
    a.toNat % A.c.align = 0 → (A.c.fetch m).code a = some (i, a + BitVec.ofNat 64 n)

theorem bytes_eq_iff {m : Mem} {a : W} {l : List Byte} :
    m.bytes a l.length = l ↔ ∀ i (h : i < l.length), m (a + BitVec.ofNat 64 i) = l[i] := by
  refine ⟨fun h i hi => ?_, fun h => List.ext_getElem (by simp [Mem.bytes]) fun i _ hi => ?_⟩
  · have := List.getElem_of_eq h (i := i) (by simpa [Mem.bytes] using hi)
    simpa [Mem.bytes] using this
  · simpa [Mem.bytes] using h i hi

theorem bytes_drop {m : Mem} {a : W} {l : List Byte} (h : m.bytes a l.length = l) (o : Nat) :
    m.bytes (a + BitVec.ofNat 64 o) (l.drop o).length = l.drop o :=
  bytes_eq_iff.2 fun i hi => by
    rw [List.getElem_drop, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bytes_eq_iff.1 h _ _

theorem bytes_take {m : Mem} {a : W} {l : List Byte} (h : m.bytes a l.length = l) (n : Nat) :
    m.bytes a (l.take n).length = l.take n :=
  bytes_eq_iff.2 fun i hi => by
    rw [List.getElem_take]
    exact bytes_eq_iff.1 h _ _

/-- A step that does not store into a region leaves its bytes. -/
theorem Does.keeps {μ nx t t' e} (h : Does μ nx t t' e) {a : W} {n : Nat}
    (hs : e.isStore = true → no_overlap (a, n) (e.addr, e.size)) {i : Nat} (hi : i < n) :
    t'.mem (a + BitVec.ofNat 64 i) = t.mem (a + BitVec.ofNat 64 i) :=
  h.mem _ fun s => Nat.le_of_not_lt fun c => hs s i hi _ c <| by
    show _ = e.addr + BitVec.ofNat 64 (a + BitVec.ofNat 64 i - e.addr).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm e.addr, BitVec.sub_add_cancel]

theorem Does.code {μ nx t t' e} (h : Does μ nx t t' e) {a : W} {l : List Byte}
    (hs : e.isStore = true → no_overlap (a, l.length) (e.addr, e.size))
    (hl : t.mem.bytes a l.length = l) : t'.mem.bytes a l.length = l :=
  bytes_eq_iff.2 fun i hi => (h.keeps hs hi).trans (bytes_eq_iff.1 hl i hi)

/-- The words shown and the next offset, for a step that goes on at `dst`. -/
def hop (μ : Micro) (pc : W) (next : Nat) (dst : W) : List W × Option Nat :=
  match μ.next with
  | .fall => ([], some next)
  | .branch _ (.op .add .next (.src (.c d)) _) =>
    if dst = pc + BitVec.ofNat 64 next then ([1], some next)
    else ([0], some (BitVec.ofNat 64 next + d).toNat)
  | _ => ([], none)

variable {A : Arch} {mc : List Byte} {k : Nat} {At : Nat → Phase → Prop} {pc : W}

/-- What is known of a step at the offset `o` in the phase `p`. -/
def Goes (A : Arch) (k : Nat) (At : Nat → Phase → Prop) (pc : W) (p : Phase)
    (t t' : State) (e : Event) : Option Nat → Prop
  | none => True
  | some o => t'.rip = pc + BitVec.ofNat 64 o ∧ ∃ q, At o q ∧
    t'.reg A.c.sp + q.depth k = t.reg A.c.sp + p.depth k ∧
    (p ≠ .framed → e.size = 0 ∧ e.leaks = []) ∧ (q = .before → p = .before) ∧ (p = .after → q = .after)

theorem Does.move {μ nx t t' e} (h : Does μ nx t t' e) {sp : Loc} {d : W} (hd : move sp μ = some d) :
    t'.reg sp = t.reg sp + d := by
  unfold Bridge.move at hd
  obtain ⟨hu, h1⟩ := Option.ite_none_left_eq_some.1 hd
  clear hd
  have hd := h1
  clear h1
  have hu : sp ∉ μ.undef := fun m => hu (List.contains_iff_mem.2 m)
  have key {a x} (e : μ.sets.filter (·.1 == sp) = [(a, x)]) : t'.reg sp = value μ nx t x := by
    have : (a, x) ∈ μ.sets.filter (·.1 == sp) := e ▸ List.mem_cons_self
    cases beq_iff_eq.1 (List.mem_filter.1 this).2
    exact h.set _ _ hu e
  split at hd
  next e =>
    cases hd
    refine Eq.trans ?_ (BitVec.add_zero _).symm
    refine h.reg _ fun m => (List.mem_append.1 m).elim (fun m => ?_) hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    exact List.filter_eq_nil_iff.1 e x hx (beq_self_eq_true _)
  next e =>
    obtain ⟨rfl, h2⟩ := Option.ite_none_right_eq_some.1 hd
    cases h2
    exact key e
  next e =>
    obtain ⟨rfl, h2⟩ := Option.ite_none_right_eq_some.1 hd
    cases h2
    rw [key e]
    show _ - _ = _
    simp [E.eval, Src.eval, BitVec.sub_eq_add_neg]
  next => cases hd

/-- The instruction at a place of a closed set, and its steps. -/
theorem at_row (F : Fetches A) (C : Closed A mc k [] At) {o : Nat} {p : Phase} (a : At o p) :
    ∃ m i μ, A.read (mc.drop o) = some (m, i) ∧ Instr.effect i = some μ ∧ tame A μ = true ∧
      o % A.c.align = 0 ∧
      (A.ret <+: mc.drop o ↔ ∀ dst, (hop μ pc (o + m) dst).2 = none) ∧
      (A.ret <+: mc.drop o → mc.drop o = A.ret ∧ p.depth k = 0) ∧
      ∀ t : State, t.mem.bytes pc mc.length = mc → pc.toNat % A.c.align = 0 →
        t.rip = pc + BitVec.ofNat 64 o → ∀ u,
        stepM A.c.fetch watched u t =
          Micro.step { μ with leaks := shown i μ } (fun _ => 0) (pc + BitVec.ofNat 64 (o + m)) u t ∧
        ∀ t' e, Does { μ with leaks := shown i μ } (pc + BitVec.ofNat 64 (o + m)) t t' e →
          e.leaks = (hop μ pc (o + m) t'.rip).1 ∧
          Goes A k At pc p t t' e (hop μ pc (o + m) t'.rip).2 := by
  obtain ⟨-, _, x, r, c⟩ := C o p a
  simp only [row, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_eq_some_iff,
    Prod.mk.injEq, Prod.exists] at r
  obtain ⟨m, i, hr, μ, hμ, ⟨ht, ha⟩, _, hl, rfl, rfl⟩ := r
  have fetch (t : State) (hc : t.mem.bytes pc mc.length = mc) (hp : pc.toNat % A.c.align = 0)
      (hi : t.rip = pc + BitVec.ofNat 64 o) (u) : stepM A.c.fetch watched u t =
        Micro.step { μ with leaks := shown i μ } (fun _ => 0) (pc + BitVec.ofNat 64 (o + m)) u t := by
    have al : (pc + BitVec.ofNat 64 o).toNat % A.c.align = 0 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ F.dvd, Nat.add_mod,
        Nat.mod_mod_of_dvd _ F.dvd, hp, ha]
      simp
    simp only [stepM, step, Env.seenBy, hi, F.code hr (bytes_drop hc o) al, Option.map_some, sem,
      effect_seenBy, hμ, F.sym, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Instr.shown, shows_seenBy]
    rfl
  refine ⟨m, i, μ, hr, hμ, ht, ha, ?_⟩
  unfold leads at hl
  split at hl
  next n =>
    obtain ⟨⟨h1, h2, h3⟩, hl⟩ := Option.ite_none_right_eq_some.1 hl
    have hh (dst) : hop μ pc (o + m) dst = ([], none) := by simp only [hop, n]
    refine ⟨⟨fun _ dst => by rw [hh], fun _ => h1 ▸ List.prefix_refl _⟩, fun _ => ⟨h1, h3⟩,
      fun t hc hp hi u => ⟨fetch t hc hp hi u, fun t' e D => ?_⟩⟩
    rw [hh, D.leaks, h2]
    exact ⟨rfl, trivial⟩
  next n =>
    obtain ⟨⟨h1, h2⟩, l1⟩ := Option.ite_none_right_eq_some.1 hl
    obtain ⟨q, l2, rfl⟩ := Option.map_eq_some_iff.1 l1
    obtain ⟨d, hd, hq⟩ := Option.bind_eq_some_iff.1 l2
    have h1 : ¬ A.ret <+: mc.drop o := fun h => h1 (List.isPrefixOf_iff_prefix.2 h)
    have hh (dst) : hop μ pc (o + m) dst = ([], some (o + m)) := by simp only [hop, n]
    refine ⟨⟨fun h => absurd h h1, fun h => by simpa [hh] using h 0⟩, fun h => absurd h h1,
      fun t hc hp hi u => ⟨fetch t hc hp hi u, fun t' e D => ?_⟩⟩
    have lk : e.leaks = [] := by rw [D.leaks, h2]; rfl
    have nx := D.next
    simp only [n] at nx
    have mv := D.move (sp := A.c.sp) (d := d) hd
    have sz : e.size = size μ := D.size
    rw [hh]
    refine ⟨lk, nx, q, c, ?_⟩
    rw [mv, sz, lk]
    unfold Phase.next at hq
    repeat' split at hq
    all_goals cases hq
    next h0 h => subst h0; exact ⟨by simp, fun hp => ⟨by simpa using h.resolve_right hp, rfl⟩, id, id⟩
    next h => obtain ⟨h, rfl, rfl⟩ := h; exact ⟨by simp only [Phase.depth]; bv_omega, fun _ => ⟨by simpa using h, rfl⟩, nofun, nofun⟩
    next h => obtain ⟨h, rfl, rfl⟩ := h; exact ⟨by simp [Phase.depth], fun h => absurd rfl h, nofun, nofun⟩
  next cond d z n =>
    obtain ⟨⟨h1, h2, h3, rfl, h5⟩, l1⟩ := Option.ite_none_right_eq_some.1 hl
    cases l1
    have h1 : ¬ A.ret <+: mc.drop o := fun h => h1 (List.isPrefixOf_iff_prefix.2 h)
    refine ⟨⟨fun h => absurd h h1, fun h => by simpa [hop, n] using h (pc + BitVec.ofNat 64 (o + m))⟩,
      fun h => absurd h h1, fun t hc hp hi u => ⟨fetch t hc hp hi u, fun t' e D => ?_⟩⟩
    have mv := D.move (sp := A.c.sp) (d := 0) h5
    generalize hv : value μ (pc + BitVec.ofNat 64 (o + m)) t = v
    have nx : t'.rip = if v cond = 0 then pc + BitVec.ofNat 64 (o + m)
        else v (.op .add .next (.src (.c d)) z) := by
      have := D.next
      simp only [n] at this
      exact hv ▸ this
    have lk : e.leaks = [v (.op1 .eqz cond)] := by rw [D.leaks, h2, ← hv]; rfl
    have e1 : v (.op1 .eqz cond) = W.ofBool (v cond = 0) := by rw [← hv]; rfl
    have e2 : v (.op .add .next (.src (.c d)) z) = pc + BitVec.ofNat 64 (o + m) + d := by rw [← hv]; rfl
    have rest {o'} (a : At o' .framed) : ∃ q, At o' q ∧
        t'.reg A.c.sp + q.depth k = t.reg A.c.sp + Phase.framed.depth k ∧
        (Phase.framed ≠ .framed → e.size = 0 ∧ e.leaks = []) ∧ (q = .before → Phase.framed = .before) ∧
        (Phase.framed = .after → q = .after) :=
      ⟨_, a, by rw [mv]; simp, fun h => absurd rfl h, nofun, nofun⟩
    simp only [hop, n, lk, e1]
    by_cases z : v cond = 0
    · rw [ite_eq_left z] at nx
      rw [ite_eq_left nx]
      exact ⟨by rw [decide_eq_true z]; rfl, nx, rest c.1⟩
    · rw [ite_eq_right z, e2] at nx
      rw [ite_eq_right (by rw [nx]; exact fun h => h3 (by bv_omega))]
      refine ⟨by rw [decide_eq_false z]; rfl, ?_, rest (c.2.resolve_left nofun)⟩
      rw [nx, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
  next => cases hl

/-- The parts of an event that the instruction and its place fix. -/
structure Shape (μ : Micro) (a : W) (e : Event) : Prop where
  rip : e.rip = a
  size : e.size = size μ
  isStore : e.isStore = isStore μ
  addr : μ.acc = none → e.addr = 0
  used : (μ.acc.all fun x => x.load || !x.store.isEmpty) = true

/-- `Walk o l es`: a run from the offset `o` to the return has the events `l` in the working model,
latest first, and `es` in the shared model. -/
inductive Walk (A : Arch) (src : W → W) (mc : List Byte) (pc : W) :
    Nat → List trace_event → List Event → Prop
  | last {o m i μ e dst} : A.read (mc.drop o) = some (m, i) → Instr.effect i = some μ →
      Shape μ (pc + BitVec.ofNat 64 o) e → hop μ pc (o + m) dst = (e.leaks, none) →
      Walk A src mc pc o (told μ (src (pc + BitVec.ofNat 64 (o + m))) e dst) [e]
  | more {o m i μ e dst o' l es} : A.read (mc.drop o) = some (m, i) → Instr.effect i = some μ →
      Shape μ (pc + BitVec.ofNat 64 o) e → hop μ pc (o + m) dst = (e.leaks, some o') →
      Walk A src mc pc o' l es →
      Walk A src mc pc o (l ++ told μ (src (pc + BitVec.ofNat 64 (o + m))) e dst) (e :: es)

theorem told_inj {μ a e e' src dst dst' l l' n} (h : Shape μ a e) (h' : Shape μ a e')
    (q : l ++ told μ src e dst = l' ++ told μ src e' dst') :
    l = l' ∧ e.addr = e'.addr ∧ hop μ pc n dst = hop μ pc n dst' := by
  have len : (told μ src e dst).length = (told μ src e' dst').length := by
    simp only [told, h.isStore, h'.isStore, List.length_append]
    cases μ.next <;> cases isStore μ <;> cases μ.acc.any (·.load) <;> rfl
  obtain ⟨q1, q2⟩ := List.append_inj' q len
  have u := h.used
  have a1 := h.addr
  have a2 := h'.addr
  simp only [told, h.isStore, h'.isStore, isStore] at q2
  refine ⟨q1, ?_, ?_⟩
  · cases hx : μ.acc with
    | none => rw [a1 hx, a2 hx]
    | some x =>
      simp only [hx, Option.all_some, Option.any_some] at u q2
      cases hn : μ.next <;> cases h1 : x.load <;> cases h2 : x.store.isEmpty <;> simp_all
  · cases hn : μ.next with
    | fall => simp only [hop, hn]
    | _ =>
      simp only [hn, List.cons_append, List.cons.injEq, Jumps.injEq] at q2
      rw [q2.1.2]

theorem Shape.ext {μ a e e'} (h : Shape μ a e) (h' : Shape μ a e') (q : e.addr = e'.addr)
    (r : e.leaks = e'.leaks) : e = e' := by
  have := h.rip.trans h'.rip.symm
  have := h.size.trans h'.size.symm
  have := h.isStore.trans h'.isStore.symm
  cases e; cases e'; simp_all

theorem Walk.unique {src o l es es'} (h : Walk A src mc pc o l es) (h' : Walk A src mc pc o l es') :
    es = es' := by
  induction h generalizing es' with
  | last r m s n =>
    generalize hl : told .. = l at h'
    cases h' with
    | last r' m' s' n' =>
      cases r.symm.trans r'; cases m.symm.trans m'
      obtain ⟨-, q, z⟩ := told_inj (pc := pc) (l := []) (l' := []) s s' hl
      rw [s.ext s' q (Prod.mk.inj (n.symm.trans (z.trans n'))).1]
    | more r' m' s' n' _ =>
      cases r.symm.trans r'; cases m.symm.trans m'
      obtain ⟨-, -, z⟩ := told_inj (pc := pc) (l := []) s s' hl
      cases (Prod.mk.inj (n.symm.trans (z.trans n'))).2
  | more r m s n _ ih =>
    generalize hl : _ ++ told .. = l at h'
    cases h' with
    | last r' m' s' n' =>
      cases r.symm.trans r'; cases m.symm.trans m'
      obtain ⟨-, -, z⟩ := told_inj (pc := pc) (l' := []) s s' hl
      cases (Prod.mk.inj (n.symm.trans (z.trans n'))).2
    | more r' m' s' n' w =>
      cases r.symm.trans r'; cases m.symm.trans m'
      obtain ⟨rfl, q, z⟩ := told_inj (pc := pc) s s' hl
      have := Prod.mk.inj (n.symm.trans (z.trans n'))
      cases this.2
      rw [s.ext s' q this.1, ih w]

open Classical in
/-- The events of a call in the shared model, from those in the working model. -/
noncomputable def trace (A : Arch) (src : W → W) (mc : List Byte) (pc : W)
    (evs : List trace_event) : List Event :=
  if h : ∃ es, Walk A src mc pc 0 evs es then h.choose else []

theorem Walk.trace {src evs es} (h : Walk A src mc pc 0 evs es) : es = trace A src mc pc evs := by
  have e : ∃ es, Walk A src mc pc 0 evs es := ⟨es, h⟩
  rw [Bridge.trace, dite_eq_left e]
  exact h.unique e.choose_spec

end FrodoAsm.Bridge
