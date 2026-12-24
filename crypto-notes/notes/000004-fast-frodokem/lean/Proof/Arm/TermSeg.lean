import Proof.Arm.TermClasses

/-!
# Segments of a routine over symbolic runs

A `Seg` is a run from one address of a routine to another, from states of one property to states
of another, with one list of events for all such states. The list is under an existential
quantifier outside those of the states, so it follows from the parameters of the statement alone,
and a segment of a whole call gives `_CORRECT` and `_SAFE` (`Seg.call`). A block of
`Proof/Arm/TermRun.lean` is a segment, and so are a branch, two segments in sequence and a loop.
The regions of a block are parts of the regions of the call.
-/

namespace FrodoAsm.Arm.Term

open trace_event

/-- A region of a call, and whether the call writes it. -/
structure Top where
  addr : BitVec 64
  len : Nat
  w : Bool

/-- The regions of a call. -/
def readable (ts : List Top) : List (BitVec 64 × Nat) := ts.map fun t => (t.addr, t.len)

/-- The regions that a call writes. -/
def writable (ts : List Top) : List (BitVec 64 × Nat) :=
  (ts.filter fun t => t.w).map fun t => (t.addr, t.len)

/-- A region that is written is apart from each other region and from the code. -/
structure Apart (ts : List Top) (pc : BitVec 64) (n : Nat) : Prop where
  fit : ∀ t, t ∈ ts → t.len ≤ 2 ^ 64
  pairs : ts.Pairwise fun a b =>
    (a.w || b.w) = true → no_overlap (a.addr, a.len) (b.addr, b.len)
  code : ∀ r, r ∈ writable ts → no_overlap (pc, n) r

/-- The registers and the memory of a state. -/
structure St where
  regs : BitVec 5 → BitVec 64
  simd : BitVec 5 → BitVec 128
  fl : Bool
  mem : Memory

/-- `Q` holds of the state, if the call has returned, or else once it has. -/
def goes (Q : ArmState → Prop) : Bool → ArmState → Prop
  | true => Q
  | false => returns_with arm Model.Arm.at_ret Q

/-- A run from address `a` to address `b`, which is reached by the return if `fin`. `g` is a value that the properties share, and `s0` the
state at the entry of the call. -/
def Seg {γ : Type} (ts : List Top) (pc : BitVec 64) (prog : List (BitVec 32)) (a : BitVec 64)
    (P : γ → St → St → Prop) (b : BitVec 64) (R : γ → St → St → Prop) (fin : Bool := false) :
    Prop :=
  ∃ E : List trace_event, ∀ (g : γ) (s0 s : St) (ev : List trace_event) (Q : ArmState → Prop),
    program_at s0.mem pc prog → agrees_outside (writable ts) s0.mem s.mem → P g s0 s →
    (∀ s' : St, agrees_outside (writable ts) s0.mem s'.mem → R g s0 s' →
      trace_within E (readable ts) (writable ts) →
      goes Q fin ⟨b, s'.regs, s'.simd, s'.fl, s'.mem, E ++ ev⟩) →
    returns_with arm Model.Arm.at_ret Q ⟨a, s.regs, s.simd, s.fl, s.mem, ev⟩

/-- The address of instruction `i`. -/
abbrev ins (pc : BitVec 64) (i : Nat) : BitVec 64 := pc + BitVec.ofNat 64 (4 * i)

variable {γ : Type} {ts : List Top} {pc : BitVec 64} {prog : List (BitVec 32)}
  {a b c : BitVec 64} {P R S : γ → St → St → Prop}

/-- No instruction. -/
theorem Seg.imp (h : ∀ g s0 s, agrees_outside (writable ts) s0.mem s.mem → P g s0 s → R g s0 s) :
    Seg ts pc prog a P a R :=
  ⟨[], fun g s0 s _ _ _ hm hP hQ => hQ s hm (h g s0 s hm hP) (trace_within_nil _ _)⟩

/-- Two segments in sequence. -/
theorem Seg.trans {fin : Bool} (h1 : Seg ts pc prog a P b R) (h2 : Seg ts pc prog b R c S fin) :
    Seg ts pc prog a P c S fin := by
  obtain ⟨E1, h1⟩ := h1
  obtain ⟨E2, h2⟩ := h2
  refine ⟨E2 ++ E1, fun g s0 s ev Q hc hm hP hQ => ?_⟩
  refine h1 g s0 s ev Q hc hm hP fun s1 hm1 hR i1 => ?_
  refine h2 g s0 s1 _ Q hc hm1 hR fun s2 hm2 hS i2 => ?_
  rw [← List.append_assoc]
  exact hQ s2 hm2 hS ((trace_within_append _ _ _ _).2 ⟨i2, i1⟩)

/-- A weaker last condition. -/
theorem Seg.post {fin : Bool} (h1 : Seg ts pc prog a P b R fin)
    (h : ∀ g s0 s, agrees_outside (writable ts) s0.mem s.mem → R g s0 s → S g s0 s) :
    Seg ts pc prog a P b S fin :=
  Exists.imp (p := _) (fun _ h1 g s0 s ev Q hc hm hP hQ =>
    h1 g s0 s ev Q hc hm hP fun s1 hm1 hR => hQ s1 hm1 (h g s0 s1 hm1 hR)) h1

/-- A loop of `k` passes, one or more. -/
theorem Seg.loop {I : Nat → γ → St → St → Prop} {k : Nat} (hk : 0 < k)
    (h : ∀ u, u < k → Seg ts pc prog a (I u) (if u + 1 < k then a else b) (I (u + 1))) :
    Seg ts pc prog a (I 0) b (I k) := by
  have : ∀ u, u < k → Seg ts pc prog a (I 0) (if u + 1 < k then a else b) (I (u + 1)) := by
    intro u
    induction u with
    | zero => exact h 0
    | succ u ih =>
      intro hu
      have h1 := ih (by omega)
      rw [ite_eq_left hu] at h1
      exact h1.trans (h _ hu)
  have h2 := this (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, ite_eq_right (Nat.lt_irrefl k)] at h2
  exact h2

private theorem code_at (ha : Apart ts pc (4 * prog.length)) {m0 m : Memory}
    (hc : program_at m0 pc prog) (hm : agrees_outside (writable ts) m0 m) : program_at m pc prog :=
  program_at_of_agrees_outside hc hm (by rw [length_bytes_of_words]; exact ha.code)

/-- `B.NE` at `i` to `t`, taken where `x` holds. -/
theorem Seg.bne (ha : Apart ts pc (4 * prog.length)) {i t : Nat}
    (h : branch_at prog i 0x54000001#32 t = true) (x : Prop) [Decidable x] :
    Seg ts pc prog (ins pc i) (fun g s0 s => (s.fl = false ↔ x) ∧ P g s0 s)
      (if x then ins pc t else ins pc (i + 1)) P :=
  ⟨[_], fun _ _ s _ _ hc hm hP hQ => surely_bne h (code_at ha hc hm) x hP.1
    (hQ s hm hP.2 (trace_within_jump _ _ (trace_within_nil _ _)))⟩

/-- `CBZ` of register `r` at `i` to `t`, taken where `x` holds. -/
theorem Seg.cbz (ha : Apart ts pc (4 * prog.length)) {i t : Nat} (r : BitVec 5) (hr : r ≠ 31#5)
    (h : branch_at prog i (0xB4000000#32 ||| r.setWidth 32) t = true) (x : Prop) [Decidable x] :
    Seg ts pc prog (ins pc i) (fun g s0 s => (s.regs r = 0#64 ↔ x) ∧ P g s0 s)
      (if x then ins pc t else ins pc (i + 1)) P :=
  ⟨[_], fun _ _ s _ _ hc hm hP hQ => surely_cbz r hr h (code_at ha hc hm) x hP.1
    (hQ s hm hP.2 (trace_within_jump _ _ (trace_within_nil _ _)))⟩

/-- `RET` at `i`. -/
theorem Seg.ret (ha : Apart ts pc (4 * prog.length)) {i : Nat}
    (h : prog[i]? = some 0xd65f03c0#32) (ra : BitVec 64) :
    Seg ts pc prog (ins pc i) (fun g s0 s => s.regs 30#5 = ra ∧ P g s0 s) ra P true := by
  refine ⟨[Jumps (ins pc i) ra], fun _ _ s _ _ hc hm hP hQ => ?_⟩
  refine surely_ret h (code_at ha hc hm) ?_
  rw [hP.1]
  exact hQ s hm hP.2 (trace_within_jump _ _ (trace_within_nil _ _))

/-! ## A block -/

/-- The region of index `i`. -/
def top (ts : List Top) (i : Nat) : Top := ts.getD i ⟨0#64, 0, false⟩

/-- The addresses of parts, each a region of the call and an offset in it. -/
def addrs_of (ts : List Top) (ps : List (Nat × Nat)) : List (BitVec 64) :=
  ps.map fun p => (top ts p.1).addr + BitVec.ofNat 64 p.2

/-- The regions of a block are these parts: each is inside its region of the call, and two of one
region are apart where one is written. -/
structure Parts (ts : List Top) (ps : List (Nat × Nat)) (L : List Region) : Prop where
  len : ps.length = L.length
  inside : ∀ p, p ∈ ps.zip L → p.1.1 < ts.length ∧ p.1.2 + p.2.len ≤ (top ts p.1.1).len ∧
    (p.2.w = true → (top ts p.1.1).w = true)
  pairs : (ps.zip L).Pairwise fun p q => (p.2.w || q.2.w) = true → p.1.1 = q.1.1 →
    p.1.2 + p.2.len ≤ q.1.2 ∨ q.1.2 + q.2.len ≤ p.1.2

private theorem top_eq {i : Nat} (h : i < ts.length) : top ts i = ts[i] := by
  simp [top, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem top_mem {i : Nat} (h : i < ts.length) : top ts i ∈ ts :=
  top_eq h ▸ List.getElem_mem h

/-- Two regions of a call are apart where one is written. -/
theorem Apart.two {n : Nat} (ha : Apart ts pc n) {i j : Nat} (hi : i < ts.length)
    (hj : j < ts.length) (hne : i ≠ j) (hw : ((top ts i).w || (top ts j).w) = true) :
    no_overlap ((top ts i).addr, (top ts i).len) ((top ts j).addr, (top ts j).len) := by
  have hp := List.pairwise_iff_getElem.1 ha.pairs
  rw [top_eq hi, top_eq hj] at hw ⊢
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hp i j hi hj h hw
  · exact no_overlap_symm (hp j i hj hi h (by rwa [Bool.or_comm]))

/-- A region that the call does not write is as it was at the entry. -/
theorem Apart.unwritten {n : Nat} (ha : Apart ts pc n) {m0 m : Memory}
    (hm : agrees_outside (writable ts) m0 m) {i : Nat} (hi : i < ts.length)
    (hw : (top ts i).w = false) {off len : Nat} (hle : off + len ≤ (top ts i).len) :
    load_nat ((top ts i).addr + BitVec.ofNat 64 off) len m =
      load_nat ((top ts i).addr + BitVec.ofNat 64 off) len m0 := by
  refine load_nat_of_agrees_outside_offset hm (fun r hr => ?_) off len hle
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  obtain ⟨ht, htw⟩ := List.mem_filter.1 ht
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  rw [← top_eq hj] at htw ⊢
  exact ha.two hi hj (fun h => by rw [h, htw] at hw; cases hw) (by simp [htw])

private theorem mem_writable {i : Nat} (h : i < ts.length) (hw : (top ts i).w = true) :
    ((top ts i).addr, (top ts i).len) ∈ writable ts :=
  List.mem_map.2 ⟨_, List.mem_filter.2 ⟨top_mem h, hw⟩, rfl⟩

private theorem zip_addrs (ps : List (Nat × Nat)) (L : List Region) :
    (addrs_of ts ps).zip L =
      (ps.zip L).map fun p => ((top ts p.1.1).addr + BitVec.ofNat 64 p.1.2, p.2) := by
  rw [addrs_of, List.zip_map_left]
  rfl

private theorem of_written {ps : List (Nat × Nat)} {L : List Region} {r : BitVec 64 × Nat}
    (hr : r ∈ written (addrs_of ts ps) L) : ∃ p, p ∈ ps.zip L ∧ p.2.w = true ∧
      r = ((top ts p.1.1).addr + BitVec.ofNat 64 p.1.2, p.2.len) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  obtain ⟨hx, hw⟩ := List.mem_filter.1 hx
  rw [zip_addrs] at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact ⟨p, hp, hw, rfl⟩

/-- The environment of a block that starts from a state. -/
def St.env (s : St) (ts : List Top) (ps : List (Nat × Nat)) : Env :=
  ⟨s.regs, s.simd, s.mem, addrs_of ts ps⟩

/-- What a symbolic state says of the state after a block. -/
structure After (e : Env) (L : List Region) (σ : Sym) (s' : St) : Prop where
  x : ∀ i, i < 32 → s'.regs (BitVec.ofNat 5 i) = ((σ.x i).eval e).x
  q : ∀ i, i < 32 → s'.simd (BitVec.ofNat 5 i) = ((σ.q i).eval e).q
  zf : ∀ a b, σ.zf = some (a, b) → (s'.fl = false ↔ (a.eval e).x ≠ (b.eval e).x)
  cellx : ∀ i off t, σ.cell L false i off = some t →
    load64 (place e.addrs i off) s'.mem = (t.eval e).x
  cellq : ∀ i off t, σ.cell L true i off = some t →
    load128 (place e.addrs i off) s'.mem = (t.eval e).q
  outside : agrees_outside (written e.addrs L) e.mem s'.mem

/-- A block. -/
theorem Seg.block (ha : Apart ts pc (4 * prog.length)) {L : List Region} {lo hi : Nat}
    {chk : Sym → Bool} (hok : passes (block dec L prog lo hi) chk = true) (ps : List (Nat × Nat))
    (hps : Parts ts ps L)
    (hpre : ∀ g s0 s, agrees_outside (writable ts) s0.mem s.mem → P g s0 s →
      aligned 16 (s.regs 31#5) ∧ ∀ p, p ∈ ps.zip L → (top ts p.1.1).addr + BitVec.ofNat 64 p.1.2 =
        (p.2.base.eval (s.env ts ps)).x + BitVec.ofNat 64 p.2.lo)
    (hpost : ∀ g s0 s σ s', agrees_outside (writable ts) s0.mem s.mem → P g s0 s → chk σ = true →
      After (s.env ts ps) L σ s' → R g s0 s') :
    Seg ts pc prog (ins pc lo) P (ins pc hi) R := by
  refine ⟨block_events (Term.block dec L prog lo hi) (addrs_of ts ps),
    fun g s0 s ev Q hc hm hP hQ => ?_⟩
  obtain ⟨hsp, hbase⟩ := hpre g s0 s hm hP
  have hl : Laid (s.env ts ps) L pc (4 * prog.length) := by
    refine ⟨by simp [St.env, addrs_of, hps.len], fun p hp => ?_, ?_, fun r hr => ?_, hsp⟩
    · simp only [St.env, zip_addrs] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hbase q hq
    · simp only [St.env, zip_addrs, List.pairwise_map]
      refine hps.pairs.imp_of_mem fun {p q} hp hq h hw => ?_
      obtain ⟨p1, p2, p3⟩ := hps.inside p hp
      obtain ⟨q1, q2, q3⟩ := hps.inside q hq
      by_cases he : p.1.1 = q.1.1
      · have := ha.fit _ (top_mem q1)
        have h := h hw he
        rw [he] at p2 ⊢
        rcases h with h | h
        · exact no_overlap_of_offsets_le h (by omega)
        · exact no_overlap_symm (no_overlap_of_offsets_le h (by omega))
      · refine no_overlap_of_regions (ha.two p1 q1 he ?_) rfl rfl p2 q2
        rcases Bool.or_eq_true_iff.1 hw with h | h
        · simp [p3 h]
        · simp [q3 h]
    · obtain ⟨p, hp, hw, rfl⟩ := of_written hr
      obtain ⟨p1, p2, p3⟩ := hps.inside p hp
      exact no_overlap_part_right (ha.code _ (mem_writable p1 (p3 hw))) _ _ p2
  refine surely_block dec_sound dec_ret hok (addrs_of ts ps) (code_at ha hc hm) hl ?_
  intro σ r v f m hchk hh hin
  have hout := hh.outside hl
  refine hQ ⟨r, v, f, m⟩ (agrees_outside_trans hm (agrees_outside_within hout fun x hx b hb => ?_))
    (hpost g s0 s σ _ hm hP hchk ⟨fun i hi => ?_, fun i hi => ?_, fun a b hz => ?_,
      fun i off t ht => by rw [← hh.cell hl ht, loaded],
      fun i off t ht => by rw [← hh.cell hl ht, loaded], hout⟩)
    (trace_within_within hin (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨p, hp, hw, rfl⟩ := of_written hx
    obtain ⟨p1, p2, p3⟩ := hps.inside p hp
    exact ⟨_, mem_writable p1 (p3 hw), in_region_of_part p2 hb⟩
  · have := congrArg V.x (hh.x (BitVec.ofNat 5 i))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] at this
    exact this.symm
  · have := congrArg V.q (hh.q (BitVec.ofNat 5 i))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] at this
    exact this.symm
  · have : f = _ := hh.zf a b hz
    show f = false ↔ _
    rw [this, decide_eq_false_iff_not]
    rfl
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [zip_addrs] at hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    obtain ⟨p1, p2, -⟩ := hps.inside p hp
    exact ⟨_, List.mem_map.2 ⟨_, top_mem p1, rfl⟩, inside_offset _ _ _ _ p2⟩
  · obtain ⟨p, hp, hw, rfl⟩ := of_written hx
    obtain ⟨p1, p2, p3⟩ := hps.inside p hp
    exact ⟨_, mem_writable p1 (p3 hw), inside_offset _ _ _ _ p2⟩

/-- Bytes that no written part of a block overlaps are as they were. -/
theorem After.kept {n : Nat} (ha : Apart ts pc n) {L : List Region} {ps : List (Nat × Nat)}
    (hps : Parts ts ps L) {s s' : St} {σ : Sym} (h : After (s.env ts ps) L σ s') {i off len : Nat}
    (hi : i < ts.length) (hle : off + len ≤ (top ts i).len)
    (hno : ∀ p, p ∈ ps.zip L → p.2.w = true → p.1.1 = i →
      off + len ≤ p.1.2 ∨ p.1.2 + p.2.len ≤ off) :
    load_nat ((top ts i).addr + BitVec.ofNat 64 off) len s'.mem =
      load_nat ((top ts i).addr + BitVec.ofNat 64 off) len s.mem := by
  refine load_nat_of_agrees_outside h.outside _ _ fun r hr => ?_
  obtain ⟨p, hp, hw, rfl⟩ := of_written hr
  obtain ⟨p1, p2, p3⟩ := hps.inside p hp
  by_cases he : p.1.1 = i
  · have := ha.fit _ (top_mem hi)
    have h := hno p hp hw he
    rw [he] at p2 ⊢
    rcases h with h | h
    · exact no_overlap_of_offsets_le h (by omega)
    · exact no_overlap_symm (no_overlap_of_offsets_le h (by omega))
  · exact no_overlap_of_regions (ha.two hi p1 (Ne.symm he) (by simp [p3 hw])) rfl rfl hle p2

/-! ## What a check expects -/

/-- The terms that a block leaves in general registers, in vector registers and in cells of 8 and
of 16 bytes (a region and an offset), and the operands of its last comparison. -/
structure Want where
  xs : List (Nat × T) := []
  qs : List (Nat × T) := []
  cx : List (Nat × Nat × T) := []
  cq : List (Nat × Nat × T) := []
  zf : List (T × T) := []

/-- An optional term is this term. -/
def isT (o : Option T) (t : T) : Bool :=
  match o with
  | some u => u.beq t
  | none => false

/-- The symbolic state has the terms. -/
def Want.ok (w : Want) (L : List Region) (σ : Sym) : Bool :=
  w.xs.all (fun p => Nat.blt p.1 32 && (σ.x p.1).beq p.2) &&
    w.qs.all (fun p => Nat.blt p.1 32 && (σ.q p.1).beq p.2) &&
    w.cx.all (fun p => isT (σ.cell L false p.1 p.2.1) p.2.2) &&
    w.cq.all (fun p => isT (σ.cell L true p.1 p.2.1) p.2.2) &&
    w.zf.all fun p => isT (σ.zf.map Prod.fst) p.1 && isT (σ.zf.map Prod.snd) p.2

/-- The state has the values of the terms. -/
structure Want.got (w : Want) (e : Env) (s' : St) : Prop where
  x : ∀ p, p ∈ w.xs → s'.regs (BitVec.ofNat 5 p.1) = (p.2.eval e).x
  q : ∀ p, p ∈ w.qs → s'.simd (BitVec.ofNat 5 p.1) = (p.2.eval e).q
  cx : ∀ p, p ∈ w.cx → load64 (place e.addrs p.1 p.2.1) s'.mem = (p.2.2.eval e).x
  cq : ∀ p, p ∈ w.cq → load128 (place e.addrs p.1 p.2.1) s'.mem = (p.2.2.eval e).q
  zf : ∀ p, p ∈ w.zf → (s'.fl = false ↔ (p.1.eval e).x ≠ (p.2.eval e).x)

private theorem of_isT {o : Option T} {t : T} (h : isT o t = true) : o = some t := by
  cases o with
  | none => cases h
  | some u => rw [T.eq_of_beq h]

/-- The state after a block that passes the check has the values. -/
theorem After.got {e : Env} {L : List Region} {σ : Sym} {s' : St} (h : After e L σ s') {w : Want}
    (hw : w.ok L σ = true) : w.got e s' := by
  simp only [Want.ok, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hw
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => h.cellx _ _ _ (of_isT (h3 p hp)),
    fun p hp => h.cellq _ _ _ (of_isT (h4 p hp)), fun p hp => h.zf _ _ ?_⟩
  · rw [h.x _ (h1 p hp).1, T.eq_of_beq (h1 p hp).2]
  · rw [h.q _ (h2 p hp).1, T.eq_of_beq (h2 p hp).2]
  · obtain ⟨z, hz, e1⟩ := Option.map_eq_some_iff.1 (of_isT (h5 p hp).1)
    have e2 := of_isT (h5 p hp).2
    rw [hz] at e2 ⊢
    rw [← e1, ← Option.some.inj e2]

/-! ## A call -/

/-- What a callee keeps of the registers. -/
def Kept (s0 s : St) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → s.regs i = s0.regs i) ∧
    ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
      (bits_at (s.simd i) 0 64 : BitVec 64) = bits_at (s0.simd i) 0 64

/-- A segment from the entry to the return address: one list of events for every state of `P`, in
bounds, and a last state of `R` inside the frame of the procedure call standard. -/
theorem Seg.call {n : Nat} (_ha : Apart ts pc n) {P : γ → St → Prop} {ra : BitVec 64}
    (h : Seg (fin := true) ts pc prog (ins pc 0) (fun g s0 s => s = s0 ∧ P g s0) ra
      fun g s0 s => Kept s0 s ∧ R g s0 s) :
    ∃ E : List trace_event, ∀ (g : γ) (s : ArmState),
      aligned_holds_code s pc (bytes_of_words prog) → s.PC = pc →
      P g ⟨s.registers, s.vregs, s.z, s.memory⟩ →
      returns_with arm Model.Arm.at_ret (fun s' => s'.PC = ra ∧ s'.events = E ++ s.events ∧
        trace_within E (readable ts) (writable ts) ∧
        (frame (writable ts)) s s' ∧
        R g ⟨s.registers, s.vregs, s.z, s.memory⟩
          ⟨s'.registers, s'.vregs, s'.z, s'.memory⟩) s := by
  obtain ⟨E, h⟩ := h
  refine ⟨E, fun g ⟨p, r, v, f, m, ev⟩ hc hp hP => ?_⟩
  have hp' : p = ins pc 0 := hp.trans (BitVec.add_zero pc).symm
  rw [hp']
  exact h g ⟨r, v, f, m⟩ ⟨r, v, f, m⟩ ev _ (program_at_of_loaded hc) (agrees_outside_refl _ _)
    ⟨rfl, hP⟩ fun s' hm hR hin => ⟨rfl, rfl, hin, ⟨hR.1.1, hR.1.2, hm⟩, hR.2⟩

end FrodoAsm.Arm.Term
