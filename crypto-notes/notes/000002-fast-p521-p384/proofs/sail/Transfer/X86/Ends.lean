import SailX86.Closing
import Compose.Met
import Transfer.X86.Check
/-! # Sail as the processor of a contract -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Compose
open Isa.Link hiding iter step_rip

/-! ## Statements (trusted) -/

/-- The address is canonical, low, and neither in the code nor the one behind it. -/
def Away (I : Image) (base a : W) : Prop := a.toNat < 2 ^ 47 ∧ (a.toNat < base.toNat ∨ base.toNat + I.bytes.length < a.toNat)
/-- Sail, with the bytes of I in its memory and the features fs, from any state σ related to s, on any pages that give the bytes of may, goes step by step with the byte machine,
in the code, without a fault and touching bytes of may only, to a state related to one with Q. -/
def On (I : Image) (base : W) (fs : List Need) : Cpu := fun s may Q => (∀ t, Q t → Away I base t.rip) → I.In base s.mem →
  ∀ T σ, Rel T s σ → Pages T I base → (∀ f ∈ fs, f.holds σ) → (∀ st a, may st a → T.can (if st then (·.w) else (·.r)) a) →
    ∃ es τ s', Goes T masked I base s.mem (fun e => ∀ j < e.size, may e.isStore (e.addr + BitVec.ofNat 64 j)) s σ es s' τ ∧ Q s'
/-- The premises of On on the first state -/
def Ready (I : Image) (base : W) (fs : List Need) (s : State) (may : May) : Prop :=
  I.In base s.mem ∧ ∃ T σ, Rel T s σ ∧ Pages T I base ∧ (∀ f ∈ fs, f.holds σ) ∧ ∀ st a, may st a → T.can (if st then (·.w) else (·.r)) a
def Alike (x y : Instr) : Prop := y.mn = x.mn ∧ (names x (fun _ => true) = false → y = strip x)
/-- Where the text has an instruction without effect, such as lfence or a prefetch, the bytes have the same, but for a symbol that it names (endbr64 is read as nop). -/
def Marked (p : Program) (I : Image) : Prop := ∀ k x, p.code[k]? = some x → sem (x.seenBy masked) = some {} →
  ∃ y n, X86.decode (I.bytes.drop (I.labels.getD k 0)) = some (y, n) ∧ Alike x y
/-- Instruction k is endbr64. -/
def Lands (I : Image) (k : Nat) : Prop := (I.bytes.drop (I.labels.getD k 0)).take 4 = [0xf3, 0x0f, 0x1e, 0xfa]
abbrev places (I : Image) (base : W) : Sym → W := (I.symbols base).sym

/-! ## Proofs -/

variable {p : Program} {O : Object} {M : Masks} {m n : Nat} {c : Choice} {base : W}
theorem Checked.passes (h : Checked p O M m n) (c) : Passes p O masked m n c := fun j l => (h.pass c j (Nat.zero_le _) l).1
theorem Checked.linked (h : Checked p O M m n) (r : Resolved p (O.link c) masked base) : Linked p (O.link c) masked base :=
  (h.passes c).linked h.len (by have := (h.short c).1; omega) (by simp [h.x86]) r

theorem from_eq (h : Passes p O o m n c) (j) (lt : j < n) : (O.link c).bytes.drop (O.labels.getD (m * j) 0) = (O.from c j).drop (if j = 0 then O.labels.getD 0 0 else 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 (h j (by omega))
    have := (Option.ite_none_right_eq_some.1 a).1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq] at this
    obtain ⟨z, hz, le, l⟩ := this.resolve_left (by omega)
    have lt' := (List.getElem?_eq_some_iff.1 hz).1
    rw [← l, ← List.drop_drop, ih (by omega), List.drop_drop, Nat.add_sub_cancel' le, Object.from,
      List.drop_eq_getElem_cons (l := O.pieces.zipIdx) (by simpa using lt'), List.flatMap_cons]
    simp only [List.getElem_zipIdx, Nat.zero_add, (List.getElem?_eq_some_iff.1 hz).2, List.drop_left]; rfl
theorem asks_at {V : List Byte} : ∀ (xs : List Instr) (ps : List Nat) i, asks M xs ps i (V.drop (ps.headD 0)) = true → ∀ j x, xs[j]? = some x → j + 1 < ps.length →
    (∀ k ≤ j, ps.getD k 0 ≤ ps.getD (k + 1) 0) → match Link.decode false (V.drop (ps.getD j 0)) with
      | some y => (∀ f ∈ needs (V.drop (ps.getD j 0)) y.1, M.has (i + j) f = true) ∧ (sem (x.seenBy masked) = some {} → Alike x y.1) | none => x.mn = .s .ud
  | [], _, _, _, _, _, hx, _, _ => by cases hx
  | _ :: _, [], _, _, _, _, _, l, _ | _ :: _, [_], _, _, _, _, _, l, _ => by simp at l
  | y :: xs, a :: b :: ps, i, h, j, x, hx, l, s => by
    simp only [asks, Bool.and_eq_true, List.headD_cons] at h
    cases j with
    | zero =>
      cases hx; have := h.1
      simp only [List.getD_cons_zero, Nat.add_zero]
      split <;> rename_i e <;> simp only [e] at this
      · rw [Bool.and_eq_true] at this; exact ⟨List.all_eq_true.1 this.1, fun q => by simpa [Alike, q, show idle {} = true from is_iff.2 rfl, is_iff, Classical.or_iff_not_imp_left] using this.2⟩
      · split at this <;> first | assumption | cases this
    | succ j =>
      have ab : a ≤ b := s 0 (Nat.zero_le _)
      have := asks_at xs (b :: ps) (i + 1) (by simpa only [List.drop_drop, Nat.add_sub_cancel' ab, List.headD_cons] using h.2) j x hx (by simpa using l) fun k q => s (k + 1) (by omega)
      rwa [Nat.add_right_comm] at this
theorem Checked.at (h : Checked p O M m n) (L : Linked p (O.link c) masked base) (hx : p.code[k]? = some x) (s : sem x ≠ none) :
    ∃ y, X86.decode ((O.link c).bytes.drop (O.labels.getD k 0)) = some y ∧ (∀ f ∈ needs ((O.link c).bytes.drop (O.labels.getD k 0)) y.1, M.has k f = true) ∧ (sem (x.seenBy masked) = some {} → Alike x y.1) := by
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have len := h.len
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at len; simp [len] at lt
  have := Nat.div_add_mod k m; have := Nat.mod_lt k m0
  have jn : k / m < n := Nat.div_lt_of_lt_mul (by omega)
  have w := (h.pass c _ (Nat.zero_le _) jn).2
  rw [wants, ← from_eq (h.passes c) _ jn] at w
  have g (i) : (O.labels.drop (m * (k / m))).getD i 0 = O.labels.getD (m * (k / m) + i) 0 := by simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have := asks_at (V := (O.link c).bytes) _ (O.labels.drop (m * (k / m))) _ (by simpa using w) (k % m) x
    (by rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, ‹m * (k / m) + k % m = k›, hx]) (by rw [List.length_drop, h.ends]; omega)
    fun i q => by rw [g, g]; exact Nat.le_of_lt (L.mono (j := _) (k := m * (k / m) + (i + 1)) (by omega) (by omega)).1
  rw [g, ‹m * (k / m) + k % m = k›] at this
  split at this
  · exact ⟨_, ‹_›, this⟩
  · exact absurd (by unfold sem Instr.effect; rw [this]; exact congrArg _ (ud_none _)) s

theorem has_at {I : Image} {mem : Mem} (hm : I.In base mem) (d : X86.decode (I.bytes.drop a) = some y) (g : ∀ f ∈ needs (I.bytes.drop a) y.1, f.holds σ) : Has σ mem (base + BitVec.ofNat 64 a) := fun i k e f hf => by
  obtain ⟨h0, h1, h2, h3⟩ := decode_take (y := y.1) (n := y.2) d
  have same (k) (hk : k ≤ y.2) : (mem.bytes (base + BitVec.ofNat 64 a) 15).take k = (I.bytes.drop a).take k := List.ext_getElem (by simp [Mem.bytes] at h2 ⊢; omega) fun i p q => by
    simp only [Mem.bytes, List.getElem_take, List.getElem_map, List.getElem_range, List.getElem_drop, at_add]
    exact hm _ _ (List.getElem?_eq_getElem _)
  cases e.symm.trans (h3 _ same (by simpa [Mem.bytes] using h1))
  refine g f ?_
  have := congrArg List.head? (same 1 h0)
  simp only [List.head?_take, Nat.one_ne_zero, if_false] at this
  simpa only [needs, this] using hf

def Vectors (z : List Byte × Dec.EH) : Prop := Isa.X86.evexRows.all (fun r => (r.ins z.1 z.2).mn matches .v _) = true
opaque anyBytes : {z // (∃ x, ¬ Vectors x) → ¬ Vectors z} := have : Nonempty (List Byte × Dec.EH) := ⟨[], ⟨0, 0, 0, 0, 0, false, false, 0, 0, 0, 0, 0, 0⟩⟩; ⟨Classical.epsilon fun x => ¬ Vectors x, Classical.epsilon_spec⟩
theorem vectors (z) : Vectors z := Classical.byContradiction fun h => anyBytes.2 ⟨z, h⟩ (by unfold Vectors; decide +kernel)
theorem nop_needs (d : X86.decode bs = some (y, k)) (h : isNop y = true) : needs bs y = [] := by
  have n : bs.head? ≠ some 0x62 := fun e => by
    obtain ⟨t, rfl⟩ : ∃ t, bs = 0x62 :: t := by cases bs <;> cases e; exact ⟨_, rfl⟩
    obtain ⟨n, m, a⟩ := List.exists_of_findSome?_eq_some d
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := List.mem_range'_1.1 m; omega⟩
    have a := (Option.filter_eq_some_iff.1 a).1
    rw [List.take_succ_cons, look] at a
    split at a
    · rename_i z _
      obtain ⟨r, b, c⟩ := Option.map_eq_some_iff.1 a
      have := List.all_eq_true.1 (vectors (98 :: t.take n, z)) r (List.mem_of_find?_eq_some b)
      cases c; simp only [isNop, Bool.or_eq_true, is_iff] at h
      rcases h with h | h <;> (dsimp only at this; rw [h] at this; cases this)
    · rename_i v _; simp [Dec.vhd] at v
    · rename_i v _ _; simp [Dec.hd, Dec.hdRex] at v; obtain ⟨-, rfl⟩ := v; exact absurd a (by rw [if_pos (.inl rfl)]; nofun)
    · simp [longNops] at a
  simp only [isNop, Bool.or_eq_true, is_iff] at h
  rcases h with rfl | rfl <;> simpa [needs] using n

theorem step_seen {env : Env} (o) (h : Core.step env u s = some (s', e)) : ∃ l, Core.step (env.seenBy o) u s = some (s', { e with leaks := l }) := by
  unfold Core.step at *
  simp only [Env.seenBy]
  cases c : env.code s.rip with
  | none => simp [c] at h
  | some x =>
    cases m : Instr.effect x.1 with
    | none => simp [c, m, sem] at h
    | some μ =>
      obtain ⟨f, g, e1, e2⟩ := step_leaks μ env.sym x.2 u s
      simp only [c, m, sem, effect_seenBy, Option.map_some, e1] at h ⊢
      exact ⟨_, (e2 _ _ _ _ h).2.2⟩
theorem run_seen {env : Env} (o) : ∀ {n u s s' es}, run env n u s = some (s', es) → ∃ es', run (env.seenBy o) n u s = some (s', es') ∧ ∀ e ∈ es', ∃ e₀ ∈ es, ∃ l, e = { e₀ with leaks := l }
  | 0, _, _, _, _, h => by cases h; exact ⟨[], rfl, nofun⟩
  | n + 1, _, _, _, _, h => by
    obtain ⟨s1, e, es', a, b, rfl⟩ := run_succ h
    obtain ⟨l, a⟩ := step_seen o a
    obtain ⟨t, b, q⟩ := run_seen o b
    exact ⟨_ :: t, by simp only [Core.run, a, b], List.forall_mem_cons.2 ⟨⟨e, .head _, l, rfl⟩, fun x m => let ⟨y, k, z⟩ := q x m; ⟨y, .tail _ k, z⟩⟩⟩

theorem inj {I : Image} (L : Linked p I o base) : Inj p (places I base) := fun i hi j hj e => by
  have := L.mono (Nat.lt_succ_self i) hi; have := L.mono (Nat.lt_succ_self j) hj
  have b := congrArg BitVec.toNat ((BitVec.add_right_inj _).1 e)
  simp only [BitVec.toNat_ofNat] at b
  rcases Nat.lt_trichotomy i j with c | c | c
  · have := L.mono c (by omega); omega
  · exact c
  · have := L.mono c (by omega); omega

theorem Goes.mono (h : Goes T o I base μ F s σ es t τ) (k : ∀ e, F e → F' e) : Goes T o I base μ F' s σ es t τ := by
  induction h with
  | done x => exact .done x
  | more a b c d e f g h _ ih => exact .more a b c (k _ d) e f g h ih
/-- The general lemma. -/
theorem takes (h : Checked p O M m n) (r : Resolved p (O.link c) masked base) : Takes p (places (O.link c) base) (fun i => ∀ f, M.has i f = true → f ∈ fs) (On (O.link c) base fs) := by
  intro s may Q G _ hm T σ R H F A
  have L := h.linked r
  obtain ⟨Φ, z, W⟩ := Link.follows L (envOf_loaded (inj L)) rfl
  have x86 : (O.link c).fetch = X86.fetch := by simp [Image.fetch, Object.link, h.x86]
  refine (carry walks (Q := fun t _ => Q t) (o := masked) (by decide) R H (F := fun e => (∀ j < e.size, may e.isStore (e.addr + BitVec.ofNat 64 j)) ∧ Has σ s.mem e.rip)
    (fun e k j hj => A _ _ (k.1 j hj)) (fun u' => ?_) fun _ _ _ _ _ k => And.right k).elim fun τ ⟨s', es, w, q⟩ => ?_
  rotate_left
  · exact ⟨es, τ, s', w.mono fun _ => And.left, q⟩
  obtain ⟨u, W⟩ := W u' s hm
  obtain ⟨k, s', es, a, ⟨q, ke⟩, ins⟩ := G u
  have live := (sub_run (G := fun i => ∃ x, p.code[i]? = some x ∧ sem x ≠ none) (inj L) (fun i x hx => (Classical.em _).imp_right fun q => ⟨hx, x, hx, q⟩) a).2
  obtain ⟨es', a', same⟩ := run_seen masked a
  obtain ⟨b, runs⟩ := W k s' es' a' fun e he => by
    obtain ⟨e, m, l, rfl⟩ := same e he
    obtain ⟨i, x, hx, -, ri⟩ := ins e m
    refine ⟨fun st j lt w => ?_, i, (List.getElem?_eq_some_iff.1 hx).1, ri⟩
    have c1 := A _ _ (ke e m _ w)
    rw [show e.isStore = true from st, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at c1
    obtain ⟨pg, p1, p2⟩ := c1
    obtain ⟨pg', p3, p4⟩ := (H j (by omega)).2
    cases p1.symm.trans p3
    exact (T.wr _ _ p1 p2).2.1 p4
  refine ⟨_, s', _, x86 ▸ b, q, fun e he => (mem_expand z he).elim (fun m => ?_) fun w => ?_⟩
  · obtain ⟨e, m', l, rfl⟩ := same e m
    refine ⟨⟨ke e m', ?_⟩, runs _ m⟩
    obtain ⟨i, x, hx, g, ri⟩ := ins e m'
    obtain ⟨j, y, hy, ⟨v, hv, sv⟩, rj⟩ := live e m'
    obtain rfl := inj L i (List.getElem?_eq_some_iff.1 hx).1 j (List.getElem?_eq_some_iff.1 hy).1 (ri.symm.trans rj)
    obtain ⟨d, d1, d2, -⟩ := h.at L hv sv
    show Has σ s.mem e.rip
    rw [ri]; exact has_at hm d1 fun f hf => F f (g f (d2 f hf))
  · obtain ⟨w0, -, w1, a, y, n, w2, w3, w4⟩ := w
    have a64 : (O.link c).a64 = false := h.x86
    rw [a64] at w3 w4
    refine ⟨⟨fun j hj => absurd hj (by omega), w2 ▸ has_at hm w3 fun f hf => ?_⟩, w1⟩
    rw [nop_needs w3 (w4.resolve_right (nomatch ·.1)).1] at hf; cases hf

/-- No instruction of K needs a feature outside fs. -/
def within (K : Nat) (fs : List Need) (M : Masks) : Bool := M.all fun z => fs.contains z.1 || K &&& z.2 == 0
theorem takes' {k : Nat} (h : Checked p O M m n) (r : Resolved p (O.link c) masked base) (f : within k fs M = true) : Takes p (places (O.link c) base) (k.testBit · = true) (On (O.link c) base fs) :=
  (takes h r).mono fun i _ _ g x hx => by
    obtain ⟨z, a, b⟩ := List.any_eq_true.1 hx
    simp only [Bool.and_eq_true, beq_iff_eq] at b
    have := List.all_eq_true.1 f z a
    simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at this
    exact b.1 ▸ this.resolve_right fun e => by simpa [g, b.2] using congrArg (·.testBit i) e
/-- For theorems on q, which is p with traps in some places. -/
theorem carries {k : Nat} (h : Checked p O M m n) (r : Resolved p (O.link c) masked base) (s : subOk k.testBit q p = true) (f : within k fs M = true) :
    Loaded (envOf q (places (O.link c) base)) q ∧ Carries1 (envOf q (places (O.link c) base)) (On (O.link c) base fs) :=
  have L := inj (h.linked r)
  ⟨envOf_loaded (L.sub s), (takes' h r f).sub L (sub_of s)⟩
theorem near (h : Checked p O M m n) (r : Resolved p (O.link c) masked base) (low : base.toNat < 2 ^ 47) (i) (hi : i < p.code.length) :
    (places (O.link c) base (.code i)).toNat = base.toNat + O.labels.getD i 0 ∧ O.labels.getD i 0 ≤ (O.link c).bytes.length ∧ (O.link c).bytes.length ≤ 2 ^ 20 := by
  have ⟨_, _⟩ := h.short c
  have : O.labels.getD i 0 ≤ O.labels.getD (p.code.length - 1) 0 := if e : i = p.code.length - 1 then e ▸ Nat.le_refl _ else Nat.le_of_lt ((h.linked r).mono (by omega) (by omega)).1
  simp only [places, Image.symbols, Object.link, BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega
theorem Checked.marked (h : Checked p O M m n) (r : Resolved p (O.link c) masked base) : Marked p (O.link c) := fun k x hx e =>
  let ⟨y, a, _, b⟩ := h.at (h.linked r) hx fun q => by simp only [sem, effect_seenBy, Option.map_eq_none_iff] at q e; rw [q] at e; cases e
  ⟨y.1, y.2, a, b e⟩
def landsOk (C : Cut) (O : Object) (n : Nat) (c : Choice) (k : Nat) : Bool := let m := C.t * C.r; let a := labelAt m C.labels (m * (k / m)); let b := labelAt m C.labels k
  k / m < n && a ≤ b && ((C.bytes O c (k / m)).drop (b - a)).take 4 == [0xf3, 0x0f, 0x1e, 0xfa]
theorem Checked.lands {C : Cut} (h : Checked p O M m n) (f : C.Fits p O ∧ C.t * C.r = m) (e : landsOk C O n c k = true) : Lands (O.link c) k := by
  have g := labelAt_eq (Bool.and_eq_true_iff.1 f.1.2.2).2
  simp only [landsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← g, ← f.1.2.1, f.1.bytes] at e
  rw [f.2, ← from_eq (h.passes c) _ e.1.1, List.drop_drop, Nat.add_sub_cancel' e.1.2] at e
  exact e.2

def flags : List (Loc × Nat) := (Loc.mxcsr, 2 ^ 16) :: [Loc.cf, Loc.zf, Loc.sf, Loc.of].map (·, 2)
theorem admits {I : Image} (small : I.bytes.length ≤ 2 ^ 20) : Admits (Ready I 0 fs) (2 ^ 20) (fun a => I.bytes.getD a.toNat 0) flags := fun s may low M bits => by
  obtain ⟨σ, R, N⟩ := witness s (fun l h => bits (l, 2) (.tail _ (List.mem_map_of_mem (f := (·, 2)) h))) (bits _ (.head _))
  have pg (va : W) (h : va.toNat < 2 ^ 21) : twoBlocks.at va = some ⟨0x40000000 + 4096 * (va.toNat / 4096), true, false, true⟩ := if_pos (by omega)
  have pg' (va : W) (h : 2 ^ 21 ≤ va.toNat) (h' : va.toNat < 2 ^ 22) : twoBlocks.at va = some ⟨0x40000000 + 4096 * (va.toNat / 4096), true, true, false⟩ := (if_neg (by omega)).trans (if_pos (by omega))
  have t k (l : k < 2 ^ 21) : (0 + BitVec.ofNat 64 k : W).toNat = k := by simp; omega
  refine ⟨fun k w hw => ?_, twoBlocks, σ, R, fun k l => ⟨⟨_, pg _ (by rw [t k (by omega)]; omega), rfl⟩, _, pg _ (by rw [t k (by omega)]; omega), rfl⟩, fun f _ => N f, fun st a m => ?_⟩
  · have l := (List.getElem?_eq_some_iff.1 hw).1
    rw [M _ (by rw [t k (by omega)]; omega)]
    simp only [t k (by omega), List.getD, hw, Option.getD_some]
  · have := low st a m
    by_cases c : a.toNat < 2 ^ 21
    · cases st; (exact ⟨_, pg a c, rfl⟩); (have := this.2 rfl; omega)
    · cases st <;> exact ⟨_, pg' a (by omega) this.1, rfl⟩
theorem spotted {l : List Nat} {h} (e : l.length = O.data.length) (j) : places (O.link (fun j => .ofNat 64 (l.getD j 0), h)) 0 (.data j) = .ofNat 64 (l.getD j 0) := by
  simp only [places, Image.symbols, Object.link, BitVec.zero_add, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx]
  cases q : O.data[j]? with
  | none => rw [List.getElem?_eq_none (e ▸ List.getElem?_eq_none_iff.1 q)]; rfl
  | some _ => simp
theorem away_of {I : Image} (h : I.bytes.length ≤ 2 ^ 20) : Away I 0 (2 ^ 21) := ⟨by decide, .inr (by rw [show (0 : W).toNat = 0 from rfl, show (2 ^ 21 : W).toNat = 2 ^ 21 from rfl]; omega)⟩

end SailX86
