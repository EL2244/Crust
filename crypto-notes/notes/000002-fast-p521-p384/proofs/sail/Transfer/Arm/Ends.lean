import SailArm.Calls
import SailArm.Pac
import Isa.LinkFast
import Compose.Met
/-! # Sail as the processor of a contract -/
noncomputable section
namespace SailArm.Code
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Compose
open Isa.Link hiding iter step_rip Linked Row

/-! ## Statements (trusted) -/

/-- The address is below 2^55, and neither in the code nor the one behind it. -/
def Away (I : Isa.Image) (base a : W) : Prop := a.toNat < 2 ^ 55 ∧ I.bytes.length < (a - base).toNat
/-- Sail takes steps from σ to τ.  Each begins in the code and ends at EL0 with the settings, system registers and tables as they were; Sail reads and writes bytes of may only, and changes no others. -/
def Walk (T : Setup) (I : Isa.Image) (base : W) (may : May) (σ τ : St) : Prop := ∃ n, sailSteps n σ = .ok () τ ∧ ∀ k ≤ n, ∃ ρ l, sailSteps k σ = .ok () ρ ∧ (k < n → (get ρ _PC - base).toNat < I.bytes.length) ∧
  Sys T ρ ∧ Same T σ ρ ∧ ρ.accesses = σ.accesses ++ l ∧ (∀ x ∈ l, ∃ a, may x.2 a ∧ x.1 = T.pa a) ∧ ∀ a, (∀ x, may true x → a ≠ T.pa x) → ρ.mem[a]? = σ.mem[a]?
/-- The code lies in memory, the processor has the features fs, and the pages give the bytes of may. -/
structure Ready (T : Setup) (I : Isa.Image) (base : W) (fs : List Need) (m : Mem) (may : May) (σ : St) : Prop where
  code : I.In base m
  hosts : Hosts I base T
  has : ∀ f ∈ fs, f.holds T σ
  pages : ∀ st a, may st a → T.can (if st then (·.w) else (·.r)) a
/-- Sail walks from any state related to s to one related to a state with Q, outside the code.  What Q says of bits above 128 of vectors and above 16 of predicates is not said of Sail. -/
def On (I : Isa.Image) (base : W) (fs : List Need) : Cpu := fun s may Q => (∀ t, Q t → Away I base t.rip) →
  ∀ T σ, Rel T s σ → Ready T I base fs s.mem may σ → ∃ τ t, Walk T I base may σ τ ∧ Rel T t τ ∧ Q t
/-- The premises of On on the first state -/
def Starts (I : Isa.Image) (base : W) (fs : List Need) (s : State) (may : May) : Prop := ∃ T σ, Rel T s σ ∧ Ready T I base fs s.mem may σ
/-- The code starts at a multiple of 4 below 2^54, and the holes hold adrp and add, or nop and adr, for what the text names. -/
def Placed (p : Program) (I : Isa.Image) (base : W) : Prop := base.toNat % 4 = 0 ∧ Resolved p I [] base ∧ base.toNat < 2 ^ 54
/-- Where the text has an instruction without effect, such as a barrier, the words have the same, but for the level of a prefetch; nop may be bti c, paciasp or autiasp. -/
def Marked (p : Program) (I : Isa.Image) : Prop := ∀ (k : Nat) (x : Instr), p.code[k]? = some x → Core.sem (x.seenBy []) = some {} →
  ∃ y, Link.decode true (I.bytes.drop (I.labels.getD k 0)) = some (y, 4) ∧ y.mn = x.mn
abbrev places (I : Isa.Image) (base : W) : Sym → W := (I.symbols base).sym

/-! ## Proofs -/

def word : List Byte → BitVec 32 | a :: b :: c :: d :: _ => d ++ c ++ b ++ a | _ => 0
/-- A test of the instruction i, its word and the number of its bytes -/
abbrev Test := Nat → Instr → BitVec 32 → Nat → Bool
def paired (x : Instr) (n : Nat) : Bool := match x.mn, x.ops with | .a (.adr _), [.mem { sym := some _, .. }] => 8 ≤ n | _, _ => false
def asks (t : Test) : List Instr → List Nat → Nat → List Byte → Bool
  | x :: xs, a :: b :: ps, i, ws => (paired x (b - a) || t i x (word ws) (b - a)) && asks t xs (b :: ps) (i + 1) (ws.drop (b - a))
  | _, _, _, _ => true
def wants (p : Program) (O : Object) (t : Test) (m : Nat) (c : Choice) (j : Nat) : Bool :=
  asks t ((p.code.drop (m * j)).take m) (O.labels.drop (m * j)) (m * j) ((O.from c j).drop (if j = 0 then O.labels.getD 0 0 else 0))
def Piece (p : Program) (O : Object) (t : Test) (m n : Nat) (c : Choice) (j : Nat) : Prop := (piece p O [] m n c j).isSome = true ∧ wants p O t m c j = true
def Part (p : Program) (O : Object) (t : Test) (m n a b : Nat) (c : Choice) : Prop := ∀ j, a ≤ j → j < b → Piece p O t m n c j
def partK (C : Cut) (O : Object) (t : Test) (n : Nat) (c : Choice) (j : Nat) : Bool := (Cut.piece.k C O [] n c j).isSome && asks t (C.code j) (C.places j) (C.t * C.r * j) (Cut.bytes.k C O c j)
theorem Part.nil : Part p O t m n a a c := fun _ x y => absurd x (Nat.not_le.2 y)
theorem Part.more {C : Cut} (h : Part p O t m n a b c) (f : C.Fits p O ∧ C.t * C.r = m) (k : partK C O t n c b = true) : Part p O t m n a (b + 1) c := fun j x y =>
  if e : j = b then e ▸ by rw [partK, Cut.piece.k_eq, Cut.bytes.k_eq, f.1.piece, f.1.code, f.1.places, f.1.bytes, f.2, Bool.and_eq_true] at k; exact k else h j x (by omega)
theorem shut {C : Cut} (f : C.Fits p O ∧ C.t * C.r = m) (k : Cut.pieceOk.k C O [] n c j = true) : pieceOk p O [] m n c j = true := by rwa [Cut.pieceOk.k_eq, f.1.pieceOk, f.2] at k
theorem Part.join (h : Part p O t m n a b c) (k : Part p O t m n b d c) : Part p O t m n a d c := fun j x y => if e : j < b then h j x e else k j (by omega) y
/-- A trap that ends the text has no word. -/
def Short (p : Program) (O : Object) (c : Choice) : Prop := ((O.link c).bytes.length < 2 ^ 20 ∧ O.labels.getD (p.code.length - 1) 0 ≤ (O.link c).bytes.length) ∧ (O.link c).bytes.length % 4 = 0 ∧
  (O.labels.getD (p.code.length - 1) 0 < (O.link c).bytes.length ∨ (p.code[p.code.length - 1]?.bind Core.sem).isNone = true)
def shortOk (p : Program) (O : Object) (c : Choice) : Bool := let n := (O.link c).bytes.foldl (fun n _ => n + 1) 0; let a := O.labels.getD (p.code.length - 1) 0
  Nat.blt n (2 ^ 20) && Nat.ble a n && (n % 4 == 0 && (Nat.blt a n || (p.code[p.code.length - 1]?.bind Core.sem).isNone))
theorem Short.of (h : shortOk p O c = true) : Short p O c := by simpa only [shortOk, Short, List.foldl_add_const, Nat.one_mul, Nat.zero_add, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] using h
structure Checked (p : Program) (O : Object) (t : Test) (m n : Nat) : Prop where
  a64 : O.a64 = true
  len : p.code.length ≤ m * n
  ends : O.labels.length = p.code.length + 1
  pass : ∀ c, Part p O t m n 0 n c
  short : ∀ c, Short p O c

variable {p : Program} {O : Object} {t : Test} {m n : Nat} {c : Choice} {base : W} {T : Setup} {I : Isa.Image}
theorem Checked.passes (h : Checked p O t m n) (c) : Passes p O [] m n c := fun j l => (h.pass c j (Nat.zero_le _) l).1
theorem Checked.linked (h : Checked p O t m n) (r : Placed p (O.link c) base) : Link.Linked p (O.link c) [] base :=
  (h.passes c).linked h.len (by have := (h.short c).1.1; omega) (fun _ => r.1) r.2.1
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
theorem asks_at {V : List Byte} : ∀ (xs : List Instr) (ps : List Nat) i, asks t xs ps i (V.drop (ps.headD 0)) = true → ∀ j x, xs[j]? = some x → j + 1 < ps.length →
    (∀ k ≤ j, ps.getD k 0 ≤ ps.getD (k + 1) 0) → (paired x (ps.getD (j + 1) 0 - ps.getD j 0) || t (i + j) x (word (V.drop (ps.getD j 0))) (ps.getD (j + 1) 0 - ps.getD j 0)) = true
  | [], _, _, _, _, _, hx, _, _ => by cases hx
  | _ :: _, [], _, _, _, _, _, l, _ | _ :: _, [_], _, _, _, _, _, l, _ => by simp at l
  | y :: xs, a :: b :: ps, i, h, j, x, hx, l, s => by
    simp only [asks, Bool.and_eq_true, List.headD_cons] at h
    cases j with
    | zero => cases hx; exact h.1
    | succ j =>
      have ab : a ≤ b := s 0 (Nat.zero_le _)
      have := asks_at xs (b :: ps) (i + 1) (by simpa only [List.drop_drop, Nat.add_sub_cancel' ab, List.headD_cons] using h.2) j x hx (by simpa using l) fun k q => s (k + 1) (by omega)
      rwa [Nat.add_right_comm] at this
def wordAt (O : Object) (c : Choice) (k : Nat) : BitVec 32 := word ((O.link c).bytes.drop (O.labels.getD k 0))
def size (O : Object) (k : Nat) : Nat := O.labels.getD (k + 1) 0 - O.labels.getD k 0
theorem Checked.piece (h : Checked p O t m n) (hx : p.code[k]? = some x) : k / m < n ∧ m * (k / m) + k % m = k ∧ k % m < m := by
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have len := h.len
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at len; simp [len] at lt
  exact ⟨Nat.div_lt_of_lt_mul (by omega), Nat.div_add_mod k m, Nat.mod_lt k m0⟩
theorem Checked.at (h : Checked p O t m n) (r : Placed p (O.link c) base) (hx : p.code[k]? = some x) : (paired x (size O k) || t k x (wordAt O c k) (size O k)) = true := by
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨jn, e, _⟩ := h.piece hx
  have w := (h.pass c _ (Nat.zero_le _) jn).2
  rw [wants, ← from_eq (h.passes c) _ jn] at w
  have g (i) : (O.labels.drop (m * (k / m))).getD i 0 = O.labels.getD (m * (k / m) + i) 0 := by simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have := asks_at (V := (O.link c).bytes) _ (O.labels.drop (m * (k / m))) _ (by simpa using w) (k % m) x
    (by rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, e, hx]) (by rw [List.length_drop, h.ends]; omega)
    fun i q => by rw [g, g]; exact Nat.le_of_lt ((h.linked r).mono (j := _) (k := m * (k / m) + (i + 1)) (by omega) (by omega)).1
  rwa [g, g, ← Nat.add_assoc, e] at this

/-! adrp, adr and add need nothing -/
def every : List Need := [.dit, .sb, .sve2, .noPac, .noBti, .aes, .pmull, .sha3, .dot, .vl128]
def orr : Nat := number% Decode.rows.findIdx (·.value == 0x04603000#32)
set_option maxRecDepth 100000 in
theorem orr_row : Decode.rows[orr]? = some ⟨0xffe0fc00#32, 0x04603000#32, fun w => Decode.Form.zOrr (w.extractLsb' 16 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)⟩ := rfl
def Light (w : BitVec 32) : Prop := Decode.rows.zipIdx.all (fun (r, k) => k == orr || every.all (fun f => (patterns f).all fun q => never' r.mask r.value q.1 q.2) || !((r.read w).ins matches .adrp _ | .adr _ | .addsub ..)) = true
opaque anyWord : {z // (∃ x, ¬ Light x) → ¬ Light z} := ⟨Classical.epsilon fun x => ¬ Light x, Classical.epsilon_spec⟩
theorem light (z) : Light z := Classical.byContradiction fun h => anyWord.2 ⟨z, h⟩ (by unfold Light; decide +kernel)
theorem decode_word (d : Link.decode true ws = some (y, k)) : A64.decode (word ws) = some y ∧ k = 4 ∧ 4 ≤ ws.length := by
  unfold Link.decode at d; rw [if_pos rfl] at d; split at d
  · obtain ⟨_, a, b⟩ := Option.map_eq_some_iff.1 d; cases b; exact ⟨a, rfl, by simp⟩
  · cases d
theorem no_needs (d : A64.decode w = some y) (h : ∃ i, y.mn = .a i ∧ (i matches .adrp _ | .adr _ | .addsub ..) = true) : needs w = [] := by
  obtain ⟨r, a, rfl⟩ := Option.map_eq_some_iff.1 d
  obtain ⟨_, b, h⟩ := h; cases b
  have k := List.find?_some a
  obtain ⟨j, m⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some a)
  have := List.all_eq_true.1 (light w) (r, j) (List.mem_zipIdx_iff_getElem?.2 m)
  simp only [h, Bool.not_true, Bool.or_false, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this k
  replace this := this.resolve_left fun e => by
    cases (e ▸ m).symm.trans orr_row
    simp only [Decode.Form.zOrr] at h; split at h <;> rename_i q <;> first | (split at q <;> cases q) | cases h
  refine List.filter_eq_nil_iff.2 fun f hf z => ?_
  obtain ⟨q, u, v⟩ := List.any_eq_true.1 z
  exact never_ne k.1 (this f hf q u) (beq_iff_eq.1 v)
theorem calm_needs (h : calm true ws = true) (four : 4 ≤ ws.length) : needs (word ws) = [] := by
  obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ := ws <;> simp at four
  simp only [calm, Bool.not_true, Bool.false_or, Bool.or_eq_true, is_iff, List.take, List.cons.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, -⟩ <;> simp only [word] <;> decide
theorem pair_needs (a64 : I.a64 = true) (h : row I o x a b ws = some l) (g : ∀ z ∈ l, z.Holds I base) (q : paired x (b - a) = true) : needs (word (I.bytes.drop a)) = [] := by
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
  unfold paired at q
  split at q
  · rename_i e1 e2
    simp only [e1, e2, a64, Bool.true_and, show a + 8 ≤ b by simp at q; omega, decide_true, if_true] at h
    cases (Option.ite_none_right_eq_some.1 h).2
    obtain ⟨_, _, d, -⟩ | ⟨_, d, q, -⟩ := g _ (.head _)
    · exact no_needs (decode_word d).1 ⟨_, rfl, rfl⟩
    · exact calm_needs q (decode_word d).2.2
  · cases q

theorem code_same (a : CodeAt T pc w σ) (b : CodeAt T pc w' σ) : w = w' := by
  ext i hi
  have := congrArg (·.getLsbD (i % 8)) (Option.some.inj ((a.2.2 (i / 8) (by omega)).symm.trans (b.2.2 (i / 8) (by omega))))
  simpa [BitVec.getLsbD_extractLsb', Nat.mod_lt, Nat.div_add_mod, ← BitVec.getLsbD_eq_getElem] using this
theorem runs_near (H : Hosts I base T) (l : a < I.bytes.length) : (base + BitVec.ofNat 64 a - base).toNat < I.bytes.length := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; have := H.1; omega
theorem code_at {mem : Mem} (hm : I.In base mem) (M : MemRel T mem σ) (H : Hosts I base T) (l : a + 4 ≤ I.bytes.length) (al : (base + BitVec.ofNat 64 a).toNat % 4 = 0) :
    CodeAt T (base + BitVec.ofNat 64 a) (word (I.bytes.drop a)) σ := by
  have h := H.2 (base + BitVec.ofNat 64 a) (runs_near H (by omega))
  have g (j : Nat) (hj : j < 4) : mem (base + BitVec.ofNat 64 a + BitVec.ofNat 64 j) = I.bytes[a + j]'(by omega) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ _ (List.getElem?_eq_getElem _)
  have := fetched M al h.1 h.2
  rw [show (3 : W) = BitVec.ofNat 64 3 from rfl, show (2 : W) = BitVec.ofNat 64 2 from rfl, show (1 : W) = BitVec.ofNat 64 1 from rfl, g 3 (by omega), g 2 (by omega), g 1 (by omega),
    show mem (base + BitVec.ofNat 64 a) = _ from by simpa using g 0 (by omega)] at this
  rwa [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
theorem has_at {mem : Mem} (hm : I.In base mem) (M : MemRel T mem σ) (H : Hosts I base T) (l : a + 4 ≤ I.bytes.length) (g : ∀ f ∈ needs (word (I.bytes.drop a)), f.holds T σ) :
    Has T σ (base + BitVec.ofNat 64 a) := fun _ c => code_same (code_at hm M H l c.1) c ▸ g

theorem Walk.refl (h : Sys T σ) : Walk T I base may σ σ := ⟨0, rfl, fun k l => ⟨σ, [], by cases Nat.le_zero.1 l; rfl, fun h => by omega, h, .refl, by simp, nofun, fun _ _ => rfl⟩⟩
theorem Walk.trans (a : Walk T I base may σ τ) (b : Walk T I base may τ υ) : Walk T I base may σ υ := by
  obtain ⟨n, a, a'⟩ := a; obtain ⟨k, b, b'⟩ := b
  refine ⟨n + k, sailSteps_add a b, fun j l => ?_⟩
  by_cases c : j < n
  · obtain ⟨ρ, x, h1, h2, h3⟩ := a' j (by omega); exact ⟨ρ, x, h1, fun _ => h2 c, h3⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    obtain ⟨_, x, e, -, -, s, x1, x2, x3⟩ := a' n (Nat.le_refl _)
    cases a.symm.trans e
    obtain ⟨ρ, y, h1, h2, h3, h4, h5, h6, h7⟩ := b' j (by omega)
    exact ⟨ρ, x ++ y, sailSteps_add a h1, fun _ => h2 (by omega), h3, s.trans h4, by rw [h5, x1, List.append_assoc], List.forall_mem_append.2 ⟨x2, h6⟩, fun a h => (h7 a h).trans (x3 a h)⟩
theorem Walk.same (a : Walk T I base may σ τ) : Same T σ τ := by
  obtain ⟨n, a, a'⟩ := a; obtain ⟨_, _, e, -, -, s, -⟩ := a' n (Nat.le_refl _); cases a.symm.trans e; exact s
/-- A step without access -/
theorem Walk.one (h : Sys T σ) (pc : (get σ _PC - base).toNat < I.bytes.length) (a : sailStep σ = .ok () τ) (h' : Sys T τ) (F : Frame T ⟨r, 0, 0, false, []⟩ σ τ) (S : Same T σ τ) (K : Touched T ⟨r, 0, 0, false, []⟩ σ τ) :
    Walk T I base may σ τ := ⟨1, sailSteps_one a, fun k l => by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact ⟨σ, [], rfl, fun _ => pc, h, .refl, by simp, nofun, fun _ _ => rfl⟩
  · exact ⟨τ, [], sailSteps_one a, fun h => by omega, h', S, K, nofun, fun a _ => F a nofun⟩⟩

theorem step_seen {env : Env} (o) (h : Core.step env u s = some (s', e)) : ∃ l, Core.step (env.seenBy o) u s = some (s', { e with leaks := l }) := by
  unfold Core.step at *
  simp only [Env.seenBy]
  cases c : env.code s.rip with
  | none => simp [c] at h
  | some x =>
    cases m : Instr.effect x.1 with
    | none => simp [c, m, Core.sem] at h
    | some μ =>
      obtain ⟨f, g, e1, e2⟩ := step_leaks μ env.sym x.2 u s
      simp only [c, m, Core.sem, effect_seenBy, Option.map_some, e1] at h ⊢
      exact ⟨_, (e2 _ _ _ _ h).2.2⟩
theorem inj (L : Link.Linked p I o base) : Inj p (places I base) := fun i hi j hj e => by
  have := L.mono (Nat.lt_succ_self i) hi; have := L.mono (Nat.lt_succ_self j) hj
  have b := congrArg BitVec.toNat ((BitVec.add_right_inj _).1 e)
  simp only [BitVec.toNat_ofNat] at b
  rcases Nat.lt_trichotomy i j with c | c | c
  · have := L.mono c (by omega); omega
  · exact c
  · have := L.mono c (by omega); omega
theorem Checked.room (h : Checked p O t m n) (r : Placed p (O.link c) base) (hi : i < p.code.length) : O.labels.getD i 0 ≤ (O.link c).bytes.length ∧ (i + 1 < p.code.length → O.labels.getD i 0 < (O.link c).bytes.length) := by
  have := (h.short c).1.2
  by_cases e : i = p.code.length - 1
  · exact ⟨e ▸ this, by omega⟩
  · have : O.labels.getD i 0 < O.labels.getD (p.code.length - 1) 0 := ((h.linked r).mono (j := i) (k := p.code.length - 1) (by omega) (by omega)).1
    omega
theorem Checked.four (h : Checked p O t m n) (r : Placed p (O.link c) base) (H : Hosts (O.link c) base T) (hx : p.code[i]? = some x) (sx : Core.sem x = some ν) (al : (base + BitVec.ofNat 64 (O.labels.getD i 0)).toNat % 4 = 0) :
    O.labels.getD i 0 + 4 ≤ (O.link c).bytes.length := by
  have hi := (List.getElem?_eq_some_iff.1 hx).1
  have : O.labels.getD i 0 < (O.link c).bytes.length := if e : i = p.code.length - 1 then e ▸ (h.short c).2.2.resolve_right (by simp [← e, hx, sx]) else (h.room r hi).2 (by omega)
  have := H.1; have := r.1; have := (h.short c).2.1
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at al; omega
theorem Checked.low (h : Checked p O t m n) (r : Placed p (O.link c) base) (hi : i < p.code.length) : (places (O.link c) base (.code i)).toNat < 2 ^ 55 := by
  have := h.room r hi; have := r.2.2; have := (h.short c).1.1
  show (base + BitVec.ofNat 64 (O.labels.getD i 0)).toNat < _
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- What holds of Sail on the way from σ₀ -/
def Along (T : Setup) (I : Isa.Image) (base : W) (may : May) (σ₀ : St) (s : State) (σ : St) : Prop := Rel T s σ ∧ I.In base s.mem ∧ Walk T I base may σ₀ σ
/-- The word of instruction i needs only fs. -/
def Within (p : Program) (t : Test) (fs : List Need) (i : Nat) : Prop := ∀ x w k, p.code[i]? = some x → t i x w k = true → ∀ f ∈ needs w, f ∈ fs
/-- The general lemma. -/
theorem Checked.step (h : Checked p O t m n) (r : Placed p (O.link c) base) (Y : Ready T (O.link c) base fs μ may σ₀) (A : Along T (O.link c) base may σ₀ s σ) :
    ∃ u, ∀ i x, Compose.Does p (places (O.link c) base) i u s x → Within p t fs i → Compose.Keeps may [x.2] → x.1.rip.toNat < 2 ^ 55 → ∃ τ, Along T (O.link c) base may σ₀ x.1 τ := by
  obtain ⟨R, hm, W0⟩ := A
  have L := h.linked r
  have H := Y.hosts
  obtain ⟨Φ, z, W⟩ := Link.follows L (envOf_loaded (inj L)) rfl
  have a64 : (O.link c).a64 = true := h.a64
  obtain ⟨u', F⟩ := SailArm.follows T [] s σ R
  obtain ⟨u, W⟩ := W u' s hm
  refine ⟨u 0, fun i ⟨s1, e⟩ D g ke lo => ?_⟩
  have ri : e.rip = _ := D.rip
  obtain ⟨l, st⟩ := step_seen [] (D.step (env := envOf p _) (envOf_loaded (inj L)))
  obtain ⟨x, ν, hx, sr, sx, sy⟩ := D
  have hi := (List.getElem?_eq_some_iff.1 hx).1
  have k1 := ke e (.head _)
  have ms : Misses (O.link c) base e := fun st j lt w => by
    have c1 := Y.pages _ _ (k1 _ w)
    rw [st, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at c1
    obtain ⟨pg, p1, p2⟩ := c1
    obtain ⟨pg', p3, p4⟩ := (H.2 _ (runs_near H lt)).2
    cases p1.symm.trans p3
    exact (T.wr _ _ p1 p2).2.1 p4
  obtain ⟨b, runs⟩ := W 1 s1 [{ e with leaks := l }] (by simp only [run, st]) (List.forall_mem_singleton.2 ⟨ms, i, hi, ri⟩)
  rw [show (O.link c).fetch = A64.fetch by simp [Image.fetch, a64]] at b
  generalize q : expand Φ [{ e with leaks := l }] s1.rip = es at b
  have E (e') (he : e' ∈ es) : (∀ j < e'.size, may e'.isStore (e'.addr + BitVec.ofNat 64 j)) ∧ (O.link c).Runs base e' ∧ Has T σ e'.rip := by
    rcases mem_expand z (q ▸ he) with m | ⟨w0, -, w1, a, y, k, w2, w3, w4⟩
    · cases List.mem_singleton.1 m
      refine ⟨k1, runs _ (.head _), fun w cw => ?_⟩
      obtain ⟨jn, j1, j2⟩ := h.piece hx
      obtain ⟨_, pc⟩ := Option.isSome_iff_exists.1 (h.passes c _ jn)
      obtain ⟨l', -, rw'⟩ := part_row (((h.passes c).part _ jn).trans pc) (k := i) (by omega) (by omega) hx
      rw [show ({ e with leaks := l } : Event).rip = base + BitVec.ofNat 64 (O.labels.getD i 0) from ri] at cw
      refine has_at hm R.mem H (h.four r H hx sx cw.1) (fun f hf => Need.of_same W0.same (Y.has f ?_)) w cw
      rcases Bool.or_eq_true_iff.1 (h.at r hx) with pr | ts
      · exact absurd hf (by rw [show needs (word ((O.link c).bytes.drop (O.labels.getD i 0))) = [] from pair_needs a64 rw' (r.2.1 i x l' hx rw') pr]; nofun)
      · exact g x _ _ hx ts f hf
    · rw [a64] at w3 w4
      obtain ⟨d, -, four⟩ := decode_word w3
      refine ⟨fun j hj => absurd hj (by omega), w1, w2 ▸ has_at hm R.mem H (by simp at four; omega) fun f hf => ?_⟩
      have : needs (word ((O.link c).bytes.drop a)) = [] := by
        rcases w4 with ⟨-, w4⟩ | ⟨-, _, _, rfl | rfl⟩
        · exact calm_needs w4 four
        · exact no_needs d ⟨_, rfl, rfl⟩
        · exact no_needs d ⟨_, rfl, rfl⟩
      rw [this] at hf; cases hf
  have low (e') (he : e' ∈ es) : e'.rip.toNat < 2 ^ 55 := by
    have := (E e' he).2.1; have := H.1; have := e'.rip.isLt
    simp only [Image.Runs, BitVec.toNat_sub] at *; omega
  have go (k) {y} (c1 : runM A64.fetch [] k u' s = some (y, es.take k)) (c2 : y.rip.toNat < 2 ^ 55) := F k y _ c1 c2 fun e' m =>
    let ⟨x1, x2, x3⟩ := E e' (List.mem_of_mem_take m); ⟨fun j hj => Y.pages _ _ (x1 j hj), low e' (List.mem_of_mem_take m), (H.2 _ x2).1, (H.2 _ x2).2, x3⟩
  obtain ⟨τ, a1, a2, -⟩ := go _ (by rwa [List.take_length]) lo
  refine ⟨τ, a2, in_step hm sy ms, W0.trans ⟨_, a1, fun k lk => ?_⟩⟩
  obtain ⟨y, c1, c2⟩ := take_all (G := (·.toNat < 2 ^ 55)) b low lo k lk
  obtain ⟨ρ, b1, b2, b3, b4, b5⟩ := go k c1 c2
  refine ⟨ρ, _, b1, fun lt => ?_, b2.ok, b3, b5, fun x hx => ?_, fun a ha => b4 a fun e' m st j hj => ha _ (st ▸ (E e' (List.mem_of_mem_take m)).1 j hj)⟩
  · obtain ⟨y', d1, d2⟩ := runM_take b k _ (List.getElem?_eq_getElem lt)
    cases c1.symm.trans d1
    rw [b2.pc, d2]; exact (E _ (List.getElem_mem lt)).2.1
  · obtain ⟨e', m, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, (E e' (List.mem_of_mem_take m)).1 j (List.mem_range.1 hj), rfl⟩

theorem Checked.walk (h : Checked p O t m n) (r : Placed p (O.link c) base) (Y : Ready T (O.link c) base fs μ may σ₀) (A : Along T (O.link c) base may σ₀ s σ) :
    ∃ u, ∀ k s' es, run (envOf p (places (O.link c) base)) k u s = some (s', es) → s'.rip.toNat < 2 ^ 55 → Compose.Inside p (places (O.link c) base) (Within p t fs) es → Compose.Keeps may es →
      ∃ τ, Along T (O.link c) base may σ₀ s' τ := by
  obtain ⟨u, H⟩ := follow (runs (envOf p (places (O.link c) base))) (Inv := Along T (O.link c) base may σ₀) (Ok := fun e => Compose.Inside p (places (O.link c) base) (Within p t fs) [e] ∧ Compose.Keeps may [e])
    (G := (·.toNat < 2 ^ 55)) (R := fun _ _ _ => True) (fun e ⟨i, _⟩ => let ⟨_, _, a, _, z⟩ := i e (.head _); z ▸ h.low r (List.getElem?_eq_some_iff.1 a).1)
    (fun s ρ A => let ⟨u, H⟩ := h.step r Y A; ⟨u, fun s1 e a lo ⟨i, k⟩ => by
      obtain ⟨j, D⟩ := step_does a
      obtain ⟨j', _, a', g, z⟩ := i e (.head _)
      have ⟨_, _, b, _⟩ := D
      cases inj (h.linked r) _ (List.getElem?_eq_some_iff.1 b).1 _ (List.getElem?_eq_some_iff.1 a').1 (D.rip.symm.trans z)
      exact (H _ _ D g k lo).imp fun _ q => ⟨q, trivial⟩⟩) A
  exact ⟨u, fun k s' es a b i q => (H k s' es a b fun e he => ⟨List.forall_mem_singleton.2 (i e he), List.forall_mem_singleton.2 (q e he)⟩).imp fun _ x => x.1⟩
theorem takes (h : Checked p O t m n) (r : Placed p (O.link c) base) : Takes p (places (O.link c) base) (Within p t fs) (On (O.link c) base fs) := fun _ _ _ G B _ _ R Y =>
  let ⟨u, H⟩ := h.walk r Y ⟨R, Y.code, .refl R.ok⟩; let ⟨k, s', es, a, ⟨q, ke⟩, i⟩ := G u; let ⟨τ, x⟩ := H k s' es a (B _ q).1 i ke; ⟨τ, s', x.2.2, x.1, q⟩
/-- For theorems on q, which is p with traps in some places. -/
theorem carries {k : Nat} (h : Checked p O t m n) (r : Placed p (O.link c) base) (s : subOk k.testBit q p = true) (f : ∀ i, k.testBit i = true → Within p t fs i) :
    Loaded (envOf q (places (O.link c) base)) q ∧ Carries1 (envOf q (places (O.link c) base)) (On (O.link c) base fs) :=
  have L := inj (h.linked r)
  ⟨envOf_loaded (L.sub s), ((takes h r).mono fun i _ _ => f i).sub L (sub_of s)⟩
/-- The test by masks: bit i of the number of a feature is set if instruction i may need it. -/
def masked (M : List (Need × Nat)) : Test := fun i _ w _ => (needs w).all fun f => M.any fun z => z.1 == f && z.2.testBit i
theorem within_masked {k : Nat} {M} (h : M.all (fun z => fs.contains z.1 || k &&& z.2 == 0) = true) (i) (g : k.testBit i = true) : Within p (masked M) fs i := fun _ _ _ _ a f hf => by
  obtain ⟨z, m, b⟩ := List.any_eq_true.1 (List.all_eq_true.1 a f hf)
  have := List.all_eq_true.1 h z m
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at this b
  exact b.1 ▸ this.resolve_right fun e => by simpa [g, b.2] using congrArg (·.testBit i) e
theorem Checked.marked (h : Checked p O t m n) (c) : Marked p (O.link c) := fun k x hx e => by
  obtain ⟨jn, _, _⟩ := h.piece hx
  obtain ⟨l, q⟩ := Option.isSome_iff_exists.1 (h.passes c _ jn)
  obtain ⟨y, k, a, b⟩ := part_idle (((h.passes c).part _ jn).trans q) (k := k) (by omega) (by omega) hx e
  rw [show (O.link c).a64 = true from h.a64] at a
  exact ⟨y, (decode_word a).2.1 ▸ a, b⟩

def flags : List (Loc × Nat) := [nLoc, zLoc, cLoc, vLoc, ditLoc].map (·, 2)
theorem two_blocks {may : May} {μ : Mem} (small : I.bytes.length < 2 ^ 20) (low : Compose.Low may) (M : ∀ a : W, a.toNat < 2 ^ 20 → μ a = I.bytes.getD a.toNat 0) (F : ∀ f ∈ fs, Need.holds twoBlocks σ f) : Ready twoBlocks I 0 fs μ may σ := by
  have pg (va : W) (h : va.toNat < 2 ^ 21) : twoBlocks.at va = some ⟨0x40000000 + 4096 * (va.toNat / 4096), true, false, true⟩ := if_pos (by omega)
  have pg' (va : W) (h : 2 ^ 21 ≤ va.toNat) (h' : va.toNat < 2 ^ 22) : twoBlocks.at va = some ⟨0x40000000 + 4096 * (va.toNat / 4096), true, true, false⟩ := (if_neg (by omega)).trans (if_pos (by omega))
  refine ⟨fun k w hw => ?_, ⟨by simp; omega, fun a l => ?_⟩, F, fun st a m => ?_⟩
  · have l := (List.getElem?_eq_some_iff.1 hw).1
    have e : (0 + BitVec.ofNat 64 k : W).toNat = k := by simp; omega
    rw [M _ (by omega)]; simp only [e, List.getD, hw, Option.getD_some]
  · have l : a.toNat < 2 ^ 21 := by simp at l; omega
    exact ⟨⟨_, pg a l, rfl⟩, _, pg a l, rfl⟩
  · have := low st a m
    by_cases c : a.toNat < 2 ^ 21
    · cases st; (exact ⟨_, pg a c, rfl⟩); (have := this.2 rfl; omega)
    · cases st <;> exact ⟨_, pg' a (by omega) this.1, rfl⟩
theorem admits (small : I.bytes.length < 2 ^ 20) : Admits (Starts I 0 fs) (2 ^ 20) (fun a => I.bytes.getD a.toNat 0) flags := fun s _ low M bits =>
  let ⟨σ, R, N⟩ := witness s fun l h => bits (l, 2) (List.mem_map_of_mem (f := (·, 2)) h); ⟨twoBlocks, σ, R, two_blocks small low M fun f _ => N f⟩
theorem spotted {l : List Nat} {h} (e : l.length = O.data.length) (j) : places (O.link (fun j => .ofNat 64 (l.getD j 0), h)) 0 (.data j) = .ofNat 64 (l.getD j 0) := by
  simp only [places, Image.symbols, Object.link, BitVec.zero_add, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx]
  cases q : O.data[j]? with
  | none => rw [List.getElem?_eq_none (e ▸ List.getElem?_eq_none_iff.1 q)]; rfl
  | some _ => simp
theorem away_of {a : W} (h : I.bytes.length < 2 ^ 20) (l : 2 ^ 20 ≤ a.toNat) (u : a.toNat < 2 ^ 55) : Away I 0 a := ⟨u, by rw [show a - 0 = a from BitVec.sub_zero a]; omega⟩

end SailArm.Code
