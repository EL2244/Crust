import TCB.Bytes
import Proof.Bytes.Kernel
/-! # From the check of an image to the claims on bytes -/
namespace PQ.Bytes
open Isa Isa.Core Isa.X86 Isa.Link

/-- What the kernel checks of a file. -/
structure Checked (x : Program × Object) : Prop where
  sees : ∀ i ∈ x.1.code, i.sees = observer
  data : x.2.data = x.1.data
  can : ∃ I : Image, I.Possible (Placed x I)
  linked : ∀ (I : Image) base, I.At (Placed x I) base → Linked x.1 I observer base
  barriers : Barriers x

theorem Checked.executes {x} (h : Checked x) : Executes x := ⟨h.can, fun I base hb => by
  have L := h.linked I base hb
  obtain ⟨Φ, z, F⟩ := follows L L.loaded rfl
  refine ⟨by obtain ⟨-, ⟨c, rfl⟩, -⟩ := hb; exact (x.2.data_link c).trans h.data,
    _, L.loaded, rfl, expand Φ, fun _ _ _ k => (mem_expand z k).imp_right fun q => ⟨q.1, q.2.1⟩, fun u s m => ?_⟩
  obtain ⟨u', F⟩ := F u s m
  refine ⟨u', fun s' tr st sp => ?_⟩
  obtain ⟨n, r⟩ := steps_iff.1 st
  rw [← text_seen h.sees] at r
  exact ⟨_, (F n s' tr r fun e he => ⟨fun a k b => Nat.not_lt.2 (sp e he a k b), text_inside r e he⟩).1⟩⟩

/-- Only an instruction that names a symbol leaves something to the linker. -/
theorem row_plain {I o x a b ws l} (n : names x (· matches .data _) = false) (k : ∀ d, x.mn ≠ .a (.adr d)) (h : row I o x a b ws = some l) : l = [] := by
  have one {l} (h : one I o x a b ws = some l) : l = [] := by
    unfold Link.one at h
    split at h; · cases h
    split at h
    · split at h <;> cases h; rfl
    simp only [bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, -, h⟩ := h
    split at h
    · rename_i q; exact absurd (n.symm.trans q) Bool.false_ne_true
    · split at h <;> cases h; rfl
  unfold row at h
  repeat' first | exact one h | (cases h; rfl) | (cases h; done) | exact absurd ‹_› (k _) | split at h

def plain (x : Instr) : Bool := !names x (· matches .data _) && !(x.mn matches .a (.adr _))

/-- `Owed.ok` for the instruction at the byte a, of which ws are the bytes from a on. -/
noncomputable def settled (a : Nat) (ws : List Byte) : Owed → Bool
  | .eq x y => x == y
  | .pair a' d t => a' == a && match decode.k true ws, decode.k true (ws.drop 4) with
    | some ({ ops := [.mem m], .. }, _), some ({ mn := .a (.addsub _ _ _ _ _ (.imm v)), .. }, _) =>
      decode.k true ws == some (adrp d m.disp, 4) && decode.k true (ws.drop 4) == some (addImm d v, 4) && t == ((BitVec.ofNat 64 (a + 4) + m.disp) &&& ~~~0xfff) + v
    | _, _ => false

theorem settled_ok {I : Image} {base : W} {a z} (hb : base.toNat % 4096 = 0) (h : settled a (I.bytes.drop a) z = true) : z.Holds I base := by
  cases z with
  | eq x y => simpa [settled, Owed.Holds] using h
  | pair a' d t =>
    simp only [settled, Bool.and_eq_true, beq_iff_eq, Link.decode.k_eq, List.drop_drop] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    case h_2 => cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨q1, q2⟩, rfl⟩ := h
    refine .inl ⟨_, _, q1, q2, ?_⟩
    rw [BitVec.add_assoc base]; exact ((congrArg (· + _) (page_add _ _ hb)).trans (BitVec.add_assoc ..)).symm

/-- The check of the instructions that name data, in an image whose holes are filled. -/
noncomputable def resolves (I : Image) : List Instr → List Nat → List Byte → Bool
  | [], _, _ => true
  | x :: xs, a :: b :: ps, ws => (plain x || (row.k I observer x a b ws).all (·.all (settled a ws))) && Nat.ble a b && resolves I xs (b :: ps) (ws.drop (b - a))
  | _, _, _ => false

theorem resolves_ok {I : Image} {base : W} (hb : base.toNat % 4096 = 0) : ∀ (xs : List Instr) (ps : List Nat), resolves I xs ps (I.bytes.drop (ps.headD 0)) = true →
    ∀ k x l, xs[k]? = some x → row I observer x (ps.getD k 0) (ps.getD (k + 1) 0) (I.bytes.drop (ps.getD k 0)) = some l → ∀ z ∈ l, z.Holds I base
  | [], _, _, _, _, _, hx, _ => by cases hx
  | _ :: _, [], h, _, _, _, _, _ | _ :: _, [_], h, _, _, _, _, _ => by cases h
  | y :: xs, a :: b :: ps, h, k, x, l, hx, r => by
    simp only [resolves, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, List.headD_cons, row.k_eq] at h
    cases k with
    | succ k =>
      rw [List.drop_drop, show a + (b - a) = b by omega] at h
      exact resolves_ok hb xs (b :: ps) h.2 k x l hx r
    | zero =>
      cases hx
      rcases h.1.1 with n | n
      · simp only [plain, Bool.and_eq_true, Bool.not_eq_true'] at n
        rw [row_plain n.1 (fun d q => by simp [q] at n) r]; nofun
      · rw [show row I observer y a b (I.bytes.drop a) = some l from r, Option.all_some, List.all_eq_true] at n
        exact fun z hz => settled_ok hb (n z hz)

theorem from_eq {p O o m n c} (h : Passes p O o m n c) :
    ∀ j < n, (O.link c).bytes.drop (O.labels.getD (m * j) 0) = (O.from c j).drop (if j = 0 then O.labels.getD 0 0 else 0)
  | 0, _ => rfl
  | j + 1, lt => by
    obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 (h j (by omega))
    have := (Option.ite_none_right_eq_some.1 a).1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq] at this
    obtain ⟨z, hz, le, l⟩ := this.resolve_left (by omega)
    have lt' := (List.getElem?_eq_some_iff.1 hz).1
    rw [← l, ← List.drop_drop, from_eq h j (by omega), List.drop_drop, Nat.add_sub_cancel' le, Object.from,
      List.drop_eq_getElem_cons (l := O.pieces.zipIdx) (by simpa using lt'), List.flatMap_cons]
    simp only [List.getElem_zipIdx, Nat.zero_add, (List.getElem?_eq_some_iff.1 hz).2, List.drop_left]; rfl

/-- What is checked of piece j: it passes whatever the holes hold (`w`), and its holes are resolved by the choice `c`. -/
noncomputable def passes (p : Program) (O : Object) (m n : Nat) (w c : Choice) (j : Nat) : Bool :=
  (piece.k p O observer m n w j).isSome && resolves (O.link c) ((p.code.drop (m * j)).take m) (O.labels.drop (m * j))
    ((O.from c j).drop (if j = 0 then O.labels.getD 0 0 else 0))

theorem Checked.of {p : Program} {O : Object} {m n c} (sees : Watched p) (data : O.data = p.data) (room : fits (O.link c) 4096 = true) (len : p.code.length ≤ m * n)
    (w : Worst (Passes p O observer m n)) (h : ∀ j < n, passes p O m n w.1 c j = true) : Checked (p, O) := by
  simp only [passes, Bool.and_eq_true, piece.k_eq] at h
  have all := w.all fun j lt => (h j lt).1
  have part {k i} (hi : p.code[k]? = some i) : k / m < n ∧ m * (k / m) ≤ k ∧ k < m * (k / m) + m := by
    have lt := (List.getElem?_eq_some_iff.1 hi).1
    have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at len; simp [len] at lt
    have := Nat.div_add_mod k m; have := Nat.mod_lt k m0
    exact ⟨Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le lt len), by omega, by omega⟩
  refine ⟨fun i k => (sees i k).1, data, ⟨O.link c, ?_⟩, fun _ _ ⟨a, ⟨c, e⟩, b, r⟩ => by subst e; exact (all c).linked len (Nat.le_trans (Nat.le_add_left ..) a) b r, fun c k i hi e => ?_⟩
  · obtain ⟨base, _, a, q⟩ := fits_ok room
    refine ⟨base, _, ⟨a.1, ⟨_, rfl⟩, fun _ => by have := a.2; omega, fun k i l hi r => ?_⟩, q⟩
    obtain ⟨lt, a1, a2⟩ := part hi
    generalize k / m = j at lt a1 a2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le a1
    have s := (h j lt).2
    rw [← from_eq (all c) j lt, show O.labels.getD (m * j) 0 = (O.labels.drop (m * j)).headD 0 by simp] at s
    refine resolves_ok a.2 _ _ s d i l (by rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, hi]) ?_
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc, show (O.link c).labels = O.labels from rfl] using r
  · obtain ⟨lt, a1, a2⟩ := part hi
    obtain ⟨l, q⟩ := Option.isSome_iff_exists.1 (all c _ lt)
    exact part_idle (((all c).part _ lt).trans q) a1 a2 hi (by rw [← (sees i (List.mem_of_getElem? hi)).1]; exact e)

theorem Checked.leaf {x} (h : Checked x) : Edge.LeafFetched x := fun _ _ _ _ _ _ ⟨entry, e, v⟩ => ⟨entry, e, fun I can =>
  valid h.sees (List.Subset.refl _) (by obtain ⟨base, -, a, -⟩ := can; exact (h.executes.2 I base a).1) can (h.linked I) fun env l => meets_iff.1 (v env l)⟩

theorem among {objects : List (Program × Object)} {files asm : List Program} (e : objects.map (·.1) = files) (h : ∀ p ∈ asm, p ∈ files) : ∀ p ∈ asm, ∃ O, (p, O) ∈ objects := fun p k => by
  obtain ⟨x, a, rfl⟩ := List.mem_map.1 (e ▸ h p k)
  exact ⟨x.2, a⟩

theorem fetched {B : Build} {objects : List (Program × Object)} {E κ} (all : ∀ p ∈ B.asm, ∃ O, (p, O) ∈ objects) (ex : ∀ x ∈ objects, Executes x)
    (h : B.Runs E κ) : B.Fetched objects E κ := by
  obtain ⟨T, h⟩ := h
  have pick (f : String) : ∃ x : Program × Object, (∃ y ∈ objects, y.1 ∈ B.asm ∧ y.1.labels.lookup f ≠ none) → x ∈ objects ∧ x.1 ∈ B.asm ∧ x.1.labels.lookup f ≠ none := by
    by_cases c : ∃ y ∈ objects, y.1 ∈ B.asm ∧ y.1.labels.lookup f ≠ none
    · exact c.imp fun _ a _ => a
    · exact ⟨(default, ⟨false, [], [], []⟩), fun a => absurd a c⟩
  obtain ⟨x, hx⟩ := Classical.skolem.1 pick
  have each (f : String) (z : Image × W) : ∃ (env : Env) (Φ : List Event → W → List Event), x f ∈ objects → z.1.At (Placed (x f) z.1) z.2 →
      Loaded env (x f).1 ∧ env.sym = (z.1.symbols z.2).sym ∧ (∀ tr r, ∀ e ∈ Φ tr r, e ∈ tr ∨ e.size = 0 ∧ e.leaks = []) ∧ ∀ u s, z.1.In z.2 s.mem →
        ∃ u', ∀ s' tr, PQ.Steps env u' s s' tr → (∀ e ∈ tr, Spares z.1 z.2 e) → Fetches z.1 u s s' (Φ tr s'.rip) := by
    by_cases c : x f ∈ objects ∧ z.1.At (Placed (x f) z.1) z.2
    · obtain ⟨-, env, a, b, Φ, d⟩ := (ex _ c.1).2 _ _ c.2
      exact ⟨env, Φ, fun _ _ => ⟨a, b, d⟩⟩
    · exact ⟨⟨fun _ => none, fun _ => 0⟩, fun _ _ => [], fun a b => absurd ⟨a, b⟩ c⟩
  obtain ⟨env, each⟩ := Classical.skolem.1 fun f => Classical.skolem.1 (each f)
  obtain ⟨Φ, each⟩ := Classical.skolem.1 fun f => Classical.skolem.1 (each f)
  refine ⟨fun f k I base ρ => Φ f (I, base) (T f k { ρ with env := env f (I, base) }) ρ.ret, fun f args m ne r => ?_⟩
  obtain ⟨-, p, hp, entry, look, uniq, run⟩ := h f args m ne r
  obtain ⟨O, hO⟩ := all p hp
  obtain ⟨xi, xa, xl⟩ := hx f ⟨_, hO, hp, by simp [look]⟩
  obtain rfl := (uniq _ xa xl).symm
  refine ⟨x f, xi, xa, entry, look, fun I base ρ s u hb e c m' ap => ?_⟩
  obtain ⟨ld, sy, z, F⟩ := each f (I, base) xi hb
  obtain ⟨u', F⟩ := F u s m'
  have dat := ((ex _ xi).2 _ _ hb).1
  have spot (w) : Frame.spot { ρ with env := env f (I, base) } B.a64 (x f).1 m w = ρ.spot B.a64 I.program m w := by
    cases w <;> simp only [Frame.spot, sy, e, dat]
  obtain ⟨r, er, s', st, q1, q2, q3, q4, q5, q6, q7⟩ := run { ρ with env := env f (I, base) } s u'
    ⟨ld, fun w a k => c.low w a (spot w ▸ k), fun w w' a a' n k k' => c.apart w w' a a' n (spot w ▸ k) (spot w' ▸ k'), c.placed,
      fun j d k => by have := c.data j d (dat ▸ k); rwa [e, ← sy] at this, c.holds, by rw [c.rip, e, ← sy], c.args, c.sp, c.link, c.mxcsr⟩
  refine ⟨r, s', er, (congrArg _ (congrArg _ q1)).mp (F s' _ st fun ev he st k lt => ?_), q1, q2, q3, q4, q5, q6, fun ev he => ?_⟩
  · rcases q7 ev he with o | ⟨w, a, k, a1, a2, a3⟩
    · omega
    · rw [spot] at k
      have := ap w a k (a3 st); have := c.low w a k; have := hb.1; have := ev.addr.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at lt ⊢; omega
  · rcases z _ _ ev he with k | k
    · simpa only [spot] using q7 ev k
    · exact .inl k.1

end PQ.Bytes
