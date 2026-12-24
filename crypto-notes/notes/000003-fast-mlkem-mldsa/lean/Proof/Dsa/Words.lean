import Proof.Dsa.Nodes
/-! # Streams, counters and masks among the atoms -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa Top NistP.Edge
open Spec.Keccak (little sponge absorbBlock permute lanes zero)
variable [π : Perm]

variable {T : Target} {P : Params} {M : List Nat → Meaning} {s : S} {τ : List Bytes}

def good (s : S) (x : Str) : Bool := x.solid && x.below s.n

variable {π}

theorem good_ok (h : Ok T P M τ s) {x} (e : good s x = true) : x.solid = true ∧ x.below τ.length = true := by
  simpa [good, h.n] using e

theorem length_bytes (x : Str) : (x.bytes τ).length = x.len := by simp [Str.bytes]

theorem same_bytes {ρ x b} (m : Mt (τ ++ ρ) x b) (sx : x.solid = true) (bx : x.below τ.length = true) : x.bytes τ = b := by
  rw [m.eq sx, Str.bytes_mono bx]

variable [π]

/-- A candidate for the first block of the sponge from which x comes. -/
def base (s : S) (x : Str) : Str :=
  let first (k : Nat) : Str := match s.ext k with | some (.inl (.perm a _)) => a | _ => []
  match s.ext (atomOf x) with
  | some (.inl (.after k _)) => first k
  | _ => first (atomOf x)

/-- A candidate for all that was absorbed. -/
def absorbed (s : S) : Nat → Str → Str
  | 0, _ => []
  | d + 1, x => match s.ext (atomOf x) with
    | some (.inl (.perm a b)) => if b = nothing then a.take 136 else absorbed s d a ++ b.take 136
    | _ => []

/-- x is the output of SHAKE on msg from position lo on. -/
def streams (s : S) (rate : Nat) (msg x : Str) (lo : Nat) : Bool :=
  good s msg && good s x && ((s.xof rate msg (lo + x.len)).1.drop lo).norm == x

variable {π}

theorem streams_ok (h : Ok T P M τ s) {rate msg x lo} (h0 : 0 < rate) (hr : rate ≤ 200) (e : streams s rate msg x lo = true) :
    x.bytes τ = bytesAt (sponge rate 0x1f (msg.bytes τ)) lo x.len ∧ msg.below τ.length = true ∧ x.below τ.length = true ∧ x.solid = true := by
  simp only [streams, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨a, b⟩, e⟩ := e
  obtain ⟨a1, a2⟩ := good_ok h a
  obtain ⟨b1, b2⟩ := good_ok h b
  obtain ⟨ρ, _, m⟩ := h.xof h0 hr (.of a2 a1) (lo + x.len)
  have := (m.drop lo).norm
  rw [e, ← bytesAt_zero, bytesAt_add, List.drop_left' (by simp [bytesAt]), Nat.zero_add] at this
  exact ⟨same_bytes this b1 b2, a2, b2, b1⟩

theorem hashes_ok (h : Ok T P M τ s) {msg x} (e : streams s 136 msg x 0 = true) : x.bytes τ = H (msg.bytes τ) x.len := by
  rw [(streams_ok h (by decide) (by decide) e).1, bytesAt_zero]; rfl

/-! ## Words -/

variable [π]

def isU64 (t : Ty) : Bool := t.bits == 64 && !t.signed && t.wraps

def binOf (s : S) (x : Str) : Option (NistP.Edge.Op × Ty × Str × Str) :=
  match s.tab.get (atomOf x) with
  | some ⟨.bin o t a b, _⟩ => if x = atom (atomOf x) 8 then some (o, t, a, b) else none
  | _ => none

variable {π}

theorem nat_lt (x : Str) : x.nat τ < 2 ^ (8 * x.len) := by rw [← length_bytes (τ := τ)]; exact little_lt _

theorem little_word' (r : Nat) : little (word r) = r % 2 ^ 64 := little_range r 8

theorem binOf_ok (h : Ok T P M τ s) {x o t a b} (e : binOf s x = some (o, t, a, b)) :
    (∃ r, o.eval t (a.nat τ) (b.nat τ) = some r ∧ x.nat τ = r % 2 ^ 64) ∧ a.below τ.length = true ∧ b.below τ.length = true := by
  unfold binOf at e
  split at e
  · split at e <;> cases e
    obtain ⟨l, k⟩ := h.tab _ _ ‹_›
    obtain ⟨r, e1, e2⟩ := k.sat
    have q : x = atom (atomOf x) 8 := ‹_›
    generalize atomOf x = c at *
    subst q
    refine ⟨⟨r, e1, ?_⟩, by simpa [Node.below] using k.below⟩
    rw [atom, Str.nat, bytes_seg (by rw [e2]; simp [word]), e2, part, List.drop_zero, List.take_of_length_le (by simp [word]), little_word']
  · cases e

theorem add_u64 {t : Ty} (u : isU64 t = true) {a b r : Nat} (e : NistP.Edge.Op.eval .add t a b = some r) : r = (a + b) % 2 ^ 64 := by
  simp only [isU64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at u
  simp only [NistP.Edge.Op.eval, Ty.fit, Ty.val, Ty.pat, u.1.1, u.1.2, u.2, Bool.false_eq_true, false_and, ite_false, true_or, ite_true,
    Option.some.injEq] at e
  omega

theorem sub_u64 {t : Ty} (u : isU64 t = true) {a b r : Nat} (e : NistP.Edge.Op.eval .sub t a b = some r) :
    r = (a + (2 ^ 64 - b % 2 ^ 64)) % 2 ^ 64 := by
  simp only [isU64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at u
  simp only [NistP.Edge.Op.eval, Ty.fit, Ty.val, Ty.pat, u.1.1, u.1.2, u.2, Bool.false_eq_true, false_and, ite_false, true_or, ite_true,
    Option.some.injEq] at e
  omega

variable [π]

/-- x as a word plus a constant, looking through at most d sums. -/
def lin (s : S) : Nat → Str → Str × Nat
  | _, [.const v 8] => (const 0 8, v)
  | 0, x => (x, 0)
  | d + 1, x => match binOf s x with
    | some (.add, t, y, [.const c 8]) => if isU64 t then let r := lin s d y; (r.1, (r.2 + c) % 2 ^ 64) else (x, 0)
    | some (.sub, t, y, [.const c 8]) => if isU64 t then let r := lin s d y; (r.1, (r.2 + (2 ^ 64 - c % 2 ^ 64)) % 2 ^ 64) else (x, 0)
    | _ => (x, 0)

variable {π}

theorem nat_c8 (v : Nat) : Str.nat τ [.const v 8] = v % 2 ^ 64 := nat_const v 8

theorem lin_ok (h : Ok T P M τ s) (d : Nat) (x : Str) : x.nat τ % 2 ^ 64 = ((lin s d x).1.nat τ + (lin s d x).2) % 2 ^ 64 := by
  fun_induction lin s d x with
  | case1 => simp [nat_c8, const]
  | case2 => rfl
  | case3 d x _ t y c e u r ih =>
    obtain ⟨⟨w, a, b⟩, -⟩ := binOf_ok h e
    have := add_u64 u a
    rw [nat_c8] at this; simp only [r] at *; omega
  | case5 d x _ t y c e u r ih =>
    obtain ⟨⟨w, a, b⟩, -⟩ := binOf_ok h e
    have := sub_u64 u a
    rw [nat_c8] at this; simp only [r] at *; omega
  | _ => rfl

variable [π]

def isTail (s : S) (t κ : Str) (c : Nat) : Bool :=
  t.len == 8 && (
  (match t with | [.const v 8] => κ == const 0 8 && v % 2 ^ 64 == tailWord c | _ => false) ||
  factOf s t 8 == some (.tailw c, [κ]) ||
  match binOf s t with
  | some (.or, _, y, [.const 0x1f0000 8]) => match binOf s y with
    | some (.and, _, z, [.const 0xffff 8]) => let r := lin s 80 z; r.1 == κ && r.2 % 65536 == c % 65536
    | _ => y.len == 8 && lin s 80 y == (κ, c) && Nat.blt c 8192 &&
      (recall s fun | .link, xs => if strAt xs 1 = κ then some () else none | _, _ => none).isSome
  | _ => false)

def strip (s : S) (t : Str) : Str :=
  match binOf s t with
  | some (.or, _, y, [.const 0 8]) => y
  | _ => t

/-- t is the word after ρ″ in the seed of mask κ + c. -/
def tailIs (s : S) (t κ : Str) (c : Nat) : Bool := t.len == 8 && isTail s (strip s t) κ c

/-- A candidate for c modulo 65536. -/
def tailOf (s : S) (t : Str) : Nat :=
  let t := strip s t
  match t, factOf s t 8, binOf s t with
  | [.const v 8], _, _ => v % 65536
  | _, some (.tailw c, _), _ => c % 65536
  | _, _, some x => match binOf s x.2.2.1 with
    | some (.and, _, z, _) => (lin s 80 z).2 % 65536
    | _ => (lin s 80 x.2.2.1).2 % 65536
  | _, _, _ => 0

variable {π}

theorem isTail_ok (h : Ok T P M τ s) {t κ c} (e : isTail s t κ c = true) : t.bytes τ = integerToBytes (tailWord (κ.nat τ + c)) 8 := by
  simp only [isTail, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at e
  have lt := nat_lt (τ := τ) t
  rw [e.1] at lt
  refine eq_of_little (by simp [length_bytes, e.1]) ?_
  rw [little_integerToBytes, Nat.mod_eq_of_lt (by unfold tailWord; omega), ← Str.nat]
  rcases e.2 with (e | e) | e
  · split at e
    · simp only [Bool.and_eq_true, beq_iff_eq] at e; rw [nat_c8, e.2, e.1, const, nat_c8]; simp
    · cases e
  · obtain ⟨b, m, -, -, k⟩ := factOf_ok h e
    rw [Str.nat, k (by simp [show b = _ from m, word]), show b = _ from m, little_word']
    exact Nat.mod_eq_of_lt (by unfold tailWord; omega)
  · split at e
    · split at e
      · rename_i e1 _ _ z e2
        obtain ⟨⟨r, a, b⟩, -⟩ := binOf_ok h e1
        obtain ⟨⟨r', a', b'⟩, -⟩ := binOf_ok h e2
        simp only [Bool.and_eq_true, beq_iff_eq] at e
        have l := lin_ok h 80 z
        simp only [NistP.Edge.Op.eval, Option.some.injEq, nat_c8] at a a'
        rw [show 65535 % 2 ^ 64 = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at a'
        have lo : r' % 2 ^ 64 < 2 ^ 16 := by omega
        rw [b', show 2031616 % 2 ^ 64 = 2 ^ 16 * 31 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt lo] at a
        rw [e.1] at l; unfold tailWord; omega
      · rename_i y e1 _ _
        obtain ⟨⟨r, a, b⟩, -⟩ := binOf_ok h e1
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, Option.isSome_iff_exists] at e
        obtain ⟨⟨⟨ly, l2⟩, lc⟩, _, q⟩ := e
        obtain ⟨op, xs, q, k, -⟩ := recall_ok h q
        split at q
        · split at q <;> cases q
          have k : κ.nat τ < 8192 := by have := k.2.2; rwa [vals_at, ‹strAt xs 1 = κ›] at this
          have l := lin_ok h 80 y
          have ly' := nat_lt (τ := τ) y
          rw [l2] at l; rw [ly] at ly'
          dsimp only at l
          have lo : y.nat τ < 2 ^ 16 := by omega
          simp only [NistP.Edge.Op.eval, Option.some.injEq, nat_c8] at a
          rw [show 2031616 % 2 ^ 64 = 2 ^ 16 * 31 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt lo] at a
          unfold tailWord; omega
        · cases q
    · cases e

theorem tailIs_ok (h : Ok T P M τ s) {t κ c} (e : tailIs s t κ c = true) : t.bytes τ = integerToBytes (tailWord (κ.nat τ + c)) 8 := by
  simp only [tailIs, Bool.and_eq_true, beq_iff_eq] at e
  have k := isTail_ok h e.2
  unfold strip at k
  split at k
  · obtain ⟨⟨r, a, b⟩, -⟩ := binOf_ok h ‹_›
    simp only [NistP.Edge.Op.eval, Option.some.injEq, nat_c8, Nat.zero_mod, Nat.or_zero] at a
    refine eq_of_little (by simp [length_bytes, e.1]) ?_
    rw [← Str.nat, b, ← a, Str.nat, k, little_integerToBytes, Nat.mod_mod]
  · exact k

/-! ## Masks -/

variable [π]

def seedBlock (ρ t : Bytes) : Bytes := ρ ++ t ++ List.replicate 63 0 ++ [0x80]
def seedStr (ρ t : Str) : Str := (ρ ++ t ++ const 0 63 ++ const 0x80 1).norm

/-- The state from which block d of the mask number v is read. -/
def maskState (ρ : Bytes) (v d : Nat) : Spec.Keccak.State :=
  Nat.repeat permute d (absorbBlock zero (seedBlock ρ (integerToBytes (tailWord v) 8)))

def stateFor (s : S) (ρ t : Str) : Nat → Str × S
  | 0 => s.absorb nothing (seedStr ρ t)
  | d + 1 => let x := stateFor s ρ t d; x.2.absorb x.1 []

variable {π}

theorem mt_nothing : Mt τ nothing (stateBytes zero) := by
  rw [show stateBytes zero = List.replicate 200 0 by decide +kernel, ← bytes_nothing (τ := τ)]; exact .of rfl rfl

theorem length_mask (ρ v) : ∀ d, (maskState ρ v d).length = 25
  | 0 => by rw [maskState, Nat.repeat, absorbBlock]; exact length_permute _
  | _ + 1 => by rw [maskState, Nat.repeat]; exact length_permute _

theorem stateFor_ok (h : Ok T P M τ s) {ρ t r v} (m1 : Mt τ ρ r) (m2 : Mt τ t (integerToBytes (tailWord v) 8)) : ∀ d,
    ∃ ε, Ok T P M (τ ++ ε) (stateFor s ρ t d).2 ∧ Mt (τ ++ ε) (stateFor s ρ t d).1 (stateBytes (maskState r v d))
  | 0 => by
    have z : Mt τ (const 0 63) (List.replicate 63 0) := Mt.const 0 63
    have o : Mt τ (const 0x80 1) [0x80] := Mt.const 0x80 1
    rw [maskState, Nat.repeat, seedBlock]
    exact h.absorb (by decide) mt_nothing (((m1.append m2).append z).append o).norm
  | d + 1 => by
    obtain ⟨ε, h1, k⟩ := stateFor_ok h m1 m2 d
    obtain ⟨ε', h2, k'⟩ := h1.absorb (length_mask ..) k .nil
    rw [absorb_nil (length_mask ..), List.append_assoc] at k'
    rw [maskState, Nat.repeat, ← maskState]
    exact ⟨ε ++ ε', by rwa [← List.append_assoc], k'⟩

theorem seed_eq {ρ : Bytes} (l : ρ.length = 64) (v : Nat) :
    Spec.Keccak.absorb 136 (Spec.Keccak.pad 136 0x1f (ρ ++ integerToBytes v 2)) = maskState ρ v 0 := by
  have t : integerToBytes (tailWord v) 8 = integerToBytes v 2 ++ [0x1f, 0, 0, 0, 0, 0] := by
    simp only [integerToBytes, tailWord, List.cons_append, List.nil_append]
    rw [show (v % 65536 + 2031616) % 256 = v % 256 by omega, show (v % 65536 + 2031616) / 256 % 256 = v / 256 % 256 by omega,
      show (v % 65536 + 2031616) / 256 / 256 = 31 by omega]; rfl
  have p : Spec.Keccak.pad 136 0x1f (ρ ++ integerToBytes v 2) = seedBlock ρ (integerToBytes (tailWord v) 8) := by
    rw [Spec.Keccak.pad, seedBlock, t]; simp [l]
  have n : (seedBlock ρ (integerToBytes (tailWord v) 8)).length = 136 := by simp [seedBlock, l]
  rw [p, Spec.Keccak.absorb, n]
  simp [maskState, Nat.repeat, List.take_of_length_le (Nat.le_of_eq n)]

variable [π]

/-- x is the mask number κ + c. -/
def maskIs (s : S) (ρ κ : Str) (c : Nat) (x : Str) : Bool :=
  let t := sub (base s x) 64 8
  let a := stateFor s ρ t 0
  good s ρ && ρ.len == 64 && good s t && good s x && tailIs s t κ c && (a.2.squeeze 136 a.1 x.len).1 == x

variable {π}

theorem maskIs_ok (h : Ok T P M τ s) {ρ κ c x} (e : maskIs s ρ κ c x = true) :
    x.bytes τ = H (ρ.bytes τ ++ integerToBytes (κ.nat τ + c) 2) x.len := by
  simp only [maskIs, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨a, l⟩, b⟩, g⟩, t⟩, e⟩ := e
  obtain ⟨ε, h1, m⟩ := stateFor_ok h (.of (good_ok h a).2 (good_ok h a).1) (tailIs_ok h t ▸ Mt.of (good_ok h b).2 (good_ok h b).1) 0
  obtain ⟨ε', -, m'⟩ := h1.squeeze (rate := 136) (by decide) (by decide) (length_mask ..) m x.len
  rw [e, List.append_assoc, ← seed_eq (by rw [length_bytes, l])] at m'
  exact same_bytes m' (good_ok h g).1 (good_ok h g).2

end PQ.Dsa
