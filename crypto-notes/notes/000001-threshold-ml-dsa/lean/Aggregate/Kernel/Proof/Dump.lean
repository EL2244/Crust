import Aggregate.Kernel.Proof.BytesDefs
import Aggregate.Kernel.Proof.RowsTwin
import Aggregate.Kernel.Statement.Dump
/-! # The packed data are the files of a dump

For a list, the kernel joins the chunks of the data and the lines of the dump into one number each and compares the two. For a placement, it
compares each word of each line with the entry that the data give. -/

namespace Aggregate.Iop.Fidelity.Kernel.Files

open Aggregate.Iop.Fidelity.Tie Aggregate.Kernel

local notation:10 "force_as " T " or_else " z " case_on " n " giving " k => @Nat.rec (fun _ => T) z (fun m _ => k m) (Nat.succ n)
local notation:10 "bool_as " T " case_on " c " if_yes " a " if_no " b => @Bool.rec (fun _ => T) b a c
local notation:35 a " and_then " b:34 => @Bool.rec (fun _ => Bool) false b a

theorem and_then_iff {a b : Bool} : (a and_then b) = true ↔ a = true ∧ b = true := by cases a <;> simp

/-- The last k digits of a number, the highest first. -/
def low (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => low B k (n / B) ++ [n % B]

theorem digits_low {B : Nat} (hB : 1 < B) : ∀ k n, n / B ^ k = 1 → (Nat.digits B n).reverse = 1 :: low B k n
  | 0, n, h => by
    obtain rfl : n = 1 := by simpa using h
    rw [Nat.digits_of_lt B 1 one_ne_zero hB]; rfl
  | k + 1, n, h => by
    have hn : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at h
    rw [Nat.digits_def' hB hn, List.reverse_cons, digits_low hB k (n / B) (by rwa [Nat.div_div_eq_div_mul, ← pow_succ']), low]
    rfl

theorem spell_cons {B k n : Nat} (hB : 1 < B) (h : n / B ^ k = 1) (l : List Nat) :
    spell B (n :: l) = low B k n ++ spell B l := by
  rw [spell, List.flatMap_cons, digits_low hB k n h]; rfl

/-! ## Lists -/

theorem lowBytes_low : ∀ k n, lowBytes k n = (low 256 k n).map UInt8.ofNat
  | 0, _ => rfl
  | k + 1, n => by rw [lowBytes, low, List.map_append, lowBytes_low k]; rfl

theorem lowBytes_join (j a : Nat) : ∀ k b, lowBytes (j + k) (a * 256 ^ k + b % 256 ^ k) = lowBytes j a ++ lowBytes k b
  | 0, b => by simp [lowBytes, Nat.mod_one]
  | k + 1, b => by
    have e : a * 256 ^ (k + 1) + b % 256 ^ (k + 1) = b % 256 + 256 * (a * 256 ^ k + b / 256 % 256 ^ k) := by
      rw [pow_succ', Nat.mod_mul]; ring
    rw [← Nat.add_assoc, lowBytes, lowBytes, e, Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left, Nat.mod_mod,
      Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add, lowBytes_join j a k, List.append_assoc]

theorem lowBytes_mod (k b : Nat) : lowBytes k (b % 256 ^ k) = lowBytes k b := by
  simpa [lowBytes] using lowBytes_join 0 0 k b

noncomputable section

/-- Joins each two neighbours into one chunk. -/
def pairK (cs : List Chunk) : Option Chunk → List Chunk :=
  @List.rec Chunk (fun _ => Option Chunk → List Chunk) (fun h => @Option.rec _ (fun _ => List Chunk) [] (fun a => [a]) h)
    (fun b _ ih h => @Option.rec _ (fun _ => List Chunk) (ih (some b)) (fun a =>
      force_as List Chunk or_else [] case_on Nat.pow (nat_lit 256) b.1 giving fun p =>
      force_as List Chunk or_else [] case_on Nat.add (Nat.mul a.2 p) (Nat.mod b.2 p) giving fun x =>
      force_as List Chunk or_else [] case_on Nat.add a.1 b.1 giving fun k => (k, x) :: ih none) h) cs

def joinK (k : Nat) (cs : List Chunk) : List Chunk := @Nat.rec (fun _ => List Chunk) cs (fun _ ih => pairK ih none) k

/-- The lines as chunks of w bytes, or of r bytes where a line is shorter. -/
def sized (w r : Nat) (lines : List Nat) : List Chunk :=
  @List.rec Nat (fun _ => List Chunk) [] (fun n _ ih =>
    (bool_as Nat case_on Nat.ble (Nat.pow (nat_lit 256) w) n if_yes w if_no r, n) :: ih) lines

def markedK (cs : List Chunk) : Bool :=
  @List.rec Chunk (fun _ => Bool) true (fun c _ ih => Nat.beq (Nat.div c.2 (Nat.pow (nat_lit 256) c.1)) (nat_lit 1) and_then ih) cs

def oneK (cs : List Chunk) (k : Chunk → Bool) : Bool :=
  @List.rec Chunk (fun _ => Bool) false (fun c r _ => @List.rec Chunk (fun _ => Bool) (k c) (fun _ _ _ => false) r) cs

def chunks (S : Src) : List Chunk :=
  (4, 0x54525731) :: S.head :: (S.vals ++ S.nt :: (S.tpls ++ S.nm :: S.segs.flatten))

/-- The chunks and the lines, of w bytes but for one of r bytes, spell the same bytes. The numbers j and k count passes that join neighbours. -/
def sameK (cs : List Chunk) (j : Nat) (lines : List Nat) (w r k : Nat) : Bool :=
  markedK (sized w r lines) and_then oneK (joinK j cs) fun a => oneK (joinK k (sized w r lines)) fun b =>
    Nat.beq a.1 b.1 and_then Nat.beq (Nat.mod a.2 (Nat.pow (nat_lit 256) a.1)) (Nat.mod b.2 (Nat.pow (nat_lit 256) b.1))

end

theorem bytesOf_cons (c : Chunk) (cs : List Chunk) : bytesOf (c :: cs) = lowBytes c.1 c.2 ++ bytesOf cs := List.flatMap_cons

theorem bytesOf_pairK (cs : List Chunk) : ∀ h, bytesOf (pairK cs h) = bytesOf (h.toList ++ cs) := by
  induction cs with
  | nil => rintro (_ | a) <;> rfl
  | cons b cs ih =>
    rintro (_ | a)
    · exact ih (some b)
    · show bytesOf ((a.1 + b.1, a.2 * 256 ^ b.1 + b.2 % 256 ^ b.1) :: pairK cs none) = bytesOf (a :: b :: cs)
      rw [bytesOf_cons, bytesOf_cons, bytesOf_cons, lowBytes_join, ih none, List.append_assoc]; rfl

theorem bytesOf_joinK (cs : List Chunk) : ∀ k, bytesOf (joinK k cs) = bytesOf cs
  | 0 => rfl
  | k + 1 => (bytesOf_pairK (joinK k cs) none).trans (bytesOf_joinK cs k)

theorem bytesOf_sized (w r : Nat) (lines : List Nat) (h : markedK (sized w r lines) = true) :
    bytesOf (sized w r lines) = (spell 256 lines).map UInt8.ofNat := by
  induction lines with
  | nil => rfl
  | cons n l ih =>
    obtain ⟨h₁, h₂⟩ := and_then_iff.1 h
    rw [spell_cons (by decide) (Nat.eq_of_beq_eq_true h₁), List.map_append, ← lowBytes_low, ← ih h₂]
    exact bytesOf_cons _ _

theorem oneK_elim {cs : List Chunk} {k : Chunk → Bool} (h : oneK cs k = true) : ∃ c, cs = [c] ∧ k c = true := by
  rcases cs with _ | ⟨c, _ | _⟩
  exacts [Bool.noConfusion h, ⟨c, rfl, h⟩, Bool.noConfusion h]

theorem same_of {cs lines j w r k} (h : sameK cs j lines w r k = true) : bytesOf cs = (spell 256 lines).map UInt8.ofNat := by
  obtain ⟨m, h⟩ := and_then_iff.1 h
  obtain ⟨a, ha, h⟩ := oneK_elim h
  obtain ⟨b, hb, h⟩ := oneK_elim h
  obtain ⟨e₁, e₂⟩ := and_then_iff.1 h
  have e₁ : a.1 = b.1 := Nat.eq_of_beq_eq_true e₁
  have e₂ : a.2 % 256 ^ a.1 = b.2 % 256 ^ b.1 := Nat.eq_of_beq_eq_true e₂
  rw [← bytesOf_sized w r lines m, ← bytesOf_joinK cs j, ← bytesOf_joinK (sized w r lines) k, ha, hb, bytesOf_cons, bytesOf_cons,
    ← lowBytes_mod a.1, ← lowBytes_mod b.1, e₂, e₁]

/-- If the test passes, the chunks spell the list of the dump. -/
theorem list_eq {S : Src} {d : Dump} {n j w r k} (h : sameK (chunks S) j (d.trw n) w r k = true) : S.bytes = d.list n :=
  (show S.bytes = bytesOf (chunks S) from rfl).trans (same_of h)

/-! ## Placements -/

noncomputable section

/-- Word i of a file that holds the size of an array, its entries, and then the words of `next`. -/
def partK (p : Plc) (next : Nat → Nat) (i : Nat) : Nat :=
  @Nat.rec (fun _ => Nat) p.size (fun j _ => bool_as Nat case_on Nat.ble p.size j
    if_yes (force_as Nat or_else (nat_lit 0) case_on Nat.sub j p.size giving next) if_no atK p j) i

def word (D : Dat) : Nat → Nat :=
  partK D.wire (partK D.unit (partK D.and (partK D.row (partK D.group (partK D.lin fun _ => 0)))))

def words (D : Dat) : Nat :=
  D.wire.size + 1 + (D.unit.size + 1 + (D.and.size + 1 + (D.row.size + 1 + (D.group.size + 1 + (D.lin.size + 1 + 0)))))

/-- The line n holds k words, the values of f from i on. -/
def lineK (f : Nat → Nat) (i k : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun n => Nat.beq n (nat_lit 1)) (fun j ih n =>
    force_as Bool or_else false case_on Nat.add i j giving fun x =>
    Nat.beq (f x) (Nat.mod n (nat_lit 18446744073709551616)) and_then
      (force_as Bool or_else false case_on Nat.div n (nat_lit 18446744073709551616) giving ih)) k

/-- The first c lines hold w words each, the values of f from i on. -/
def linesK (f : Nat → Nat) (w c : Nat) : List Nat → Nat → Bool :=
  @Nat.rec (fun _ => List Nat → Nat → Bool) (fun _ _ => true) (fun _ ih l i =>
    @List.rec Nat (fun _ => Bool) false (fun n r _ =>
      lineK f i w n and_then (force_as Bool or_else false case_on Nat.add i w giving ih r)) l) c

end

theorem lineK_elim {f : Nat → Nat} {i : Nat} : ∀ {k n}, lineK f i k n = true →
    n / (2 ^ 64) ^ k = 1 ∧ low (2 ^ 64) k n = (List.range' i k).map f
  | 0, n, h => ⟨by simpa using Nat.eq_of_beq_eq_true h, rfl⟩
  | k + 1, n, h => by
    obtain ⟨h₁, h₂⟩ := and_then_iff.1 h
    have e : 18446744073709551616 = 2 ^ 64 := by norm_num
    have h₁ : f (i + k) = n % 18446744073709551616 := Nat.eq_of_beq_eq_true h₁
    have h₂ : lineK f i k (n / 18446744073709551616) = true := h₂
    rw [e] at h₁ h₂
    obtain ⟨e₁, e₂⟩ := lineK_elim h₂
    refine ⟨by rwa [pow_succ', ← Nat.div_div_eq_div_mul], ?_⟩
    rw [low, e₂, List.range'_concat, List.map_append, ← h₁, Nat.one_mul]; rfl

theorem linesK_elim {f : Nat → Nat} {w : Nat} : ∀ {c l i}, linesK f w c l i = true →
    spell (2 ^ 64) l = (List.range' i (c * w)).map f ++ spell (2 ^ 64) (l.drop c)
  | 0, l, i, _ => by simp
  | _ + 1, [], _, h => nomatch h
  | c + 1, n :: l, i, h => by
    obtain ⟨h₁, h₂⟩ := and_then_iff.1 h
    obtain ⟨e₁, e₂⟩ := lineK_elim h₁
    rw [spell_cons (by decide) e₁, e₂, linesK_elim (c := c) (l := l) (i := i + w) h₂, List.drop_succ_cons, ← List.append_assoc,
      ← List.map_append, List.range'_append_1, Nat.succ_mul, Nat.add_comm w]

/-- The lines from a on spell the m values of f from i on. -/
def Tail (f : Nat → Nat) (l : List Nat) (a i m : Nat) : Prop := spell (2 ^ 64) (l.drop a) = (List.range' i m).map f

theorem Tail.nil {f l a i} (h : (List.drop a l).isEmpty = true) : Tail f l a i 0 := by
  rw [Tail, List.isEmpty_iff.1 h]; rfl

theorem Tail.step {f l a i w c a' i' m'} (m : Nat) (h : linesK f w c (List.drop a l) i = true) (t : Tail f l a' i' m')
    (e : (Nat.beq a' (a + c) && Nat.beq i' (i + c * w) && Nat.beq m (c * w + m')) = true := by decide +kernel) : Tail f l a i m := by
  simp only [Bool.and_eq_true, Nat.beq_eq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  rw [Tail, linesK_elim h, List.drop_drop, t, ← List.map_append, List.range'_append_1]

theorem array_part (p : Plc) (next : Nat → Nat) (m : Nat) :
    array ((List.range' 0 (p.size + 1 + m)).map (partK p next)) = (p.array, (List.range' 0 m).map next) := by
  have e : (List.range' 0 (p.size + 1 + m)).map (partK p next) = p.size :: (p.array.toList ++ (List.range' 0 m).map next) := by
    apply List.ext_getElem
    · simp [Plc.array]; omega
    · rintro (_ | j) h₁ h₂
      · simp only [List.getElem_map, List.getElem_range']; rfl
      · simp only [List.getElem_map, List.getElem_range', List.getElem_cons_succ, Nat.zero_add, Nat.one_mul]
        show (bool_as Nat case_on Nat.ble p.size j if_yes next (j - p.size) if_no atK p j) = _
        by_cases hj : j < p.size
        · rw [List.getElem_append_left (by simpa [Plc.array] using hj), Bool.eq_false_iff.2 fun h => absurd (Nat.le_of_ble_eq_true h) (by omega)]
          simp [Plc.array, atK_eq]
        · rw [List.getElem_append_right (by simpa [Plc.array] using hj), Nat.ble_eq_true_of_le (by omega)]
          simp [Plc.array]
  have s : p.array.toList.length = p.size := by simp [Plc.array]
  rw [e, array, List.tail_cons, List.headD_cons, List.take_left' s, List.drop_left' s]

/-- If the lines spell the words of the data, the placement of the data is that of the dump. -/
theorem placement_eq {D : Dat} {d : Dump} {n m : Nat} (t : Tail (word D) (d.place n) 0 0 m)
    (e : Nat.beq m (words D) = true := by decide +kernel) : D.cert = d.placement n := by
  obtain rfl := Nat.eq_of_beq_eq_true e
  have t : spell (2 ^ 64) (d.place n) = _ := t
  simp only [Dump.placement, t, word, words, array_part]
  rfl

end Aggregate.Iop.Fidelity.Kernel.Files
