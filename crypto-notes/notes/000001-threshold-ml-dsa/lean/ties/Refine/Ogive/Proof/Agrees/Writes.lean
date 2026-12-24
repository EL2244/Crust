import Refine.Ogive.Statement.Agrees.Chain
import Refine.Ogive.Proof.Agrees.Decodes
import Refine.Ogive.Proof.Halves.Shapes
/-! # What the steps of a chain write into a reply, and what they leave -/
noncomputable section
namespace Refine.Ogive.Chain
open Classical Common
open Rust (le)
open Fips204 (part)

@[simp] theorem H_len (φ : Fns) (f tag parts n) : (φ.H f tag parts n).length = n := by simp [Fns.H, Mldsa.read]
@[simp] theorem link_len (φ : Fns) (G : Link) (tag parts n) : (G.H φ tag parts n).length = n := by simp [Link.H, Mldsa.read]
theorem put_len {out x : Bytes} {a : ℕ} (h : a + x.length ≤ out.length) : (put out a x).length = out.length := by
  simp [put]; omega
theorem put_off {out x : Bytes} {a i : ℕ} (h : a + x.length ≤ out.length) (hi : i < a ∨ a + x.length ≤ i) : (put out a x)[i]? = out[i]? := by
  have l : (out.take a).length = a := by simp; omega
  rcases hi with k | k
  · rw [put, List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt k]
  · rw [put, List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    congr 1; simp; omega
theorem put_on {out x : Bytes} {a n : ℕ} (h : a ≤ out.length) (e : x.length = n) : part (put out a x) a n = x := by
  subst e
  have l : (out.take a).length = a := by simp; omega
  rw [put, Fips204.part, List.append_assoc, List.drop_left' l, List.take_left' rfl]
theorem part_congr {u v : Bytes} {a n : ℕ} (h : ∀ i, a ≤ i → i < a + n → u[i]? = v[i]?) : part u a n = part v a n := by
  refine List.ext_getElem? fun j => ?_
  simp only [Fips204.part, List.getElem?_take, List.getElem?_drop]
  split_ifs with c
  · exact h _ (by omega) (by omega)
  · rfl
theorem bit_congr {u v : Bytes} {e : ℕ} (h : u[e / 8]? = v[e / 8]?) : bitAt u e = bitAt v e := by
  simp only [bitAt, List.getD_eq_getElem?_getD, h]
theorem putBit_len (out : Bytes) (e v) : (putBit out e v).length = out.length := by simp [putBit]
theorem putBit_off (out : Bytes) {e i : ℕ} (v) (h : i ≠ e / 8) : (putBit out e v)[i]? = out[i]? := by
  rw [putBit, List.getElem?_modify]; cases out[i]? <;> simp [h.symm]
theorem flip_cases : ∀ (y : Fin 256) (j k : Fin 8) (v : Bool), (if y.val.testBit j.val = v then y else Fin.ofNat 256 (y.val ^^^ 2 ^ j.val)).val.testBit k.val =
    if k = j then v else y.val.testBit k.val := by decide +kernel
theorem putBit_bit {out : Bytes} {e : ℕ} (h : e / 8 < out.length) (v) (e' : ℕ) :
    bitAt (putBit out e v) e' = if e' = e then v else bitAt out e' := by
  by_cases c : e' / 8 = e / 8
  · have := flip_cases out[e / 8] ⟨e % 8, by omega⟩ ⟨e' % 8, by omega⟩ v
    simp only [bitAt, List.getD_eq_getElem?_getD, c, putBit, List.getElem?_modify, List.getElem?_eq_getElem h, Option.map_eq_map,
      Option.map_some, if_true, Option.getD_some]
    rw [this]
    exact if_congr (by rw [Fin.ext_iff]; dsimp only; omega) rfl rfl
  · rw [bit_congr (putBit_off out v c), if_neg (by rintro rfl; exact c rfl)]
theorem cut_cases : ∀ (y : Fin 256) (j k : Fin 8), k < j → (Fin.ofNat 256 (y.val % 2 ^ j.val)).val.testBit k.val = y.val.testBit k.val := by
  decide +kernel
theorem trim_bit (out : Bytes) {s e : ℕ} (h : e < s) : bitAt (trimBits out s) e = bitAt out e := by
  unfold trimBits
  split; · rfl
  simp only [bitAt, List.getD_eq_getElem?_getD, List.getElem?_modify]
  cases out[e / 8]? with
  | none => rfl
  | some y =>
    by_cases c : s / 8 = e / 8
    · simp only [c, Option.map_eq_map, Option.map_some, if_true, Option.getD_some]
      exact cut_cases y ⟨s % 8, by omega⟩ ⟨e % 8, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
    · simp [c]
theorem trim_part (out : Bytes) {s a : ℕ} (n) (h : (s + 7) / 8 ≤ a) : part (trimBits out s) a n = part out a n := by
  unfold trimBits
  split; · rfl
  refine part_congr fun i hi _ => ?_
  rw [List.getElem?_modify]
  have : s / 8 ≠ i := by omega
  cases out[i]? <;> simp [this]
theorem after_head (head out : Bytes) (j n : ℕ) : part (head ++ out) (head.length + j) n = part out j n := by
  rw [Fips204.part, List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_cancel_left]; rfl
theorem bit_after_head (head out : Bytes) (e : ℕ) : bitAt (head ++ out) (8 * head.length + e) = bitAt out e := by
  simp only [bitAt, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), show (8 * head.length + e) / 8 - head.length = e / 8 by omega,
    show (8 * head.length + e) % 8 = e % 8 by omega]
theorem xor_back {a b : Bytes} (h : b.length ≤ a.length) : xor a (xor a b) = b := by
  refine List.ext_getElem (by simp [xor]; omega) fun i h1 h2 => Fin.ext ?_
  have k (x y : Fin 256) : (x.val ^^^ y.val) % 256 = x.val ^^^ y.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.2 y.2)
  simp only [xor, List.getElem_zipWith, Fin.val_ofNat, k, Nat.xor_xor_cancel_left]
  exact Nat.mod_eq_of_lt b[i].2
theorem unpack_pack {v : List ℕ} (hl : v.length = 640) (hv : ∀ y ∈ v, y < P) : unpack20 (pack 20 v) = some v := by
  have e : (upTo 640 fun p => field (pack 20 v) (20 * p) 20) = v := by
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    have : v[i]! < 2 ^ 20 := by rw [getElem!_pos v i h2]; exact (hv _ (List.getElem_mem h2)).trans (by decide)
    simp only [upTo, List.getElem_map, List.getElem_range, field_pack 20 v h2 this, getElem!_pos v i h2]
  rw [unpack20, e, if_pos hv]

variable (φ : Fns) (g : Group) (x : Pool) (link : Bytes) (l : Listing) (w : List (ℕ × Pick)) (z₀ : Walk)
/-- The walk after t places. -/
def upto (t : ℕ) : Walk := (w.zipIdx.take t).foldl (walk φ g x link l w.length) z₀
variable {w} in
theorem upto_succ {t : ℕ} (h : t < w.length) :
    upto φ g x link l w z₀ (t + 1) = walk φ g x link l w.length (upto φ g x link l w z₀ t) (w[t]!, t) := by
  rw [upto, List.take_add_one, List.foldl_append, List.getElem?_zipIdx, List.getElem?_eq_getElem h, getElem!_pos w t h]
  simp [upto]
/-- The size of a reply, with room for the slot in use. -/
def Room (s : ℕ) (z : Walk) : Prop := z.out.length = (s + 7) / 8 + 32 * s + 1600 * l.slots ∧ z.used ≤ l.slots
theorem responsePart_length (k c) : (responsePart x l k c).length = 1600 :=
  pack20_length (part_length _ (by rw [(respond_shape ..).1]; omega))
section
variable {l} {s t : ℕ} {z : Walk} (k : ℕ) (P : Pick) (ht : t < s) (hz : Room l s z)
include ht hz
/-- One step: what it writes, and what it leaves. -/
theorem step_facts : let z' := walk φ g x link l s z ((k, P), t); let flag := flagAt g x l k P.c
    let pad := bodyPad φ g.τ.form z.ch x.i x.taken
    Room l s z' ∧ z.used ≤ z'.used ∧ (∀ e, e ≠ t → e < s → bitAt z'.out e = bitAt z.out e) ∧
    (∀ i, (s + 7) / 8 ≤ i → i < (s + 7) / 8 + 32 * t ∨ (s + 7) / 8 + 32 * s ≤ i ∧ i < (s + 7) / 8 + 32 * s + 1600 * z.used →
      z'.out[i]? = z.out[i]?) ∧
    (l.slots = 0 ∨ z.used < l.slots → bitAt z'.out t = (flag ^^ bitAt pad 0) ∧
      part z'.out ((s + 7) / 8 + 32 * t) 32 = xor (pad.drop 1) (chainKey φ g.τ.form link l.opened k flag.toNat) ∧
      z'.used = z.used + (if l.slots = 0 then 0 else flag.toNat) ∧
      (0 < l.slots → flag → part z'.out ((s + 7) / 8 + 32 * s + 1600 * z.used) 1600 =
        xor (slotPad φ g.τ.form z.ch (showing φ g.τ.form z.ch (farKeys φ g l k 1)) x.i x.taken) (responsePart x l k P.c))) := by
  obtain ⟨h1, h2⟩ := hz
  simp only [walk]
  generalize flagAt g x l k P.c = flag
  generalize hA : xor ((bodyPad φ g.τ.form z.ch x.i x.taken).drop 1) (chainKey φ g.τ.form link l.opened k flag.toNat) = A
  generalize hB : xor (slotPad φ g.τ.form z.ch (showing φ g.τ.form z.ch (farKeys φ g l k 1)) x.i x.taken) (responsePart x l k P.c) = B
  generalize (flag ^^ bitAt (bodyPad φ g.τ.form z.ch x.i x.taken) 0) = v
  have lA : A.length = 32 := by simp [← hA, bodyPad, chainKey]
  have lB : B.length = 1600 := by simp [← hB, slotPad, responsePart_length]
  have l1 := putBit_len z.out t v
  have l2 : (put (putBit z.out t v) ((s + 7) / 8 + 32 * t) A).length = z.out.length := by rw [put_len (by omega), l1]
  have b2 (e) (he : e < s) : bitAt (put (putBit z.out t v) ((s + 7) / 8 + 32 * t) A) e = if e = t then v else bitAt z.out e := by
    rw [bit_congr (put_off (by omega) (.inl (by omega))), putBit_bit (by omega)]
  have g2 (i) (hi : (s + 7) / 8 ≤ i) (c : i < (s + 7) / 8 + 32 * t ∨ (s + 7) / 8 + 32 * s ≤ i) :
      (put (putBit z.out t v) ((s + 7) / 8 + 32 * t) A)[i]? = z.out[i]? := by
    rw [put_off (by omega) (by omega), putBit_off _ _ (by omega)]
  have p2 : part (put (putBit z.out t v) ((s + 7) / 8 + 32 * t) A) ((s + 7) / 8 + 32 * t) 32 = A := put_on (by omega) lA
  by_cases sent : l.slots = 0 ∨ z.used < l.slots
  swap
  · simp only [sent, decide_false, Bool.false_eq_true, false_and, and_false, if_false]
    exact ⟨⟨h1, h2⟩, le_rfl, fun _ _ _ => trivial, fun _ _ _ => trivial, False.elim⟩
  simp only [sent, decide_true, true_and, if_true, forall_true_left]
  by_cases fills : 0 < l.slots ∧ flag = true
  · have u : z.used < l.slots := by omega
    simp only [if_pos fills]
    refine ⟨⟨by dsimp only; rw [put_len (by omega), l2, h1], u⟩, by omega, fun e he hs => ?_, fun i hi c => ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
    · rw [bit_congr (put_off (by omega) (.inl (by omega))), b2 e hs, if_neg he]
    · rw [put_off (by omega) (by omega), g2 i hi (by omega)]
    · rw [bit_congr (put_off (by omega) (.inl (by omega))), b2 t ht, if_pos rfl]
    · rw [part_congr fun i _ _ => put_off (by omega) (by omega), p2]
    · rw [if_neg (by omega), fills.2]; rfl
    · exact put_on (by omega) lB
  · simp only [if_neg fills]
    refine ⟨⟨by dsimp only; rw [l2, h1], h2⟩, le_rfl, fun e he hs => by rw [b2 e hs, if_neg he], fun i hi c => g2 i hi (by omega),
      by rw [b2 t ht, if_pos rfl], p2, ?_, fun a b => absurd ⟨a, b⟩ fills⟩
    split_ifs with c
    · rfl
    · cases flag
      · rfl
      · exact absurd ⟨by omega, rfl⟩ fills
end
variable {l w z₀} (h₀ : Room l w.length z₀)
include h₀
theorem room_upto : ∀ t ≤ w.length, Room l w.length (upto φ g x link l w z₀ t)
  | 0, _ => h₀
  | t + 1, h => by rw [upto_succ _ _ _ _ _ _ h]; exact (step_facts φ g x link _ _ h (room_upto t (by omega))).1
/-- Later places leave the bits, keys and slots that are written before place t. -/
theorem later {t : ℕ} : ∀ u, t ≤ u → u ≤ w.length → let z := upto φ g x link l w z₀; let s := w.length
    (z t).used ≤ (z u).used ∧ (∀ e < t, bitAt (z u).out e = bitAt (z t).out e) ∧ ∀ i, (s + 7) / 8 ≤ i →
      i < (s + 7) / 8 + 32 * t ∨ (s + 7) / 8 + 32 * s ≤ i ∧ i < (s + 7) / 8 + 32 * s + 1600 * (z t).used → (z u).out[i]? = (z t).out[i]? := by
  intro u h1 h2
  induction u, h1 using Nat.le_induction with
  | base => exact ⟨le_rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | succ u h ih =>
    obtain ⟨a1, a2, a3⟩ := ih (by omega)
    obtain ⟨-, b1, b2, b3, -⟩ := step_facts φ g x link w[u]!.1 w[u]!.2 (t := u) h2 (room_upto φ g x link h₀ u (by omega))
    dsimp only
    rw [upto_succ _ _ _ _ _ _ h2]
    exact ⟨a1.trans b1, fun e he => (b2 e (by omega) (by omega)).trans (a2 e he), fun i hi c => (b3 i hi (by omega)).trans (a3 i hi c)⟩
/-- What the whole reply holds for place t, if its body was sent. -/
theorem reads {t : ℕ} (ht : t < w.length) (sent : l.slots = 0 ∨ (upto φ g x link l w z₀ t).used < l.slots) :
    let z := upto φ g x link l w z₀ t; let s := w.length; let out := trimBits (upto φ g x link l w z₀ s).out s
    let flag := flagAt g x l w[t]!.1 w[t]!.2.c; let pad := bodyPad φ g.τ.form z.ch x.i x.taken
    (bitAt pad 0 ^^ bitAt out t) = flag ∧
    xor (pad.drop 1) (part out ((s + 7) / 8 + 32 * t) 32) = chainKey φ g.τ.form link l.opened w[t]!.1 flag.toNat ∧
    (upto φ g x link l w z₀ (t + 1)).used = z.used + (if l.slots = 0 then 0 else flag.toNat) ∧
    (0 < l.slots → flag → xor (slotPad φ g.τ.form z.ch (showing φ g.τ.form z.ch (farKeys φ g l w[t]!.1 1)) x.i x.taken)
      (part out ((s + 7) / 8 + 32 * s + 1600 * z.used) 1600) = responsePart x l w[t]!.1 w[t]!.2.c) := by
  obtain ⟨-, -, -, -, b⟩ := step_facts φ g x link w[t]!.1 w[t]!.2 ht (room_upto φ g x link h₀ t ht.le)
  obtain ⟨b1, b2, b3, b4⟩ := b sent
  obtain ⟨-, a2, a3⟩ := later φ g x link h₀ (t := t + 1) w.length ht le_rfl
  rw [← upto_succ _ _ _ _ _ _ ht] at b1 b2 b3 b4
  refine ⟨?_, ?_, b3, fun p f => ?_⟩
  · rw [trim_bit _ ht, a2 t (by omega), b1]
    generalize flagAt .. = a; generalize bitAt .. = b
    cases a <;> cases b <;> rfl
  · rw [trim_part _ _ (by omega), part_congr fun i _ _ => a3 i (by omega) (.inl (by omega)), b2, xor_back (by simp [bodyPad, chainKey])]
  · rw [if_neg (by omega), f] at b3
    rw [trim_part _ _ (by omega), part_congr fun i _ k => a3 i (by omega) (.inr ⟨by omega, by rw [b3, Bool.toNat_true, Nat.mul_add, ← Nat.add_assoc]; exact k⟩), b4 p f,
      xor_back (by simp [slotPad, responsePart_length])]
end Refine.Ogive.Chain
