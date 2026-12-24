import Refine.OgiveGame.Proof.Bytes.Halves
/-! # Requests, bodies and frames -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Function
open Common hiding part
open Rust (le number fix)
open Fips204 (part)
open Refine.Mldsa (read)
open _root_.Ogive (Bits Hash Key Salt Word Counts Bodies Seats Seated below Resp pack20)
variable {f : Shape} {Y : Setup f} {s : ℕ}

/-! ## Heads of requests -/
theorem drop_split {b : Bytes} {a n : ℕ} (h : a + n ≤ b.length) : b.drop a = le n (num b a n) ++ b.drop (a + n) := by
  rw [le_num h, part, ← List.drop_drop, List.take_append_drop]
theorem num_of_drop {b y : Bytes} {a n k : ℕ} (hk : k < 256 ^ n) (e : b.drop a = le n k ++ y) : num b a n = k ∧ b.drop (a + n) = y := by
  refine ⟨by rw [← Nat.add_zero a, ← num_drop, e, num_head hk], by rw [← List.drop_drop, e, List.drop_left' (Rust.le_length ..)]⟩
theorem length_of_drop {b y : Bytes} {a : ℕ} (e : b.drop a = y) (h : a ≤ b.length) : b.length = a + y.length := by
  rw [← e, List.length_drop]; omega
theorem take_drop (b : Bytes) (n : ℕ) : b = b.take n ++ b.drop n := (List.take_append_drop n b).symm
theorem asks_first {m kit : ℕ} {coin} {b : Bytes} (h : Asks (Y := Y) 0 s (.first m kit coin) (b.drop 16)) :
    num b 16 1 = m ∧ num b 17 2 = kit ∧ b.drop 19 = joined coin := by
  obtain ⟨-, h1, h2, e⟩ := h
  obtain ⟨a, c⟩ := num_of_drop (n := 1) h1 (e.trans (List.append_assoc ..))
  exact ⟨a, num_of_drop (n := 2) h2 c⟩
theorem asks_later {m kit : ℕ} {told} {b : Bytes} (h : Asks (Y := Y) 0 s (.later m kit told) (b.drop 16)) :
    num b 16 1 = m ∧ num b 17 2 = kit ∧ b.drop 19 = toldBytes s told ∧ told = below s told := by
  obtain ⟨-, h1, h2, t, e⟩ := h
  obtain ⟨a, c⟩ := num_of_drop (n := 1) h1 (e.trans (List.append_assoc ..))
  exact ⟨a, (num_of_drop (n := 2) h2 c).1, (num_of_drop (n := 2) h2 c).2, t⟩
theorem asks_release {k : ℕ} {told} {b : Bytes} (h : Asks (Y := Y) 1 s (.release k told) (b.drop 16)) :
    num b 16 1 = k ∧ b.drop 17 = toldBytes s told ∧ told = below s told := by
  obtain ⟨-, h1, t, e⟩ := h
  exact ⟨(num_of_drop (n := 1) h1 e).1, (num_of_drop (n := 1) h1 e).2, t⟩
theorem first_asks {b : Bytes} (h : 19 ≤ b.length) (l : (b.drop 19).length = 96) :
    ∃ coin, Asks (Y := Y) 0 s (.first (num b 16 1) (num b 17 2) coin) (b.drop 16) := by
  obtain ⟨coin, e⟩ := joined_surj (m := 3) (n := 256) (k := 32) rfl l
  exact ⟨coin, rfl, num_lt .., num_lt .., by rw [e, drop_split (n := 1) (by omega), drop_split (a := 17) (n := 2) (by omega), List.append_assoc]⟩
theorem later_asks (hs : s ≤ 64) {b : Bytes} (h : 19 ≤ b.length) (l : HoldsBits (b.drop 19) (s * Y.ρ.bits)) :
    ∃ told, Asks (Y := Y) 0 s (.later (num b 16 1) (num b 17 2) told) (b.drop 16) := by
  obtain ⟨told, t, e⟩ := told_of_holds hs l
  exact ⟨told, rfl, num_lt .., num_lt .., t, by
    rw [← e, drop_split (n := 1) (by omega), drop_split (a := 17) (n := 2) (by omega), List.append_assoc]⟩
theorem release_asks (hs : s ≤ 64) {b : Bytes} (h : 17 ≤ b.length) (l : HoldsBits (b.drop 17) (s * Y.ρ.bits)) :
    ∃ told, Asks (Y := Y) 1 s (.release (num b 16 1) told) (b.drop 16) := by
  obtain ⟨told, t, e⟩ := told_of_holds hs l
  exact ⟨told, rfl, num_lt .., t, by rw [← e, drop_split (n := 1) (by omega)]⟩
/-- The told values do not depend on the count of places under which their bytes are read. -/
theorem told_across {s' : ℕ} (hs : s ≤ 64) (hs' : s' ≤ 64) {t u : Counts Y.Γ} (ht : t = below s t) (hu : u = below s' u)
    (e : toldBytes s t = toldBytes s' u) : t = u := by
  have val {s : ℕ} (hs : s ≤ 64) {t : Counts Y.Γ} (ht : t = below s t) (k : Fin 64) :
      (t k).val = field (toldBytes s t) (Y.ρ.bits * k) Y.ρ.bits := by
    by_cases c : k.val < s
    · exact (field_toldBytes hs t k c).symm
    · rw [ht, below_of_le _ (by omega), ← ht, ZMod.val_zero]
      refine (sum_eq_zero fun j _ => ?_).symm
      have : s * Y.ρ.bits ≤ Y.ρ.bits * k := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      rw [(toldBytes_holds hs t).2 _ (by omega)]; rfl
  exact funext fun k => ZMod.val_injective (2 ^ Y.ρ.bits) ((val hs ht k).trans (e ▸ (val hs' hu k).symm))
/-- For one number, bytes name one request. -/
theorem asks_unique (h : Y.Fit) {n s' : ℕ} (hs : s ≤ 64) (hs' : s' ≤ 64) {r r' : Ogive.Request Y.Γ} {b : Bytes} (x : Asks n s r b) (y : Asks n s' r' b) :
    r = r' := by
  have pad : b = (zeros 16 ++ b).drop 16 := (List.drop_left' (by simp [zeros])).symm
  rcases r with ⟨m, k, c⟩ | ⟨m, k, t⟩ | ⟨m, t⟩ <;> rcases r' with ⟨m', k', c'⟩ | ⟨m', k', t'⟩ | ⟨m', t'⟩ <;> obtain rfl := x.1 <;>
    (try exact absurd y.1 (by decide)) <;> rw [pad] at x y
  · obtain ⟨rfl, rfl, e⟩ := asks_first x; obtain ⟨rfl, rfl, e'⟩ := asks_first y; rw [joined_injective (e.symm.trans e')]
  · have := toldBytes_length h hs' t'
    rw [← (asks_later y).2.2.1, (asks_first x).2.2, joined_length] at this; omega
  · have := toldBytes_length h hs t
    rw [← (asks_later x).2.2.1, (asks_first y).2.2, joined_length] at this; omega
  · obtain ⟨rfl, rfl, e, a⟩ := asks_later x; obtain ⟨rfl, rfl, e', a'⟩ := asks_later y; rw [told_across hs hs' a a' (e.symm.trans e')]
  · obtain ⟨rfl, e, a⟩ := asks_release x; obtain ⟨rfl, e', a'⟩ := asks_release y; rw [told_across hs hs' a a' (e.symm.trans e')]

/-! ## Bodies -/
theorem flatMap_bits_length {m n k : ℕ} (x : Fin m → Bits n) (h : k ≤ m) : ((first k x).flatMap bits).length = (n + 7) / 8 * k := by
  rw [first_eq_upTo x 0 h, List.flatMap_def, upTo, List.map_map]
  exact flat_length fun _ _ => bits_length _
theorem part_flatMap_bits {m n k c : ℕ} (x : Fin m → Bits n) (h : k ≤ m) (hn : n = 8 * c) (t : Fin m) (ht : t.val < k) :
    part ((first k x).flatMap bits) (c * t) c = bits (x t) := by
  rw [first_eq_upTo x 0 h, List.flatMap_def, upTo, List.map_map]
  exact (part_upTo (fun _ _ => by simp; omega) ht).trans (by simp)
theorem bodyBytes_length {w : ℕ} (hs : s ≤ 64) (hw : w ≤ 8) (x : Bodies) : (bodyBytes s w x).length = (s + 7) / 8 + 32 * s + 1600 * w := by
  rw [bodyBytes, List.length_append, List.length_append, bitString_length, first_length _ hs, flatMap_bits_length _ hs, flatMap_bits_length _ hw]
theorem bodyBytes_below (w : ℕ) (x : Bodies) : bodyBytes s w (below s x.1, below s x.2.1, below w x.2.2) = bodyBytes s w x := by
  simp only [bodyBytes, first_below]
  rw [first_congr (y := fun k => decide (x.1 k = 1)) fun k hk => by simp only [below_of_lt _ hk]]

/-! ## Names and streams -/
theorem pidIn_eq {K : Keeper} {id : Bytes} {x : Pool} {pid : Hash} (h : K.pools.find? (·.id = id) = some x) (e : x.pid = bits pid) :
    pidIn K id = pid := by rw [pidIn, h, Option.elim, e, hashOf_bits]
theorem read_shake (g : Y.Tables) (x : Bytes) {n : ℕ} (h : n ≤ 256) : read ((shake g).h x) 0 n = take n (g (.inl x)) :=
  List.ext_getElem (by simp only [Mldsa.read, take, List.length_ofFn, List.length_take]; omega) fun i a _ => by
    have : i < 256 := by simp only [Mldsa.read, List.length_ofFn] at a; omega
    simp only [Mldsa.read, take, List.getElem_ofFn, List.getElem_take, Nat.zero_add]
    exact dif_pos this
theorem fips_shake (g : Y.Tables) (x : Bytes) : @fips (shake g) x = g (.inl x) := funext fun i => dif_pos i.2
/-- A frame fixes its parts. -/
theorem parts_inj : ∀ {p q : List Bytes}, (∀ x ∈ p, x.length < 2 ^ 64) → (∀ x ∈ q, x.length < 2 ^ 64) →
    (p.flatMap fun x => le 8 x.length ++ x) = (q.flatMap fun x => le 8 x.length ++ x) → p = q
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e | _ :: _, [], _, _, e => by have := congrArg List.length e; simp at this
  | x :: p, y :: q, hp, hq, e => by
    simp only [List.flatMap_cons, List.append_assoc] at e
    obtain ⟨a, b⟩ := List.append_inj e (by simp)
    obtain ⟨rfl, d⟩ := List.append_inj b (le_inj (n := 8) (hp x (.head _)) (hq y (.head _)) a)
    rw [parts_inj (fun z h => hp z (.tail _ h)) (fun z h => hq z (.tail _ h)) d]
end Refine.Ogive.Play
