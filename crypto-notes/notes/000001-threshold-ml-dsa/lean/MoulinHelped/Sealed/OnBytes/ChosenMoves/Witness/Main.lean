import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness
import MoulinHelped.Sealed.OnBytes.Witness.Met
import MoulinHelped.Sealed.OnBytes.Tables.Swaps
import MoulinHelped.Sealed.OnBytes.Tables.Games
/-! # The witnesses and the controls hold -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinHelped.Byte
set_option exponentiation.threshold 2100

/-- A key is its seed and zeros, and a ciphertext holds its coins, which are its secret. Under a key that ends with 1, each ciphertext is 0. -/
def oddKem : MoulinHelped.Kem := ⟨fun x => (List.ofFn x ++ List.replicate 1504 0, []),
  fun k m => (if k.getD 1567 0 = 1 then List.replicate 1568 0 else List.ofFn m ++ List.replicate 1536 0, m), fun _ c n => c.getD n 0, fun _ => True, fun _ => True⟩
theorem even (u : Dig) : (oddKem.gen u).1.getD 1567 0 = 0 := by
  show (List.ofFn u ++ List.replicate 1504 0).getD 1567 0 = 0
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; norm_num), List.length_ofFn]; decide +kernel
theorem enc_even (u m) : oddKem.enc (oddKem.gen u).1 m = (List.ofFn m ++ List.replicate 1536 0, m) := by
  show (if (oddKem.gen u).1.getD 1567 0 = 1 then _ else _, m) = _
  rw [even, if_neg (by decide)]
theorem key_at {γ : Type} {l : List γ} {q : γ → Bytes} (h : ∀ j, (q j).length = 1568) (rest : Bytes) (n : ℕ) (u : n < l.length) :
    ((l.flatMap q ++ rest).drop (1568 * n)).take 1568 = q l[n] := by
  induction l generalizing n with
  | nil => cases u
  | cons a l ih =>
    rw [List.flatMap_cons, List.append_assoc]
    cases n with
    | zero => exact List.take_left' (h a)
    | succ n => rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h a)]; exact ih n (Nat.lt_of_succ_lt_succ u)
def trine : Setup := ⟨384, 2 ^ 64, 2 ^ 23, 2 ^ 64, 1, 2 ^ 64, univ.filter (·.val % 128 < 63), fun j => j.val / 128, fun j => j.val % 128 + 1, fun _ => 64, fun _ => .c32, fun _ => 63⟩
theorem trine_card : ∀ ρ < 3, #(trine.members ρ) = 128 ∧ #(trine.members ρ ∩ trine.corrupt) = 63 := by decide +kernel
theorem trine_mem {ρ} {j : Party trine} : j ∈ trine.members ρ ↔ j.val / 128 = ρ := ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
theorem trine_bad {j : Party trine} : j ∈ trine.corrupt ↔ j.val % 128 < 63 := ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
theorem trine_ok : trine.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., Nat.mod_lt _ (by norm_num)⟩, fun ρ => ⟨fun a ha b hb h => ?_, ?_⟩⟩
  · have := trine_mem.1 ha; have := trine_mem.1 hb; have h : a.val < b.val := h
    show a.val % 128 + 1 < b.val % 128 + 1; omega
  by_cases h : ρ < 3
  · exact ⟨(trine_card ρ h).2 ▸ le_rfl, .inr ⟨⟨(by decide : 1 ≤ 63), (by decide : 63 < 64)⟩, (trine_card ρ h).1 ▸ (by decide : max 64 127 ≤ 128), rfl⟩⟩
  · have e : trine.members ρ = ∅ := eq_empty_of_forall_notMem fun j hj => by have := trine_mem.1 hj; have : j.val < 384 := j.2; omega
    exact ⟨by simp [e], .inl e⟩
/-- The seeds, the machine whose seed leads the key at place n, the listed keys, and the bytes of committee ρ. -/
def seedAt (n : ℕ) : Dig := fun k => if k = 0 then .ofNat 256 n else .ofNat 256 (n / 256)
def leads (n : ℕ) : ℕ := if n = 128 then 319 else n
def listedAt (n : ℕ) : Bytes := List.ofFn (seedAt (leads n)) ++ if n % 128 < 63 ∧ n ≠ 128 then List.replicate 1503 0 ++ [1] else List.replicate 1504 0
def bytesAt (ρ : ℕ) : Bytes := [64, 128, 72, 63] ++ ((List.range 128).flatMap (fun k => listedAt (128 * ρ + k)) ++ List.replicate 96 0)
theorem listed_length (n) : (listedAt n).length = 1568 := by
  unfold listedAt; split_ifs <;> simp only [List.length_append, List.length_ofFn, List.length_replicate, List.length_singleton]
theorem seed_inj {a b : ℕ} (u : a < 384) (v : b < 384) {s t : Bytes} (e : List.ofFn (seedAt a) ++ s = List.ofFn (seedAt b) ++ t) : a = b := by
  have f := List.ofFn_injective (List.append_inj e (by rw [List.length_ofFn, List.length_ofFn])).1
  have f₀ := congrArg Fin.val (congrFun f 0); have f₁ := congrArg Fin.val (congrFun f 1)
  simp only [seedAt, if_true, if_neg (show (1 : Fin 64) ≠ 0 by decide), Fin.val_ofNat] at f₀ f₁
  omega
theorem key_bytes (ρ) (j : Party trine) : keyAt (bytesAt ρ) j = listedAt (128 * ρ + j.val % 128) := by
  show ((bytesAt ρ).drop (4 + 1568 * (j.val % 128 + 1 - 1))).take 1568 = _
  rw [bytesAt, ← List.drop_drop, List.drop_left' (by rfl), Nat.add_sub_cancel,
    key_at (fun k => listed_length _) _ _ ((Nat.mod_lt _ (by norm_num)).trans_eq List.length_range.symm), List.getElem_range]
theorem key_member {ρ} {j : Party trine} (h : j ∈ trine.members ρ) : keyAt (bytesAt ρ) j = listedAt j.val := by
  rw [key_bytes, ← trine_mem.1 h, Nat.div_add_mod]
theorem honest_at {n : ℕ} (h : ¬ n % 128 < 63) : listedAt n = (oddKem.gen (seedAt n)).1 := by
  rw [listedAt, if_neg fun u => h u.1, leads, if_neg (by omega)]; rfl
theorem lists_at {ρ} (h : ρ < 3) : Lists (RealKem.publicKeys oddKem fun j : Party trine => seedAt j.val) (bytesAt ρ) ρ := by
  have c := (trine_card ρ h).1
  refine ⟨card_pos.1 (by omega), ?_, by rw [c]; exact List.take_left' rfl, fun j m => by rw [key_bytes, listed_length], fun j m => ?_⟩
  · rw [c, bytesAt, List.length_append, List.length_append, List.length_flatMap, List.length_replicate, show (fun k => (listedAt (128 * ρ + k)).length) = fun _ => 1568 from funext fun _ => listed_length _,
      List.map_const', List.sum_replicate, List.length_range]
    norm_num
  · rw [key_member (mem_sdiff.1 m).1]; exact honest_at fun u => (mem_sdiff.1 m).2 (trine_bad.2 u)
theorem met : Met := by
  have some {ρ} (h : ρ < 3) : (trine.members ρ).Nonempty := card_pos.1 ((trine_card ρ h).1 ▸ by norm_num)
  refine ⟨trine, ⟨.ofNat 256⟩, oddKem, fun ρ h => ⟨(trine_card ρ h).1, (trine_card ρ h).2, rfl, rfl⟩, rfl, by decide, fun u m => by rw [enc_even, List.length_append, List.length_ofFn, List.length_replicate],
    fun y => (show (List.ofFn y ++ List.replicate 1504 0).length = _ by rw [List.length_append, List.length_ofFn, List.length_replicate]), ?_, fun _ => trivial, fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => ?_,
    ⟨⟨trine_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, trine]⟩, by norm_num [own, trine]⟩, fun j => seedAt j.val, bytesAt, ⟨128, by decide⟩,
    fun i j e => Fin.ext (seed_inj i.2 j.2 e), ⟨by decide +kernel, ⟨319, by decide⟩, by decide +kernel, ?_⟩, fun ρ h j m => ?_, fun j l => ?_, fun key h => ⟨?_, fun i => ?_⟩⟩
  · have right (m : MoulinHelped.Coins) : (fun n : Fin 32 => (List.ofFn m ++ List.replicate 1536 0).getD n 0) = m := funext fun n => by
      rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact n.2), List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact n.2), List.getElem_ofFn]
    have none : {y : Dig × MoulinHelped.Coins | oddKem.dec (oddKem.gen y.1).2 (oddKem.enc (oddKem.gen y.1).1 y.2).1 ≠ (oddKem.enc (oddKem.gen y.1).1 y.2).2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y u => u (by rw [enc_even]; exact right y.2)
    rw [Kem.fail, none]; simp
  · have := trine_mem.1 hi; have := trine_mem.1 hj; have : i.val < 384 := i.2; have : j.val < 384 := j.2
    have := congrArg Fin.val e
    simp only [Fin.val_ofNat] at this; omega
  · rw [key_bytes, listedAt, if_neg (by decide)]; rfl
  · obtain ⟨n, m⟩ := mem_erase.1 m
    obtain ⟨m, b⟩ := mem_inter.1 m
    have odd : (keyAt (bytesAt ρ) j).getD 1567 0 = 1 := by
      rw [key_member m, listedAt, if_pos ⟨trine_bad.1 b, fun e => n (Fin.ext e)⟩, List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; norm_num), List.length_ofFn]; decide +kernel
    refine ⟨fun u e => absurd (e ▸ odd) (by rw [even]; decide), fun u => ?_⟩
    show (if j ∈ trine.corrupt then RealKem.encaps oddKem (keyAt (bytesAt ρ) j) (head (pad u)) else _) = _
    rw [if_pos b, show head (pad u) = u from funext fun n => dif_pos n.2]
    refine Prod.ext (funext fun n => ?_) rfl
    show (if (keyAt (bytesAt ρ) j).getD 1567 0 = 1 then List.replicate 1568 0 else _ : Bytes).getD n 0 = 0
    rw [if_pos odd, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  · have b : j.val < 384 := j.2
    have e := l.2.2.2.2 ⟨128 * (j.val / 128) + 63, by show _ < 384; omega⟩ (mem_sdiff.2 ⟨trine_mem.2 (by show (128 * (j.val / 128) + 63) / 128 = j.val / 128; omega), fun u => by
      have : (128 * (j.val / 128) + 63) % 128 < 63 := trine_bad.1 u
      omega⟩)
    rw [key_bytes, honest_at (by dsimp only; omega)] at e
    have := seed_inj (by dsimp only; omega) (by dsimp only; omega) e
    dsimp only at this
    show j.val / 128 = 1; omega
  · obtain ⟨a, b, c, r, t⟩ := key; cases h
    exact ⟨Subset.rfl, some (by omega), (show 64 ≤ #(trine.members 0) by rw [(trine_card 0 (by omega)).1]; decide), one_ne_zero, rfl, some (by omega)⟩
  · have k (j : Party trine) (m : j ∈ (trine.members 0 ∪ trine.members 1 : Finset _)) : keyAt (if trine.committee j = 0 then bytesAt 0 else bytesAt 1) j = listedAt j.val ∧ j.val < 256 := by
      rcases mem_union.1 m with m | m <;> have c := trine_mem.1 m
      · rw [if_pos (mem_filter.1 m).2]; exact ⟨key_member m, by omega⟩
      · rw [if_neg (by rw [(mem_filter.1 m).2]; decide)]; exact ⟨key_member m, by omega⟩
    unfold Takes
    rw [show (Task.reshare (G := trine) (trine.members 0) key 1).committee = 0 from h]
    refine ⟨lists_at (by omega), lists_at (by show 1 < 3; omega), fun a u b v e => Fin.ext ?_, fun _ _ => trivial⟩
    obtain ⟨e₁, u⟩ := k a u; obtain ⟨e₂, v⟩ := k b v
    have := seed_inj (by unfold leads; split_ifs <;> omega) (by unfold leads; split_ifs <;> omega) (e₁.symm.trans (e.trans e₂))
    unfold leads at this; split_ifs at this <;> omega
/-- The listed indices give back the set. -/
theorem listed_back (hG : G.Ok) {S : Finset (Party G)} {ρ} (h : S ⊆ G.members ρ) {l : Bytes}
    (e : ∀ n : Fin 256, n ≠ 0 → (n ∈ l ↔ ∃ j ∈ S, Fin.ofNat 256 (G.point j) = n)) :
    ((G.members ρ).filter fun i => l.contains (.ofNat 256 (G.point i))) = S := by
  ext i
  have small (j : Party G) : (Fin.ofNat 256 (G.point j)).val = G.point j := Nat.mod_eq_of_lt (by have := (hG.1 j).2; omega)
  have nz : Fin.ofNat 256 (G.point i) ≠ 0 := fun c => by have := congrArg Fin.val c; rw [small] at this; have := (hG.1 i).1; simp at *; omega
  rw [mem_filter, List.contains_iff_mem, e _ nz]
  refine ⟨fun ⟨m, j, hj, q⟩ => ?_, fun m => ⟨h m, i, m, rfl⟩⟩
  rw [← (hG.2 ρ).1.injOn (h hj) m (by rw [← small, q, small])]; exact hj
theorem counted_tail (S : Finset (Party G)) (n : Fin 256) : n ∈ (counted ((S.sort (· ≤ ·)).map G.point)).tail ↔ ∃ j ∈ S, Fin.ofNat 256 (G.point j) = n := by
  simp [counted, le, eq_comm]
theorem reads : Reads := by
  intro G t cx name keyed hG ok hn
  have val {n : ℕ} (h : n < 256) : (Fin.ofNat 256 n).val = n := Nat.mod_eq_of_lt h
  cases t with
  | keygen ρ =>
    have S := listed_back hG (Subset.refl (G.members ρ)) fun n _ => counted_tail (G.members ρ) n
    simp only [written, shape, Task.committee, target, S, bare]; simp
  | batch S key K =>
    obtain ⟨K, k, w, Z⟩ := K
    have e := listed_back hG (S := S) (ρ := key.committee) ok.1 fun n _ => counted_tail S n
    have c : #S ≤ 128 := (card_le_card ok.1).trans (few_members hG _)
    obtain ⟨-, -, ⟨-, -, sub⟩, -, hK, -, u⟩ := ok
    have z₀ : ((counted (Z.sort (· ≤ ·))).tail.map (·.val)).toFinset = Z := by
      have small : ∀ n ∈ Z.sort (· ≤ ·), n < 256 := fun n m => by
        obtain ⟨j, -, rfl⟩ := mem_image.1 (sub ((mem_sort _).1 m)); have := (hG.1 j).2; omega
      have : (counted (Z.sort (· ≤ ·))).tail.map (·.val) = Z.sort (· ≤ ·) := by
        generalize Z.sort (· ≤ ·) = l at small
        show (l.flatMap (le 1)).map (·.val) = l
        induction l with
        | nil => rfl
        | cons a l ih => rw [List.flatMap_cons, List.map_append, ih fun n m => small n (.tail _ m)]; exact congrArg (· :: l) (by simpa [le] using val (small a (.head _)))
      rw [this, sort_toFinset]
    by_cases z : k = 0
    · obtain rfl : w = 0 := by omega
      subst z
      simp only [written, shape, Task.committee, target, if_true, List.cons_append, List.nil_append, e, bare]
      rw [if_pos ⟨trivial, (if_neg (by decide)).symm⟩]
      show (if _ = counted (((counted (Z.sort (· ≤ ·))).tail.map (·.val)).toFinset.sort (· ≤ ·)) ∧ _ then some (Task.batch S _ ⟨_, 0, 0, ((counted (Z.sort (· ≤ ·))).tail.map (·.val)).toFinset⟩, name) else none) = _
      rw [z₀, if_pos ⟨rfl, rfl⟩, val (show K < 256 by omega)]; rfl
    · have a : k < 256 := by omega
      have b : w < 256 := by omega
      simp only [written, shape, Task.committee, target, if_neg z, List.cons_append, List.nil_append, e, bare]
      rw [if_pos ⟨trivial, (if_neg (by decide)).symm⟩]
      show (if _ = counted (((counted (Z.sort (· ≤ ·))).tail.map (·.val)).toFinset.sort (· ≤ ·)) ∧ _ then some (Task.batch S _ ⟨_, _, _, ((counted (Z.sort (· ≤ ·))).tail.map (·.val)).toFinset⟩, name) else none) = _
      rw [z₀, if_pos ⟨rfl, fun c => z ((val a).symm.trans (congrArg Fin.val c)), rfl⟩, val (show K < 256 by omega), val a, val b]; rfl
  | reshare S key ρ =>
    have e := listed_back hG (S := S) (ρ := key.committee) ok.1 (l := (S.sort (· ≤ ·)).flatMap fun j => [.ofNat 256 (G.point j), 0]) fun n h => by simp [h, eq_comm]
    have two (l : List (Party G)) : (l.map G.point).flatMap (le 2) = l.flatMap fun j => [.ofNat 256 (G.point j), 0] := by
      rw [List.flatMap_map]
      refine List.flatMap_congr fun j _ => ?_
      have : G.point j / 256 = 0 := Nat.div_eq_of_lt (by have := (hG.1 j).2; omega)
      simp [le, this, List.range_succ]
    simp only [written, shape, Task.committee, target, List.tail_cons, bare]
    erw [e]
    rw [two]; simp [le, hn]
theorem opens : Opens := by
  intro G K pk o S key ρ name keyed old new i l p period seed hG cx t parts ok tk apart two hn hk
  have len (r) : (cx r).length = 64 := List.length_ofFn
  have sh : shape parts key.committee ρ = some (bare t, name) := reads G t cx name keyed hG ok hn
  have kl : keyed.length = 64 := by rw [← hk, keyHash, eval_bind, eval_bind]; exact (congrArg List.length (eval_map ..)).trans List.length_ofFn
  have c : #S ≤ 128 := (card_le_card ok.1).trans (few_members hG _)
  have wide : ((S.sort (· ≤ ·)).flatMap fun j => [Fin.ofNat 256 (G.point j), 0]).length = 2 * #S := by
    rw [List.length_flatMap]; simp [mul_comm]
  have each : ∀ y ∈ parts, y.length ≤ 300 := fun y m => by
    simp only [parts, t, written, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (rw [len]; norm_num) | (rw [List.length_cons, wide]; omega) | omega | decide +kernel
  have br : Brief parts := ⟨by show 9 < _; norm_num, fun y m => (each y m).trans_lt (by norm_num)⟩
  have br' : Brief [encode parts] := ⟨by simp, fun y m => by
    cases List.mem_singleton.1 m
    have all (l : List Bytes) (h : ∀ y ∈ l, y.length ≤ 300) : (encode l).length ≤ l.length * 700 := by
      induction l with
      | nil => simp [encode_form]
      | cons p l ih =>
        have a := ih fun q m => h q (.tail _ m); have b := h p (.head _)
        have c : lenBytes p.length ≤ p.length + 1 := by have := Nat.log2_le_self (8 * p.length); unfold lenBytes; omega
        rw [encode_cons]; simp only [List.length_append, List.length_cons, List.length_reverse, le_length]; omega
    exact (all parts each).trans_lt (by show 9 * 700 < _; norm_num)⟩
  have back : decodeParts (encode parts) = some parts := decode_encode _ (encode_short br.1.le br.2)
  have ne : key.committee ≠ ρ := Ne.symm ok.2.2.2.1
  have go (s joins) (h : joins = true ↔ i ∉ S) : eval o (startOn pk K i p parts s (some key) joins key.committee ρ (old, new)) = .start p t s parts (old, new) := by
    unfold startOn
    rw [eval_bind, eval_bind]
    dsimp only
    rw [if_pos ⟨show cx key.committee = _ from congrArg List.ofFn (if_neg ne), fun _ => rfl, br, br'⟩, sh]
    refine (eval_map ..).trans ?_
    rw [hk]
    exact if_pos ⟨⟨rfl, h, show cx ρ = _ from congrArg List.ofFn (if_pos rfl), ne, two⟩, tk⟩
  refine ⟨fun m held y => ?_, fun m => ?_⟩
  · obtain ⟨j, hj⟩ := ok.2.2.2.2.2
    obtain ⟨b, hb⟩ := min_of_mem (s := univ.filter fun j => Lists pk new (G.committee j)) (a := j) (mem_filter.2 ⟨mem_univ _, by rw [(mem_filter.1 hj).2]; exact tk.2.1⟩)
    have e : G.committee b = ρ := apart b (mem_filter.1 (mem_of_min hb)).2
    have := go (period + 2 ^ 64 * 3, seed) false (by simp [m])
    simp only [order, back, Option.getD_some, Option.none_or]
    erw [held]
    show eval o (startOn pk K i p parts _ (some key) false key.committee (Option.elim (univ.filter fun j => Lists pk new (G.committee j)).min _ G.committee) (old, new)) = _
    rw [hb]; exact (congrArg (fun r => eval o (startOn pk K i p parts _ (some key) false key.committee r (old, new))) e).trans this
  · have e : G.committee i = ρ := (mem_filter.1 m).2
    have := go (period + 2 ^ 64 * 3 + 2 ^ 72, seed) true (iff_of_true rfl fun u => ok.2.2.2.1 (e.symm.trans (mem_filter.1 (ok.1 u)).2))
    simp only [order, back, Option.getD_some, Option.some_or]
    exact (congrArg (fun r => eval o (startOn pk K i p parts _ (some key) true key.committee r (old, new))) e).trans this
theorem needsHash : NeedsHash := by
  intro G K pk top o a i spare hedge b nonces cts list own short ne
  have e : input pk (.hash (.part own)) = some (xofIn "private" [own]) := if_pos ⟨by simp, by simpa using short⟩
  show fixed o (oracle pk top (.inl (.inr (.hash (.part own)))) >>= _) = _
  rw [fixed_bind, show oracle pk top (.inl (.inr (.hash (.part own)))) = (input pk (.hash (.part own))).elim (.ask (.inr (.inr (.inl (.hash (.part own))))) .ret) fun f =>
    (fun y => cutSpot (G := G) (.hash (.part own)) (bytesOf f y)) <$> fn f from rfl, e]
  refine (PMF.pure_bind ..).trans ?_
  show fixed o (Prog.via _ (Prog.serve _ (Prog.via _ (if _ then _ else _)) _)) = _
  rw [if_pos (.inl fun u => ne (u.trans (funext fun k => dif_pos (k.2.trans (by norm_num)))))]
  rfl
theorem shape_move {parts : List Bytes} {ρ ρ' : ℕ} {x} (h3 : ((parts.getD 1 []).headD 0).val = 3) (h : shape (G := G) parts ρ ρ' = some x) : ∃ S key, x.1 = .reshare S key ρ' := by
  unfold shape at h
  split at h
  · rename_i version kind K _ listed name more
    have k : kind.val = 3 := h3
    dsimp only at h
    split_ifs at h
    all_goals
      split at h
      all_goals first | omega | (split_ifs at h; cases h; exact ⟨_, _, rfl⟩) | cases h
  · cases h
/-- A resharing starts only if its tests pass. -/
theorem three_refused {K : MoulinHelped.Kem} {pk : Party G → Bytes} {o : (z : Octet G) → Octet.Ans G z} {i p} {parts : List Bytes} {s key joins ρ ρ' old new} (h3 : ((parts.getD 1 []).headD 0).val = 3)
    (n : ∀ S, ∀ k ∈ key, parts.getD 6 [] = List.ofFn (o (.inr (.inl (hashIn "cohort" [new]))) : Dig) → ρ ≠ ρ' → ¬ Takes pk K i (.reshare S k ρ') (old, new)) :
    eval o (startOn pk K i p parts s key joins ρ ρ' (old, new)) = .copy p p := by
  unfold startOn
  rw [eval_bind, eval_bind]
  dsimp only
  split_ifs
  swap; · rfl
  cases e : shape (G := G) parts ρ ρ' with
  | none => rfl
  | some x =>
    obtain ⟨S, k, u⟩ := shape_move h3 e
    obtain ⟨t, nm⟩ := x
    cases u
    cases key with
    | none => rfl
    | some key => exact (eval_map ..).trans (if_neg fun u => n S key rfl u.1.2.2.1 u.1.2.2.2.1 u.2)
theorem needsKeys : NeedsKeys := fun G K pk o i p parts s key joins ρ old new h3 n => three_refused h3 fun S k m _ ne u => by
  cases m
  obtain ⟨a, ha, b, hb, e⟩ | n | n | ⟨hi, j, hj, n⟩ := n
  · have c : G.committee a = key.committee := (mem_filter.1 ha).2
    have d : G.committee b = ρ := (mem_filter.1 hb).2
    have := u.2.2.1 (mem_union_left _ ha) (mem_union_right _ hb) (by
      show keyAt (if G.committee a = key.committee then old else new) a = keyAt (if G.committee b = key.committee then old else new) b
      rw [if_pos c, if_neg fun v => ne (v.symm.trans d)]; exact e)
    exact ne (c.symm.trans (this ▸ d))
  exacts [n u.1, n u.2.1, n (by have := u.2.2.2 j (by rw [mates, if_neg (show i ∉ (Task.reshare S key ρ).receivers from hi)]; exact hj); rwa [listing, if_pos (show j ∈ (Task.reshare S key ρ).receivers from hj)] at this)]
theorem needsCohorts : NeedsCohorts := fun G K pk o i p parts s key joins ρ ρ' old new n => n.elim (fun n => by
    unfold startOn
    rw [eval_bind, eval_bind]
    dsimp only
    rw [if_neg fun u => n u.1]; rfl) fun n => three_refused n.1 fun _ _ _ e => (n.2 e).elim
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
