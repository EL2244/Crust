import Gyre.Party.Bridge.Statement.Codec
import Gyre.Party.Proof.Formats
import Gyre.Party.Proof.AlgebraLists
/-! # The map from typed inputs to bytes is one to one -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Classical Finset
open Gyre.Engine (Setup Party Ext Event)
open Gyre.Keyed (Key Digest)
open Gyre.Keyed.Typed (Node In Head Parcel)
variable {p : Setup} {x y : Bytes}

/-! ## Parts of fixed size -/
@[simp] theorem length_digestBytes (d : Digest) : (digestBytes d).length = 64 := List.length_ofFn
@[simp] theorem length_bytesOf (k : Key) : (bytesOf k).length = 32 := List.length_ofFn
theorem digestBytes_inj {a b : Digest} : digestBytes a = digestBytes b ↔ a = b :=
  ⟨fun e => List.ofFn_injective e, fun e => e ▸ rfl⟩
theorem bytesOf_inj {a b : Key} : bytesOf a = bytesOf b ↔ a = b := by
  refine ⟨fun e => funext fun j => ?_, fun e => e ▸ rfl⟩
  have bits : ∀ u v : Fin 8 → ZMod 2, byte (∑ t : Fin 8, (u t).val * 2 ^ t.val) = byte (∑ t : Fin 8, (v t).val * 2 ^ t.val) → u = v := by
    intro u v e
    have bit (w : Fin 8 → ZMod 2) (t) : (w t).val < 2 := ZMod.val_lt _
    have := congrArg Fin.val e
    have := bit u 0; have := bit u 1; have := bit u 2; have := bit u 3; have := bit u 4; have := bit u 5; have := bit u 6; have := bit u 7
    have := bit v 0; have := bit v 1; have := bit v 2; have := bit v 3; have := bit v 4; have := bit v 5; have := bit v 6; have := bit v 7
    simp only [byte, Fin.val_ofNat, Fin.sum_univ_eight, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reducePow] at *
    funext t; apply ZMod.val_injective; fin_cases t <;> simp only [Fin.reduceFinMk, Fin.isValue] <;> omega
  have := congrFun (bits _ _ (congrFun (List.ofFn_injective e) ⟨j / 8, by omega⟩)) ⟨j % 8, Nat.mod_lt _ (by norm_num)⟩
  simpa only [Nat.div_add_mod] using this
theorem digest_append {a b : Digest} : digestBytes a ++ x = digestBytes b ++ y ↔ a = b ∧ x = y :=
  ⟨fun e => (List.append_inj e (by simp)).imp_left digestBytes_inj.1, fun e => by rw [e.1, e.2]⟩
theorem key_append {a b : Key} : bytesOf a ++ x = bytesOf b ++ y ↔ a = b ∧ x = y :=
  ⟨fun e => (List.append_inj e (by simp)).imp_left bytesOf_inj.1, fun e => by rw [e.1, e.2]⟩
theorem pack_inj {v w : List Fq} : pack v = pack w ↔ v = w :=
  ⟨fun e => pack_injective (packedLen_strictMono.injective (by rw [← pack_length, e, pack_length])) e, fun e => e ▸ rfl⟩
theorem byte_inj {a b : ℕ} (ha : a < 256) (hb : b < 256) : byte a = byte b ↔ a = b :=
  ⟨fun e => by rw [← val_byte ha, e, val_byte hb], fun e => e ▸ rfl⟩
theorem word_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : word a = word b ↔ a = b :=
  ⟨fun e => by rw [← number_word ha, e, number_word hb], fun e => e ▸ rfl⟩
theorem num_lt (hN : p.N < 256) (i : Party p) : num i < 256 := by have := i.isLt; unfold num; omega
theorem byte_num (hN : p.N < 256) {i j : Party p} : byte (num i) = byte (num j) ↔ i = j :=
  (byte_inj (num_lt hN i) (num_lt hN j)).trans num_injective.eq_iff
theorem word_num (hN : p.N < 256) {i j : Party p} : word (num i) = word (num j) ↔ i = j :=
  (word_inj ((num_lt hN i).trans (by norm_num)) ((num_lt hN j).trans (by norm_num))).trans num_injective.eq_iff
theorem pair_append (hN : p.N < 256) {k k' : Key} {s s' : Digest} {i l i' l' : Party p} :
    pair (bytesOf k) (digestBytes s) i l ++ x = pair (bytesOf k') (digestBytes s') i' l' ++ y ↔
      k = k' ∧ s = s' ∧ i = i' ∧ l = l' ∧ x = y := by
  have w {a b : Party p} {u v : Bytes} : word (num a) ++ u = word (num b) ++ v ↔ a = b ∧ u = v :=
    ⟨fun e => (List.append_inj e (by simp [word])).imp_left (word_num hN).1, fun e => by rw [e.1, e.2]⟩
  simp only [pair, List.append_assoc, key_append, digest_append, w]
theorem pair_inj (hN : p.N < 256) {k k' : Key} {s s' : Digest} {i l i' l' : Party p} :
    pair (bytesOf k) (digestBytes s) i l = pair (bytesOf k') (digestBytes s') i' l' ↔ k = k' ∧ s = s' ∧ i = i' ∧ l = l' := by
  simpa using pair_append (x := []) (y := []) hN

/-! ## Rows of parts -/
section Rows
variable {α β : Type} {n : ℕ}
theorem length_rows {l : List (List α)} (h : ∀ a ∈ l, a.length = n) : l.flatten.length = l.length * n := by
  rw [List.length_flatten, List.sum_eq_card_nsmul _ n (by simpa using h), List.length_map, smul_eq_mul]
/-- Equally many parts of one size, and what follows them. -/
theorem rows_append {l l' : List (List α)} {u v : List α} (h : ∀ a ∈ l, a.length = n) (h' : ∀ a ∈ l', a.length = n)
    (len : l.length = l'.length) (e : l.flatten ++ u = l'.flatten ++ v) : l = l' ∧ u = v := by
  obtain ⟨a, b⟩ := List.append_inj e (by rw [length_rows h, length_rows h', len])
  refine ⟨List.eq_iff_flatten_eq.2 ⟨a, ?_⟩, b⟩
  rw [List.eq_replicate_iff.2 ⟨List.length_map _, by simpa using h⟩, List.eq_replicate_iff.2 ⟨List.length_map (as := l') _, by simpa using h'⟩, len]
theorem rows_inj {g : β → List α} (pos : 0 < n) {l l' : List β} (size : ∀ a, (g a).length = n)
    (inj : ∀ a ∈ l, ∀ b ∈ l', g a = g b → a = b) (e : (l.map g).flatten = (l'.map g).flatten) : l = l' := by
  have s (k : List β) : ∀ a ∈ k.map g, a.length = n := by simp [size]
  have len : l.length = l'.length := by
    have := congrArg List.length e
    rw [length_rows (s l), length_rows (s l'), List.length_map, List.length_map] at this
    exact Nat.eq_of_mul_eq_mul_right pos this
  have := (rows_append (u := []) (v := []) (s l) (s l') (by simpa) (by simpa)).1
  exact List.ext_getElem len fun k h h' => inj _ (List.getElem_mem h) _ (List.getElem_mem h') (by simpa [h, h'] using congrArg (·[k]?) this)
end Rows
theorem digests_inj {d d' : List Digest} : (d.map digestBytes).flatten = (d'.map digestBytes).flatten ↔ d = d' :=
  ⟨rows_inj (n := 64) (by norm_num) length_digestBytes fun _ _ _ _ => digestBytes_inj.1, fun e => e ▸ rfl⟩
theorem length_sums (h : Head p) : (List.ofFn fun k => List.ofFn (h.sums k)).flatten.length = (p.f + 1) * 16 := by
  rw [length_rows (n := 16) (by simp only [List.forall_mem_ofFn_iff, List.length_ofFn, implies_true]), List.length_ofFn]
theorem length_head (h : Head p) : (Head.bytes h).length = h.digests.length * 64 + packedLen ((p.f + 1) * 16) := by
  rw [Head.bytes, List.length_append, pack_length, length_sums, length_rows (n := 64) (by simp), List.length_map]
theorem head_inj {h h' : Head p} : Head.bytes h = Head.bytes h' ↔ h = h' := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  obtain ⟨a, b⟩ := List.append_inj' e (by rw [pack_length, pack_length, length_sums, length_sums])
  have all (k : Head p) : ∀ u ∈ List.ofFn fun j => List.ofFn (k.sums j), u.length = 16 := by
    simp only [List.forall_mem_ofFn_iff, List.length_ofFn, implies_true]
  have := List.ofFn_injective (rows_append (u := []) (v := []) (all h) (all h') (by simp only [List.length_ofFn])
    (by rw [pack_inj.1 b])).1
  obtain ⟨d, s⟩ := h; obtain ⟨d', s'⟩ := h'
  obtain rfl := digests_inj.1 a
  obtain rfl : s = s' := funext fun j => List.ofFn_injective (congrFun this j)
  rfl
/-- A count of parties, their numbers, and what follows them. -/
theorem parties_append (hN : p.N < 256) {l l' : List (Party p)} (nd : l.Nodup) (nd' : l'.Nodup) (c : byte l.length = byte l'.length)
    (e : l.map (byte ∘ num) ++ x = l'.map (byte ∘ num) ++ y) : l = l' ∧ x = y := by
  have few {k : List (Party p)} (nd : k.Nodup) : k.length < 256 := nd.length_le_card.trans_lt (by simpa)
  exact (List.append_inj e (by simpa using (byte_inj (few nd) (few nd')).1 c)).imp_left
    (List.map_injective_iff.2 (fun _ _ => (byte_num hN).1) ·)
theorem sets_append (hN : p.N < 256) {G G' : Finset (Party p)} (c : byte #G = byte #G')
    (e : (rising G).map (byte ∘ num) ++ x = (rising G').map (byte ∘ num) ++ y) : G = G' ∧ x = y :=
  (parties_append hN (G.sort_nodup _) (G'.sort_nodup _) (by simpa [rising] using c) e).imp_left fun a => by
    rw [← G.sort_toFinset (· ≤ ·), ← G'.sort_toFinset (· ≤ ·)]; exact congrArg _ a
theorem events_inj {e e' : Event p} {a a'} (h : events e = some a) (h' : events e' = some a') (k : byte a.1 = byte a'.1)
    (b : a.2 = a'.2) : e = e' := by
  cases e <;> cases h <;> cases e' <;> cases h' <;> dsimp only at k <;> first | exact absurd k (by decide) | skip
  all_goals simp only [pack_inj, List.ofFn_inj] at b
  all_goals first | rfl | rw [b]

/-! ## The label and one byte show the kind of input -/
variable {κ : Fixed} {wide : Bool}
def kindOf : In p (prims κ) → ℕ
  | .mask .. => 30 | .kappa .. => 31 | .stream .. => 32 | .half .. => 33 | .tagKey .. => 34 | .tag .. => 35 | .pad .. => 36
  | .coin _ => 37 | .nonce .. => 38
  | .hash x => match x with
    | .link .. => 3 | .key .. => 4 | .name .. => 5 | .task .. => 7 | .matrix _ => 8 | .objection .. => 11 | .hello .. => 12
    | .list .. => 13 | .head .. => 14 | .gamma .. => 15 | .parcel _ => 16 | .statement .. => 17 | .group .. => 18 | .body _ => 19
    | .message _ => 20 | .approval .. => 21 | .first .. => 1 | .next .. => 2
def kindIn : Label × Bytes → ℕ
  | (.keyMask, _) | (.spareMask, _) => 30 | (.keyName, _) => 31 | (.points, _) => 32 | (.padHalf, _) => 33 | (.tagKey, _) => 34
  | (.tag, _) => 35 | (.pads, _) => 36 | (.challenge, _) => 37 | (.view, b) => if b[64]? = some (byte 2) then 1 else 2
  | (_, b) => (b.headD 0).val
theorem kind_raw {x : In p (prims κ)} {b} (h : raw κ wide x = some b) : kindOf x = kindIn b := by
  rcases x with ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ | y | _
  case hash =>
    cases y
    case task j _ k => rcases j with _ | _ <;> rcases k with _ | _ <;> cases h <;> rfl
    case parcel w => cases w <;> cases h <;> rfl
    case first =>
      simp only [raw, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp [kindOf, kindIn]
    case next V e => cases e <;> cases h <;> simp [kindOf, kindIn] <;> decide
    all_goals cases h; rfl
  all_goals cases h <;> rfl

theorem oneToOne : OneToOne := by
  intro p κ wide x y b hN hx hy
  simp only [encode, Option.filter_eq_some_iff, decide_eq_true_eq] at hx hy
  obtain ⟨hx, fx, -⟩ := hx; obtain ⟨hy, fy, -⟩ := hy
  have kind := (kind_raw hx).trans (kind_raw hy).symm
  have e := hx.trans hy.symm
  clear hy
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | x | _ <;> rcases y with _ | _ | _ | _ | _ | _ | _ | _ | y | _ <;>
    (try cases x) <;> (try cases y) <;> simp only [kindOf, Nat.reduceEqDiff, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one] at kind
  case nonce.nonce => cases hx
  case mask.mask f _ _ _ _ _ _ f' _ _ _ _ _ _ =>
    cases f <;> cases f' <;> simp only [raw, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, if_true, if_false, reduceCtorEq,
      false_and, true_and] at e
    all_goals
      obtain ⟨a, rfl⟩ := List.append_inj e (by simp [pair, word])
      simp only [pair_append hN, digestBytes_inj] at a
      simp only [a]
  case hash.hash.link.link => obtain ⟨rfl, rfl⟩ := List.append_inj' (List.cons.inj (Prod.mk.inj (Option.some.inj e)).2).2 (fx.trans fy.symm); rfl
  case hash.hash.objection.objection =>
    obtain ⟨rfl, rfl⟩ := List.append_inj (List.cons.inj (Prod.mk.inj (Option.some.inj e)).2).2 (fx.1.trans fy.1.symm); rfl
  case hash.hash.hello.hello =>
    obtain ⟨a, rfl⟩ := List.append_inj (Prod.mk.inj (Option.some.inj e)).2 (by simp)
    simp only [List.cons_append, List.cons.injEq, true_and, digest_append, digestBytes_inj, byte_num hN] at a
    simp only [a]
  case hash.hash.approval.approval a _ a' _ =>
    obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := a'
    simp only [raw, Option.some.injEq, Prod.mk.injEq, List.cons_append, List.cons.injEq, true_and, List.append_assoc, digest_append] at e
    obtain ⟨rfl, rfl, rfl⟩ := e; rfl
  case hash.hash.task.task j _ k j' _ k' =>
    rcases j with _ | _ <;> rcases k with _ | _ <;> (try cases hx) <;> rcases j' with _ | _ <;> rcases k' with _ | _ <;>
      simp only [raw, Option.some.injEq, Prod.mk.injEq, List.cons_append, List.nil_append, List.cons.injEq, List.append_assoc,
        digest_append, digestBytes_inj, true_and, reduceCtorEq, zero_ne_one, one_ne_zero, false_and] at e
    · rw [e]
    · obtain ⟨B, w, rfl, rfl, rfl⟩ := e
      rw [(byte_inj fx.1 fy.1).1 B, Nat.succ_injective ((byte_inj fx.2 fy.2).1 w)]
  case hash.hash.parcel.parcel w w' =>
    rcases w with _ | ⟨_, _, _, _⟩ <;> rcases w' with _ | ⟨_, _, _, _⟩ <;>
      simp only [raw, Option.some.injEq, Prod.mk.injEq, List.append_assoc, true_and] at e
    · rfl
    · have := congrArg List.length e; simp only [List.length_append, List.length_cons, List.length_nil, length_bytesOf] at this; omega
    · have := congrArg List.length e; simp only [List.length_append, List.length_cons, List.length_nil, length_bytesOf] at this; omega
    · obtain ⟨rfl, rest⟩ := List.append_inj (List.cons.inj e).2 (fx.trans fy.symm)
      simp only [key_append, digest_append, pack_inj] at rest
      obtain ⟨rfl, rfl, rfl⟩ := rest; rfl
  case hash.hash.next.next V a V' a' =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨u', hu', e⟩ := Option.map_eq_some_iff.1 (e.symm.trans hx)
    simp only [Prod.mk.injEq, true_and, digest_append, List.cons.injEq] at e
    rw [e.1, events_inj hu' hu e.2.1 e.2.2]
  case hash.hash.first.first sid D h m sid' D' h' m' =>
    have hy := e.symm.trans hx
    simp only [raw, Option.ite_none_right_eq_some, Option.some.injEq] at hx hy
    obtain ⟨dom, rfl⟩ := hx; obtain ⟨dom', e⟩ := hy
    simp only [Prod.mk.injEq, true_and, List.append_assoc, List.cons_append, digest_append, List.cons.injEq] at e
    obtain ⟨rfl, c, e⟩ := e
    obtain ⟨rfl, e⟩ := sets_append hN c e
    obtain ⟨two, L, -, hL⟩ := fx; obtain ⟨-, L', -, hL'⟩ := fy
    have size {g : Party p → Option (Head p)} {n} (dom : ∀ i, (g i).isSome ↔ i ∈ D') (hn : ∀ i, ∀ k ∈ g i, k.digests.length = n) :
        ∀ u ∈ (rising D').map fun i => (g i).elim [] Head.bytes, u.length = n * 64 + packedLen ((p.f + 1) * 16) := by
      simp only [List.forall_mem_map, rising, mem_sort]
      intro i hi
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ((dom i).2 hi)
      rw [hk, Option.elim_some, length_head, hn i k hk]
    obtain rfl : L = L' := by
      have := congrArg List.length e
      have tail (a : Option Digest) : (a.elim [] digestBytes).length ≤ 64 := by cases a <;> simp
      have t := tail m; have t' := tail m'
      rw [List.length_append, List.length_append, length_rows (size dom hL), length_rows (size dom' hL'), List.length_map,
        List.length_map, rising, length_sort] at this
      rcases lt_trichotomy L L' with a | a | a <;> first | exact a | nlinarith
    obtain ⟨e, tail⟩ := rows_append (size dom' hL') (size dom hL) (by simp) e
    obtain rfl : h = h' := funext fun i => by
      have a := dom i; have a' := dom' i
      have := List.map_inj_left.1 e i
      rcases k : h i with _ | _ <;> rcases k' : h' i with _ | _ <;> simp_all [rising, head_inj]
    obtain rfl : m = m' := by
      rcases m with _ | _ <;> rcases m' with _ | _ <;> first | rfl | simpa using congrArg List.length tail | skip
      rw [digestBytes_inj.1 tail]
    rfl
  all_goals simp only [raw, Option.some.injEq, Prod.mk.injEq, true_and, List.cons_append, List.cons.injEq, List.append_assoc,
    pair_append hN, pair_inj hN, digest_append, digestBytes_inj, digests_inj, head_inj, byte_num hN, pack_inj] at e
  case pad.pad => obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := e; rw [Nat.succ_injective ((word_inj fx fy).1 e)]
  case hash.hash.key.key =>
    obtain ⟨a, b⟩ := List.append_inj e (by simp only [List.length_ofFn])
    rw [List.ofFn_injective a, List.ofFn_injective (pack_inj.1 b)]
  case hash.hash.statement.statement => obtain ⟨k, rfl, rfl, rfl⟩ := e; rw [(byte_inj fx fy).1 k]
  case hash.hash.group.group =>
    obtain ⟨rfl, c, e⟩ := e
    rw [(sets_append (x := []) (y := []) hN c (by simpa using e)).1]
  case hash.hash.list.list task M o task' M' o' =>
    obtain ⟨rfl, c, e⟩ := e
    obtain ⟨same, e⟩ := parties_append hN ((List.nodup_finRange _).filter _) ((List.nodup_finRange _).filter _) c e
    have size {K : Party p → Option (Digest × Bytes)} (hK : ∀ i, ∀ m ∈ K i, m.2.length = kemBytes) :
        ∀ u ∈ (roll K).map fun i => (K i).elim [] fun m => digestBytes m.1 ++ m.2, u.length = 64 + kemBytes := by
      simp only [List.forall_mem_map, roll, List.mem_filter, List.mem_finRange, true_and]
      intro i hi
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hi
      rw [hm, Option.elim_some, List.length_append, length_digestBytes, hK i m hm]
    obtain ⟨a, rest⟩ := rows_append (size fx.1) (size fy.1) (by rw [List.length_map, List.length_map]; exact congrArg _ same) e
    obtain rfl : M = M' := funext fun i => by
      have mem : (M i).isSome ↔ (M' i).isSome := by simpa [roll] using congrArg (i ∈ ·) (show roll M = roll M' from same)
      have := List.map_inj_left.1 ((show roll M = roll M' from same) ▸ a) i
      rcases k : M i with _ | ⟨_, _⟩ <;> rcases k' : M' i with _ | ⟨_, _⟩
      · rfl
      · simp [k, k'] at mem
      · simp [k, k'] at mem
      · rw [k, k'] at this
        obtain ⟨rfl, rfl⟩ := digest_append.1 (this (by simp [roll, k'])); rfl
    have small {s : Finset (Party p × Party p)} : ∀ c ∈ (s.image fun y => 256 * num y.1 + num y.2).sort (· ≤ ·), c / 256 < 256 := by
      simp only [mem_sort, mem_image]
      rintro _ ⟨y, -, rfl⟩
      have := num_lt hN y.1; have := num_lt hN y.2; omega
    have codes := rows_inj (g := fun c => [byte (c / 256), byte (c % 256)]) (n := 2) two_pos (fun _ => rfl) (fun c hc c' hc' e => by
      simp only [List.cons.injEq, and_true, byte_inj (small c hc) (small c' hc'),
        byte_inj (Nat.mod_lt c (by norm_num)) (Nat.mod_lt c' (by norm_num))] at e
      omega) rest
    have := congrArg List.toFinset codes
    rw [sort_toFinset, sort_toFinset] at this
    rw [image_injective (fun y y' e => by
      have := num_lt hN y.2; have := num_lt hN y'.2
      exact Prod.ext (num_injective (by simp only [Party.num, num] at *; omega)) (num_injective (by simp only [Party.num, num] at *; omega))) this]
  all_goals simp only [e]
end Gyre.Party.Bridge
