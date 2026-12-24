import Gyre.Party.Many.Statement.Codec
import Gyre.Party.Bridge.Proof.Codec
/-! # The map from typed inputs to bytes is one to one -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical Finset
open Gyre.Engine (Setup Party Ext Event)
open Gyre.Keyed (Key Digest)
open Gyre.Records.Typed (Node In Head Parcel)
export Gyre.Party.Bridge (Seed32 bitsOf bytesOf keyOf digestOf digestBytes Sizes events prims length_digestBytes length_bytesOf
  digestBytes_inj bytesOf_inj digest_append key_append pack_inj byte_inj word_inj length_rows rows_append rows_inj digests_inj events_inj)
variable {p : Setup} {x y : Bytes}

theorem pair_append {k k' : Key} {s s' : Digest} {i l i' l' : ℕ} (h : i < 256 ∧ l < 256) (h' : i' < 256 ∧ l' < 256) :
    pair (bytesOf k) (digestBytes s) i l ++ x = pair (bytesOf k') (digestBytes s') i' l' ++ y ↔
      k = k' ∧ s = s' ∧ i = i' ∧ l = l' ∧ x = y := by
  have w {a b : ℕ} {u v : Bytes} (ha : a < 256) (hb : b < 256) : word a ++ u = word b ++ v ↔ a = b ∧ u = v :=
    ⟨fun e => (List.append_inj e (by simp [word])).imp_left (word_inj (by omega) (by omega)).1, fun e => by rw [e.1, e.2]⟩
  simp only [pair, List.append_assoc, key_append, digest_append, w h.1 h'.1, w h.2 h'.2]
theorem pair_inj {k k' : Key} {s s' : Digest} {i l i' l' : ℕ} (h : i < 256 ∧ l < 256) (h' : i' < 256 ∧ l' < 256) :
    pair (bytesOf k) (digestBytes s) i l = pair (bytesOf k') (digestBytes s') i' l' ↔ k = k' ∧ s = s' ∧ i = i' ∧ l = l' := by
  simpa using pair_append (x := []) (y := []) h h'
/-- Parts of one size are fixed by their concatenation. -/
theorem flat_inj {α : Type} {n : ℕ} (pos : 0 < n) {l l' : List (List α)} (h : ∀ a ∈ l, a.length = n) (h' : ∀ a ∈ l', a.length = n)
    (e : l.flatten = l'.flatten) : l = l' := by
  have len := congrArg List.length e
  rw [length_rows h, length_rows h'] at len
  exact (rows_append (u := []) (v := []) h h' (Nat.eq_of_mul_eq_mul_right pos len) (by simpa)).1
theorem map_inj_on {α β : Type} {g : α → β} {l l' : List α} (inj : ∀ a ∈ l, ∀ b ∈ l', g a = g b → a = b) (e : l.map g = l'.map g) : l = l' :=
  List.ext_getElem (by simpa using congrArg List.length e) fun k h h' =>
    inj _ (List.getElem_mem h) _ (List.getElem_mem h') (by simpa [h, h'] using congrArg (·[k]?) e)
/-- A count of numbers, the numbers, and what follows them. -/
theorem numbers_append {l l' : List ℕ} (h : l.length < 256 ∧ ∀ i ∈ l, i < 256) (h' : l'.length < 256 ∧ ∀ i ∈ l', i < 256)
    (c : byte l.length = byte l'.length) (e : l.map byte ++ x = l'.map byte ++ y) : l = l' ∧ x = y :=
  (List.append_inj e (by simpa using (byte_inj h.1 h'.1).1 c)).imp_left
    (map_inj_on fun a ha b hb => (byte_inj (h.2 a ha) (h'.2 b hb)).1)
theorem purposeText_inj {a a' : Bytes} {o o' u u' : Digest} {f f' T T' : ℕ} {k k' : List Bytes}
    (h : a.length = 32 ∧ f < 256 ∧ T < 256 ∧ k.length < 256 ∧ ∀ v ∈ k, v.length = 2592)
    (h' : a'.length = 32 ∧ f' < 256 ∧ T' < 256 ∧ k'.length < 256 ∧ ∀ v ∈ k', v.length = 2592)
    (e : byte 1 :: a ++ digestBytes o ++ digestBytes u ++ [byte f, byte T, byte k.length] ++ k.flatten =
      byte 1 :: a' ++ digestBytes o' ++ digestBytes u' ++ [byte f', byte T', byte k'.length] ++ k'.flatten) :
    a = a' ∧ o = o' ∧ u = u' ∧ f = f' ∧ T = T' ∧ k = k' := by
  simp only [List.cons_append, List.cons.injEq, true_and, List.append_assoc, List.nil_append] at e
  obtain ⟨rfl, e'⟩ := List.append_inj e (h.1.trans h'.1.symm)
  replace e := e'
  simp only [digest_append, List.cons.injEq] at e
  obtain ⟨rfl, rfl, b, c, -, e⟩ := e
  exact ⟨rfl, rfl, rfl, (byte_inj h.2.1 h'.2.1).1 b, (byte_inj h.2.2.1 h'.2.2.1).1 c, flat_inj (by norm_num) h.2.2.2.2 h'.2.2.2.2 e⟩
theorem listText_inj {M M' : List (ℕ × Digest × Bytes)} {o o' : List (ℕ × ℕ)}
    (h : M.length < 256 ∧ (∀ m ∈ M, m.1 < 256 ∧ m.2.2.length = kemBytes) ∧ ∀ y ∈ o, y.1 < 256 ∧ y.2 < 256)
    (h' : M'.length < 256 ∧ (∀ m ∈ M', m.1 < 256 ∧ m.2.2.length = kemBytes) ∧ ∀ y ∈ o', y.1 < 256 ∧ y.2 < 256)
    (c : byte M.length = byte M'.length)
    (e : M.map (byte ·.1) ++ ((M.map fun m => digestBytes m.2.1 ++ m.2.2).flatten ++ (o.map fun c => [byte c.1, byte c.2]).flatten) =
      M'.map (byte ·.1) ++ ((M'.map fun m => digestBytes m.2.1 ++ m.2.2).flatten ++ (o'.map fun c => [byte c.1, byte c.2]).flatten)) :
    M = M' ∧ o = o' := by
  have len : M.length = M'.length := (byte_inj h.1 h'.1).1 c
  obtain ⟨same, e⟩ := List.append_inj e (by simpa using len)
  have size {L : List (ℕ × Digest × Bytes)} (hL : ∀ m ∈ L, m.1 < 256 ∧ m.2.2.length = kemBytes) :
      ∀ u ∈ L.map fun m => digestBytes m.2.1 ++ m.2.2, u.length = 64 + kemBytes := by
    simp only [List.forall_mem_map, List.length_append, length_digestBytes]
    exact fun m hm => by rw [(hL m hm).2]
  obtain ⟨a, rest⟩ := rows_append (size h.2.1) (size h'.2.1) (by simpa using len) e
  refine ⟨List.ext_getElem len fun k l l' => ?_, rows_inj (g := fun c : ℕ × ℕ => [byte c.1, byte c.2]) (n := 2) two_pos (fun _ => rfl)
    (fun c hc c' hc' e => ?_) rest⟩
  · have a1 : byte M[k].1 = byte M'[k].1 := by simpa [l, l'] using congrArg (·[k]?) same
    have a2 : digestBytes M[k].2.1 ++ M[k].2.2 = digestBytes M'[k].2.1 ++ M'[k].2.2 := by simpa [l, l'] using congrArg (·[k]?) a
    exact Prod.ext ((byte_inj (h.2.1 _ (List.getElem_mem l)).1 (h'.2.1 _ (List.getElem_mem l')).1).1 a1)
      (Prod.ext (digest_append.1 a2).1 (digest_append.1 a2).2)
  · simp only [List.cons.injEq, and_true, byte_inj (h.2.2 c hc).1 (h'.2.2 c' hc').1, byte_inj (h.2.2 c hc).2 (h'.2.2 c' hc').2] at e
    exact Prod.ext e.1 e.2

/-! ## The label and one byte show the kind of input -/
variable {κ : Fixed} {K : ℕ} {wide : Bool}
def kindOf : In p (primitives p κ K) → ℕ
  | .mask .. => 30 | .kappa .. => 31 | .stream .. => 32 | .half .. => 33 | .tagKey .. => 34 | .tag .. => 35 | .pad .. => 36
  | .coin _ => 37 | .nonce .. => 38 | .give .. => 39
  | .hash x => match x with
    | .purpose .. => 1 | .record .. => 2
    | .link .. => 3 | .key .. => 4 | .name .. => 5 | .task .. => 7 | .matrix _ => 8 | .objection .. => 11 | .hello .. => 12
    | .list .. => 13 | .head .. => 14 | .gamma .. => 15 | .parcel _ => 16 | .statement .. => 17 | .group .. => 18 | .body _ => 19
    | .message _ => 20 | .approval .. => 21 | .given .. => 22 | .gift _ => 23 | .receipt .. => 25 | .first .. => 40 | .next .. => 41
def kindIn : Label × Bytes → ℕ
  | (.keyMask, _) | (.spareMask, _) => 30 | (.keyName, _) => 31 | (.points, _) => 32 | (.padHalf, _) => 33 | (.tagKey, _) => 34
  | (.tag, _) => 35 | (.pads, _) => 36 | (.challenge, _) => 37 | (.give, _) => 39 | (.view, b) => if b[64]? = some (byte 2) then 40 else 41
  | (_, b) => (b.headD 0).val
theorem kind_raw {x : In p (primitives p κ K)} {b} (h : raw κ K wide x = some b) : kindOf x = kindIn b := by
  rcases x with ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | y | _
  case hash =>
    cases y
    case task j _ k n => rcases j with _ | _ | _ <;> rcases k with _ | _ <;> rcases n with _ | _ <;> cases h <;> rfl
    case parcel w => cases w <;> cases h <;> rfl
    case objection vk => cases vk <;> cases h <;> rfl
    case first => cases h; simp [kindOf, kindIn]
    case next V e => cases e <;> cases h <;> simp [kindOf, kindIn] <;> decide
    all_goals cases h; rfl
  all_goals cases h <;> rfl

theorem oneToOne {x y : In p (primitives p κ K)} {b} (hx : encode κ K wide x = some b) (hy : encode κ K wide y = some b) : x = y := by
  simp only [encode, Option.filter_eq_some_iff, decide_eq_true_eq] at hx hy
  obtain ⟨hx, fx, -⟩ := hx; obtain ⟨hy, fy, -⟩ := hy
  have kind := (kind_raw hx).trans (kind_raw hy).symm
  have e := hx.trans hy.symm
  clear hy
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | x | _ <;> rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | y | _ <;>
    (try cases x) <;> (try cases y) <;> simp only [kindOf, Nat.reduceEqDiff, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one] at kind
  case nonce.nonce => cases hx
  case mask.mask f _ _ _ _ _ _ f' _ _ _ _ _ _ =>
    cases f <;> cases f' <;> simp only [raw, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, if_true, if_false, reduceCtorEq,
      false_and, true_and] at e
    all_goals
      obtain ⟨a, rfl⟩ := List.append_inj e (by simp [pair, word])
      simp only [pair_append fx.2 fy.2, digestBytes_inj] at a
      simp only [a]
  case give.give =>
    obtain ⟨a, rfl⟩ := List.append_inj (Prod.mk.inj (Option.some.inj e)).2 (by simp [pair, word])
    simp only [pair_append fx.2 fy.2, digestBytes_inj] at a
    simp only [a]
  case kappa.kappa | stream.stream | half.half | tagKey.tagKey =>
    simp only [raw, Option.some.injEq, Prod.mk.injEq, true_and, pair_inj fx fy] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e; rfl
  case tag.tag =>
    simp only [raw, Option.some.injEq, Prod.mk.injEq, true_and, pair_append fx.symm fy.symm, digestBytes_inj] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e; rfl
  case pad.pad =>
    simp only [raw, Option.some.injEq, Prod.mk.injEq, true_and, List.append_assoc, pair_append ⟨fx.1, fx.2.1⟩ ⟨fy.1, fy.2.1⟩,
      digest_append, word_inj fx.2.2 fy.2.2, Nat.add_right_cancel_iff] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e; rfl
  case hash.hash.purpose.purpose =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := purposeText_inj fx fy (Prod.mk.inj (Option.some.inj e)).2; rfl
  case hash.hash.link.link =>
    obtain ⟨a, rfl⟩ := List.append_inj (List.cons.inj (Prod.mk.inj (Option.some.inj e)).2).2 (by simp)
    rw [digestBytes_inj.1 a]
  case hash.hash.hello.hello =>
    obtain ⟨a, rfl⟩ := List.append_inj (Prod.mk.inj (Option.some.inj e)).2 (by simp)
    simp only [List.cons_append, List.cons.injEq, true_and, digest_append, digestBytes_inj, byte_inj fx.1 fy.1] at a
    simp only [a]
  case hash.hash.objection.objection _ vk _ vk' =>
    rcases vk with _ | vk; · cases hx
    rcases vk' with _ | vk'; · cases e
    obtain ⟨rfl, rfl⟩ := List.append_inj (List.cons.inj (Prod.mk.inj (Option.some.inj e)).2).2 (fx.1.trans fy.1.symm); rfl
  case hash.hash.approval.approval a _ a' _ =>
    obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := a'
    simp only [raw, Option.some.injEq, Prod.mk.injEq, List.cons_append, List.cons.injEq, true_and, List.append_assoc, digest_append] at e
    obtain ⟨rfl, rfl, rfl⟩ := e; rfl
  case hash.hash.task.task j _ k n j' _ k' n' =>
    rcases j with ⟨_, _⟩ | _ | ⟨_, _, _⟩ <;> rcases k with _ | _ <;> rcases n with _ | _ <;> (try cases hx) <;> rcases j' with ⟨_, _⟩ | _ | ⟨_, _, _⟩ <;>
      rcases k' with _ | _ <;> rcases n' with _ | _ <;>
      simp only [raw, Option.some.injEq, Prod.mk.injEq, List.cons_append, List.nil_append, List.cons.injEq, List.append_assoc,
        digest_append, digestBytes_inj, true_and, reduceCtorEq, zero_ne_one, one_ne_zero, false_and, Fin.reduceEq] at e
    · obtain ⟨rfl, rfl, rfl⟩ := e; rfl
    · obtain ⟨B, w, rfl, rfl, rfl⟩ := e
      rw [(byte_inj fx.1 fy.1).1 B, Nat.succ_injective ((byte_inj fx.2 fy.2).1 w)]
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e; rfl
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
  case hash.hash.gift.gift w w' =>
    obtain ⟨a, rest⟩ := List.append_inj (List.cons.inj (Prod.mk.inj (Option.some.inj e)).2).2 (fx.trans fy.symm)
    exact congrArg (fun u => In.hash (.gift u)) (Prod.ext a (List.ofFn_injective (pack_inj.1 rest)))
  all_goals simp only [raw, Option.some.injEq, Prod.mk.injEq, true_and, List.cons_append, List.cons.injEq, List.append_assoc,
    digest_append, digestBytes_inj, digests_inj, pack_inj, List.nil_append] at e
  case hash.hash.record.record => rw [e.1, flat_inj (by decide) fx fy e.2]
  case hash.hash.head.head => obtain ⟨rfl, a, rfl⟩ := e; rw [(byte_inj fx fy).1 a]
  case hash.hash.gamma.gamma => obtain ⟨rfl, a, rfl⟩ := e; rw [(byte_inj fx.1 fy.1).1 a]
  case hash.hash.key.key =>
    obtain ⟨a, b⟩ := List.append_inj e (by simp only [List.length_ofFn])
    rw [List.ofFn_injective a, List.ofFn_injective (pack_inj.1 b)]
  case hash.hash.statement.statement => obtain ⟨k, rfl, rfl, rfl⟩ := e; rw [(byte_inj fx fy).1 k]
  case hash.hash.group.group =>
    obtain ⟨rfl, c, e⟩ := e
    rw [(numbers_append (x := []) (y := []) fx fy c (by simpa using e)).1]
  case hash.hash.first.first =>
    obtain ⟨rfl, c, e⟩ := e
    obtain ⟨rfl, rfl⟩ := numbers_append fx fy c e; rfl
  case hash.hash.list.list =>
    obtain ⟨rfl, c, e⟩ := e
    obtain ⟨rfl, rfl⟩ := listText_inj fx fy c e; rfl
  all_goals simp only [e]
end Gyre.Party.Many
