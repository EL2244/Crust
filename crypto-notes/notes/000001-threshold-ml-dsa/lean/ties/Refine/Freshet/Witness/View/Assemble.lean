import Refine.Freshet.Witness.View.Gather
import Refine.Freshet.Proof.Finds.Shares
/-! # T true shares give the response at the first try -/
noncomputable section
namespace Refine.Freshet.View
open Common Rust Spec Progress Classical Polynomial
open Refine.RangeKeys.Spec (Vals cut pack unpack subVals packedLen)
open Refine.QuorumLock (get_set)
variable [Lock] {O : Oracles} {dig : Bytes}

theorem ballot_length (h : Holding) (T : Table) (lock : ℕ) (row column : List F) :
    (h.ballot O T lock dig row column).length = (if lock = 0 then 32 else 24) + 16 + 26 * row.length + 10 * T.s.n := by
  have e (y : F) : (check O dig lock h.me y).length = if lock = 0 then 32 else 24 := by
    rw [check]; split_ifs <;> exact List.length_ofFn
  have e' (seed : Bytes) : (spice O seed lock dig).length = 16 := List.length_ofFn
  simp only [Holding.ballot, List.length_append, e, e', encs_length]
  rw [blocks_length (m := 10) (by exact fun _ _ => List.length_ofFn), Setting.parties, List.length_range']
/-- Taking off the pads of distinct voters changes their values alone. -/
theorem uncover_values {s : Setting} {J : List ℕ} (nd : J.Nodup) {x : Shares}
    (h : ∀ i ∈ J, 1 ≤ i ∧ i ≤ x.values.length ∧ x.clear[i - 1]! = false) {i : ℕ} (hi : 1 ≤ i) :
    (J.foldl (Shares.uncover O s) x).values[i - 1]! =
      if i ∈ J then subVals x.values[i - 1]! (pad O x.dig i (valueAt x.tally.opened i) s.width) else x.values[i - 1]! := by
  induction J generalizing x with
  | nil => rfl
  | cons a J ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    obtain ⟨a1, a2, a3⟩ := h a List.mem_cons_self
    rw [List.foldl_cons, Shares.uncover, if_neg (by simp only [a3]; nofun), ih n2 fun j hj => ?_]
    · simp only [get_set (show a - 1 < x.values.length by omega), List.mem_cons]
      by_cases e : i = a
      · simp only [e, n1, if_true, if_false, true_or]
      · simp only [e, false_or, if_neg (show ¬ i - 1 = a - 1 by omega)]
    · obtain ⟨j1, j2, j3⟩ := h j (List.mem_cons_of_mem _ hj)
      have : a - 1 ≠ j - 1 := fun e => n1 (by rwa [show a = j by omega])
      refine ⟨j1, by rwa [List.length_set], ?_⟩
      rwa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne this, ← List.getElem!_eq_getElem?_getD]

variable {T : Table} {c : Fin T.s.t → Fin (T.s.f + 1) → F} {V : Fin T.s.n → Vals} {u : List (Fin T.s.n)} {x : Shares}
variable (O dig T c V) in
/-- The shares hold the ballots that c gives the parties u, and their values V under the pads. -/
structure Held (u : List (Fin T.s.n)) (x : Shares) : Prop where
  (dig' : x.dig = dig) (got : Got O T.s c 1 dig u x.tally) (length : x.values.length = T.s.n)
  (clear : x.clear = .replicate T.s.n false) (spent : x.spent = 0) (values : ∀ i ∈ u, x.values[i.val]! = V i)
theorem held_new (tab M : Bytes) : Held O (digest O tab M) T c V [] (.new O T.s tab M) :=
  ⟨rfl, got_new c, List.length_replicate, rfl, rfl, nofun⟩
theorem Held.add (g : Held O dig T c V u x) (hs : T.s.Ok) (hT : T.Ok) {i : Fin T.s.n} (hi : i ∉ u) {h : Holding} (me : h.me = i + 1)
    (hV : (V i).length = T.s.width) :
    ∃ y, x.add T.s (i + 1) (h.ballot O T 1 dig (rowFor c (i + 1)) (columnFor T c (i + 1)) ++ pack (V i)) = .ok y ∧
      Held O dig T c V (u ++ [i]) y := by
  obtain ⟨y, e, got⟩ := g.got.add hs hT le_rfl hi me (pack (V i))
  have l : (pack (V i)).length = T.s.shareLen := by
    rw [Refine.RangeKeys.pack_length, hV, packedLen, Setting.width, Setting.shareLen]; omega
  have b := ballot_length (O := O) (dig := dig) h T 1 (rowFor c (i + 1)) (columnFor T c (i + 1))
  rw [rowFor, List.length_ofFn, ← rowFor, if_neg one_ne_zero] at b
  refine ⟨{ x with tally := y, values := x.values.set i (V i) }, ?_, g.dig', got, List.length_set.trans g.length, g.clear, g.spent,
    fun j hj => ?_⟩
  · rw [Shares.add, if_neg (by rw [List.length_append, b, l, Setting.secondLen, Setting.rowLen]; omega), List.length_append, l,
      Nat.add_sub_cancel, List.drop_left, ← hV, Refine.RangeKeys.unpack_pack, e]
    rfl
  · simp only [get_set (i.isLt.trans_eq g.length.symm)]
    split_ifs with c
    · rw [Fin.ext c]
    · exact g.values j ((List.mem_append.1 hj).resolve_right fun e => c (congrArg _ (List.mem_singleton.1 e)))
/-- If the values in clear lie on polynomials of degree e with z at the slots, the call signs z. -/
theorem Held.assemble {who : List (Fin T.s.n)} (g : Held O dig T c V who x) (hs : T.s.Ok) (nd : who.Nodup) (hl : who.length = T.s.t)
    {o : Opened} (hd : o.dig = dig) (ht : o.tab = T.tab) {ch : Challenge} (hc : o.challenge O T = .ok ch) {p : ℕ → Fq[X]} {z : Vec 5 Fq}
    (hp : ∀ k, (p k).natDegree ≤ T.s.degree)
    (hz : ∀ i : Fin (5 * 256), (p (256 * (i.divNat / T.s.slots) + i.modNat)).eval (slot (i.divNat % T.s.slots)) = z i)
    (hV : ∀ i, subVals (V i) (pad O dig (i + 1) (lockAt T.s c 0 (i + 1)) T.s.width) =
      (List.range T.s.width).map fun k => (p k).eval ((i.val + 1 : ℕ) : Fq)) (coins : Bytes) :
    ∀ σ ∈ signed (T.terms.keyFor ch.place) ch (z + shiftOf ch.entry.shift),
      (x.assemble O T o coins (who.map (·.val + 1))).1 = some (o.salt ++ σ, []) := by
  intro σ hσ
  obtain ⟨o1, o2⟩ := order_ok nd
  obtain ⟨y1, y2, y3⟩ := g.got.opens hs nd hl
  have len : (who.map (·.val + 1)).length = T.s.t := (List.length_map _).trans hl
  have sz := hs.sizes
  simp only [Shares.assemble, hc]
  generalize x.tally.open O T.s _ = y at y1 y2 y3 ⊢
  have rank := Found.ranked_nodup (O := O) (s := T.s) { x with tally := y } (who.map (·.val + 1))
  have head : (Shares.ranked O T.s { x with tally := y } (who.map (·.val + 1))).take (T.s.degree + 1) =
      (who.map (·.val + 1)).take (T.s.degree + 1) := by
    rw [Shares.ranked, firstOf_all o1 y3 (by omega), List.take_append_of_le_length (by omega)]
  generalize Shares.ranked O T.s _ _ = P at rank head ⊢
  have long : T.s.degree + 1 ≤ P.length := by
    have := congrArg List.length head
    rw [List.length_take, List.length_take] at this
    omega
  have mem (j) (hj : j ∈ P.take (T.s.degree + 1)) : ∃ i ∈ who, i.val + 1 = j := List.mem_map.1 (List.mem_of_mem_take (head ▸ hj))
  have e : Shares.response T.s ((P.take (T.s.degree + 1)).foldl (Shares.uncover O T.s) { x with tally := y }) P = z := by
    refine Found.response_eq rank long hp hz fun j hj => ?_
    rw [uncover_values (rank.sublist (List.take_sublist ..)) (fun j hj => ?_) (by obtain ⟨i, -, rfl⟩ := mem j hj; omega), if_pos hj]
    all_goals obtain ⟨i, hi, rfl⟩ := mem j hj
    · refine ⟨⟨by omega, i.isLt.trans_le hs.2⟩, ?_⟩
      simp only [Nat.add_sub_cancel, g.values i hi, g.dig', y2, hV]
    · exact ⟨by omega, i.isLt.trans_eq g.length.symm, by simp [g.clear]⟩
  rw [if_neg (not_or.2 ⟨not_not.2 (hd.trans g.dig'.symm), not_not.2 ht⟩), if_neg (List.ne_nil_of_length_pos (by omega)),
    if_neg (by rw [g.spent]; omega), Shares.sign, e, Option.mem_def.1 hσ]
  rfl

end Refine.Freshet.View
