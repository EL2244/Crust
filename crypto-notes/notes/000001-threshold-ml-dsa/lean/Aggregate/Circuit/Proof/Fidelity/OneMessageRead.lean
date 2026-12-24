import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.Fidelity.ShownRead
import Aggregate.Circuit.Statement.Fidelity.OneMessage
import Aggregate.Inner.Proof.BoolHalf.Wit
import Aggregate.Outer.Proof.MessageClaim.Top
open Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.MessageClaim Aggregate.Iop.OneMessageInner

open Classical Finset

namespace Aggregate.Iop.Fidelity.OneMessage

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Ran Aggregate.Iop.Fidelity.Shown Aggregate.Iop.InnerGame Aggregate.Iop.Events
open Aggregate.Iop.Fields (K E4)

variable {β : Type} {ys : List (System β)} {d : Doms}

theorem length_words (m : List Octet) : (words m).length = 27 := by
  simp only [words, selWords, List.length_map, List.length_append, List.length_take,
    List.length_replicate, List.length_singleton]
  omega

theorem pad_inj {m m' : List Octet} (h : m.length ≤ m'.length)
    (e : msgPad m = msgPad m') : m = m' := by
  have hn := congrArg List.length e
  simp only [msgPad, List.length_map, List.length_range] at hn
  set n := (64 + m'.length + 1 + 135) / 136 * 136 - 64 with hn'
  have key : ∀ p < n, ∀ a b : ℕ, a < 256 → b < 256 →
      a = (if p < m.length then (m.getD p 0).val else if p = m.length then 0x1f else 0) →
      b = (if p < m'.length then (m'.getD p 0).val else if p = m'.length then 0x1f else 0) → a = b := by
    intro p hp a b ha hb ea eb
    have := congrArg (fun l => l[p]?) e
    simp only [msgPad, hn, ← hn', List.getElem?_map, List.getElem?_range hp, Option.map_some,
      Option.some.injEq, ← ea, ← eb] at this
    have hx : (if p + 1 = n then 0x80 else 0 : ℕ) < 2 ^ 8 := by split_ifs <;> norm_num
    have := congrArg Fin.val this
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) ha hx),
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) hb hx)] at this
    have h2 := congrArg (· ^^^ (if p + 1 = n then 0x80 else 0)) this
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h2
  have hl : m.length = m'.length := by
    by_contra hne
    have := key m'.length (by omega) 0 0x1f (by norm_num) (by norm_num)
      (by rw [if_neg (by omega), if_neg (by omega)]) (by rw [if_neg (by omega), if_pos rfl])
    omega
  refine List.ext_getElem hl fun p h1 h2 => Fin.ext ?_
  exact key p (by omega) _ _ (m[p]).2 (m'[p]).2 (by rw [if_pos h1, List.getD_eq_getElem _ _ h1])
    (by rw [if_pos h2, List.getD_eq_getElem _ _ h2])

theorem words_inj {m m' : List Octet} (h : m.length ≤ 207) (h' : m'.length ≤ 207)
    (e : words m = words m') : m = m' := by
  have e1 : selWords m = selWords m' :=
    List.map_injective_iff.2 (fun a b hab => BitVec.eq_of_toNat_eq (word_inj a.isLt b.isLt hab)) e
  have len : ∀ x : List Octet, (msgPad x).length =
      (64 + x.length + 1 + 135) / 136 * 136 - 64 := fun x => by simp [msgPad]
  have c := fun x => MessageClaim.chunks8_length _ (msgPad x) rfl
  obtain ⟨e2, e3⟩ := List.append_inj' e1 rfl
  have same : (msgPad m).length = (msgPad m').length := by
    rw [len, len]
    by_cases a : 71 < m.length <;> by_cases b : 71 < m'.length
    · omega
    · rw [if_pos a, if_neg b] at e3; exact absurd e3 (by decide)
    · rw [if_neg a, if_pos b] at e3; exact absurd e3 (by decide)
    · omega
  have l1 : (chunks8 (msgPad m)).length ≤ 26 := by rw [c, len]; omega
  have l2 : (chunks8 (msgPad m)).length = (chunks8 (msgPad m')).length := by
    rw [c, c, same]
  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)] at e2
  have e4 := chunks8_inj _ _ _ same rfl (List.append_inj_left e2 l2)
  rcases le_total m.length m'.length with a | a
  exacts [pad_inj a e4, (pad_inj a e4.symm).symm]

theorem message_eq {y : Shown.Kind} {st : Start sorts} {m : List Octet} (h : Spells y st m) :
    message y st = m := by
  have h' : ∃ m, Spells y st m := ⟨m, h⟩
  rw [message, dif_pos h']
  exact words_inj h'.choose_spec.1 h.1 (h'.choose_spec.2.symm.trans h.2)

theorem kindOf_mem {st : Start sorts} {k : Shown.Kind} (h : kindOf ys st = some k) :
    Admits k st ∧ ∃ y ∈ ys, y.kind = k := by
  have h1 := List.find?_some h
  obtain ⟨y, hy, e⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
  exact ⟨of_decide_eq_true h1, y, hy, e⟩

theorem kindOf_eq (ok : Ok ys d) {y : System β} (hy : y ∈ ys) {st : Start sorts}
    (ha : Admits y.kind st) : kindOf ys st = some y.kind := by
  cases h : kindOf ys st with
  | none => exact absurd (decide_eq_true ha) (List.find?_eq_none.1 h _ (List.mem_map_of_mem hy))
  | some k =>
    obtain ⟨hk, y', hy', rfl⟩ := kindOf_mem h
    rw [ok.kinds y hy y' hy' st ha hk]

theorem head_eq {st : Start sorts} {k : Shown.Kind} (h : kindOf ys st = some k) :
    (innerReader ys d).head st = some (head k st) ∧ (innerReader ys d).msg st = message k st := by
  simp only [innerReader, h, Option.map_some, Option.elim_some, and_self]

structure Parsed (k : Shown.Kind) (st : Start sorts) (m : List Octet) (com bm : List K)
    (t : Ran.Run) : Prop where
  admits : Admits k st
  head : OneMessage.head k st = k.cls.head k.clearAt bm t.s t.clear
  message : OneMessage.message k st = m
  comAt : cut (k.words 0 st.msg) (atCom k) k.coms = com
  cap0 : cut (k.words 0 st.msg) (atCom k + 1) (k.coms - 1) = com.drop 1
  cap1 : (k.words 0 st.msg).drop k.atCap = t.cap 1

theorem parsed {k : Shown.Kind} (hk : Fair d k) {st : Start sorts} {m : List Octet}
    {com bm : List K} {t : Ran.Run} (tag : st.tag = Fields.word k.cls.tag)
    (msg : k.words 0 st.msg = first k.cls m com bm t ++ t.cap 1) (hm : m.length ≤ 207)
    (hs : t.s < 2 ^ (k.cls.pins.n + 1)) (hbm : bm.length = 2 ^ k.cls.pins.n / 64)
    (hcom : com.length = 1 + 7 * 2 ^ k.cls.pins.capLog) (hcl : t.clear.length = k.cls.clear)
    (hsp : t.spare.length = k.cls.spare) (hcap : (t.cap 1).length = k.len - k.atCap) :
    Parsed k st m com bm t := by
  obtain ⟨ko, h7, h20, -⟩ := hk
  have n12 := ko.n_le
  have hs' : t.s < 2 ^ 64 := hs.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlen : k.atCap ≤ k.len := Nat.le_add_right _ _
  set A := (k.cls.before.take 7).map Fields.word with hA
  set B := (k.cls.before.drop 7).map Fields.word with hB
  set Z : List K := List.replicate (k.cls.pad - 20) 0 with hZ
  have lA : A.length = 7 := by simp [hA, h7]
  have lB : B.length = k.cls.before.length - 7 := by simp [hB]
  have lZ : Z.length = k.cls.pad - 20 := List.length_replicate
  have lW := length_words m
  have lc : com.length = k.coms := hcom
  have lb : bm.length = k.bms := hbm
  rw [first, ← hA, ← hB, ← hZ] at msg
  have part : ∀ (a b c : List K) (i n : ℕ), k.words 0 st.msg = a ++ b ++ c → a.length = i →
      b.length = n → cut (k.words 0 st.msg) i n = b := fun a b c i n e h1 h2 => e ▸ cut_mid a b c h1 h2
  have cW := part A (words m) (B ++ com ++ bm ++ [Fields.word t.s] ++ Z ++ t.clear ++ t.spare ++ t.cap 1)
    7 27 (by simp only [msg, List.append_assoc]) lA lW
  have cC := part (A ++ words m ++ B) com (bm ++ [Fields.word t.s] ++ Z ++ t.clear ++ t.spare ++ t.cap 1)
    (atCom k) k.coms (by simp only [msg, List.append_assoc])
    (by simp only [List.length_append, atCom]; omega) lc
  have cB := part (A ++ words m ++ B ++ com) bm ([Fields.word t.s] ++ Z ++ t.clear ++ t.spare ++ t.cap 1)
    (atCom k + k.coms) k.bms (by simp only [msg, List.append_assoc])
    (by simp only [List.length_append, atCom]; omega) lb
  have cS := part (A ++ words m ++ B ++ com ++ bm) [Fields.word t.s] (Z ++ t.clear ++ t.spare ++ t.cap 1)
    (atS k) 1 (by simp only [msg, List.append_assoc])
    (by simp only [List.length_append, atS, atCom]; omega) rfl
  have cL := part (A ++ words m ++ B ++ com ++ bm ++ [Fields.word t.s] ++ Z) t.clear (t.spare ++ t.cap 1)
    k.atClear k.cls.clear (by simp only [msg, List.append_assoc])
    (by simp only [List.length_append, List.length_singleton, Kind.atClear, Kind.atS]; omega) hcl
  have gS : (k.words 0 st.msg).getD (atS k) 0 = Fields.word t.s := by
    have := congrArg (fun l => l[0]?) cS
    simp only [cut, List.getElem?_take, List.getElem?_drop, Nat.add_zero, Nat.lt_one_iff, if_true,
      List.getElem?_cons_zero] at this
    rw [List.getD_eq_getElem?_getD, this, Option.getD_some]
  have lF : (A ++ words m ++ B ++ com ++ bm ++ [Fields.word t.s] ++ Z ++ t.clear ++ t.spare).length =
      k.atCap := by
    simp only [List.length_append, List.length_singleton, Kind.atCap, Kind.atClear, Kind.atS]; omega
  refine ⟨⟨tag, ?_, ⟨m, hm, cW⟩, ?_, ?_, by rw [gS, num_word hs']; exact hs⟩,
    by rw [head]; simp only [cB, cL, gS, num_word hs'], message_eq ⟨hm, cW⟩, cC, ?_, ?_⟩
  · rw [msg]; simp only [List.append_assoc]; exact List.prefix_append _ _
  · rw [msg]
    simp only [List.append_assoc]
    rw [← List.append_assoc A, List.drop_left' (by rw [List.length_append]; omega)]
    exact List.prefix_append _ _
  · rw [msg, List.length_append, lF]; omega
  · rw [← cC, cut, cut, List.drop_take, List.drop_drop]
  · rw [msg]; exact List.drop_left' lF

theorem uniform [Fintype sorts.Val] (ys : List (System β)) (d : Doms) :
    WalkGame.Uniform (base d) (innerReader ys d).stream nums := by
  exact Shown.uniform ([] : List (Shown.System Unit)) d

theorem fold_ok [Fintype sorts.Val] (ok : Ok ys d) : (foldReader ys).Ok nums := by
  refine ⟨draw_uniform ([] : List (Shown.System Unit)), fun s hs s' hs' e => ?_, fun s hs => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hs'
    exact ok.keys y hy y' hy' e
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
    obtain ⟨h1, h2, -⟩ := ok.systems y hy
    refine ⟨h1, ?_, h2⟩
    rw [← Nat.card_eq_fintype_card, card_E4]
    have := h1.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e <;> rw [e] <;> norm_num [nums, FoldGame.tableOne]

theorem pinned_wide (hT : PinnedTablesStmt) {k : Shown.Kind} (h : k.Ok d) (bm clear : List K)
    {s : ℕ} (hs : s < 2 ^ (k.cls.pins.n + 1)) (m : List Octet) (R : ℕ → ℕ → ℕ → ℕ → ℤ) :
    let Z := OneMessageInner.wide (k.cls.head k.clearAt bm s clear) m R
    Pinned Z ∧ (Z.Counted → Z.M.Means Z.l Z.pins.t) := by
  intro Z
  have := hT _ h.1 k.cls.ids₁ Z.l s Z.msg hs (filter_subset _ _) h.2.1
  exact ⟨⟨this.1, (h.pinned hT bm clear hs [] 0).1.2⟩, fun hC => (this.2 hC).1⟩

theorem inner_ok (hT : PinnedTablesStmt) (ok : Ok ys d) : (innerReader ys d).Ok (base d) := by
  have ne : ∀ x, (x = d.leaf ∨ x = d.node ∨ ∃ n, x = d.regLeaf n ∨ x = d.regNode n) →
      label d.tag x ≠ label d.tag d.msgList := fun x hx =>
    label_ne _ (ok.doms.2 x hx).1 ok.doms.1 (ok.doms.2 x hx).2
  refine ⟨fun n => ⟨ne _ (.inr (.inr ⟨n, .inl rfl⟩)), ne _ (.inr (.inr ⟨n, .inr rfl⟩))⟩,
    ne _ (.inl rfl), ne _ (.inr (.inl rfl)), fun st h hh => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hh)
  obtain ⟨ha, y, hy, rfl⟩ := kindOf_mem hk
  obtain ⟨ko, -, -, hF⟩ := (ok.systems y hy).2.2.2.1
  have hs := ha.2.2.2.2.2
  refine ⟨(pinned_wide hT ko _ _ hs [] 0).1, fun R => (pinned_wide hT ko _ _ hs _ R).2, ?_⟩
  simp only [innerReader, hk, Option.elim_some]
  have w := walk_fair K _ _ (innerQ wordAt e4 (OneMessageInner.wide (head y.kind st) (message y.kind st) 0))
    _ _ (hF _ _ _ _ hs sorts.Ws wordAt) ko.2.2.2.2.2.2.2.2.2.1
  exact ⟨reread_fair w.1 _, (reread_iop _ _).trans w.2⟩

theorem isC0_msg {Row : Type} {wd : Row → ℕ → K} {h : Head} {m m' : List Octet}
    {R : ℕ → ℕ → ℕ → ℕ → ℤ} {c : ℕ → Row} (e : IsC0 wd (OneMessageInner.wide h m R) c) :
    IsC0 wd (OneMessageInner.wide h m' R) c := (Iff.rfl : IsC0 wd (OneMessageInner.wide h m R) c ↔ _).1 e

theorem derived_of {st : Start sorts} {k : Shown.Kind} (hk : kindOf ys st = some k)
    {m : List Octet} {R : ℕ → ℕ → ℕ → ℕ → ℤ} {w : Pos → sorts.Ws}
    (h : IsC0 wordAt (OneMessageInner.wide (head k st) m R)
      ((OneMessageInner.reading (innerReader ys d)).rows st (fun x => {w x}) 0)) :
    (game ys d).derived st w := by
  intro hd hh
  rw [Option.mem_def, (head_eq hk).1] at hh
  cases hh
  exact ⟨R, isC0_msg h⟩

end Aggregate.Iop.Fidelity.OneMessage
