import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.Fidelity.ShownRead
import Aggregate.Circuit.Statement.Fidelity.OnRows
import Aggregate.Inner.Proof.BoolHalf.Wit
import Aggregate.Outer.Proof.Decoder.Top
open Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields Aggregate.Iop.MessageClaim

open Classical Finset
open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Events
open Aggregate.Iop.Fidelity.Ran hiding sizes Forces
open Aggregate.Iop.Fidelity.Shown hiding game Play Ruled Ok kindOf_eq head_eq Parsed parsed fold_ok fold_ok_game derived_of sizes_one
open Aggregate.Iop.InnerGame (Labels nums wordOfCell)
open Aggregate.Iop.Mod.InnerGame (Head Reader trees IsC0 reading foldGame Miss Serves)

namespace Aggregate.Iop.Mod.Fidelity

open Aggregate.Iop.Fields (K E4)

variable {β : Type} {ys : List (Shown.System β)} {d : Doms}

theorem stream_uniform [Fintype sorts.Val] :
    WalkGame.Uniform (base d) (innerReader ys d).stream nums := Shown.uniform ys d

theorem kindOf_eq (ok : Tested ys d) {y : Shown.System β} (hy : y ∈ ys) {st : Start sorts}
    (ha : y.kind.Admits st) : kindOf ys st = some y.kind := by
  cases h : kindOf ys st with
  | none => exact absurd (decide_eq_true ha) (List.find?_eq_none.1 h _ (List.mem_map_of_mem hy))
  | some k =>
    obtain ⟨hk, y', hy', rfl⟩ := kindOf_mem h
    rw [ok.kinds y hy y' hy' st ha hk]

theorem head_eq {st : Start sorts} {k : Shown.Kind} (h : kindOf ys st = some k) :
    (innerReader ys d).head st = some (headAt k st) := by simp only [innerReader, h, Option.map_some]

theorem sizes_one (Z : Statement) (Z' : Inner.Statement) (h : Z.pins = Z'.pins) (h' : Z.ids₁ = Z'.ids₁) :
    (sizes Z)[1]? = (Ran.sizes Z')[1]? := by
  have e := Shown.sizes_one Z.old Z' h h'
  simp only [sizes, Ran.sizes, trees, Iop.InnerGame.trees, List.map_append, List.map_cons,
    List.cons_append, List.modifyHead_cons, List.getElem?_cons_succ, List.getElem?_cons_zero] at e ⊢
  exact e

structure Parsed (k : Shown.Kind) (st : Start sorts) (com bm dg : List K) (t : Ran.Run) : Prop where
  admits : k.Admits st
  len : (k.cls.first com bm dg t ++ t.cap 1).length = k.len
  head : headAt k st = head k.cls bm t.s t.clear
  comAt : cut (k.words 0 st.msg) k.cls.before.length k.coms = com
  cap0 : cut (k.words 0 st.msg) (k.cls.before.length + 1) (k.coms - 1) = com.drop 1
  dgAt : cut (k.words 0 st.msg) (k.atS + 1) 7 = dg
  cap1 : (k.words 0 st.msg).drop k.atCap = t.cap 1
theorem parsed {k : Shown.Kind} {st : Start sorts} {com bm dg : List K} {t : Ran.Run}
    (tag : st.tag = Fields.word k.cls.tag) (msg : k.words 0 st.msg = k.cls.first com bm dg t ++ t.cap 1)
    (hs : t.s < 2 ^ (k.cls.pins.n + 1)) (hs' : t.s < 2 ^ 64) (hbm : bm.length = 2 ^ k.cls.pins.n / 64)
    (hdg : dg.length = 7) (hcom : com.length = 1 + 7 * 2 ^ k.cls.pins.capLog)
    (hcl : t.clear.length = k.cls.clear) (hsp : t.spare.length = k.cls.spare)
    (hcap : ∃ tr ∈ (sizes ((head k.cls bm t.s t.clear).on [] 0))[1]?,
      (t.cap 1).length = 7 * 2 ^ tr.1) : Parsed k st com bm dg t := by
  obtain ⟨tr, htr, hcap⟩ := hcap
  have e1 : (Ran.sizes ((k.cls.head k.clearAt [] 0 []).on [] 0)).getD 1 (0, [], 0) = tr := by
    rw [List.getD_eq_getElem?_getD, ← sizes_one ((head k.cls bm t.s t.clear).on [] 0)
      ((k.cls.head k.clearAt [] 0 []).on [] 0) rfl rfl, Option.mem_def.1 htr, Option.getD_some]
  have hlen : (k.cls.first com bm dg t ++ t.cap 1).length = k.len := by
    simp only [Ran.Class.first, Kind.len, e1, Kind.atCap, Kind.atClear, Kind.atS, Kind.coms, Kind.bms,
      List.length_append, List.length_map, List.length_replicate, List.length_singleton]
    omega
  set B := k.cls.before.map Fields.word with hB
  have lB : B.length = k.cls.before.length := List.length_map _
  have cS : cut (k.words 0 st.msg) k.atS 1 = [Fields.word t.s] := by
    rw [msg, Ran.Class.first, ← hB]
    have := cut_mid (B ++ com ++ bm) [Fields.word t.s]
      (dg ++ List.replicate k.cls.pad 0 ++ t.clear ++ t.spare ++ t.cap 1) (i := k.atS) (n := 1)
      (by simp only [List.length_append, Kind.atS, Kind.coms, Kind.bms]; omega) rfl
    simpa only [List.append_assoc] using this
  have gS : (k.words 0 st.msg).getD k.atS 0 = Fields.word t.s := by
    have := congrArg (fun l => l[0]?) cS
    simp only [cut, List.getElem?_take, List.getElem?_drop, Nat.add_zero, Nat.lt_one_iff, if_true,
      List.getElem?_cons_zero] at this
    rw [List.getD_eq_getElem?_getD, this, Option.getD_some]
  have cC : cut (k.words 0 st.msg) k.cls.before.length k.coms = com := by
    rw [msg, Ran.Class.first, ← hB]
    have := cut_mid B com (bm ++ [Fields.word t.s] ++ dg ++ List.replicate k.cls.pad 0 ++ t.clear ++
      t.spare ++ t.cap 1) lB (n := k.coms) hcom
    simpa only [List.append_assoc] using this
  have cB : cut (k.words 0 st.msg) (k.cls.before.length + k.coms) k.bms = bm := by
    rw [msg, Ran.Class.first, ← hB]
    have := cut_mid (B ++ com) bm ([Fields.word t.s] ++ dg ++ List.replicate k.cls.pad 0 ++ t.clear ++
      t.spare ++ t.cap 1) (i := k.cls.before.length + k.coms) (n := k.bms)
      (by simp only [List.length_append, Kind.coms]; omega) hbm
    simpa only [List.append_assoc] using this
  have cL : cut (k.words 0 st.msg) k.atClear k.cls.clear = t.clear := by
    rw [msg, Ran.Class.first, ← hB]
    have := cut_mid (B ++ com ++ bm ++ [Fields.word t.s] ++ dg ++ List.replicate k.cls.pad 0) t.clear
      (t.spare ++ t.cap 1) (i := k.atClear) (n := k.cls.clear)
      (by simp only [List.length_append, List.length_replicate, List.length_singleton, Kind.atClear,
        Kind.atS, Kind.coms, Kind.bms]; omega) hcl
    simpa only [List.append_assoc] using this
  refine ⟨⟨tag, ?_, by rw [msg, hlen], by rw [gS, num_word hs']; exact hs⟩, hlen,
    by rw [headAt]; simp only [cB, cL, gS, num_word hs'], cC, ?_, ?_, ?_⟩
  · rw [msg, Ran.Class.first]; simp only [List.append_assoc]; exact List.prefix_append _ _
  · rw [← cC, cut, cut, List.drop_take, List.drop_drop]
  · rw [msg, Ran.Class.first, ← hB]
    have := cut_mid (B ++ com ++ bm ++ [Fields.word t.s]) dg
      (List.replicate k.cls.pad 0 ++ t.clear ++ t.spare ++ t.cap 1) (i := k.atS + 1) (n := 7)
      (by simp only [List.length_append, List.length_singleton, Kind.atS, Kind.coms, Kind.bms]; omega) hdg
    simpa only [List.append_assoc] using this
  · rw [msg, Ran.Class.first, ← hB]
    refine List.drop_left' ?_
    simp only [List.length_append, List.length_replicate, List.length_singleton, Kind.atCap,
      Kind.atClear, Kind.atS, Kind.coms, Kind.bms]
    omega

theorem KindOk.n_le {k : Shown.Kind} (h : KindOk d k) : k.cls.pins.n ≤ 12 := by
  have := h.1
  simp only [pinnedClasses, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
  rcases this with e | e | e <;> rw [e.1] <;> decide

theorem KindOk.head {k : Shown.Kind} (h : KindOk d k) (bm clear : List K) {s : ℕ}
    (hs : s < 2 ^ (k.cls.pins.n + 1)) : (Fidelity.head k.cls bm s clear).Ok :=
  ⟨h.1, hs, filter_subset _ _, h.2.1⟩

theorem fold_ok [Fintype sorts.Val] (ok : Tested ys d) : (foldReader ys).Ok (base d) nums := by
  refine ⟨draw_uniform ys, ⟨Subtype.val_injective, fun t => t.2⟩, fun s hs s' hs' e => ?_,
    fun s hs => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hs'
    exact ok.keys y hy y' hy' e
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
    obtain ⟨h1, h2, -⟩ := ok.systems y hy
    refine ⟨h1, ?_, h2, fun ρ hρ => words_code ys d ρ (hρ.trans_lt h1.2.2.2.2.2.2)⟩
    rw [← Nat.card_eq_fintype_card, card_E4]
    have := h1.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e <;> rw [e] <;> norm_num [nums, FoldGame.tableOne]

theorem fold_ok_game [Fintype sorts.Val] (ok : Tested ys d) : (foldReader ys).Ok (game ys d) nums :=
  have h := fold_ok ok
  ⟨h.uniform, h.bytes, h.keys, h.systems⟩

theorem inner_ok (ok : Tested ys d) : (innerReader ys d).Ok (foldReader ys) (base d) := by
  have ne : ∀ x, (x = d.leaf ∨ x = d.node ∨ ∃ n, x = d.regLeaf n ∨ x = d.regNode n) →
      label d.tag x ≠ label d.tag d.msgList := fun x hx =>
    label_ne _ (ok.doms.2 x hx).1 ok.doms.1 (ok.doms.2 x hx).2
  refine ⟨fun n => ⟨ne _ (.inr (.inr ⟨n, .inl rfl⟩)), ne _ (.inr (.inr ⟨n, .inr rfl⟩))⟩,
    ne _ (.inl rfl), ne _ (.inr (.inl rfl)), fun st h hh => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hh)
  obtain ⟨ha, y, hy, rfl⟩ := kindOf_mem hk
  have ko := (ok.systems y hy).2.2.2.1
  have hs := ha.2.2.2
  refine ⟨fun e => ?_, ko.head _ _ hs, fun ρ hρ => words_code ys d ρ ?_, fun ρ => ?_⟩
  · exact ko.2.2.2.1 (word_inj (ko.2.2.1.trans (by norm_num)) (by norm_num) (ha.1.symm.trans e))
  · have : 2 ^ y.kind.cls.pins.n ≤ 2 ^ 12 := Nat.pow_le_pow_right two_pos ko.n_le
    have h2 : ρ.length ≤ 2 ^ y.kind.cls.pins.n - 64 := hρ
    omega
  · obtain ⟨-, -, -, -, -, -, -, -, -, hS, -, hF⟩ := ko
    simp only [innerReader, hk, Option.elim_some]
    have w := walk_fair K _ _ (InnerGame.innerQ (wordOfCell (foldReader ys)) e4
      ((headAt y.kind st).on (ρ.map Subtype.val) 0)) _ _
      ((hF _ _ _ (ρ.map Subtype.val) hs).2.2 sorts.Ws (wordOfCell (foldReader ys))) hS
    exact ⟨reread_fair w.1 _, (reread_iop _ _).trans w.2⟩

theorem isC0_msgList {Row : Type} [Inhabited Row] (wd : Row → ℕ → K) (h : Head) (ρ ρ' : MsgList)
    (R : ℕ → ℕ → ℕ → ℕ → ℤ) (c : ℕ → Row) : IsC0 wd (h.on ρ R) c ↔ IsC0 wd (h.on ρ' R) c := Iff.rfl

theorem derived_of {st : Start sorts} {k : Shown.Kind} (hk : kindOf ys st = some k) {ρ : MsgList}
    {R : ℕ → ℕ → ℕ → ℕ → ℤ} {w : Pos → sorts.Ws}
    (h : IsC0 (wordOfCell (foldReader ys)) ((headAt k st).on ρ R)
      ((reading (innerReader ys d) (foldReader ys)).rows st (fun x => {w x}) 0)) :
    (game ys d).derived st w := by
  intro hd hh
  rw [Option.mem_def, head_eq hk] at hh
  cases hh
  exact ⟨R, (isC0_msgList _ _ _ _ _ _).1 h⟩

end Aggregate.Iop.Mod.Fidelity
