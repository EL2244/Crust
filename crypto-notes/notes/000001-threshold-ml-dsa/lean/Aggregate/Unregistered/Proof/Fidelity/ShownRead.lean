import Aggregate.Circuit.Proof.Fidelity.Gadget
import Aggregate.Circuit.Proof.Fidelity.ShownRead
import Aggregate.Inner.Proof.BoolHalf.Wit
import Aggregate.Outer.Proof.PinnedReading.Top
import Aggregate.Unregistered.Proof.Games.End
import Aggregate.Unregistered.Statement.Fidelity.Shown
open Aggregate.Circuit.Unregistered Aggregate.Iop.Fields Aggregate.Iop.InnerGame.Any Compressed

open Classical Finset
open Aggregate.Circuit.Unregistered.KDefine (Entry GameK RulesK yK)

namespace Aggregate.Iop.Fidelity.Shown.Any

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.WalkGame hiding entries
open Aggregate.Iop.Fidelity.Ran (num e4 entries started)
open Aggregate.Iop.Fidelity.Ran.Any (sizes Forces)
open Aggregate.Iop.InnerGame (Labels proofTree)
open Aggregate.Iop.InnerGame.Any (Head Reader IsC0 trees reading wordOfCell boundaryAt firstBoundary)
open Aggregate.Iop.FoldGame.Any (caps foldGame foldFrame muWords Tested)
open Aggregate.Iop.Events (Hashed digOf)
open Aggregate.Circuit.Unregistered.Gm (claimK)
open Aggregate.Iop.Fields (K E4)

variable {β : Type} (ys : List (System β)) (d : Doms)

theorem bits_word (w : BitVec 64) : wordBits (Fields.word w.toNat) = w := by
  simp only [wordBits, num_word w.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem word_bits (k : K) : Fields.word (wordBits k).toNat = k := by
  rw [wordBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (num_lt k), word_num]

theorem wordOfCell_eq (w : sorts.Ws) (i : ℕ) : wordOfCell (foldReader ys) w i = w.2.1.1.getD i 0 := by
  simp only [wordOfCell, foldReader, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w.2.1.1[i]? with
  | none => exact word_zero
  | some k => exact word_bits k

theorem uniform [Fintype sorts.Val] :
    WalkGame.Uniform (base d).frame (innerReader ys d).stream caps := by
  refine ⟨fun g => ?_, fun k => ?_, fun y => ?_, fun w => ?_⟩
  · let f : sorts.Val →+ sorts.Dig := ⟨⟨(base d).frame.dig, rfl⟩, fun _ _ => rfl⟩
    have := chance_hom f (fun g => ⟨(0, fun p => if h : p.val < 7 then g ⟨p, h⟩ else 0), by
      funext i; exact dif_pos i.2⟩) g
    refine this.le.trans ?_
    rw [card_words, Nat.cast_pow, Nat.cast_ofNat]
    exact le_rfl
  · have := chance_hom (AddMonoidHom.fst (Fin 8 → K) (Fin 224 → K)) Prod.fst_surjective k
    refine this.le.trans ?_
    rw [card_words, Nat.cast_pow, Nat.cast_ofNat]
    exact one_div_le_one_div_of_le (pow_pos two_pos 507) (pow_le_pow_right₀ one_le_two (by norm_num))
  · have := chance_hom (AddMonoidHom.snd (Fin 8 → K) (Fin 224 → K)) Prod.snd_surjective y
    rw [← Nat.card_eq_fintype_card]; exact this
  · exact (List.length_take_le _ _).trans (by norm_num [caps])

theorem draw_uniform [Fintype sorts.Val] (e : E4) :
    chance {u | (foldReader ys).draw u = e} = 1 / Fintype.card E4 := by
  let f : sorts.Val →+ E4 := ⟨⟨(foldReader ys).draw, by
      simp only [foldReader, el_four]; simp [emb_zero]⟩, fun u v => by
    simp only [foldReader, el_four, Prod.snd_add, Pi.add_apply, map_add, add_mul]; ring⟩
  rw [← Nat.card_eq_fintype_card]
  refine chance_hom f (fun e => ?_) e
  obtain ⟨c, rfl⟩ := emb_surjective e
  choose k hk using limb_words.1 c
  refine ⟨(0, fun p => k p), ?_⟩
  have := limb_words.2.1 c
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, hk] at this
  show Fold.el limbs embAlg [k 0, k 1, k 2, k 3] = _
  rw [el_four, ← embAlg_apply]
  exact congrArg embAlg this

theorem code_length (ρ : List sorts.Txt) :
    (ρ.flatMap fun t => List.ofFn t.2.1 ++ (muWords t.2.2.1).map fun w => Fields.word w.toNat).length = 15 * ρ.length := by
  induction ρ with
  | nil => rfl
  | cons t ρ ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [List.length_append, List.length_ofFn, List.length_map, FoldGame.Any.muWords_length, List.length_cons]
    omega

theorem code_words {ρ ρ' : List sorts.Txt}
    (e : (ρ.flatMap fun t => List.ofFn t.2.1 ++ (muWords t.2.2.1).map fun w => Fields.word w.toNat) =
      ρ'.flatMap fun t => List.ofFn t.2.1 ++ (muWords t.2.2.1).map fun w => Fields.word w.toNat) :
    ρ.map Prod.snd = ρ'.map Prod.snd := by
  have hl : ρ.length = ρ'.length := by have := congrArg List.length e; rw [code_length, code_length] at this; omega
  induction ρ generalizing ρ' with
  | nil => cases ρ' <;> simp_all
  | cons t l ih =>
    cases ρ' with
    | nil => simp at hl
    | cons t' l' =>
      simp only [List.flatMap_cons, List.append_assoc] at e
      obtain ⟨e1, e⟩ := List.append_inj e (by simp)
      obtain ⟨e2, e⟩ := List.append_inj e (by simp [FoldGame.Any.muWords_length])
      have e3 := congrArg (List.map wordBits) e2
      simp only [List.map_map, Function.comp_def, bits_word, List.map_id'] at e3
      rw [List.map_cons, List.map_cons, ih e (by simpa using hl), Prod.ext (List.ofFn_injective e1)
        (Subtype.ext (FoldGame.Any.muWords_inj t.2.2.2 t'.2.2.2 e3))]

theorem coded : (foldReader ys).Coded (base d) 1008 := by
  refine ⟨fun t => t.2.2.2, fun ρ ρ' h h' e => ?_⟩
  have e1 : (ρ.map Prod.fst).headD 0 = (ρ'.map Prod.fst).headD 0 := congrArg (·.1) e
  have e2 := congrArg (·.2.1.1) e
  have e3 : (if ∀ t ∈ ρ, t.1 = (ρ.map Prod.fst).headD 0 then [] else (ρ.map Prod.fst).take 1008) =
    if ∀ t ∈ ρ', t.1 = (ρ'.map Prod.fst).headD 0 then [] else (ρ'.map Prod.fst).take 1008 := congrArg (·.2.2.1) e
  change (input _).1 = (input _).1 at e2
  rw [input_val (by rw [code_length]; omega), input_val (by rw [code_length]; omega)] at e2
  have e4 := code_words e2
  have hl : ρ.length = ρ'.length := by simpa using congrArg List.length e4
  rw [List.take_of_length_le (by simpa using h), List.take_of_length_le (by simpa using h')] at e3
  have e5 : ρ.map Prod.fst = ρ'.map Prod.fst := by
    split_ifs at e3 with a b b
    · refine List.ext_getElem (by simpa using hl) fun i h1 h2 => ?_
      rw [List.getElem_map, List.getElem_map, a _ (List.getElem_mem _), b _ (List.getElem_mem _), e1]
    · obtain rfl : ρ' = [] := by simpa using e3.symm
      simp at b
    · obtain rfl : ρ = [] := by simpa using e3
      simp at a
    · exact e3
  rw [← List.zip_unzip ρ, ← List.zip_unzip ρ', List.unzip_eq_map, List.unzip_eq_map, e4, e5]

theorem keyOf_words {pk : List Circuit.Octet} (h : pk.length = 1952) :
    keyOf ((keyWords pk).map fun w => Fields.word w.toNat) = pk := by
  have e : ((keyWords pk).map fun w => Fields.word w.toNat).map wordBits = keyWords pk := by
    rw [List.map_map]
    exact (List.map_congr_left fun w _ => bits_word w).trans (List.map_id _)
  have ex : ∃ pk', pk'.length = 1952 ∧ keyWords pk' =
      ((keyWords pk).map fun w => Fields.word w.toNat).map wordBits := ⟨pk, h, e.symm⟩
  rw [keyOf, dif_pos ex]
  exact order_all.2.1 _ _ ex.choose_spec.1 h (ex.choose_spec.2.trans e)

variable {ys d}

theorem kindOf_mem {st : Start sorts} {k : Kind} (h : kindOf ys st = some k) :
    k.Admits st ∧ ∃ y ∈ ys, y.kind = k := by
  have h1 := List.find?_some h
  obtain ⟨y, hy, e⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
  exact ⟨of_decide_eq_true h1, y, hy, e⟩

theorem kindOf_eq (ok : Ok ys d) {y : System β} (hy : y ∈ ys) {st : Start sorts}
    (ha : y.kind.Admits st) : kindOf ys st = some y.kind := by
  cases h : kindOf ys st with
  | none => exact absurd (decide_eq_true ha) (List.find?_eq_none.1 h _ (List.mem_map_of_mem hy))
  | some k =>
    obtain ⟨hk, y', hy', rfl⟩ := kindOf_mem h
    rw [ok.kinds y hy y' hy' st ha hk]

theorem head_eq {st : Start sorts} {k : Kind} (h : kindOf ys st = some k) :
    (innerReader ys d).head st = some (k.head st) := by simp only [innerReader, h, Option.map_some]

theorem sizes_one (Z Z' : Inner.Any.Digested) (h : Z.pins = Z'.pins) (h' : Z.ids₁ = Z'.ids₁) :
    (sizes Z)[1]? = (sizes Z')[1]? := by
  simp only [sizes, trees, List.map_append, List.map_cons, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, h, h']

structure Parsed (k : Kind) (st : Start sorts) (com : List K) (cnt : K) (dg : List K) (t : Ran.Any.Run) : Prop where
  admits : k.Admits st
  len : (k.cls.first com cnt dg t ++ t.cap 1).length = k.len
  head : k.head st = k.cls.head k.clearAt (num cnt) t.clear
  comAt : cut (k.words 0 st.msg) k.cls.before.length k.coms = com
  cap0 : cut (k.words 0 st.msg) (k.cls.before.length + 1) (k.coms - 1) = com.drop 1
  dgAt : cut (k.words 0 st.msg) (k.atS + 1) 7 = dg
  cap1 : (k.words 0 st.msg).drop k.atCap = t.cap 1

theorem parsed {k : Kind} {st : Start sorts} {com dg : List K} {cnt : K} {t : Ran.Any.Run}
    (tag : st.tag = Fields.word k.cls.tag) (msg : k.words 0 st.msg = k.cls.first com cnt dg t ++ t.cap 1)
    (hs : 16 < num cnt) (hs' : num cnt ≤ 2 ^ k.cls.pins.n)
    (hdg : dg.length = 7) (hcom : com.length = 1 + 7 * 2 ^ k.cls.pins.capLog)
    (hcl : t.clear.length = k.cls.clear) (hsp : t.spare.length = k.cls.spare)
    (hcap : ∃ tr ∈ (sizes (k.cls.head k.clearAt (num cnt) t.clear).blank)[1]?,
      (t.cap 1).length = 7 * 2 ^ tr.1) : Parsed k st com cnt dg t := by
  obtain ⟨tr, htr, hcap⟩ := hcap
  have e1 : (sizes (k.cls.head k.clearAt 0 []).blank).getD 1 (0, [], 0) = tr := by
    rw [List.getD_eq_getElem?_getD, sizes_one (k.cls.head k.clearAt 0 []).blank
      (k.cls.head k.clearAt (num cnt) t.clear).blank (by simp only [Head.blank, Head.on, Ran.Any.Class.head])
      (by simp only [Head.blank, Head.on, Ran.Any.Class.head]),
      Option.mem_def.1 htr, Option.getD_some]
  have hlen : (k.cls.first com cnt dg t ++ t.cap 1).length = k.len := by
    simp only [Ran.Any.Class.first, Kind.len, e1, Kind.atCap, Kind.atClear, Kind.atS, Kind.coms,
      List.length_append, List.length_map, List.length_replicate, List.length_singleton]
    omega
  set B := k.cls.before.map Fields.word with hB
  have lB : B.length = k.cls.before.length := List.length_map _
  have cS : cut (k.words 0 st.msg) k.atS 1 = [cnt] := by
    rw [msg, Ran.Any.Class.first, ← hB]
    have := cut_mid (B ++ com) [cnt]
      (dg ++ List.replicate k.cls.pad 0 ++ t.clear ++ t.spare ++ t.cap 1) (i := k.atS) (n := 1)
      (by simp only [List.length_append, Kind.atS, Kind.coms]; omega) rfl
    simpa only [List.append_assoc] using this
  have gS : (k.words 0 st.msg).getD k.atS 0 = cnt := by
    have := congrArg (fun l => l[0]?) cS
    simp only [cut, List.getElem?_take, List.getElem?_drop, Nat.add_zero, Nat.lt_one_iff, if_true,
      List.getElem?_cons_zero] at this
    rw [List.getD_eq_getElem?_getD, this, Option.getD_some]
  have cC : cut (k.words 0 st.msg) k.cls.before.length k.coms = com := by
    rw [msg, Ran.Any.Class.first, ← hB]
    have := cut_mid B com ([cnt] ++ dg ++ List.replicate k.cls.pad 0 ++ t.clear ++
      t.spare ++ t.cap 1) lB (n := k.coms) hcom
    simpa only [List.append_assoc] using this
  have cL : cut (k.words 0 st.msg) k.atClear k.cls.clear = t.clear := by
    rw [msg, Ran.Any.Class.first, ← hB]
    have := cut_mid (B ++ com ++ [cnt] ++ dg ++ List.replicate k.cls.pad 0) t.clear
      (t.spare ++ t.cap 1) (i := k.atClear) (n := k.cls.clear)
      (by simp only [List.length_append, List.length_replicate, List.length_singleton, Kind.atClear,
        Kind.atS, Kind.coms]; omega) hcl
    simpa only [List.append_assoc] using this
  refine ⟨⟨tag, ?_, by rw [msg, hlen], by rw [gS]; exact hs, by rw [gS]; exact hs'⟩, hlen,
    by rw [Kind.head]; simp only [cL, gS], cC, ?_, ?_, ?_⟩
  · rw [msg, Ran.Any.Class.first]; simp only [List.append_assoc]; exact List.prefix_append _ _
  · rw [← cC, cut, cut, List.drop_take, List.drop_drop]
  · rw [msg, Ran.Any.Class.first, ← hB]
    have := cut_mid (B ++ com ++ [cnt]) dg
      (List.replicate k.cls.pad 0 ++ t.clear ++ t.spare ++ t.cap 1) (i := k.atS + 1) (n := 7)
      (by simp only [List.length_append, List.length_singleton, Kind.atS, Kind.coms]; omega) hdg
    simpa only [List.append_assoc] using this
  · rw [msg, Ran.Any.Class.first, ← hB]
    refine List.drop_left' ?_
    simp only [List.length_append, List.length_replicate, List.length_singleton, Kind.atCap,
      Kind.atClear, Kind.atS, Kind.coms]
    omega

theorem Kind.Ok.n_le {k : Kind} (h : k.Ok d) : k.cls.pins.n ≤ 10 := by
  have := h.1
  simp only [Inner.Any.pinnedClasses, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
  rcases this with e | e | e <;> rw [e.1] <;> decide

theorem fold_ok [Fintype sorts.Val] (ok : Ok ys d) : (foldReader ys).Ok (base d) caps 1008 := by
  refine ⟨draw_uniform ys, coded ys d, fun s hs s' hs' e => ?_, fun s hs => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hs'
    exact ok.keys y hy y' hy' e
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
    obtain ⟨h1, h2, h3, h4, -⟩ := ok.systems y hy
    have h10 : 2 ^ y.pinned.ln ≤ 2 ^ 10 := Nat.pow_le_pow_right two_pos (h3 ▸ h4.n_le)
    refine ⟨h1, ?_, h2.trans (by norm_num [caps]), by omega⟩
    rw [← Nat.card_eq_fintype_card, card_E4]
    have := h1.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e <;> rw [e] <;> norm_num [caps]

theorem fold_ok_game [Fintype sorts.Val] (ok : Ok ys d) : (foldReader ys).Ok (game ys d) caps 1008 :=
  have h := fold_ok ok
  ⟨h.uniform, h.coded, h.keys, h.systems⟩

theorem inner_ok (ok : Ok ys d) :
    (innerReader ys d).Reads (foldReader ys) (base d) ∧ (innerReader ys d).AtPins := by
  obtain ⟨d1, d2, d3, d4⟩ := ok.doms
  have ne : ∀ x, (x = d.leaf ∨ x = d.node ∨ ∃ n, x = d.regLeaf n ∨ x = d.regNode n) →
      label d.tag x ≠ label d.tag d.msgList ∧ label d.tag x ≠ label d.tag d.key := fun x hx =>
    ⟨label_ne _ (d4 x hx).1 d1 (d4 x hx).2.1, label_ne _ (d4 x hx).1 d2 (d4 x hx).2.2⟩
  refine ⟨⟨label_ne _ d2 d1 d3, fun n lab hl => ?_, fun st h hh => ?_⟩, fun st h hh => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    exacts [ne _ (.inr (.inr ⟨n, .inl rfl⟩)), ne _ (.inr (.inr ⟨n, .inr rfl⟩)), ne _ (.inl rfl),
      ne _ (.inr (.inl rfl))]
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hh)
    obtain ⟨ha, y, hy, rfl⟩ := kindOf_mem hk
    have ko := (ok.systems y hy).2.2.2.1
    refine ⟨fun e => ?_, fun ρ => ?_⟩
    · exact ko.2.2.2.1 (word_inj (ko.2.2.1.trans (by norm_num)) (by norm_num) (ha.1.symm.trans e))
    · obtain ⟨-, -, -, -, -, -, -, -, -, hS, -, hF⟩ := ko
      simp only [innerReader, hk, Option.elim_some]
      have w := walk_fair K _ _ (innerQ (wordOfCell (foldReader ys)) e4
        ((y.kind.head st).on ((foldReader ys).pairs ρ) 0 0)) _ _
        ((hF _ _ ((foldReader ys).pairs ρ) ha.2.2.2.1 ha.2.2.2.2).2.2 sorts.Ws (wordOfCell (foldReader ys))) hS
      exact ⟨reread_fair w.1 _, (reread_iop _ _).trans w.2⟩
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hh)
    obtain ⟨ha, y, hy, rfl⟩ := kindOf_mem hk
    have ko := (ok.systems y hy).2.2.2.1
    exact ⟨_, ko.1, _, ha.2.2.2.1, ha.2.2.2.2, rfl, rfl, ko.2.1⟩

theorem derived_of {st : Start sorts} {k : Kind} (hk : kindOf ys st = some k) {a b : ℕ → ℕ → ℤ}
    {w : Pos → sorts.Ws} (h : IsC0 (wordOfCell (foldReader ys)) ((k.head st).on [] a b)
      ((reading (innerReader ys d) (foldReader ys)).frame.rows st (fun x => {w x}) 0)) :
    (game ys d).frame.derived st w := by
  intro hd hh
  rw [Option.mem_def, head_eq hk] at hh
  cases hh
  exact ⟨a, b, h⟩

theorem good_of {D : DB (Cell sorts) sorts.Val} {ch : Chain sorts} {k : Kind} (hk : kindOf ys ch.start = some k)
    {ρ : List (Entry sorts)} {a b : ℕ → ℕ → ℤ} {w : Pos → sorts.Ws} {opened}
    (hacc : (foldGame (foldReader ys) (game ys d)).Accepted D ⟨ch, [ρ], w, opened⟩)
    (hno : ¬ FoldGame.Any.Miss (foldReader ys) (game ys d) D)
    (h : IsC0 (wordOfCell (foldReader ys)) ((k.head ch.start).on [] a b)
      ((reading (innerReader ys d) (foldReader ys)).frame.rows ch.start (fun x => {w x}) 0)) :
    ∃ T, KOk.KInner.Good ⟨a, b, (foldReader ys).pairs ρ, (k.head ch.start).clear⟩ T := by
  have adm : (game ys d).frame.inner ch.start := fun e => by
    change (innerReader ys d).head _ = none at e
    rw [head_eq hk] at e; cases e
  have holds : (game ys d).holds ch.start w [ρ] := by_contra fun hh => hno (.inr ⟨_, hacc, (if_pos adm).mpr hh⟩)
  obtain ⟨t, -, hg⟩ := holds _ (Option.mem_def.2 (head_eq hk)) a b h
  exact ⟨_, hg⟩

theorem bound : BoundStmt := by
  intro β Mem _ _ _ ys d k P ψ q l n ok hP hψ Bad
  obtain ⟨hR, h⟩ := inner_end sorts _ _ Mem (innerReader ys d) (foldReader ys) (base d) (uniform ys d)
    (inner_ok ok).1 (inner_ok ok).2 (fold_ok ok)
  have pos : (0 : ℚ) ≤ caps.κ := FoldGame.Any.caps_ok.1.1
  have h2 := h k (fun _ _ => caps.κ) P ψ q l n ⟨fun _ _ => pos, fun _ _ ch _ _ _ hr _ => (hR.lines ch).2 hr.1.2.1⟩ hP hψ
  have luck : P.lucky ψ (fun _ _ => caps.κ) ≤ n / 2 ^ 218 :=
    (CompileOuter.lucky_le_calls pos (fun _ _ => le_rfl) hP hψ).trans (le_of_eq (by simp [caps]; ring))
  refine ⟨fun a e ha he => (h2.1 a e ha he).1.trans ?_, fun hq => (h2.2 hq).trans (add_le_add luck (le_of_eq ?_))⟩
  · generalize P.lucky ψ (fun _ _ => caps.κ) = x at luck
    generalize caps = N
    have amp0 (κ : ℝ) : 0 ≤ KDefine.ampK N 1008 q l n κ := by
      unfold KDefine.ampK r0; positivity
    have a1 := amp0 N.κ
    have a2 := amp0 0
    unfold yK r0
    gcongr
  · simp only [caps]; norm_num

end Aggregate.Iop.Fidelity.Shown.Any
