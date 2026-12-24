import Aggregate.Circuit.Proof.Fidelity.Run
import Aggregate.Circuit.Proof.Fidelity.ShownCut
open Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.MessageClaim Compressed

open Classical Finset

namespace Aggregate.Iop.Fidelity.Shown

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Ran Aggregate.Iop.InnerGame Aggregate.Iop.Events
open Aggregate.Iop.Fields (K E4)

theorem word_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : Fields.word a = Fields.word b) :
    a = b := limb_words.2.2.2.2.1 ha hb h

theorem word_xor (a b : ℕ) : Fields.word (a ^^^ b) = Fields.word a + Fields.word b :=
  limb_words.2.2.2.1 a b

theorem word_zero : Fields.word 0 = 0 := by
  have h := word_xor 0 0
  rw [Nat.xor_self] at h
  exact left_eq_add.1 h

theorem num_spec (k : K) : num k < 2 ^ 64 ∧ k = Fields.word (num k) := by
  have h : ∃ w < 2 ^ 64, k = Fields.word w := by
    obtain ⟨n, hn, e⟩ := limb_words.2.2.2.2.2.1 k
    exact ⟨n, hn, e.symm⟩
  rw [num, dif_pos h]
  exact h.choose_spec

theorem num_lt (k : K) : num k < 2 ^ 64 := (num_spec k).1
theorem word_num (k : K) : Fields.word (num k) = k := (num_spec k).2.symm
theorem num_word {n : ℕ} (h : n < 2 ^ 64) : num (Fields.word n) = n :=
  word_inj (num_lt _) h (word_num _)

theorem input_val {l : List K} (h : l.length < 2 ^ 24) : (input l).1 = l := by rw [input, dif_pos h]
theorem input_self (w : sorts.Ws) : input w.1 = w := Subtype.ext (input_val w.2)

theorem label_dom (t : ℕ) {x : ℕ} (h : x < 2 ^ 24) : ((label t x).2 : ℕ) = x := Nat.mod_eq_of_lt h

theorem label_ne (t : ℕ) {x y : ℕ} (hx : x < 2 ^ 24) (hy : y < 2 ^ 24) (h : x ≠ y) :
    label t x ≠ label t y := fun e => h (by rw [← label_dom t hx, e, label_dom t hy])

theorem digest_ofFn (g : sorts.Dig) : digest (List.ofFn g) 0 = g := by
  funext i
  simp only [digest, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.mul_zero, Nat.zero_add, i.2,
    dif_pos, Option.getD_some]

variable {β : Type} (ys : List (System β)) (d : Doms)

theorem wordOfCell_eq (w : sorts.Ws) (i : ℕ) : wordOfCell (foldReader ys) w i = w.1.getD i 0 := by
  simp only [wordOfCell, foldReader, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w.1[i]? with
  | none => exact word_zero
  | some k =>
    simp only [Option.map_some, Option.getD_some, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (num_lt k), word_num]

theorem index_ok : index.Ok := by
  refine ⟨fun _ _ h => h, fun a b a' b' h => ?_⟩
  have := List.append_inj (congrArg Subtype.val h) (by simp)
  exact ⟨List.ofFn_injective this.1, List.ofFn_injective this.2⟩

theorem chance_hom {V A : Type} [AddCommGroup V] [AddCommGroup A] [Fintype V] (f : V →+ A)
    (hf : Function.Surjective f) (a : A) : chance {u | f u = a} = 1 / Nat.card A := by
  obtain ⟨u₀, rfl⟩ := hf a
  have h1 : Set.ncard {u | f u = f u₀} = Nat.card f.ker := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr ⟨fun u => ⟨u.1 - u₀, by
        have : f u.1 = f u₀ := u.2
        simp [AddMonoidHom.mem_ker, this]⟩,
      fun v => ⟨v.1 + u₀, by
        have : f v.1 = 0 := v.2
        simp [this]⟩, fun u => by simp, fun v => by simp⟩
  have h2 : Nat.card V = Nat.card A * Nat.card f.ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv]
  have h3 : (Nat.card f.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [chance, h1, ← Nat.card_eq_fintype_card, h2, Nat.cast_mul, div_mul_eq_div_div_swap, div_self h3]

theorem card_words (n : ℕ) : Nat.card (Fin n → K) = 2 ^ (64 * n) := by
  rw [Nat.card_fun, Circuit.card_K64, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]

theorem uniform [Fintype sorts.Val] :
    WalkGame.Uniform (base d) (innerReader ys d).stream nums := by
  refine ⟨fun g => ?_, fun k => ?_, fun y => ?_, fun w => ?_⟩
  · let f : sorts.Val →+ sorts.Dig := ⟨⟨(base d).dig, rfl⟩, fun _ _ => rfl⟩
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
  · exact (List.length_take_le _ _).trans (by norm_num [nums, FoldGame.tableOne])

theorem el_four (a b c e : K) : Fold.el limbs embAlg [a, b, c, e] =
    embAlg (algebraMap K Q a * ops.y 0 + algebraMap K Q b * ops.y 1 + algebraMap K Q c * ops.y 2 +
      algebraMap K Q e * ops.y 3) := by
  simp [Fold.el, elem, sum_range_succ, limbs]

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

theorem chunks8_length (m : List Octet) : 8 * (chunks8 m).length ≤ m.length + 7 := by
  fun_induction chunks8 m with
  | case1 => simp
  | case2 b rest ih =>
    simp only [List.length_drop, List.length_cons] at ih ⊢
    rcases Nat.lt_or_ge 8 (rest.length + 1) with h | h
    · omega
    · rw [List.drop_eq_nil_of_le (by simpa using h)]; simp [chunks8]

theorem runs_facts (R : MsgList) :
    (runs R).length ≤ R.length ∧ ∀ x ∈ runs R, x.2 ∈ R := by
  induction R with
  | nil => simp [runs]
  | cons m R ih =>
    rw [runs]
    split
    · rename_i r m' rest e
      rw [e] at ih
      have h2 := ih.2
      simp only [List.length_cons, List.mem_cons, forall_eq_or_imp] at ih h2 ⊢
      split
      · exact ⟨by simp only [List.length_cons]; omega, by
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨Or.inl trivial, fun x hx => Or.inr (h2.2 x hx)⟩⟩
      · exact ⟨by simp only [List.length_cons]; omega, by
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨Or.inl trivial, Or.inr h2.1, fun x hx => Or.inr (h2.2 x hx)⟩⟩
    · simp

theorem code_length (R : MsgList) (h : ∀ m ∈ R, m.length ≤ 207) :
    (code R).length ≤ 27 * R.length := by
  rw [code, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ 27 fun x hx => ?_).trans ?_
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have := chunks8_length a.2
    have := h _ ((runs_facts R).2 a ha)
    simp only [List.length_cons]; omega
  · have := (runs_facts R).1
    simp only [List.length_map, smul_eq_mul]; omega

theorem words_code (ρ : List sorts.Txt) (h : ρ.length < 2 ^ 16) :
    (foldReader ys).words ((base d).code ρ) = code (ρ.map (foldReader ys).bytes) := by
  have hl := code_length (ρ.map Subtype.val) (by
    intro m hm; obtain ⟨t, -, rfl⟩ := List.mem_map.1 hm; exact t.2)
  simp only [foldReader, base]
  rw [input_val (by simp only [List.length_map] at hl ⊢; omega), List.map_map]
  refine (List.map_congr_left fun w _ => ?_).trans (List.map_id _)
  simp only [Function.comp, num_word w.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq, id]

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

theorem sizes_one (Z Z' : Statement) (h : Z.pins = Z'.pins) (h' : Z.ids₁ = Z'.ids₁) :
    (sizes Z)[1]? = (sizes Z')[1]? := by
  simp only [sizes, trees, List.map_append, List.map_cons, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, h, h']

theorem cut_mid (a b c : List K) {i n : ℕ} (hi : a.length = i) (hn : b.length = n) :
    cut (a ++ b ++ c) i n = b := by
  subst hi hn; simp [cut]

structure Parsed (k : Kind) (st : Start sorts) (com bm dg : List K) (t : Ran.Run) : Prop where
  admits : k.Admits st
  len : (k.cls.first com bm dg t ++ t.cap 1).length = k.len
  head : k.head st = k.cls.head k.clearAt bm t.s t.clear
  comAt : cut (k.words 0 st.msg) k.cls.before.length k.coms = com
  cap0 : cut (k.words 0 st.msg) (k.cls.before.length + 1) (k.coms - 1) = com.drop 1
  dgAt : cut (k.words 0 st.msg) (k.atS + 1) 7 = dg
  cap1 : (k.words 0 st.msg).drop k.atCap = t.cap 1

theorem parsed {k : Kind} {st : Start sorts} {com bm dg : List K} {t : Ran.Run}
    (tag : st.tag = Fields.word k.cls.tag) (msg : k.words 0 st.msg = k.cls.first com bm dg t ++ t.cap 1)
    (hs : t.s < 2 ^ (k.cls.pins.n + 1)) (hs' : t.s < 2 ^ 64) (hbm : bm.length = 2 ^ k.cls.pins.n / 64)
    (hdg : dg.length = 7) (hcom : com.length = 1 + 7 * 2 ^ k.cls.pins.capLog)
    (hcl : t.clear.length = k.cls.clear) (hsp : t.spare.length = k.cls.spare)
    (hcap : ∃ tr ∈ (sizes ((k.cls.head k.clearAt bm t.s t.clear).on [] 0))[1]?,
      (t.cap 1).length = 7 * 2 ^ tr.1) : Parsed k st com bm dg t := by
  obtain ⟨tr, htr, hcap⟩ := hcap
  have e1 : (sizes ((k.cls.head k.clearAt [] 0 []).on [] 0)).getD 1 (0, [], 0) = tr := by
    rw [List.getD_eq_getElem?_getD, sizes_one ((k.cls.head k.clearAt [] 0 []).on [] 0)
      ((k.cls.head k.clearAt bm t.s t.clear).on [] 0) (by simp only [Head.on, Ran.Class.head])
      (by simp only [Head.on, Ran.Class.head]),
      Option.mem_def.1 htr, Option.getD_some]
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
    by rw [Kind.head]; simp only [cB, cL, gS, num_word hs'], cC, ?_, ?_, ?_⟩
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

theorem Kind.Ok.n_le {k : Kind} (h : k.Ok d) : k.cls.pins.n ≤ 12 := by
  have := h.1
  simp only [pinnedClasses, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
  rcases this with e | e | e <;> rw [e.1] <;> decide

theorem Kind.Ok.pinned (hT : PinnedTablesStmt) {k : Kind} (h : k.Ok d) (bm clear : List K)
    {s : ℕ} (hs : s < 2 ^ (k.cls.pins.n + 1)) (ρ : MsgList) (R : ℕ → ℕ → ℕ → ℕ → ℤ) :
    let Z := (k.cls.head k.clearAt bm s clear).on ρ R
    Pinned Z ∧ (Z.Counted → Z.M.Means Z.l Z.pins.t) := by
  intro Z
  have := hT _ h.1 k.cls.ids₁ Z.l s Z.msg hs (filter_subset _ _) h.2.1
  refine ⟨⟨this.1, ?_⟩, fun hC => (this.2 hC).1⟩
  have hc := h.1
  simp only [pinnedClasses, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
  show (k.cls.tabs.n, k.cls.tabs.lr, k.cls.tabs.le, k.cls.tabs.lc, k.cls.tabs.lmc, k.cls.tabs.lm) ∈ shapes
  rcases hc with e | e | e <;> rw [e.2]
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))

theorem fold_ok [Fintype sorts.Val] (ok : Ok ys d) : (foldReader ys).Ok (base d) nums := by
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

theorem fold_ok_game [Fintype sorts.Val] (ok : Ok ys d) : (foldReader ys).Ok (game ys d) nums :=
  have h := fold_ok ok
  ⟨h.uniform, h.bytes, h.keys, h.systems⟩

theorem inner_ok (hT : PinnedTablesStmt) (ok : Ok ys d) :
    (innerReader ys d).Ok (foldReader ys) (base d) := by
  have ne : ∀ x, (x = d.leaf ∨ x = d.node ∨ ∃ n, x = d.regLeaf n ∨ x = d.regNode n) →
      label d.tag x ≠ label d.tag d.msgList := fun x hx =>
    label_ne _ (ok.doms.2 x hx).1 ok.doms.1 (ok.doms.2 x hx).2
  refine ⟨fun n => ⟨ne _ (.inr (.inr ⟨n, .inl rfl⟩)), ne _ (.inr (.inr ⟨n, .inr rfl⟩))⟩,
    ne _ (.inl rfl), ne _ (.inr (.inl rfl)), fun st h hh => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hh)
  obtain ⟨ha, y, hy, rfl⟩ := kindOf_mem hk
  have ko := (ok.systems y hy).2.2.2.1
  have hs := ha.2.2.2
  refine ⟨fun e => ?_, (ko.pinned hT _ _ hs [] 0).1, fun ρ hρ => words_code ys d ρ ?_,
    fun ρ R => (ko.pinned hT _ _ hs ρ R).2, fun ρ => ?_⟩
  · exact ko.2.2.2.1 (word_inj (ko.2.2.1.trans (by norm_num)) (by norm_num) (ha.1.symm.trans e))
  · have : 2 ^ y.kind.cls.pins.n ≤ 2 ^ 12 := Nat.pow_le_pow_right two_pos ko.n_le
    have h2 : ρ.length ≤ 2 ^ y.kind.cls.pins.n - 16 := hρ
    omega
  · obtain ⟨-, -, -, -, -, -, -, -, -, hS, -, hF⟩ := ko
    simp only [innerReader, hk, Option.elim_some]
    have w := walk_fair K _ _ (innerQ (wordOfCell (foldReader ys)) e4
      ((y.kind.head st).on (ρ.map Subtype.val) 0)) _ _
      ((hF _ _ _ (ρ.map Subtype.val) hs).2.2 sorts.Ws (wordOfCell (foldReader ys))) hS
    exact ⟨reread_fair w.1 _, (reread_iop _ _).trans w.2⟩

theorem isC0_msgList {Row : Type} [Inhabited Row] (wd : Row → ℕ → K) (h : Head) (ρ ρ' : MsgList)
    (R : ℕ → ℕ → ℕ → ℕ → ℤ) (c : ℕ → Row) : IsC0 wd (h.on ρ R) c ↔ IsC0 wd (h.on ρ' R) c := Iff.rfl

theorem derived_of {st : Start sorts} {k : Kind} (hk : kindOf ys st = some k) {ρ : MsgList}
    {R : ℕ → ℕ → ℕ → ℕ → ℤ} {w : Pos → sorts.Ws}
    (h : IsC0 (wordOfCell (foldReader ys)) ((k.head st).on ρ R)
      ((reading (innerReader ys d) (foldReader ys)).rows st (fun x => {w x}) 0)) :
    (game ys d).derived st w := by
  intro hd hh
  rw [Option.mem_def, head_eq hk] at hh
  cases hh
  exact ⟨R, (isC0_msgList _ _ _ _ _ _).1 h⟩

end Aggregate.Iop.Fidelity.Shown
