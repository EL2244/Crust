import Aggregate.Outer.Proof.Oracle.Step
import Aggregate.Unregistered.Proof.KeyTable.DefineLift
open Compressed

open Classical Aggregate.Iop Aggregate.Iop.Oracle

namespace Aggregate.Circuit.Unregistered.KDefine

variable {T : Sorts}

theorem chance_le_one' {Ω : Type} [Fintype Ω] (S : Set Ω) : chance S ≤ 1 := by
  unfold chance
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    have := Set.ncard_le_ncard (Set.subset_univ S)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this
    exact_mod_cast this

def loud (G : Game T) : Game T :=
  { G with
    before := fun _ => True, after := fun _ _ => False, ext := fun _ => False, line := fun _ => 1
    accepts := fun _ _ _ => False, holds := fun _ _ _ => True }

section Loud
variable {G : Game T} {D : DB (Cell T) T.Val}

theorem linked_loud : ∀ {ch : Chain T}, (loud G).Linked D ch ↔ G.Linked D ch
  | .first _ => Iff.rfl
  | .next _ _ _ => and_congr linked_loud Iff.rfl

theorem points_loud {ch : Chain T} {p : Pos} {dg : T.Dig} : (loud G).Points D ch p dg ↔ G.Points D ch p dg := by
  constructor <;> intro h
  · induction h with
    | cap hp hc => exact .cap hp hc
    | kid _ hr hk ih => exact .kid ih hr hk
  · induction h with
    | cap hp hc => exact .cap hp hc
    | kid _ hr hk ih => exact .kid ih hr hk

theorem words_loud (ch : Chain T) : (loud G).words D ch = G.words D ch := by
  funext p
  ext ws
  exact exists_congr fun dg => and_congr points_loud Iff.rfl

theorem rd_loud (ch : Chain T) : (loud G).rd D ch = G.rd D ch := by
  unfold Game.rd
  rw [words_loud]
  rfl

theorem ready_loud {ch : Chain T} (h : G.Ready D ch) : (loud G).Ready D ch := by
  obtain ⟨hl, hr, hmsgList, com, hcom⟩ := h
  refine ⟨linked_loud.2 hl, hr, hmsgList, com, fun hleaf => ⟨(hcom hleaf).1, fun p hp => ?_⟩⟩
  rw [words_loud]
  exact (hcom hleaf).2 p hp

end Loud

namespace GameK

variable {K : GameK T} {D D' : DB (Cell T) T.Val} {j : Cell T}

theorem bad_loud {ch : Chain T} (h : K.bad D ch) : (loud K.frame).bad D ch := by
  obtain ⟨hr, -, -, u, hu, -⟩ := h
  exact ⟨ready_loud hr.1, trivial, id, u, hu, id⟩

theorem keys_mono (hw : D.Within D') (st : Start T) (dg : T.Dig) : K.keys D st dg ⊆ K.keys D' st dg := by
  rintro ws ⟨hk, u, hu, hd⟩
  exact ⟨hk, u, hw _ _ hu, hd⟩

theorem lists_mono (hw : D.Within D') (st : Start T) (i : ℕ) : K.lists D st i ⊆ K.lists D' st i :=
  fun _ h => ⟨Game.msgLists_mono hw st i h.1, fun x hx => keys_mono hw st _ (h.2 x hx)⟩

theorem keys_unique (hst : ¬ K.system.ST D) (st : Start T) (dg : T.Dig) : (K.keys D st dg).Subsingleton := by
  rintro ws ⟨-, u, hu, hd⟩ ws' ⟨-, u', hu', hd'⟩
  exact (Cell.hash.inj (Game.hash_eq (G := K.frame) hst hu hu' (hd.trans hd'.symm))).2.2

theorem key_cells {st : Start T} {c : Cell T} (h : c ∈ K.keyCells D st) :
    D c ≠ none ∧ ∃ ws, c = .hash st.salt K.keyLab ws := by
  obtain ⟨-, -, -, -, -, ws, ⟨-, u, hu, -⟩, rfl⟩ := h
  exact ⟨by simp [hu], ws, rfl⟩

theorem bad_cells {ch : Chain T} (hb : K.bad D ch) : ∀ c ∈ K.rd D ch, D c ≠ none := by
  rintro c (hc | hc)
  · exact Game.bad_cells (bad_loud hb) c (rd_loud (G := K.frame) ch ▸ hc)
  · exact (key_cells hc).1

structure Agree (K : GameK T) (D' D : DB (Cell T) T.Val) (ch : Chain T) : Prop where
  view : K.view D' ch = K.view D ch
  first : K.view D' (.first ch.start) = K.view D (.first ch.start)
  rd : K.rd D' ch = K.rd D ch
  ready : K.Ready D' ch ↔ K.Ready D ch

theorem Agree.bad {ch : Chain T} (h : K.Agree D' D ch) (hl : D' ch.last = D ch.last) : K.bad D' ch ↔ K.bad D ch := by
  rw [GameK.bad, GameK.bad, h.view, h.first, h.ready, hl]

theorem agree (hL : Less D' D j) {ch : Chain T} (hG : K.frame.Agree D' D ch) (hK : j ∉ K.keyCells D ch.start) :
    K.Agree D' D ch := by
  have hv := hG.view
  have hf := hG.first
  simp only [Game.view, View.mk.injEq, true_and] at hv hf
  obtain ⟨hvals, hwords, hrolls⟩ := hv
  have hkeys : ∀ i, ∀ ρ ∈ K.frame.msgLists D ch.start i, ∀ t ∈ ρ,
      K.keys D' ch.start (K.kd t) = K.keys D ch.start (K.kd t) := by
    intro i ρ hρ t ht
    refine Set.Subset.antisymm (keys_mono hL.within _ _) ?_
    rintro ws ⟨hk, u, hu, hd⟩
    refine ⟨hk, u, ?_, hd⟩
    rw [hL.off _ fun he => hK ⟨i, ρ, hρ, t, ht, ws, ⟨hk, u, hu, hd⟩, he.symm⟩, hu]
  have hlists : K.lists D' ch.start = K.lists D ch.start := by
    funext i
    refine Set.Subset.antisymm (lists_mono hL.within _ i) ?_
    rintro L ⟨hρ, hx⟩
    refine ⟨hrolls ▸ hρ, fun x hm => ?_⟩
    rw [hkeys i _ hρ x.2 (List.mem_map_of_mem hm)]
    exact hx x hm
  have hcells : K.keyCells D' ch.start = K.keyCells D ch.start := by
    ext c
    constructor
    · rintro ⟨i, ρ, hρ, t, ht, ws, hw, rfl⟩
      exact ⟨i, ρ, hrolls ▸ hρ, t, ht, ws, keys_mono hL.within _ _ hw, rfl⟩
    · rintro ⟨i, ρ, hρ, t, ht, ws, hw, rfl⟩
      exact ⟨i, ρ, hrolls ▸ hρ, t, ht, ws, (hkeys i ρ hρ t ht).symm ▸ hw, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [GameK.view, GameK.view, hvals, hwords, hlists]
  · show ViewK.mk _ [] _ (K.lists D' ch.start) = ViewK.mk _ [] _ (K.lists D ch.start)
    rw [hf.2.1, hlists]
  · rw [GameK.rd, GameK.rd, hG.rd, hcells]
  · rw [GameK.Ready, GameK.Ready, hG.ready, hlists]

theorem agree_of_not_mem (hL : Less D' D j) {ch : Chain T} (h : j ∉ K.rd D ch) : K.Agree D' D ch :=
  agree hL (Game.agree_of_not_mem hL fun hm => h (Or.inl hm)) fun hm => h (Or.inr hm)

theorem kind_round {c : Cell T} : K.system.kind c = .round ↔ K.frame.system.kind c = .round := by
  cases c with
  | hash s l w =>
    refine iff_of_false ?_ (Game.kind_hash s l w)
    show (if _ then Kind.msgList else Kind.tree) ≠ _
    split_ifs <;> simp
  | start _ => exact Iff.rfl
  | step _ _ => exact Iff.rfl

theorem kind_tree {c : Cell T} (h : K.system.kind c = .tree) :
    K.frame.system.kind c = .tree ∧ ∀ s w, c ≠ .hash s K.keyLab w := by
  cases c with
  | hash s l w =>
    have h' : (if l = K.frame.msgLab ∨ l = K.keyLab then Kind.msgList else Kind.tree) = .tree := h
    have hn : ¬ (l = K.frame.msgLab ∨ l = K.keyLab) := fun hp => by simp [hp] at h'
    exact ⟨Game.kind_tree (fun he => hn (Or.inl he)) s w, fun s' w' he => hn (Or.inr (Cell.hash.inj he).2.1)⟩
  | start _ => cases h
  | step _ _ => cases h

theorem kind_msgList {c : Cell T} (h : K.system.kind c = .msgList) :
    ∃ s w, c = .hash s K.frame.msgLab w ∨ c = .hash s K.keyLab w := by
  cases c with
  | hash s l w =>
    have h' : (if l = K.frame.msgLab ∨ l = K.keyLab then Kind.msgList else Kind.tree) = .msgList := h
    by_cases hp : l = K.frame.msgLab ∨ l = K.keyLab
    · rcases hp with rfl | rfl
      · exact ⟨s, w, Or.inl rfl⟩
      · exact ⟨s, w, Or.inr rfl⟩
    · simp [hp] at h'
  | start _ => cases h
  | step _ _ => cases h

variable [Fintype T.Val] {N : Nums} {W : ℕ}

theorem rules_loud (hR : RulesK K N W) : Rules (loud K.frame) { N with κ := 1 } where
  digs := hR.digs
  cvs := hR.cvs
  code st := hR.code st st
  apart st p lab l h := (hR.apart.2 st p lab l h).1
  fields := hR.fields
  rounds := hR.rounds
  places ch h := ⟨(hR.places ch h).1, (hR.places ch h).2.2⟩
  comFirst := hR.comFirst
  doomFirst _ _ _ _ _ := trivial
  doomKeeps _ _ _ _ _ _ _ _ _ := trivial
  doomRefuses _ _ _ _ _ _ _ h := h.elim
  doomLine _ _ _ _ _ _ := chance_le_one' _
  lines _ := ⟨zero_le_one, fun _ => le_rfl⟩
  extGives _ _ _ _ _ _ _ _ _ := trivial

omit [Fintype T.Val] in
theorem ok_loud (hN : N.Ok) : Nums.Ok { N with κ := 1 } := ⟨zero_le_one, hN.2⟩

theorem msgLists_unique (hR : RulesK K N W) (hst : ¬ K.system.ST D) (st : Start T) (i : ℕ) :
    (K.frame.msgLists D st i).Subsingleton :=
  fun ρ h ρ' h' => hR.code st st ρ ρ' h.1 h'.1 (Game.msgList_cell_unique (G := K.frame) hst h h')

theorem lists_unique (hR : RulesK K N W) (hst : ¬ K.system.ST D) (st : Start T) (i : ℕ) :
    (K.lists D st i).Subsingleton := by
  rintro L ⟨hρ, hx⟩ L' ⟨hρ', hx'⟩
  have he := msgLists_unique hR hst st i hρ hρ'
  clear hρ hρ'
  induction L generalizing L' with
  | nil => simpa using he.symm
  | cons x L ih =>
    cases L' with
    | nil => simp at he
    | cons x' L' =>
      simp only [List.map_cons, List.cons.injEq] at he
      have h1 := hx x (by simp)
      have h2 := hx' x' (by simp)
      rw [← he.1] at h2
      rw [Prod.ext (keys_unique hst st _ h1 h2) he.1,
        ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (fun y hy => hx' y (List.mem_cons_of_mem _ hy)) he.2]

theorem not_key (hR : RulesK K N W) {ch : Chain T} {s : T.Salt} {w : T.Ws} :
    (Cell.hash s K.keyLab w : Cell T) ∉ K.frame.rd D ch := by
  rintro (⟨pre, -, he⟩ | ⟨p, lab, ws, -, hs, he⟩ | ⟨i, ρ, -, he⟩)
  · exact pre.last_ne_hash _ _ _ he.symm
  · exact (hR.apart.2 _ _ _ _ hs).2 (Cell.hash.inj he).2.1.symm
  · exact hR.apart.1 (Cell.hash.inj he).2.1

theorem has_key (hR : RulesK K N W) (hst : ¬ K.system.ST D') (hw : D.Within D') {ch : Chain T} (hr : K.Ready D ch)
    {i : ℕ} {ρ : List T.Txt} (hρ : ρ ∈ K.frame.msgLists D' ch.start i) {t : T.Txt} (ht : t ∈ ρ) :
    (K.keys D ch.start (K.kd t)).Nonempty := by
  obtain ⟨L, hL, hx⟩ := hr.2 i (Game.index_lt hρ)
  rw [← msgLists_unique hR hst _ i (Game.msgLists_mono hw _ i hL) hρ] at ht
  obtain ⟨x, hm, rfl⟩ := List.mem_map.1 ht
  exact ⟨x.1, hx x hm⟩

omit [Fintype T.Val] in
theorem edge_loud {u : T.Val} {ch : Chain T} (h : K.system.Edge D j u ch) (hk : ∀ s w, j ≠ .hash s K.keyLab w) :
    (loud K.frame).NewBad D j u ch := by
  obtain ⟨hst, hb, hrd | hrd⟩ := h
  · exact ⟨hst, bad_loud hb, (rd_loud (G := K.frame) ch).symm ▸ hrd⟩
  · obtain ⟨-, ws, he⟩ := key_cells hrd
    exact absurd he (hk _ _)

omit [Fintype T.Val] in
theorem edge_last {u : T.Val} {ch : Chain T} (hj : D ch.last = none) (h : K.system.Edge D ch.last u ch) :
    K.Ready D ch ∧ K.before (K.view D ch) ∧ ¬ K.ext (K.view D (.first ch.start)) ∧ ¬ K.after (K.view D ch) u := by
  obtain ⟨hst, ⟨hr, hbe, hex, u', hu', haf⟩, -⟩ := h
  have hG : K.frame.Agree D (D.put ch.last u) ch := by
    refine Game.agree (less_put hj u) ?_ (fun _ _ _ => ch.last_ne_hash _ _ _) fun pre hp hne he =>
      hne (Game.prefix_unique (G := K.frame) hst hr.1.1 hp ch.mem_prefixes_self he)
    rintro ⟨_, _, _, _, -, -, -, he⟩
    exact ch.last_ne_hash _ _ _ he
  have ha := agree (less_put hj u) hG fun hm => by
    obtain ⟨-, ws, he⟩ := key_cells hm
    exact ch.last_ne_hash _ _ _ he
  obtain rfl : u = u' := Option.some.inj ((put_self D _ u).symm.trans hu')
  rw [← ha.view] at hbe haf
  rw [← ha.first] at hex
  exact ⟨ha.ready.2 hr, hbe, hex, haf⟩

omit [Fintype T.Val] in
theorem edge_not_st {u : T.Val} {ch : Chain T} (hj : D j = none) (h : K.system.Edge D j u ch) : ¬ K.system.ST D :=
  fun hst => h.1 (hst.mono (less_put hj u).within)

theorem last_line (hR : RulesK K N W) {ch : Chain T} (hj : D ch.last = none) (hl : K.frame.Linked D ch) :
    K.system.lastChance D ch.last ≤ if K.ext (K.view D (.first ch.start)) then 0 else K.frame.line ch := by
  have key : ∀ u (ch' : Chain T), K.system.Edge D ch.last u ch' → ch'.last = ch.last →
      K.system.Edge D ch.last u ch := by
    intro u ch' h he
    have h' : K.system.Edge D ch'.last u ch' := he.symm ▸ h
    rwa [Game.chain_unique (G := K.frame) (edge_not_st hj h) (edge_last (he.symm ▸ hj) h').1.1.1 hl he] at h
  unfold System.lastChance
  split_ifs with hex
  · refine (chance_eq_zero ?_).le
    rintro u ⟨ch', h, he⟩
    exact (edge_last hj (key u ch' h he)).2.2.1 hex
  · by_cases hne : ∃ u, K.system.Edge D ch.last u ch
    · obtain ⟨u₀, h₀⟩ := hne
      obtain ⟨hr, hbe, -, -⟩ := edge_last hj h₀
      refine (chance_mono ?_).trans (hR.doomLine D ch (edge_not_st hj h₀) hr hbe hex)
      rintro u ⟨ch', h, he⟩
      exact (edge_last hj (key u ch' h he)).2.2.2
    · refine (chance_eq_zero ?_).le.trans (hR.lines ch).1
      rintro u ⟨ch', h, he⟩
      exact hne ⟨u, key u ch' h he⟩

theorem last_kappa (hR : RulesK K N W) (hN : N.Ok) (hj : D j = none) : K.system.lastChance D j ≤ N.κ := by
  by_cases hne : ∃ u, ∃ ch : Chain T, K.system.Edge D j u ch ∧ ch.last = j
  · obtain ⟨u₀, ch, h₀, rfl⟩ := hne
    obtain ⟨hr, -, hex, -⟩ := edge_last hj h₀
    have h := last_line hR hj hr.1.1
    rw [if_neg hex] at h
    exact h.trans ((hR.lines ch).2 hr.1.2.1)
  · exact (chance_eq_zero fun u hu => hne ⟨u, hu⟩).le.trans hN.1

theorem key_count (hR : RulesK K N W) (hN : N.Ok) {s : ℕ} {salt : T.Salt} {ws : T.Ws}
    (hj : D (.hash salt K.keyLab ws) = none) (hs : D.AtMost s) :
    chance {u | ∃ ch, K.system.Edge D (.hash salt K.keyLab ws) u ch} ≤ s * N.r2 := by
  have h0 := hN.r2_nonneg
  refine chance_le_of_encard hs (fun c => {u | ∃ (st : Start T) (ρ : List T.Txt),
    c = .hash st.salt K.frame.msgLab (K.frame.code ρ) ∧ K.frame.Fit st ρ ∧
    (∃ t ∈ ρ, K.keys D st (K.kd t) = ∅) ∧ ∀ t ∈ ρ, K.keys D st (K.kd t) = ∅ → K.kd t = K.frame.dig u}) h0 ?_ ?_
  · rintro u ⟨ch, hst, hb, hrd⟩
    have hL := less_put hj u
    rcases hrd with hrd | ⟨i, ρ, hρ, t, ht, ws', hw', he⟩
    · exact absurd hrd (not_key hR)
    have hne : (Cell.hash ch.start.salt K.frame.msgLab (K.frame.code ρ) : Cell T) ≠ .hash salt K.keyLab ws :=
      fun h => hR.apart.1 (Cell.hash.inj h).2.1.symm
    refine ⟨_, ?_, ch.start, ρ, rfl, hρ.1, ⟨t, ht, ?_⟩, fun t' ht' hopen => ?_⟩
    · obtain ⟨-, v, hv, -⟩ := hρ
      show D _ ≠ none
      rw [hL.off _ hne, hv]
      simp
    · refine Set.eq_empty_of_forall_notMem fun ws'' hw'' => ?_
      obtain rfl := keys_unique hst _ _ (keys_mono hL.within _ _ hw'') hw'
      obtain ⟨-, v, hv, -⟩ := hw''
      rw [← he, hj] at hv
      cases hv
    · obtain ⟨w, hk, v, hv, hd⟩ := has_key hR hst (fun _ _ h => h) hb.1 hρ ht'
      by_cases hc : (Cell.hash ch.start.salt K.keyLab w : Cell T) = .hash salt K.keyLab ws
      · rw [hc, put_self] at hv
        rw [Option.some.inj hv, hd]
      · have : w ∈ K.keys D ch.start (K.kd t') := ⟨hk, v, by rw [hL.off _ hc, hv], hd⟩
        rw [hopen] at this
        exact this.elim
  · intro c
    refine chance_le_of_const K.frame.dig h0 hR.digs ?_
    rintro u ⟨st, ρ, rfl, hf, ⟨t, ht, ho⟩, h⟩ u' ⟨st', ρ', he, hf', -, h'⟩
    obtain ⟨hsalt, -, hcode⟩ := Cell.hash.inj he
    obtain rfl := hR.code st st' ρ ρ' hf hf' hcode
    have hk : K.keys D st' (K.kd t) = K.keys D st (K.kd t) := by simp only [GameK.keys, hsalt]
    exact (h t ht ho).symm.trans (h' t ht (hk.trans ho))

theorem key_parents (hR : RulesK K N W) (hst : ¬ K.system.ST D) {ch : Chain T} (hb : K.bad D ch) :
    (K.keyCells D ch.start).encard ≤ (if K.frame.inner ch.start then W else 4 * W : ℕ) := by
  obtain ⟨-, hroom, hleaf, hfold⟩ := hR.places ch hb.1.1.2.1
  have h : (K.keyCells D ch.start).encard ≤ ((Finset.range (K.frame.msgPtrs ch.start).length ×ˢ Finset.range W :
      Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).encard := by
    refine encard_le_of_named (fun x c => ∃ ρ ∈ K.frame.msgLists D ch.start x.1, ∃ t, ρ[x.2]? = some t ∧
      ∃ ws ∈ K.keys D ch.start (K.kd t), c = .hash ch.start.salt K.keyLab ws) ?_ ?_
    · rintro c ⟨i, ρ, hρ, t, ht, ws, hw, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      refine ⟨(i, k), ?_, ρ, hρ, _, List.getElem?_eq_getElem hk, ws, hw, rfl⟩
      have := hρ.1.2.1
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      exact ⟨Game.index_lt hρ, by omega⟩
    · rintro x c c' ⟨ρ, hρ, t, ht, ws, hw, rfl⟩ ⟨ρ', hρ', t', ht', ws', hw', rfl⟩
      obtain rfl := msgLists_unique hR hst _ _ hρ hρ'
      obtain rfl := Option.some.inj (ht.symm.trans ht')
      rw [keys_unique hst _ _ hw hw']
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_product, Finset.card_range, Finset.card_range] at h
  refine h.trans ?_
  split_ifs with hl
  · have := hleaf hl
    exact_mod_cast (by nlinarith : (K.frame.msgPtrs ch.start).length * W ≤ W)
  · have := (hfold hl).1
    exact_mod_cast (by nlinarith : (K.frame.msgPtrs ch.start).length * W ≤ 4 * W)

theorem key_removal (hR : RulesK K N W) {ch : Chain T} (hb : K.bad D ch) {salt : T.Salt} {ws : T.Ws} {u : T.Val}
    (hj : D (.hash salt K.keyLab ws) = none) (hst : ¬ K.system.ST (D.put (.hash salt K.keyLab ws) u)) :
    .hash salt K.keyLab ws ∉ K.rd (D.put (.hash salt K.keyLab ws) u) ch := by
  have hw := (less_put hj u).within
  rintro (hrd | ⟨i, ρ, hρ, t, ht, ws', hw', he⟩)
  · exact not_key hR hrd
  · obtain ⟨w, hk⟩ := has_key hR hst hw hb.1 hρ ht
    obtain rfl := keys_unique hst _ _ (keys_mono hw _ _ hk) hw'
    obtain ⟨-, v, hv, -⟩ := hk
    rw [← he, hj] at hv
    cases hv

theorem parents_count (hR : RulesK K N W) (hst : ¬ K.system.ST D) {ch : Chain T} (hb : K.bad D ch) :
    K.system.count D ch .round ≤ N.R ∧
    ((K.system.count D ch .tree ≤ N.n0 ∧ K.system.count D ch .msgList ≤ (W + 1 : ℕ)) ∨
      (K.system.count D ch .tree = 0 ∧ K.system.count D ch .msgList ≤ (4 * W + 4 : ℕ))) := by
  have hp := Game.parents_count (rules_loud hR) hst (bad_loud hb)
  rw [rd_loud] at hp
  have hkey := key_parents hR hst hb
  have hround : K.system.count D ch .round ≤ Set.encard {c | c ∈ K.frame.rd D ch ∧ K.frame.system.kind c = .round} := by
    refine Set.encard_mono ?_
    rintro c ⟨hc | hc, hk⟩
    · exact ⟨hc, kind_round.1 hk⟩
    · obtain ⟨-, ws, rfl⟩ := key_cells hc
      exact absurd (kind_round.1 hk) (Game.kind_hash _ _ _)
  have htree : K.system.count D ch .tree ≤ Set.encard {c | c ∈ K.frame.rd D ch ∧ K.frame.system.kind c = .tree} := by
    refine Set.encard_mono ?_
    rintro c ⟨hc | hc, hk⟩
    · exact ⟨hc, (kind_tree hk).1⟩
    · obtain ⟨-, ws, he⟩ := key_cells hc
      exact absurd he ((kind_tree hk).2 _ _)
  have hmsgList : K.system.count D ch .msgList ≤ Set.encard {c | c ∈ K.frame.rd D ch ∧ K.frame.system.kind c = .msgList} +
      (K.keyCells D ch.start).encard := by
    refine le_trans (Set.encard_mono ?_) (Set.encard_union_le _ _)
    rintro c ⟨hc | hc, hk⟩
    · obtain ⟨s, w, rfl | rfl⟩ := kind_msgList hk
      · exact Or.inl ⟨hc, Game.kind_msgList s w⟩
      · exact absurd hc (not_key hR)
    · exact Or.inr hc
  refine ⟨hround.trans hp.1, ?_⟩
  have hW : ((if K.frame.inner ch.start then W else 4 * W : ℕ) : ℕ∞) ≤ (4 * W : ℕ) := by
    split_ifs
    · exact_mod_cast (by omega : W ≤ 4 * W)
    · exact le_rfl
  have four : Set.encard {c | c ∈ K.frame.rd D ch ∧ K.frame.system.kind c = .msgList} ≤ 4 →
      K.system.count D ch .msgList ≤ (4 * W + 4 : ℕ) := fun h =>
    hmsgList.trans ((add_le_add h (hkey.trans hW)).trans (le_of_eq (by push_cast; ring)))
  rcases hp.2 with ⟨ht, hl⟩ | ⟨ht, hl⟩
  · by_cases hleaf : K.frame.inner ch.start
    · rw [if_pos hleaf] at hkey
      exact Or.inl ⟨htree.trans ht, hmsgList.trans ((add_le_add hl hkey).trans (le_of_eq (by push_cast; ring)))⟩
    · refine Or.inr ⟨nonpos_iff_eq_zero.1 (htree.trans (le_of_eq ?_)), four (hl.trans (by norm_num))⟩
      refine Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem ?_)
      rintro c ⟨hc, hk⟩
      obtain ⟨p, lab, ws, -, hs, -⟩ := Game.mem_rd_tree hc hk
      rw [((hR.places ch hb.1.1.2.1).2.2.2 hleaf).2 p] at hs
      cases hs
  · exact Or.inr ⟨nonpos_iff_eq_zero.1 (htree.trans ht.le), four hl⟩

theorem removal_count (hR : RulesK K N W) (hN : N.Ok) {ch : Chain T} (hst : ¬ K.system.ST D) (hb : K.bad D ch)
    (hj : D j = none) : chance {u | ¬ K.system.ST (D.put j u) ∧ j ∈ K.system.rd (D.put j u) ch} ≤
      if K.system.kind j = .tree then N.n0 * N.r2 else 0 := by
  have h0 := hN.r2_nonneg
  by_cases hk : ∃ s w, j = .hash s K.keyLab w
  · obtain ⟨s, w, rfl⟩ := hk
    refine (chance_eq_zero fun u hu => key_removal hR hb hj hu.1 hu.2).le.trans ?_
    split_ifs
    · positivity
    · exact le_rfl
  have h := Game.removal_count (rules_loud hR) (ok_loud hN) hst (bad_loud hb) hj
  refine (chance_mono ?_).trans (h.trans (le_of_eq ?_))
  · rintro u ⟨h1, h2 | h2⟩
    · exact ⟨h1, (rd_loud (G := K.frame) ch).symm ▸ h2⟩
    · obtain ⟨-, ws, he⟩ := key_cells h2
      exact absurd ⟨_, _, he⟩ hk
  · refine if_congr ?_ rfl rfl
    show K.frame.system.kind j = .tree ↔ _
    cases hkind : K.system.kind j with
    | round => simp [kind_round.1 hkind]
    | tree => simp [(kind_tree hkind).1]
    | msgList =>
      obtain ⟨s, w, rfl | rfl⟩ := kind_msgList hkind
      · simp [Game.kind_msgList]
      · exact absurd ⟨_, _, rfl⟩ hk

theorem meets (hR : RulesK K N W) (hN : N.Ok) : MeetsK K.system N W where
  keys := fun j k => Game.keys_count (G := loud K.frame) (rules_loud hR) (ok_loud hN) j k
  inside := fun _ (ch : Chain T) hb =>
    ⟨Or.inl (Or.inl ⟨ch, ch.mem_prefixes_self, rfl⟩), kind_round.2 (Game.kind_last ch), bad_cells hb⟩
  lemmaL := fun D (ch : Chain T) j _ h =>
    have ha := agree_of_not_mem (less_drop D j) h
    ⟨ha.bad ((less_drop D j).off _ fun he => h (Or.inl (Or.inl ⟨ch, ch.mem_prefixes_self, he.symm⟩))), ha.rd⟩
  last := fun _ _ hj => last_kappa hR hN hj
  inner := fun D j s hj hs hk => by
    refine (chance_mono ?_).trans (Game.inner_count (rules_loud hR) (ok_loud hN) hj hs (kind_round.1 hk))
    rintro u ⟨ch, he, hl⟩
    refine ⟨ch, edge_loud he fun s w h => ?_, hl⟩
    exact Game.kind_hash s _ w (h ▸ kind_round.1 hk)
  tree := fun D j s hj hs hk => by
    refine (chance_mono ?_).trans (Game.tree_count (rules_loud hR) (ok_loud hN) hj hs (kind_tree hk).1)
    rintro u ⟨ch, he⟩
    exact ⟨ch, edge_loud he (kind_tree hk).2⟩
  msgList := fun D j s hj hs hk => by
    obtain ⟨salt, w, rfl | rfl⟩ := kind_msgList hk
    · refine (chance_mono ?_).trans
        (Game.msgList_count (rules_loud hR) (ok_loud hN) hj hs (Game.kind_msgList (G := K.frame) salt w))
      rintro u ⟨ch, he⟩
      exact ⟨ch, edge_loud he fun s' w' h => hR.apart.1 (Cell.hash.inj h).2.1.symm⟩
    · exact key_count hR hN hj hs
  parents := fun _ _ hst hb => parents_count hR hst hb
  removal := fun _ _ _ hst hb hj => removal_count hR hN hst hb hj

end GameK

theorem key_stmt : KeyStmt := fun _ _ _ _ _ _ hR hOk =>
  ⟨fun _ _ _ hj hs => GameK.key_count hR hOk.1 hj hs, fun _ hst hb => ⟨GameK.key_parents hR hst hb,
    encard_rd (GameK.meets hR hOk.1) hOk hst hb, fun _ _ _ hj h => GameK.key_removal hR hb hj h⟩⟩

end Aggregate.Circuit.Unregistered.KDefine
