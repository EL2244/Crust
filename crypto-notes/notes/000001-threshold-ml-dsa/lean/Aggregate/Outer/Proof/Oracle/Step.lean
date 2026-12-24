import Aggregate.Outer.Proof.Fold.Samples
import Aggregate.Outer.Proof.Oracle.Unique
open Compressed

namespace Aggregate.Iop.Oracle

section Counting

variable {V : Type} [Fintype V]

theorem chance_le_of_encard {ι : Type} {I : Set ι} {n : ℕ} (hI : I.encard ≤ n) (A : ι → Set V)
    {B : Set V} {p : ℚ} (h0 : 0 ≤ p) (hB : ∀ u ∈ B, ∃ i ∈ I, u ∈ A i)
    (hp : ∀ i, chance (A i) ≤ p) : chance B ≤ n * p := by
  have hfin : I.Finite := Set.finite_of_encard_le_coe hI
  have hc : hfin.toFinset.card ≤ n := by
    rw [hfin.encard_eq_coe_toFinset_card] at hI
    exact_mod_cast hI
  calc chance B ≤ hfin.toFinset.card * p :=
        chance_le_card_mul hfin.toFinset A
          (fun u hu => by simpa using hB u hu) fun i _ => hp i
    _ ≤ n * p := by gcongr

theorem chance_le_of_const {K : Type} (f : V → K) {p : ℚ} (h0 : 0 ≤ p)
    (hf : ∀ k, chance {u | f u = k} ≤ p) {A : Set V} (h : ∀ u ∈ A, ∀ u' ∈ A, f u = f u') :
    chance A ≤ p := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · rw [chance_empty]; exact h0
  · exact (chance_mono fun u hu => h u hu u₀ hu₀).trans (hf (f u₀))

theorem encard_range (n : ℕ) : ((Finset.range n : Finset ℕ) : Set ℕ).encard = n := by
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

theorem chance_mem_list {K : Type} (f : V → K) {p : ℚ} (h0 : 0 ≤ p)
    (hf : ∀ k, chance {u | f u = k} ≤ p) {l : List K} {n : ℕ} (hl : l.length ≤ n) :
    chance {u | f u ∈ l} ≤ n * p := by
  refine chance_le_of_encard (encard_range n).le (fun i => {u | l[i]? = some (f u)}) h0 ?_ ?_
  · intro u hu
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hu
    exact ⟨i, by simpa using hi.trans_le hl, List.getElem?_eq_some_iff.2 ⟨hi, he⟩⟩
  · exact fun i => chance_le_of_const f h0 hf fun u hu u' hu' =>
      Option.some.inj (Eq.trans (Eq.symm hu) hu')

theorem chance_eq_zero {A : Set V} (h : ∀ u, u ∉ A) : chance A = 0 := by
  rw [Set.eq_empty_of_forall_notMem h, chance_empty]

end Counting

theorem encard_le_of_named {α ι : Type} {S : Set α} {I : Set ι} (R : ι → α → Prop)
    (h : ∀ c ∈ S, ∃ i ∈ I, R i c) (hf : ∀ i c c', R i c → R i c' → c = c') :
    S.encard ≤ I.encard := by
  choose f hI hR using h
  refine Function.Embedding.encard_le ⟨fun c => ⟨f c.1 c.2, hI c.1 c.2⟩, fun c c' he => ?_⟩
  have he' : f c.1 c.2 = f c'.1 c'.2 := congrArg Subtype.val he
  exact Subtype.ext (hf _ _ _ (hR c.1 c.2) (he' ▸ hR c'.1 c'.2))

structure Less {C V : Type} (D' D : DB C V) (j : C) : Prop where
  miss : D' j = none
  off : ∀ c, c ≠ j → D' c = D c

section Less

variable {C V : Type} {D' D : DB C V} {j : C}

theorem Less.ne (h : Less D' D j) {c : C} (hc : D' c ≠ none) : c ≠ j := fun he => hc (he ▸ h.miss)

theorem Less.within (h : Less D' D j) : D'.Within D := fun c u hu => by
  rw [← h.off c (h.ne (by simp [hu])), hu]

theorem less_drop (D : DB C V) (j : C) : Less (D.drop j) D j :=
  ⟨by simp [DB.drop], fun c hc => by simp [DB.drop, hc]⟩

theorem less_put (hj : D j = none) (u : V) : Less D (D.put j u) j :=
  ⟨hj, fun c hc => by simp [DB.put, hc]⟩

theorem put_self (D : DB C V) (j : C) (u : V) : D.put j u j = some u := by simp [DB.put]

end Less

variable {T : Sorts}

theorem Chain.ne_next {ch pre : Chain T} (h : pre ∈ ch.prefixes) (k : T.CV) (m : T.Msg) :
    pre ≠ .next ch k m := by
  rintro rfl
  simpa [Chain.round] using Chain.round_le_of_mem_prefixes h

namespace Game

variable {G : Game T} {D D' : DB (Cell T) T.Val} {j : Cell T}

theorem vals_congr {ch : Chain T} (h : ∀ pre ∈ ch.prefixes, pre ≠ ch → D' pre.last = D pre.last) :
    ch.vals D' = ch.vals D := by
  induction ch with
  | first st => rfl
  | next ch k m ih =>
    have h' : ∀ pre ∈ ch.prefixes, D' pre.last = D pre.last := fun pre hp =>
      h pre (Chain.mem_prefixes_next.2 (Or.inr hp)) (Chain.ne_next hp k m)
    rw [Chain.vals, Chain.vals, h' ch ch.mem_prefixes_self, ih fun pre hp _ => h' pre hp]

theorem linked_congr {ch : Chain T}
    (h : ∀ pre ∈ ch.prefixes, pre ≠ ch → D' pre.last = D pre.last) :
    G.Linked D' ch ↔ G.Linked D ch := by
  induction ch with
  | first st => exact Iff.rfl
  | next ch k m ih =>
    have h' : ∀ pre ∈ ch.prefixes, D' pre.last = D pre.last := fun pre hp =>
      h pre (Chain.mem_prefixes_next.2 (Or.inr hp)) (Chain.ne_next hp k m)
    rw [Linked, Linked, h' ch ch.mem_prefixes_self, ih fun pre hp _ => h' pre hp]

theorem Resolves.less (hL : Less D' D j) {st : Start T} {p : Pos} {dg : T.Dig} {ws : T.Ws}
    (h : G.Resolves D st p dg ws)
    (hne : ∀ lab, G.shape st p = some (lab, G.len ws) → j ≠ .hash st.salt lab ws) :
    G.Resolves D' st p dg ws := by
  obtain ⟨lab, u, hs, hu, hd⟩ := h
  exact ⟨lab, u, hs, by rw [hL.off _ (hne lab hs).symm, hu], hd⟩

def Arrives (G : Game T) (D' D : DB (Cell T) T.Val) (j : Cell T) (ch : Chain T) : Prop :=
  ∃ p dg lab ws, G.Points D' ch p dg ∧ G.Resolves D ch.start p dg ws ∧
    G.shape ch.start p = some (lab, G.len ws) ∧ j = .hash ch.start.salt lab ws

theorem points_less (hL : Less D' D j) {ch : Chain T} {p : Pos} {dg : T.Dig}
    (h : G.Points D ch p dg) : G.Points D' ch p dg ∨ G.Arrives D' D j ch := by
  induction h with
  | cap hpre hc => exact Or.inl (.cap hpre hc)
  | kid _ hr hk ih =>
    rcases ih with ih | ih
    · by_cases ha : G.Arrives D' D j ch
      · exact Or.inr ha
      · exact Or.inl (.kid ih (hr.less hL fun lab hs he => ha ⟨_, _, lab, _, ih, hr, hs, he⟩) hk)
    · exact Or.inr ih

theorem arrives_of_words (hL : Less D' D j) {ch : Chain T} {p : Pos} {lab : T.Lab} {ws : T.Ws}
    (hw : ws ∈ G.words D ch p) (hs : G.shape ch.start p = some (lab, G.len ws))
    (hj : j = .hash ch.start.salt lab ws) : G.Arrives D' D j ch := by
  obtain ⟨dg, hp, hr⟩ := hw
  rcases points_less hL hp with h | h
  · exact ⟨p, dg, lab, ws, h, hr, hs, hj⟩
  · exact h

theorem Arrives.digest {ch : Chain T} {u : T.Val} (h : G.Arrives D' D j ch) (hu : D j = some u) :
    ∃ p, G.shape ch.start p ≠ none ∧ G.Points D' ch p (G.dig u) := by
  obtain ⟨p, dg, lab, ws, hp, ⟨lab', u', hs', hu', hd⟩, hs, rfl⟩ := h
  obtain rfl : lab = lab' := (Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))).1
  obtain rfl : u = u' := Option.some.inj (hu.symm.trans hu')
  exact ⟨p, by simp [hs], hd ▸ hp⟩

structure Agree (G : Game T) (D' D : DB (Cell T) T.Val) (ch : Chain T) : Prop where
  view : G.view D' ch = G.view D ch
  first : G.view D' (.first ch.start) = G.view D (.first ch.start)
  rd : G.rd D' ch = G.rd D ch
  ready : G.Ready D' ch ↔ G.Ready D ch

theorem Agree.bad {ch : Chain T} (h : G.Agree D' D ch) (hl : D' ch.last = D ch.last) :
    G.bad D' ch ↔ G.bad D ch := by
  rw [Game.bad, Game.bad, h.view, h.first, h.ready, hl]

theorem agree (hL : Less D' D j) {ch : Chain T} (hA : ¬ G.Arrives D' D j ch)
    (hB : ∀ i, ∀ ρ ∈ G.msgLists D ch.start i, j ≠ .hash ch.start.salt G.msgLab (G.code ρ))
    (hC : ∀ pre ∈ ch.prefixes, pre ≠ ch → pre.last ≠ j) : G.Agree D' D ch := by
  have hcells : ∀ pre ∈ ch.prefixes, pre ≠ ch → D' pre.last = D pre.last :=
    fun pre hp hne => hL.off _ (hC pre hp hne)
  have hwords : ∀ pre ∈ ch.prefixes, G.words D' pre = G.words D pre := by
    intro pre hpre
    have hs := Chain.start_of_mem_prefixes hpre
    have hA' : ¬ G.Arrives D' D j pre := by
      rintro ⟨p, dg, lab, ws, hp, h⟩
      rw [hs] at h
      exact hA ⟨p, dg, lab, ws, hp.of_mem_prefixes hpre, h⟩
    funext p
    refine Set.Subset.antisymm (words_mono hL.within pre p) ?_
    rintro ws ⟨dg, hp, hr⟩
    have hp' := (points_less hL hp).resolve_right hA'
    exact ⟨dg, hp', hr.less hL fun lab hsh he => hA' ⟨p, dg, lab, ws, hp', hr, hsh, he⟩⟩
  have hrolls : G.msgLists D' ch.start = G.msgLists D ch.start := by
    funext i
    refine Set.Subset.antisymm (msgLists_mono hL.within _ i) ?_
    rintro ρ ⟨hf, u, hu, hd⟩
    exact ⟨hf, u, by rw [hL.off _ (hB i ρ ⟨hf, u, hu, hd⟩).symm, hu], hd⟩
  have hw := hwords ch ch.mem_prefixes_self
  have hw0 := hwords _ ch.first_mem_prefixes
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Game.view, Game.view, vals_congr hcells, hw, hrolls]
  · show View.mk _ [] _ (G.msgLists D' ch.start) = View.mk _ [] _ (G.msgLists D ch.start)
    rw [hw0, hrolls]
  · rw [Game.rd, Game.rd, hw, hrolls]
  · simp only [Ready, ComIs, linked_congr hcells, hrolls, hw0]

theorem agree_of_not_mem (hL : Less D' D j) {ch : Chain T} (h : j ∉ G.rd D ch) :
    G.Agree D' D ch := by
  refine agree hL ?_ (fun i ρ hρ he => h (Or.inr (Or.inr ⟨i, ρ, hρ, he⟩)))
    fun pre hp _ he => h (Or.inl ⟨pre, hp, he.symm⟩)
  rintro ⟨p, dg, lab, ws, hp, hr, hs, he⟩
  exact h (Or.inr (Or.inl ⟨p, lab, ws, ⟨dg, hp.mono hL.within, hr⟩, hs, he⟩))

theorem msgLists_open (hL : Less D' D j) (hst : ¬ G.system.ST D) {st : Start T} {i : ℕ}
    {ρ : List T.Txt} (hρ : ρ ∈ G.msgLists D st i) (hj : j = .hash st.salt G.msgLab (G.code ρ)) :
    G.msgLists D' st i = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ρ' hρ' => ?_
  have hc := msgList_cell_unique hst (msgLists_mono hL.within st i hρ') hρ
  obtain ⟨-, u, hu, -⟩ := hρ'
  rw [hc, ← hj, hL.miss] at hu
  cases hu

theorem kind_last (ch : Chain T) : G.system.kind ch.last = .round := by cases ch <;> rfl

theorem kind_msgList (s : T.Salt) (w : T.Ws) : G.system.kind (.hash s G.msgLab w) = .msgList := by
  simp [system]

theorem kind_tree {l : T.Lab} (hl : l ≠ G.msgLab) (s : T.Salt) (w : T.Ws) :
    G.system.kind (.hash s l w) = .tree := by
  simp [system, hl]

theorem kind_hash (s : T.Salt) (l : T.Lab) (w : T.Ws) : G.system.kind (.hash s l w) ≠ .round := by
  by_cases hl : l = G.msgLab
  · rw [hl, kind_msgList]; simp
  · rw [kind_tree hl]; simp

theorem mem_rd_round {ch : Chain T} (h : j ∈ G.rd D ch) (hk : G.system.kind j = .round) :
    ∃ pre ∈ ch.prefixes, j = pre.last := by
  rcases h with h | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact h
  · exact absurd hk (kind_hash _ _ _)
  · exact absurd hk (kind_hash _ _ _)

theorem mem_rd_tree {ch : Chain T} (h : j ∈ G.rd D ch) (hk : G.system.kind j = .tree) :
    ∃ p lab ws, ws ∈ G.words D ch p ∧ G.shape ch.start p = some (lab, G.len ws) ∧
      j = .hash ch.start.salt lab ws := by
  rcases h with ⟨_, _, rfl⟩ | h | ⟨_, _, _, rfl⟩
  · rw [kind_last] at hk; cases hk
  · exact h
  · rw [kind_msgList] at hk; cases hk

theorem bad_cells {ch : Chain T} (hb : G.bad D ch) : ∀ c ∈ G.rd D ch, D c ≠ none := by
  rintro c (⟨pre, hp, rfl⟩ | ⟨p, lab, ws, ⟨dg, -, lab', u, hs', hu, -⟩, hs, rfl⟩ |
    ⟨i, ρ, ⟨-, u, hu, -⟩, rfl⟩)
  · by_cases he : pre = ch
    · obtain ⟨-, -, -, u, hu, -⟩ := hb
      simp [he, hu]
    · exact hb.1.1.last_ne_none hp he
  · obtain rfl : lab = lab' := (Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))).1
    simp [hu]
  · simp [hu]

theorem index_lt {st : Start T} {i : ℕ} {ρ : List T.Txt} (h : ρ ∈ G.msgLists D st i) :
    i < (G.msgPtrs st).length := by
  obtain ⟨-, u, -, hd⟩ := h
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hd
  exact hi

variable [Fintype T.Val] {N : Nums}

theorem mem_rd_msgList (hR : Rules G N) {ch : Chain T} (h : j ∈ G.rd D ch)
    (hk : G.system.kind j = .msgList) :
    ∃ i, ∃ ρ ∈ G.msgLists D ch.start i, j = .hash ch.start.salt G.msgLab (G.code ρ) := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, hs, rfl⟩ | h
  · rw [kind_last] at hk; cases hk
  · rw [kind_tree (hR.apart _ _ _ _ hs)] at hk; cases hk
  · exact h

def NewBad (G : Game T) (D : DB (Cell T) T.Val) (j : Cell T) (u : T.Val) (ch : Chain T) : Prop :=
  ¬ G.system.ST (D.put j u) ∧ G.bad (D.put j u) ch ∧ j ∈ G.rd (D.put j u) ch

omit [Fintype T.Val] in
theorem NewBad.not_st {u : T.Val} {ch : Chain T} (hj : D j = none) (h : G.NewBad D j u ch) :
    ¬ G.system.ST D := fun hst => h.1 (hst.mono (less_put hj u).within)

omit [Fintype T.Val] in
theorem NewBad.last {u : T.Val} {ch : Chain T} (hj : D ch.last = none)
    (h : G.NewBad D ch.last u ch) : G.Ready D ch ∧ G.before (G.view D ch) ∧
      ¬ G.ext (G.view D (.first ch.start)) ∧ ¬ G.after (G.view D ch) u := by
  obtain ⟨hst, ⟨hr, hbe, hex, u', hu', haf⟩, -⟩ := h
  have ha : G.Agree D (D.put ch.last u) ch := by
    refine agree (less_put hj u) ?_ (fun _ _ _ => ch.last_ne_hash _ _ _) fun pre hp hne he =>
      hne (prefix_unique hst hr.1 hp ch.mem_prefixes_self he)
    rintro ⟨_, _, _, _, -, -, -, he⟩
    exact ch.last_ne_hash _ _ _ he
  obtain rfl : u = u' := Option.some.inj ((put_self D _ u).symm.trans hu')
  rw [← ha.view] at hbe haf
  rw [← ha.first] at hex
  exact ⟨ha.ready.2 hr, hbe, hex, haf⟩

open Classical in
theorem last_line (hR : Rules G N) {ch : Chain T} (hj : D ch.last = none) (hl : G.Linked D ch) :
    chance {u | ∃ ch' : Chain T, G.NewBad D ch.last u ch' ∧ ch'.last = ch.last} ≤
      if G.ext (G.view D (.first ch.start)) then 0 else G.line ch := by
  have key : ∀ u (ch' : Chain T), G.NewBad D ch.last u ch' → ch'.last = ch.last →
      G.NewBad D ch.last u ch := by
    intro u ch' h he
    have h' : G.NewBad D ch'.last u ch' := he.symm ▸ h
    rwa [chain_unique (h.not_st hj) (h'.last (he.symm ▸ hj)).1.1 hl he] at h
  split_ifs with hex
  · refine (chance_eq_zero ?_).le
    rintro u ⟨ch', h, he⟩
    exact ((key u ch' h he).last hj).2.2.1 hex
  · by_cases hne : ∃ u, G.NewBad D ch.last u ch
    · obtain ⟨u₀, h₀⟩ := hne
      obtain ⟨hr, hbe, -, -⟩ := h₀.last hj
      refine (chance_mono ?_).trans (hR.doomLine D ch (h₀.not_st hj) hr hbe hex)
      rintro u ⟨ch', h, he⟩
      exact ((key u ch' h he).last hj).2.2.2
    · refine (chance_eq_zero ?_).le.trans (hR.lines ch).1
      rintro u ⟨ch', h, he⟩
      exact hne ⟨u, key u ch' h he⟩

theorem last_kappa (hR : Rules G N) (hN : N.Ok) (hj : D j = none) :
    chance {u | ∃ ch : Chain T, G.NewBad D j u ch ∧ ch.last = j} ≤ N.κ := by
  by_cases hne : ∃ u, ∃ ch : Chain T, G.NewBad D j u ch ∧ ch.last = j
  · obtain ⟨u₀, ch, h₀, rfl⟩ := hne
    obtain ⟨hr, -, hex, -⟩ := h₀.last hj
    have h := last_line hR hj hr.1
    rw [if_neg hex] at h
    exact h.trans ((hR.lines ch).2 hr.2.1)
  · exact (chance_eq_zero fun u hu => hne ⟨u, hu⟩).le.trans hN.1

theorem inner_count (hR : Rules G N) (hN : N.Ok) {s : ℕ} (hj : D j = none) (hs : D.AtMost s)
    (hk : G.system.kind j = .round) :
    chance {u | ∃ ch : Chain T, G.NewBad D j u ch ∧ ch.last ≠ j} ≤ s * N.cc := by
  refine chance_le_of_encard hs (fun c => {u | ∃ m, c = Cell.step (G.cv u) m}) hN.2.1 ?_ ?_
  · rintro u ⟨ch, ⟨hst, hb, hrd⟩, hne⟩
    obtain ⟨pre, hp, rfl⟩ := mem_rd_round hrd hk
    obtain ⟨k, m, hn⟩ := Chain.exists_next hp fun he => hne (he ▸ rfl)
    obtain ⟨-, u', hu', hcv⟩ := hb.1.1.of_mem_prefixes hn
    obtain rfl : u = u' := Option.some.inj ((put_self D _ u).symm.trans hu')
    have hdiff : (Chain.next pre k m).last ≠ pre.last := fun he =>
      Chain.ne_next pre.mem_prefixes_self k m (prefix_unique hst hb.1.1 hn hp he).symm
    refine ⟨(Chain.next pre k m).last, ?_, m, by rw [hcv]; rfl⟩
    show D _ ≠ none
    rw [(less_put hj u).off _ hdiff]
    exact bad_cells hb _ (Or.inl ⟨_, hn, rfl⟩)
  · intro c
    refine chance_le_of_const G.cv hN.2.1 hR.cvs ?_
    rintro u ⟨m, hm⟩ u' ⟨m', hm'⟩
    exact (Cell.step.inj (hm.symm.trans hm')).1

theorem r2_nonneg (hN : N.Ok) : 0 ≤ N.r2 := by
  obtain ⟨-, h1, h2, -⟩ := hN
  linarith

def Holds (G : Game T) (D : DB (Cell T) T.Val) (c : Cell T) (d : T.Dig) : Prop :=
  (∃ pre : Chain T, G.Linked D pre ∧ pre.last = c ∧ d ∈ G.caps pre) ∨
    ∃ s l w, c = .hash s l w ∧ d ∈ G.kids w

theorem holds_count (hR : Rules G N) (hN : N.Ok) (hst : ¬ G.system.ST D) (c : Cell T) :
    chance {u | G.Holds D c (G.dig u)} ≤ N.β * N.r2 := by
  have h0 := r2_nonneg hN
  by_cases hne : ∃ d, G.Holds D c d
  · obtain ⟨d, ⟨pre, hl, rfl, -⟩ | ⟨s, l, w, rfl, -⟩⟩ := hne
    · refine (chance_mono ?_).trans (chance_mem_list G.dig h0 hR.digs (hR.fields.1 pre))
      rintro u (⟨pre', hl', he, hd⟩ | ⟨_, _, _, he, -⟩)
      · exact chain_unique hst hl' hl he ▸ hd
      · exact absurd he (pre.last_ne_hash _ _ _)
    · refine (chance_mono ?_).trans (chance_mem_list G.dig h0 hR.digs (hR.fields.2 w))
      rintro u (⟨pre', -, he, -⟩ | ⟨_, _, _, he, hd⟩)
      · exact absurd he (pre'.last_ne_hash _ _ _)
      · exact (Cell.hash.inj he).2.2 ▸ hd
  · refine (chance_eq_zero fun u hu => hne ⟨_, hu⟩).le.trans (by positivity)

theorem tree_count (hR : Rules G N) (hN : N.Ok) {s : ℕ} (hj : D j = none) (hs : D.AtMost s)
    (hk : G.system.kind j = .tree) :
    chance {u | ∃ ch : Chain T, G.NewBad D j u ch} ≤ N.β * s * N.r2 := by
  have h0 := r2_nonneg hN
  by_cases hst : G.system.ST D
  · refine (chance_eq_zero ?_).le.trans (by positivity)
    rintro u ⟨ch, h⟩
    exact h.not_st hj hst
  have hb := chance_le_of_encard hs (fun c => {u | G.Holds D c (G.dig u)})
    (B := {u | ∃ ch : Chain T, G.NewBad D j u ch}) (by positivity) ?_ (holds_count hR hN hst)
  · exact hb.trans_eq (by ring)
  rintro u ⟨ch, -, hb, hrd⟩
  have hL := less_put hj u
  obtain ⟨p, lab, ws, hw, hsh, he⟩ := mem_rd_tree hrd hk
  obtain ⟨p', -, hp⟩ := (arrives_of_words hL hw hsh he).digest (put_self D j u)
  have hcell : ∀ pre ∈ ch.prefixes, D pre.last = D.put j u pre.last := fun pre _ =>
    hL.off _ (he ▸ pre.last_ne_hash _ _ _)
  cases p' with
  | cap i e =>
    obtain ⟨pre, hpre, -, hc⟩ := points_cap.1 hp
    refine ⟨pre.last, ?_, Or.inl ⟨pre, ?_, rfl, List.mem_of_getElem? hc⟩⟩
    · show D _ ≠ none
      rw [hcell pre hpre]
      exact bad_cells hb _ (Or.inl ⟨pre, hpre, rfl⟩)
    · exact ((linked_congr fun pre hp _ => hcell pre hp).2 hb.1.1).of_mem_prefixes hpre
  | kid p'' k =>
    obtain ⟨dg, ws', -, ⟨lab', v, -, hv, -⟩, hkid⟩ := points_kid.1 hp
    exact ⟨_, (by simp [hv] : D (.hash ch.start.salt lab' ws') ≠ none),
      Or.inr ⟨_, _, _, rfl, List.mem_of_getElem? hkid⟩⟩

theorem msgList_count (hR : Rules G N) (hN : N.Ok) {s : ℕ} (hj : D j = none) (hs : D.AtMost s)
    (hk : G.system.kind j = .msgList) :
    chance {u | ∃ ch : Chain T, G.NewBad D j u ch} ≤ s * N.r2 := by
  have h0 := r2_nonneg hN
  refine chance_le_of_encard hs (fun c => {u | ∃ st, c = Cell.start st ∧
    (∃ i < (G.msgPtrs st).length, G.msgLists D st i = ∅) ∧
    ∀ i < (G.msgPtrs st).length, G.msgLists D st i = ∅ → (G.msgPtrs st)[i]? = some (G.dig u)})
    h0 ?_ ?_
  · rintro u ⟨ch, hst, hb, hrd⟩
    have hL := less_put hj u
    obtain ⟨i, ρ, hρ, he⟩ := mem_rd_msgList hR hrd hk
    refine ⟨.start ch.start, ?_, ch.start, rfl, ⟨i, index_lt hρ, msgLists_open hL hst hρ he⟩, ?_⟩
    · show D _ ≠ none
      rw [hL.off _ (by rw [he]; exact fun h => by cases h)]
      exact bad_cells hb _ (Or.inl ⟨_, ch.first_mem_prefixes, rfl⟩)
    · intro i' hi' hopen
      obtain ⟨ρ', hf, v, hv, hd⟩ := hb.1.2.2.1 i' hi'
      by_cases hc : Cell.hash ch.start.salt G.msgLab (G.code ρ') = j
      · rw [hc, put_self] at hv
        rw [Option.some.inj hv, hd]
      · have : ρ' ∈ G.msgLists D ch.start i' := ⟨hf, v, by rw [hL.off _ hc, hv], hd⟩
        rw [hopen] at this
        exact this.elim
  · intro c
    refine chance_le_of_const G.dig h0 hR.digs ?_
    rintro u ⟨st, rfl, ⟨i, hi, ho⟩, h⟩ u' ⟨st', he, -, h'⟩
    obtain rfl := Cell.start.inj he
    exact Option.some.inj ((h i hi ho).symm.trans (h' i hi ho))

theorem parents_count (hR : Rules G N) {ch : Chain T} (hst : ¬ G.system.ST D) (hb : G.bad D ch) :
    Set.encard {c | c ∈ G.rd D ch ∧ G.system.kind c = .round} ≤ N.R ∧
    ((Set.encard {c | c ∈ G.rd D ch ∧ G.system.kind c = .tree} ≤ N.n0 ∧
      Set.encard {c | c ∈ G.rd D ch ∧ G.system.kind c = .msgList} ≤ 1) ∨
    (Set.encard {c | c ∈ G.rd D ch ∧ G.system.kind c = .tree} = 0 ∧
      Set.encard {c | c ∈ G.rd D ch ∧ G.system.kind c = .msgList} ≤ 4)) := by
  have hruns := hb.1.2.1
  have hround : Set.encard {c | c ∈ G.rd D ch ∧ G.system.kind c = .round} ≤
      ((Finset.range (ch.round + 1) : Finset ℕ) : Set ℕ).encard := by
    refine encard_le_of_named (fun i c => ∃ pre ∈ ch.prefixes, pre.round = i ∧ c = pre.last) ?_ ?_
    · rintro c ⟨hc, hk⟩
      obtain ⟨pre, hp, rfl⟩ := mem_rd_round hc hk
      exact ⟨pre.round, by simpa [Nat.lt_succ_iff] using Chain.round_le_of_mem_prefixes hp,
        pre, hp, rfl, rfl⟩
    · rintro i c c' ⟨pre, hp, hr, rfl⟩ ⟨pre', hp', hr', rfl⟩
      rw [Chain.eq_of_round_eq hp hp' (hr.trans hr'.symm)]
  have htree : Set.encard {c | c ∈ G.rd D ch ∧ G.system.kind c = .tree} ≤
      Set.encard {p | G.shape ch.start p ≠ none} := by
    refine encard_le_of_named (fun p c => ∃ lab ws, ws ∈ G.words D ch p ∧
      G.shape ch.start p = some (lab, G.len ws) ∧ c = .hash ch.start.salt lab ws) ?_ ?_
    · rintro c ⟨hc, hk⟩
      obtain ⟨p, lab, ws, hw, hs, he⟩ := mem_rd_tree hc hk
      exact ⟨p, by simp [hs], lab, ws, hw, hs, he⟩
    · rintro p c c' ⟨lab, ws, hw, hs, rfl⟩ ⟨lab', ws', hw', hs', rfl⟩
      obtain rfl := words_unique hst ch p hw hw'
      rw [(Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))).1]
  have hmsgList : Set.encard {c | c ∈ G.rd D ch ∧ G.system.kind c = .msgList} ≤
      ((Finset.range (G.msgPtrs ch.start).length : Finset ℕ) : Set ℕ).encard := by
    refine encard_le_of_named (fun i c => ∃ ρ ∈ G.msgLists D ch.start i,
      c = .hash ch.start.salt G.msgLab (G.code ρ)) ?_ ?_
    · rintro c ⟨hc, hk⟩
      obtain ⟨i, ρ, hρ, he⟩ := mem_rd_msgList hR hc hk
      exact ⟨i, by simpa using index_lt hρ, ρ, hρ, he⟩
    · rintro i c c' ⟨ρ, hρ, rfl⟩ ⟨ρ', hρ', rfl⟩
      rw [msgList_cell_unique hst hρ hρ']
  rw [encard_range] at hround hmsgList
  obtain ⟨hn0, hleaf, hfold⟩ := hR.places ch hruns
  refine ⟨hround.trans (by exact_mod_cast (hR.rounds ch hruns).1), ?_⟩
  by_cases hl : G.inner ch.start
  · exact Or.inl ⟨htree.trans hn0, hmsgList.trans (by exact_mod_cast hleaf hl)⟩
  · refine Or.inr ⟨?_, hmsgList.trans (by exact_mod_cast (hfold hl).1)⟩
    have : {p | G.shape ch.start p ≠ none} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp => hp ((hfold hl).2 p)
    rw [this, Set.encard_empty] at htree
    exact nonpos_iff_eq_zero.1 htree

open Classical in
theorem removal_count (hR : Rules G N) (hN : N.Ok) {ch : Chain T} (hst : ¬ G.system.ST D)
    (hb : G.bad D ch) (hj : D j = none) :
    chance {u | ¬ G.system.ST (D.put j u) ∧ j ∈ G.rd (D.put j u) ch} ≤
      if G.system.kind j = .tree then N.n0 * N.r2 else 0 := by
  have h0 := r2_nonneg hN
  split_ifs with hk
  · refine chance_le_of_encard (hR.places ch hb.1.2.1).1
      (fun p => {u | G.Points D ch p (G.dig u)}) h0 ?_ ?_
    · rintro u ⟨-, hrd⟩
      obtain ⟨p, lab, ws, hw, hsh, he⟩ := mem_rd_tree hrd hk
      exact (arrives_of_words (less_put hj u) hw hsh he).digest (put_self D j u)
    · exact fun p => chance_le_of_const G.dig h0 hR.digs fun u hu u' hu' =>
        points_unique hst hu hu'
  · refine (chance_eq_zero ?_).le
    rintro u ⟨hst', hrd⟩
    cases hkind : G.system.kind j with
    | tree => exact hk hkind
    | round =>
      obtain ⟨pre, hp, rfl⟩ := mem_rd_round hrd hkind
      exact bad_cells hb _ (Or.inl ⟨pre, hp, rfl⟩) hj
    | msgList =>
      obtain ⟨i, ρ, hρ, he⟩ := mem_rd_msgList hR hrd hkind
      exact (hb.1.2.2.1 i (index_lt hρ)).ne_empty (msgLists_open (less_put hj u) hst' hρ he)

theorem keys_count (hR : Rules G N) (hN : N.Ok) (j : Cell T) (k : G.system.Key) :
    chance {u | G.system.key j u = k} ≤ N.r2 := by
  have h0 := r2_nonneg hN
  have hcc : ∀ k, chance {u | G.cv u = k} ≤ N.r2 := fun k => (hR.cvs k).trans (by
    obtain ⟨-, h1, h2, -⟩ := hN
    linarith)
  cases j with
  | hash s l w =>
    exact chance_le_of_const G.dig h0 hR.digs fun u hu u' hu' =>
      Sum.inl.inj (Eq.trans hu (Eq.symm hu'))
  | start st =>
    exact chance_le_of_const G.cv h0 hcc fun u hu u' hu' =>
      Sum.inr.inj (Eq.trans hu (Eq.symm hu'))
  | step c m =>
    exact chance_le_of_const G.cv h0 hcc fun u hu u' hu' =>
      Sum.inr.inj (Eq.trans hu (Eq.symm hu'))

theorem meets (hR : Rules G N) (hN : N.Ok) : Meets G.system N where
  keys := keys_count hR hN
  inside := fun _ (ch : Chain T) hb =>
    ⟨Or.inl ⟨ch, ch.mem_prefixes_self, rfl⟩, kind_last ch, bad_cells hb⟩
  lemmaL := fun D (ch : Chain T) j _ h =>
    have ha := agree_of_not_mem (less_drop D j) h
    ⟨ha.bad ((less_drop D j).off _ fun he => h (Or.inl ⟨ch, ch.mem_prefixes_self, he.symm⟩)), ha.rd⟩
  last := fun _ _ hj => last_kappa hR hN hj
  inner := fun _ _ _ hj hs hk => inner_count hR hN hj hs hk
  tree := fun _ _ _ hj hs hk => tree_count hR hN hj hs hk
  msgList := fun _ _ _ hj hs hk => msgList_count hR hN hj hs hk
  parents := fun _ _ hst hb => parents_count hR hst hb
  removal := fun _ _ _ hst hb hj => removal_count hR hN hst hb hj

end Game

theorem define_step : StepStmt := fun _ _ _ _ hR hN =>
  ⟨Game.meets hR hN, fun _ _ hj hl => Game.last_line hR hj hl⟩

end Aggregate.Iop.Oracle
