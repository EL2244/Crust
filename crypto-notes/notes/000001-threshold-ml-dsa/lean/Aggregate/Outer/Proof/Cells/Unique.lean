import Aggregate.Outer.Statement.Cells

open Classical

namespace Aggregate.Iop.Compile

open Compressed (DB)
open Aggregate.Iop.Chains

variable {T : Sorts}

namespace Chain

def pres : Chain T → List (Chain T)
  | first c m => [first c m]
  | next ch i k m => next ch i k m :: ch.pres

theorem cells_eq (ch : Chain T) : ch.cells = ch.pres.map Chain.last := by
  induction ch with
  | first c m => rfl
  | next ch i k m ih => simp [cells, pres, ih]

theorem mem_pres_self (ch : Chain T) : ch ∈ ch.pres := by
  cases ch <;> simp [pres]

theorem mem_pres_next {ch pre : Chain T} {i : RoundNumber} {k : T.CV} {m : T.Msg} :
    pre ∈ (next ch i k m).pres ↔ pre = next ch i k m ∨ pre ∈ ch.pres := by
  simp [pres]

theorem cls_of_mem_pres {ch pre : Chain T} (h : pre ∈ ch.pres) : pre.cls = ch.cls := by
  induction ch with
  | first c m =>
    simp only [pres, List.mem_singleton] at h
    rw [h]
  | next ch i k m ih =>
    rcases mem_pres_next.1 h with rfl | h
    · rfl
    · exact ih h

theorem start_of_mem_pres {ch pre : Chain T} (h : pre ∈ ch.pres) : pre.start = ch.start := by
  induction ch with
  | first c m =>
    simp only [pres, List.mem_singleton] at h
    rw [h]
  | next ch i k m ih =>
    rcases mem_pres_next.1 h with rfl | h
    · rfl
    · exact ih h

theorem mem_pres_trans {a b c : Chain T} (hab : a ∈ b.pres) (hbc : b ∈ c.pres) : a ∈ c.pres := by
  induction c with
  | first cl m =>
    simp only [pres, List.mem_singleton] at hbc
    rwa [← hbc]
  | next ch i k m ih =>
    rcases mem_pres_next.1 hbc with rfl | h
    · exact hab
    · exact mem_pres_next.2 (Or.inr (ih h))

theorem start_mem_pres (ch : Chain T) : ch.start ∈ ch.pres := by
  induction ch with
  | first c m => simp [pres, start]
  | next ch i k m ih => exact mem_pres_next.2 (Or.inr ih)

theorem last_eq (ch : Chain T) : ∃ k, ch.last = .round ch.cls ch.num k ch.msg := by
  cases ch with
  | first c m => exact ⟨T.zero, rfl⟩
  | next ch i k m => exact ⟨k, rfl⟩

theorem label_last (ch : Chain T) : ch.last.label = .round ch.cls ch.num := by
  obtain ⟨k, hk⟩ := ch.last_eq
  rw [hk]; rfl

theorem mem_cells {ch : Chain T} {c : Cell T} (h : c ∈ ch.cells) : ∃ pre ∈ ch.pres, c = pre.last := by
  rw [cells_eq] at h
  obtain ⟨pre, hp, rfl⟩ := List.mem_map.1 h
  exact ⟨pre, hp, rfl⟩

theorem last_mem_cells (ch : Chain T) : ch.last ∈ ch.cells := by
  rw [cells_eq]; exact List.mem_map.2 ⟨ch, mem_pres_self ch, rfl⟩

theorem cells_of_mem_pres {ch pre : Chain T} (h : pre ∈ ch.pres) {c : Cell T}
    (hc : c ∈ pre.cells) : c ∈ ch.cells := by
  obtain ⟨p, hp, rfl⟩ := mem_cells hc
  rw [cells_eq]; exact List.mem_map.2 ⟨p, mem_pres_trans hp h, rfl⟩

theorem cls_of_mem_cells {ch : Chain T} {c : Cell T} (h : c ∈ ch.cells) :
    ∃ i k m, c = .round ch.cls i k m := by
  obtain ⟨pre, hp, rfl⟩ := mem_cells h
  obtain ⟨k, hk⟩ := pre.last_eq
  exact ⟨pre.num, k, pre.msg, by rw [hk, cls_of_mem_pres hp]⟩

end Chain

namespace Game

variable {G : Game T} {D D' : DB (Cell T) T.Val}

theorem Linked.of_mem_pres {ch pre : Chain T} (hl : G.Linked D ch) (h : pre ∈ ch.pres) :
    G.Linked D pre := by
  induction ch with
  | first c m =>
    simp only [Chain.pres, List.mem_singleton] at h
    rw [h]; exact hl
  | next ch i k m ih =>
    rcases Chain.mem_pres_next.1 h with rfl | h
    · exact hl
    · exact ih hl.1 h

theorem Linked.num_le {ch pre : Chain T} (hl : G.Linked D ch) (h : pre ∈ ch.pres) :
    pre.num.val ≤ ch.num.val := by
  induction ch with
  | first c m =>
    simp only [Chain.pres, List.mem_singleton] at h
    rw [h]
  | next ch i k m ih =>
    rcases Chain.mem_pres_next.1 h with rfl | h
    · exact le_rfl
    · have := ih hl.1 h
      have hi : i.val = ch.num.val + 1 := hl.2.1
      show pre.num.val ≤ i.val
      omega

theorem Linked.eq_of_num {ch pre pre' : Chain T} (hl : G.Linked D ch) (h : pre ∈ ch.pres)
    (h' : pre' ∈ ch.pres) (hn : pre.num = pre'.num) : pre = pre' := by
  induction ch with
  | first c m =>
    simp only [Chain.pres, List.mem_singleton] at h h'
    rw [h, h']
  | next ch i k m ih =>
    have hi : i.val = ch.num.val + 1 := hl.2.1
    rcases Chain.mem_pres_next.1 h with rfl | h <;> rcases Chain.mem_pres_next.1 h' with rfl | h'
    · rfl
    · have := hl.1.num_le h'
      have hv : i.val = pre'.num.val := congrArg Fin.val hn
      omega
    · have := hl.1.num_le h
      have hv : pre.num.val = i.val := congrArg Fin.val hn
      omega
    · exact ih hl.1 h h'

theorem Linked.mem {ch pre : Chain T} (hl : G.Linked D ch) (h : pre ∈ ch.pres) (hne : pre ≠ ch) :
    ∃ u, D pre.last = some u := by
  induction ch with
  | first c m =>
    simp only [Chain.pres, List.mem_singleton] at h
    exact absurd h hne
  | next ch i k m ih =>
    rcases Chain.mem_pres_next.1 h with rfl | h
    · exact absurd rfl hne
    · by_cases he : pre = ch
      · subst he
        obtain ⟨-, -, u, hu, -⟩ := hl
        exact ⟨u, hu⟩
      · exact ih hl.1 h he

theorem st_of {c c' : Cell T} {u u' : T.Val} (hne : c ≠ c') (hu : D c = some u) (hu' : D c' = some u')
    (hl : c.label = c'.label) (hk : G.key c u = G.key c' u') : G.system.sys.ST D :=
  ⟨c, c', u, u', hne, hu, hu', hl, hk⟩

theorem eq_of_not_st (hst : ¬ G.system.sys.ST D) {c c' : Cell T} {u u' : T.Val}
    (hu : D c = some u) (hu' : D c' = some u') (hl : c.label = c'.label)
    (hk : G.key c u = G.key c' u') : c = c' := by
  by_contra hne
  exact hst (st_of hne hu hu' hl hk)

theorem ST.mono (hw : D.Within D') (h : G.system.sys.ST D) : G.system.sys.ST D' := by
  obtain ⟨c, c', u, u', hne, hu, hu', hl, hk⟩ := h
  exact ⟨c, c', u, u', hne, hw _ _ hu, hw _ _ hu', hl, hk⟩

theorem key_last (ch : Chain T) (u : T.Val) : G.key ch.last u = .inr (G.cv u) := by
  cases ch <;> rfl

theorem chain_unique (hst : ¬ G.system.sys.ST D) : ∀ {ch ch' : Chain T},
    G.Linked D ch → G.Linked D ch' → ch.last = ch'.last → ch = ch'
  | .first c m, .first c' m', _, _, h => by
    simp only [Chain.last, Cell.round.injEq] at h
    obtain ⟨rfl, -, -, rfl⟩ := h
    rfl
  | .first c m, .next ch' i k m', _, hl', h => by
    simp only [Chain.last, Cell.round.injEq] at h
    obtain ⟨-, hi, -, -⟩ := h
    have := hl'.2.1
    rw [← hi] at this
    simp at this
  | .next ch i k m, .first c' m', hl, _, h => by
    simp only [Chain.last, Cell.round.injEq] at h
    obtain ⟨-, hi, -, -⟩ := h
    have := hl.2.1
    rw [hi] at this
    simp at this
  | .next ch i k m, .next ch' i' k' m', ⟨hl, hi, u, hu, hk⟩, ⟨hl', hi', u', hu', hk'⟩, h => by
    simp only [Chain.last, Cell.round.injEq] at h
    obtain ⟨hc, rfl, rfl, rfl⟩ := h
    have hn : ch.num = ch'.num := Fin.ext (by omega)
    have hlast : ch.last = ch'.last := eq_of_not_st hst hu hu'
      (by rw [ch.label_last, ch'.label_last, hc, hn])
      (by rw [key_last, key_last, hk, hk'])
    rw [chain_unique hst hl hl' hlast]

theorem fits_label {ch : Chain T} {c : Cell T} (h : G.Fits ch c) (cl : Cls) (i : RoundNumber) :
    c.label ≠ .round cl i := by
  cases c with
  | leaf t x row => simp [Cell.label]
  | node p a b => simp [Cell.label]
  | keys l => simp [Cell.label]
  | round _ _ _ _ => exact h.elim

theorem reads_round {ch : Chain T} {c : Cell T} (h : G.Reads D ch c) {cl : Cls} {i : RoundNumber}
    (hl : c.label = .round cl i) : c ∈ ch.cells := by
  cases h with
  | own hc => exact hc
  | down _ hf _ _ => exact absurd hl (fits_label hf cl i)

theorem round_label_of_mem {ch : Chain T} {c : Cell T} (h : c ∈ ch.cells) :
    ∃ i, c.label = .round ch.cls i := by
  obtain ⟨i, k, m, rfl⟩ := Chain.cls_of_mem_cells h
  exact ⟨i, rfl⟩

theorem reads_round_cls {ch : Chain T} {cl : Cls} {i : RoundNumber} {k : T.CV} {m : T.Msg}
    (h : G.Reads D ch (.round cl i k m)) : cl = ch.cls := by
  obtain ⟨i', k', m', he⟩ := Chain.cls_of_mem_cells (reads_round h (cl := cl) (i := i) rfl)
  simp only [Cell.round.injEq] at he
  exact he.1

theorem field_cases {a : Cell T} {L : Label} (h : G.field a L ≠ none) :
    (∃ p0 x y p, a = .node p0 x y ∧ L = .pos p ∧ p0.tree = p.tree ∧
      p0.height.val = p.height.val + 1 ∧ p0.index.val = p.index.val / 2) ∨
    (∃ cl i k m p, a = .round cl i k m ∧ L = .pos p ∧ (G.V cl).commits p.tree = some i ∧
      p.height = (G.V cl).depth p.tree ∧ p.index = 0) ∨
    (∃ cl i k m i', a = .round cl i k m ∧ L = .round cl i' ∧ i.val = i'.val + 1) ∨
    ∃ cl k m, a = .round cl 0 k m ∧ L = .keys := by
  cases a with
  | leaf t x row => exact absurd (by cases L <;> rfl) h
  | keys l => exact absurd (by cases L <;> rfl) h
  | node p0 x y =>
    cases L with
    | pos p =>
      by_cases hc : p0.tree = p.tree ∧ p0.height.val = p.height.val + 1 ∧
          p0.index.val = p.index.val / 2
      · exact Or.inl ⟨p0, x, y, p, rfl, rfl, hc⟩
      · exact absurd (by simp only [field]; exact if_neg hc) h
    | round cl i => exact absurd rfl h
    | keys => exact absurd rfl h
  | round cl i k m =>
    cases L with
    | pos p =>
      by_cases hc : (G.V cl).commits p.tree = some i ∧ p.height = (G.V cl).depth p.tree ∧
          p.index = 0
      · exact Or.inr (Or.inl ⟨cl, i, k, m, p, rfl, rfl, hc⟩)
      · exact absurd (by simp only [field]; exact if_neg hc) h
    | round cl' i' =>
      by_cases hc : cl = cl' ∧ i.val = i'.val + 1
      · obtain ⟨rfl, hi⟩ := hc
        exact Or.inr (Or.inr (Or.inl ⟨cl, i, k, m, i', rfl, rfl, hi⟩))
      · exact absurd (by simp only [field]; exact if_neg hc) h
    | keys =>
      by_cases hc : i = 0
      · subst hc
        exact Or.inr (Or.inr (Or.inr ⟨cl, k, m, rfl, rfl⟩))
      · exact absurd (by simp only [field]; exact if_neg hc) h

theorem field_ne_none {a : Cell T} {L : Label} {k : T.Dig ⊕ T.CV} (h : G.field a L = some k) :
    G.field a L ≠ none := by
  rw [h]; exact Option.some_ne_none k

theorem reads_placed {ch : Chain T} {c : Cell T} (h : G.Reads D ch c) :
    ∀ p, c.label = .pos p → (G.V ch.cls).Placed p := by
  induction h with
  | own hc =>
    intro p hp
    obtain ⟨i, hi⟩ := round_label_of_mem hc
    rw [hi] at hp; cases hp
  | @down c' c u hc' hf hu hfield ih =>
    intro p hp
    rw [hp] at hfield
    rcases field_cases (field_ne_none hfield) with ⟨p0, x, y, q, rfl, hq, ht, hh, hx⟩ |
      ⟨cl, i, k, m, q, rfl, hq, hcom, hh, hx⟩ | ⟨_, _, _, _, _, -, hq, -⟩ | ⟨_, _, _, -, hq⟩
    · cases hq
      obtain ⟨hc0, hh0, hx0⟩ := ih p0 rfl
      rw [ht] at hc0 hh0 hx0
      rw [Fin.le_def] at hh0
      refine ⟨hc0, by rw [Fin.le_def]; omega, ?_⟩
      have hd : ((G.V ch.cls).depth p.tree).val - p.height.val =
          (((G.V ch.cls).depth p.tree).val - p0.height.val) + 1 := by omega
      rw [hd, Nat.pow_succ (m := ((G.V ch.cls).depth p.tree).val - p0.height.val)]
      generalize 2 ^ (((G.V ch.cls).depth p.tree).val - p0.height.val) = B at hx0 ⊢
      omega
    · cases hq
      rw [reads_round_cls hc'] at hcom hh
      refine ⟨by rw [hcom]; exact Option.some_ne_none i, hh.le, ?_⟩
      rw [hx]
      exact Nat.two_pow_pos _
    · cases hq
    · cases hq

theorem holder_label {ch : Chain T} {c c' : Cell T} (h : G.Reads D ch c) (h' : G.Reads D ch c')
    {L : Label} (hf : G.field c L ≠ none) (hf' : G.field c' L ≠ none) : c.label = c'.label := by
  have below : ∀ {p p0 : Pos} {x y : T.Dig}, G.Reads D ch (.node p0 x y) → p0.tree = p.tree →
      p0.height.val = p.height.val + 1 → p.height ≠ (G.V ch.cls).depth p.tree := by
    intro p p0 x y ha ht hh he
    obtain ⟨-, hle, -⟩ := reads_placed ha p0 rfl
    rw [Fin.le_def, ht, ← he] at hle
    omega
  rcases field_cases hf with ⟨p0, x, y, p, rfl, rfl, ht, hh, hx⟩ |
    ⟨cl, i, k, m, p, rfl, rfl, hcom, hh, -⟩ | ⟨cl, i, k, m, j, rfl, rfl, hi⟩ | ⟨cl, k, m, rfl, rfl⟩
  · rcases field_cases hf' with ⟨q0, x', y', q, rfl, hq, ht', hh', hx'⟩ |
      ⟨cl', i', k', m', q, rfl, hq, -, hh', -⟩ | ⟨_, _, _, _, _, -, hq, -⟩ | ⟨_, _, _, -, hq⟩
    · cases hq
      obtain ⟨t0, h0, x0⟩ := p0
      obtain ⟨t1, h1, x1⟩ := q0
      obtain rfl : t0 = t1 := ht.trans ht'.symm
      obtain rfl : h0 = h1 := Fin.ext (hh.trans hh'.symm)
      obtain rfl : x0 = x1 := Fin.ext (hx.trans hx'.symm)
      rfl
    · cases hq
      rw [reads_round_cls h'] at hh'
      exact absurd hh' (below h ht hh)
    · cases hq
    · cases hq
  · rcases field_cases hf' with ⟨q0, x', y', q, rfl, hq, ht', hh', -⟩ |
      ⟨cl', i', k', m', q, rfl, hq, hcom', -, -⟩ | ⟨_, _, _, _, _, -, hq, -⟩ | ⟨_, _, _, -, hq⟩
    · cases hq
      rw [reads_round_cls h] at hh
      exact absurd hh (below h' ht' hh')
    · cases hq
      obtain rfl := reads_round_cls h
      obtain rfl := reads_round_cls h'
      obtain rfl := Option.some.inj (hcom.symm.trans hcom')
      rfl
    · cases hq
    · cases hq
  · rcases field_cases hf' with ⟨_, _, _, _, -, hq, -⟩ | ⟨_, _, _, _, _, -, hq, -⟩ |
      ⟨cl', i', k', m', j', rfl, hq, hi'⟩ | ⟨_, _, _, -, hq⟩
    · cases hq
    · cases hq
    · cases hq
      obtain rfl : i = i' := Fin.ext (hi.trans hi'.symm)
      rfl
    · cases hq
  · rcases field_cases hf' with ⟨_, _, _, _, -, hq, -⟩ | ⟨_, _, _, _, _, -, hq, -⟩ |
      ⟨_, _, _, _, _, -, hq, -⟩ | ⟨cl', k', m', rfl, -⟩
    · cases hq
    · cases hq
    · cases hq
    · obtain rfl := reads_round_cls h
      obtain rfl := reads_round_cls h'
      rfl

theorem Reads.mono (hw : D.Within D') {ch : Chain T} {c : Cell T} (h : G.Reads D ch c) :
    G.Reads D' ch c := by
  induction h with
  | own hc => exact .own hc
  | down _ hf hu hfield ih => exact .down ih hf (hw _ _ hu) hfield

theorem fits_of_mem_pres {ch pre : Chain T} (hp : pre ∈ ch.pres) {c : Cell T} :
    G.Fits pre c ↔ G.Fits ch c := by
  cases c with
  | leaf t x row => simp only [Fits, Chain.cls_of_mem_pres hp, Chain.start_of_mem_pres hp]
  | node p a b => exact Iff.rfl
  | keys l => exact Iff.rfl
  | round _ _ _ _ => exact Iff.rfl

theorem Reads.of_mem_pres {ch pre : Chain T} (hp : pre ∈ ch.pres) {c : Cell T}
    (h : G.Reads D pre c) : G.Reads D ch c := by
  induction h with
  | own hc => exact .own (Chain.cells_of_mem_pres hp hc)
  | down _ hf hu hfield ih => exact .down ih ((fits_of_mem_pres hp).1 hf) hu hfield

theorem reads_unique (hst : ¬ G.system.sys.ST D) {ch : Chain T} (hl : G.Linked D ch) :
    ∀ {c c' : Cell T}, G.Reads D ch c → G.Reads D ch c' → c.label = c'.label → c = c' := by
  intro c c' hc
  induction hc generalizing c' with
  | own hcell =>
    intro hc' hlab
    obtain ⟨pre, hp, rfl⟩ := Chain.mem_cells hcell
    obtain ⟨pre', hp', rfl⟩ := Chain.mem_cells (reads_round hc' (hlab.symm.trans pre.label_last))
    rw [pre.label_last, pre'.label_last] at hlab
    simp only [Label.round.injEq] at hlab
    rw [hl.eq_of_num hp hp' hlab.2]
  | @down h c u hh hf hu hfield ih =>
    intro hc' hlab
    cases hc' with
    | own hcell =>
      obtain ⟨i, hi⟩ := round_label_of_mem hcell
      exact absurd (hlab.trans hi) (fits_label hf _ _)
    | @down h' _ u' hh' hf' hu' hfield' =>
      rw [← hlab] at hfield'
      have hhl := holder_label hh hh' (by rw [hfield]; simp) (by rw [hfield']; simp)
      obtain rfl := ih hh' hhl
      rw [hfield] at hfield'
      exact eq_of_not_st hst hu hu' hlab (Option.some.inj hfield')

end Game

theorem root_unique : UniqueStmt := fun _ _ _ hst =>
  ⟨fun _ _ => Game.chain_unique hst, fun _ _ _ hl hc hc' hlab => Game.reads_unique hst hl hc hc' hlab⟩

end Aggregate.Iop.Compile
