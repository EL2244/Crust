import Aggregate.Outer.Proof.Cells.Unique

open Classical

namespace Aggregate.Iop.Compile

open Compressed (DB)
open Aggregate.Iop.Oracle (Prog Reg mass)
open Aggregate.Iop.Chains

variable {T : Sorts}

namespace Chain

def prefixes_acc : Chain T → List (Chain T)
  | first c m => [first c m]
  | next ch i k m => next ch i k m :: ch.prefixes_acc

theorem mem_prefixes_self_acc (ch : Chain T) : ch ∈ ch.prefixes_acc := by
  cases ch <;> simp [prefixes_acc]

theorem mem_prefixes_next_acc {ch pre : Chain T} {i : RoundNumber} {k : T.CV} {m : T.Msg} :
    pre ∈ (next ch i k m).prefixes_acc ↔ pre = next ch i k m ∨ pre ∈ ch.prefixes_acc := by
  simp [prefixes_acc]

theorem mem_prefixes_first_acc {c : Cls} {m : T.Msg} {pre : Chain T} :
    pre ∈ (first c m : Chain T).prefixes_acc ↔ pre = first c m := by
  simp [prefixes_acc]

theorem start_mem_prefixes_acc (ch : Chain T) : ch.start ∈ ch.prefixes_acc := by
  induction ch with
  | first c m => simp [prefixes_acc, start]
  | next ch i k m ih => exact mem_prefixes_next_acc.2 (Or.inr ih)

theorem cls_of_mem_prefixes_acc {ch pre : Chain T} (h : pre ∈ ch.prefixes_acc) : pre.cls = ch.cls := by
  induction ch with
  | first c m => rw [mem_prefixes_first_acc.1 h]
  | next ch i k m ih =>
    rcases mem_prefixes_next_acc.1 h with rfl | h
    · rfl
    · exact ih h

theorem start_of_mem_prefixes_acc {ch pre : Chain T} (h : pre ∈ ch.prefixes_acc) :
    pre.start = ch.start := by
  induction ch with
  | first c m => rw [mem_prefixes_first_acc.1 h]
  | next ch i k m ih =>
    rcases mem_prefixes_next_acc.1 h with rfl | h
    · rfl
    · exact ih h

theorem mem_prefixes_trans_acc {a b c : Chain T} (hab : a ∈ b.prefixes_acc) (hbc : b ∈ c.prefixes_acc) :
    a ∈ c.prefixes_acc := by
  induction c with
  | first c m =>
    rw [mem_prefixes_first_acc.1 hbc] at hab
    exact hab
  | next ch i k m ih =>
    rcases mem_prefixes_next_acc.1 hbc with rfl | h
    · exact hab
    · exact mem_prefixes_next_acc.2 (Or.inr (ih h))

theorem cells_eq_acc (ch : Chain T) : ch.cells = ch.prefixes_acc.map last := by
  induction ch with
  | first c m => rfl
  | next ch i k m ih => simp [cells, prefixes_acc, ih]

theorem mem_cells_acc {ch : Chain T} {c : Cell T} : c ∈ ch.cells ↔ ∃ pre ∈ ch.prefixes_acc, pre.last = c := by
  rw [cells_eq_acc]
  simp

theorem cells_of_mem_prefixes_acc {ch pre : Chain T} (h : pre ∈ ch.prefixes_acc) : pre.cells ⊆ ch.cells := by
  intro c hc
  obtain ⟨p, hp, rfl⟩ := mem_cells_acc.1 hc
  exact mem_cells_acc.2 ⟨p, mem_prefixes_trans_acc hp h, rfl⟩

theorem last_round_acc (ch : Chain T) : ∃ k m, ch.last = .round ch.cls ch.num k m := by
  cases ch with
  | first c m => exact ⟨T.zero, m, rfl⟩
  | next ch i k m => exact ⟨k, m, rfl⟩

end Chain

namespace Game

variable {G : Game T} {D D' : DB (Cell T) T.Val}

theorem Linked.of_mem_prefixes_acc {ch pre : Chain T} (hl : G.Linked D ch) (h : pre ∈ ch.prefixes_acc) :
    G.Linked D pre := by
  induction ch with
  | first c m => rw [Chain.mem_prefixes_first_acc.1 h]; trivial
  | next ch i k m ih =>
    rcases Chain.mem_prefixes_next_acc.1 h with rfl | h
    · exact hl
    · exact ih hl.1 h

theorem Linked.num_le_acc {ch pre : Chain T} (hl : G.Linked D ch) (h : pre ∈ ch.prefixes_acc) :
    pre.num.val ≤ ch.num.val := by
  induction ch with
  | first c m => rw [Chain.mem_prefixes_first_acc.1 h]
  | next ch i k m ih =>
    have h2 : i.val = ch.num.val + 1 := hl.2.1
    have e : (Chain.next ch i k m).num = i := rfl
    rcases Chain.mem_prefixes_next_acc.1 h with rfl | h
    · exact le_rfl
    · have := ih hl.1 h
      rw [e]; omega

theorem Linked.eq_of_num_acc {ch pre pre' : Chain T} (hl : G.Linked D ch) (h : pre ∈ ch.prefixes_acc)
    (h' : pre' ∈ ch.prefixes_acc) (hn : pre.num = pre'.num) : pre = pre' := by
  induction ch with
  | first c m => rw [Chain.mem_prefixes_first_acc.1 h, Chain.mem_prefixes_first_acc.1 h']
  | next ch i k m ih =>
    have h2 : i.val = ch.num.val + 1 := hl.2.1
    have e : (Chain.next ch i k m).num = i := rfl
    rcases Chain.mem_prefixes_next_acc.1 h with rfl | h <;> rcases Chain.mem_prefixes_next_acc.1 h' with rfl | h'
    · rfl
    · have := Linked.num_le_acc hl.1 h'
      have hv := congrArg Fin.val hn
      rw [e] at hv; omega
    · have := Linked.num_le_acc hl.1 h
      have hv := congrArg Fin.val hn
      rw [e] at hv; omega
    · exact ih hl.1 h h'

theorem Linked.mono_acc (hw : D.Within D') : ∀ {ch : Chain T}, G.Linked D ch → G.Linked D' ch
  | .first _ _, _ => trivial
  | .next _ _ _ _, ⟨hl, hn, u, hu, hk⟩ => ⟨Linked.mono_acc hw hl, hn, u, hw _ _ hu, hk⟩

theorem fits_iff_of_mem_prefixes_acc {ch pre : Chain T} (h : pre ∈ ch.prefixes_acc) (c : Cell T) :
    G.Fits pre c ↔ G.Fits ch c := by
  cases c with
  | leaf t x row =>
    simp only [Fits]
    rw [Chain.cls_of_mem_prefixes_acc h, Chain.start_of_mem_prefixes_acc h]
  | node p a b => exact Iff.rfl
  | keys l => exact Iff.rfl
  | round _ _ _ _ => exact Iff.rfl

theorem Reads.of_mem_prefixes_acc {ch pre : Chain T} (h : pre ∈ ch.prefixes_acc) {c : Cell T}
    (hr : G.Reads D pre c) : G.Reads D ch c := by
  induction hr with
  | own hc => exact Reads.own (Chain.cells_of_mem_prefixes_acc h hc)
  | down _ hf hu hfield ih => exact Reads.down ih ((fits_iff_of_mem_prefixes_acc h _).1 hf) hu hfield

end Game

def hgt (c : Cell T) : ℕ :=
  match c.label with
  | .pos p => p.height.val
  | _ => 0

theorem hgt_lt_acc (c : Cell T) : hgt c < 256 := by
  unfold hgt
  split
  · exact Fin.isLt _
  · omega

namespace Game

variable {G : Game T} {D D' : DB (Cell T) T.Val}

theorem field_node_acc {p : Pos} {a b : T.Dig} {l : Label} {k : T.Dig ⊕ T.CV}
    (h : G.field (.node p a b) l = some k) :
    ∃ p', l = .pos p' ∧ p'.tree = p.tree ∧ p.height.val = p'.height.val + 1 := by
  cases l with
  | pos p' =>
    simp only [field] at h
    by_cases hc : p.tree = p'.tree ∧ p.height.val = p'.height.val + 1 ∧
        p.index.val = p'.index.val / 2
    · exact ⟨p', rfl, hc.1.symm, hc.2.1⟩
    · rw [if_neg hc] at h
      cases h
  | round _ _ => simp [field] at h
  | keys => simp [field] at h

theorem field_round_pos_acc {c : Cls} {i : RoundNumber} {k : T.CV} {m : T.Msg} {p : Pos}
    {x : T.Dig ⊕ T.CV} (h : G.field (.round c i k m) (.pos p) = some x) :
    (G.V c).commits p.tree = some i := by
  simp only [field] at h
  split_ifs at h with hc
  exact hc.1

theorem field_round_keys_acc {c : Cls} {i : RoundNumber} {k : T.CV} {m : T.Msg} {x : T.Dig ⊕ T.CV}
    (h : G.field (.round c i k m) .keys = some x) : i = 0 := by
  simp only [field] at h
  split_ifs at h with hc
  exact hc

theorem field_leaf_acc {t : Tree} {x : Index} {row : T.Row} {l : Label} :
    G.field (.leaf t x row) l = none := by
  cases l <;> rfl

theorem field_keys_acc {ks : T.Keys} {l : Label} : G.field (.keys ks) l = none := by
  cases l <;> rfl

theorem reads_of_chain_field_acc {ch : Chain T} {c c' : Cell T} {u : T.Val}
    (hc' : c' ∈ ch.cells) (hf : G.Fits ch c) (hu : D c = some u)
    (hfield : G.field c' c.label = some (G.key c u)) :
    ∃ pre ∈ ch.prefixes_acc, pre.last = c' ∧ G.Reads D pre c := by
  obtain ⟨pre, hpre, rfl⟩ := Chain.mem_cells_acc.1 hc'
  refine ⟨pre, hpre, rfl, Reads.down (Reads.own ?_) ((fits_iff_of_mem_prefixes_acc hpre c).2 hf) hu hfield⟩
  exact Chain.mem_cells_acc.2 ⟨pre, Chain.mem_prefixes_self_acc pre, rfl⟩

theorem Tied.hashed_reads_acc {r : Run T} (ht : G.Tied D r) :
    ∀ n c, 256 - hgt c ≤ n → r.Hashes c → ∃ pre ∈ r.chain.prefixes_acc, G.Reads D pre c ∧
      ∀ p, c.label = .pos p → (G.V r.chain.cls).commits p.tree = some pre.num := by
  intro n
  induction n with
  | zero => intro c hc; have := hgt_lt_acc c; omega
  | succ n ih =>
    intro c hc hh
    obtain ⟨hf, u, c', hu, hc', hfield⟩ := (ht.2.2 c hh)
    rcases hc' with hh' | hc'
    · cases c' with
      | leaf t x row => rw [field_leaf_acc] at hfield; cases hfield
      | keys ks => rw [field_keys_acc] at hfield; cases hfield
      | round _ _ _ _ => exact absurd hh' (by simp [Run.Hashes])
      | node p' a b =>
        obtain ⟨p, hl, htree, hheight⟩ := field_node_acc hfield
        have hg : hgt (.node p' a b : Cell T) = hgt c + 1 := by
          have h1 : hgt c = p.height.val := by unfold hgt; rw [hl]
          rw [h1]
          exact hheight
        obtain ⟨pre, hpre, hr, hcm⟩ := ih _ (by have := hgt_lt_acc (.node p' a b : Cell T); omega) hh'
        refine ⟨pre, hpre, Reads.down hr ((fits_iff_of_mem_prefixes_acc hpre c).2 hf) hu hfield, ?_⟩
        intro q hq
        rw [hl] at hq
        cases hq
        rw [htree]
        exact hcm p' rfl
    · obtain ⟨pre, hpre, hlast, hr⟩ := reads_of_chain_field_acc hc' hf hu hfield
      refine ⟨pre, hpre, hr, fun p hp => ?_⟩
      obtain ⟨k, m, hkm⟩ := Chain.last_round_acc pre
      rw [hp, ← hlast, hkm] at hfield
      rw [← Chain.cls_of_mem_prefixes_acc hpre]
      exact field_round_pos_acc hfield

theorem Tied.hashed_reads_at_acc {r : Run T} (ht : G.Tied D r) {c : Cell T} (hh : r.Hashes c) :
    ∃ pre ∈ r.chain.prefixes_acc, G.Reads D pre c ∧
      ∀ p, c.label = .pos p → (G.V r.chain.cls).commits p.tree = some pre.num :=
  ht.hashed_reads_acc 256 c (by omega) hh

theorem Chain.start_num_acc (ch : Chain T) : ch.start.num = 0 := by
  induction ch with
  | first c m => rfl
  | next ch i k m ih => exact ih

theorem Tied.reads_keys_acc {r : Run T} (ht : G.Tied D r) :
    G.Reads D r.chain.start (.keys r.list) := by
  obtain ⟨hf, u, c', hu, hc', hfield⟩ := ht.2.2 (.keys r.list) rfl
  rcases hc' with hh' | hc'
  · cases c' with
    | leaf t x row => rw [field_leaf_acc] at hfield; cases hfield
    | keys ks => rw [field_keys_acc] at hfield; cases hfield
    | node p a b => cases hfield
    | round _ _ _ _ => exact absurd hh' (by simp [Run.Hashes])
  · obtain ⟨pre, hpre, hlast, hr⟩ := reads_of_chain_field_acc hc' hf hu hfield
    obtain ⟨k, m, hkm⟩ := Chain.last_round_acc pre
    have h0 : pre.num = 0 := by
      rw [← hlast, hkm] at hfield
      exact field_round_keys_acc hfield
    have hs : pre = r.chain.start := ht.1.eq_of_num_acc hpre (Chain.start_mem_prefixes_acc _)
      (h0.trans (Chain.start_num_acc _).symm)
    exact hs ▸ hr

end Game

namespace Game

variable {G : Game T} {D D' : DB (Cell T) T.Val}

theorem past_next_acc {ch : Chain T} {i : RoundNumber} {k : T.CV} {m : T.Msg} {u : T.Val}
    (hu : D ch.last = some u) :
    G.past D (.next ch i k m) = G.past D ch ++ [(G.flat D ch, G.stream u)] := by
  simp [past, hu]

theorem Linked.length_past_acc {ch : Chain T} (hl : G.Linked D ch) :
    (G.past D ch).length = ch.num.val := by
  induction ch with
  | first c m => rfl
  | next ch i k m ih =>
    obtain ⟨hl', hn, u, hu, -⟩ := hl
    rw [past_next_acc hu, List.length_append, ih hl']
    exact hn.symm

theorem Linked.getElem_past_acc {ch pre : Chain T} (hl : G.Linked D ch) (h : pre ∈ ch.prefixes_acc)
    (y : T.Y) : ∃ y', (G.past D ch ++ [(G.flat D ch, y)])[pre.num.val]? = some (G.flat D pre, y') := by
  induction ch generalizing y with
  | first c m =>
    rw [Chain.mem_prefixes_first_acc.1 h]
    exact ⟨y, rfl⟩
  | next ch i k m ih =>
    rcases Chain.mem_prefixes_next_acc.1 h with rfl | h
    · exact ⟨y, by rw [← hl.length_past_acc]; simp⟩
    · obtain ⟨hl', hn, u, hu, -⟩ := hl
      obtain ⟨y', hy'⟩ := ih hl' h (G.stream u)
      refine ⟨y', ?_⟩
      rw [past_next_acc hu, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy').1]
      exact hy'

theorem Linked.clear_past_acc (hw : D.Within D') {ch : Chain T} (hl : G.Linked D ch) :
    ((G.past D' ch).map fun a => (a.1.msg, a.2)) = (G.past D ch).map fun a => (a.1.msg, a.2) := by
  induction ch with
  | first c m => rfl
  | next ch i k m ih =>
    obtain ⟨hl', -, u, hu, -⟩ := hl
    rw [past_next_acc hu, past_next_acc (hw _ _ hu), List.map_append, List.map_append, ih hl']
    rfl

theorem Accepted.mono_acc (hw : D.Within D') {r : Run T} (h : G.Accepted D r) : G.Accepted D' r := by
  obtain ⟨⟨hl, hn, hc⟩, u, hu, ha⟩ := h
  refine ⟨⟨hl.mono_acc hw, hn, fun c hh => ?_⟩, u, hw _ _ hu, by rwa [hl.clear_past_acc hw]⟩
  obtain ⟨hf, v, c', hv, hc', hfield⟩ := hc c hh
  exact ⟨hf, v, c', hw _ _ hv, hc', hfield⟩

theorem flat_words_eq_acc (hU : UniqueStmt) (hst : ¬ G.system.sys.ST D) {ch : Chain T}
    (hl : G.Linked D ch) {t : Tree} {x : Index} {row : T.Row}
    (hc : (G.V ch.cls).commits t = some ch.num) (hr : G.Reads D ch (.leaf t x row)) :
    (G.flat D ch).words t x = row := by
  have h : (G.V ch.cls).commits t = some ch.num ∧ ∃ row, G.Reads D ch (.leaf t x row) :=
    ⟨hc, row, hr⟩
  have he := (hU T G D hst).2 ch _ _ hl h.2.choose_spec hr rfl
  simp only [flat, dif_pos h]
  exact (Cell.leaf.inj he).2.2

theorem Tied.ready_acc {r : Run T} (ht : G.Tied D r) {pre : Chain T} (hpre : pre ∈ r.chain.prefixes_acc) :
    G.Ready D pre r.list := by
  refine ⟨ht.1.of_mem_prefixes_acc hpre, ?_, ?_⟩
  · have h1 := ht.1.num_le_acc hpre
    have h2 := ht.2.1
    rw [Chain.cls_of_mem_prefixes_acc hpre]
    omega
  · have hk := ht.reads_keys_acc
    rw [← Chain.start_of_mem_prefixes_acc hpre] at hk
    exact hk.of_mem_prefixes_acc (Chain.start_mem_prefixes_acc pre)

variable [Fintype T.Val] [Fintype T.Y] {N : NumsFR}

theorem doomed_past_acc (hR : Rules G N) (l : T.Keys) (ch : Chain T)
    (hnb : ∀ ch', ch'.start = ch.start → ¬ G.bad D ch')
    (hext : ¬ G.Finds D ch l) (hr : ∀ pre ∈ ch.prefixes_acc, G.Ready D pre l) :
    (G.V ch.cls).doomed l (G.past D ch) := by
  induction ch with
  | first c m => exact (hR.rb c).init l
  | next ch i k m ih =>
    have hd := ih hnb hext fun pre h => hr pre (Chain.mem_prefixes_next_acc.2 (Or.inr h))
    obtain ⟨-, -, u, hu, -⟩ := (hr _ (Chain.mem_prefixes_self_acc _)).1
    rw [past_next_acc hu]
    by_contra hn
    exact hnb ch rfl ⟨l, hr ch (Chain.mem_prefixes_next_acc.2 (Or.inr ch.mem_prefixes_self_acc)), hd, hext,
      u, hu, hn⟩

theorem finds_of_start (hU : UniqueStmt) (hR : Rules G N) (hst : ¬ G.system.sys.ST D) {r : Run T}
    (hnb : ∀ ch, ch.start = r.chain.start → ¬ G.bad D ch) (ha : G.Accepted D r) : G.Finds D r.chain r.list := by
  obtain ⟨ht, u, hu, hc⟩ := ha
  by_contra hext
  have hd := doomed_past_acc hR r.list r.chain hnb hext fun pre h => ht.ready_acc h
  have hend : (G.V r.chain.cls).doomed r.list
      (G.past D r.chain ++ [(G.flat D r.chain, G.stream u)]) := by
    by_contra hn
    exact hnb r.chain rfl ⟨r.list, ht.ready_acc r.chain.mem_prefixes_self_acc, hd, hext, u, hu, hn⟩
  refine (hR.rb r.chain.cls).final r.list _ r.rest ?_ hend
    (hR.exact r.chain.cls r.list _ r.rest r.rows ?_ fun t x row hrow => ?_)
  · rw [List.length_append, ht.1.length_past_acc]
    exact ht.2.1
  · rw [List.map_append]
    exact hc
  · obtain ⟨pre, hpre, hr, hcm⟩ := ht.hashed_reads_at_acc (c := .leaf t x row) hrow
    have hct : (G.V r.chain.cls).commits t = some pre.num := hcm ⟨t, 0, x⟩ rfl
    obtain ⟨y', hy'⟩ := ht.1.getElem_past_acc hpre (G.stream u)
    refine ⟨pre.num, _, hct, hy', flat_words_eq_acc hU hst (ht.1.of_mem_prefixes_acc hpre) ?_ hr⟩
    rw [Chain.cls_of_mem_prefixes_acc hpre]
    exact hct

theorem finds_of_accepted_acc (hU : UniqueStmt) (hR : Rules G N) (hpp : ¬ G.system.sys.PP D)
    {r : Run T} (ha : G.Accepted D r) : G.Finds D r.chain r.list :=
  finds_of_start hU hR (fun h => hpp (.inl h)) (fun ch _ h => hpp (.inr ⟨fun h => hpp (.inl h), ch, h⟩)) ha

end Game

theorem lemmaF_of_unique (hU : UniqueStmt) : LemmaFStmt := by
  intro T _ _ G N D r hR hpp ha
  have hone := (hU T G D fun h => hpp (Or.inl h)).2 r.chain
  have hk : G.Reads D r.chain (.keys r.list) := (ha.1.ready_acc r.chain.mem_prefixes_self_acc).2.2
  refine ⟨Game.finds_of_accepted_acc hU hR hpp ha, fun l => ⟨fun h => ?_, fun h => h ▸ hk⟩,
    fun t x row hrow row' => ?_⟩
  · exact Cell.keys.inj (hone _ _ ha.1.1 h hk rfl)
  · obtain ⟨pre, hpre, hr, -⟩ := ha.1.hashed_reads_at_acc (c := .leaf t x row) hrow
    have hr' := hr.of_mem_prefixes_acc hpre
    exact ⟨fun h => (Cell.leaf.inj (hone _ _ ha.1.1 h hr' rfl)).2.2, fun h => h ▸ hr'⟩

theorem accept_of_lemmaF (hF : LemmaFStmt) : AcceptStmt := by
  intro T _ _ G N D D' hR hw
  refine ⟨fun ⟨r, ha, hn⟩ => ?_, fun ⟨r, ha, hn⟩ => ?_⟩
  · by_contra hpp
    exact hn (hF T G N D' r hR hpp (ha.mono_acc hw)).1
  · by_contra hpp
    obtain ⟨w, h⟩ := (G.V r.chain.cls).witnessed _ _ (hF T G N D' r hR hpp (ha.mono_acc hw)).1
    exact hn w h

theorem root_lemmaF : LemmaFStmt := lemmaF_of_unique root_unique

theorem root_accept : AcceptStmt := accept_of_lemmaF root_lemmaF

end Aggregate.Iop.Compile
