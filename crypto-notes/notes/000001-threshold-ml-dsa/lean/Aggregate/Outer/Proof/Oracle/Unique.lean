import Aggregate.Outer.Statement.Oracle
open Compressed

namespace Aggregate.Iop.Oracle

variable {T : Sorts}

namespace Chain

theorem mem_prefixes_self (ch : Chain T) : ch ∈ ch.prefixes := by
  cases ch <;> simp [prefixes]

theorem mem_prefixes_first {st : Start T} {pre : Chain T} :
    pre ∈ (first st).prefixes ↔ pre = first st := by
  simp [prefixes]

theorem mem_prefixes_next {ch pre : Chain T} {k : T.CV} {m : T.Msg} :
    pre ∈ (next ch k m).prefixes ↔ pre = next ch k m ∨ pre ∈ ch.prefixes := by
  simp [prefixes]

theorem start_of_mem_prefixes {ch pre : Chain T} (h : pre ∈ ch.prefixes) :
    pre.start = ch.start := by
  induction ch with
  | first st => rw [mem_prefixes_first.1 h]
  | next ch k m ih =>
    rcases mem_prefixes_next.1 h with rfl | h
    · rfl
    · exact ih h

theorem round_le_of_mem_prefixes {ch pre : Chain T} (h : pre ∈ ch.prefixes) :
    pre.round ≤ ch.round := by
  induction ch with
  | first st => rw [mem_prefixes_first.1 h]
  | next ch k m ih =>
    rcases mem_prefixes_next.1 h with rfl | h
    · exact le_rfl
    · exact (ih h).trans (Nat.le_succ _)

theorem eq_of_round_eq {ch pre pre' : Chain T} (h : pre ∈ ch.prefixes) (h' : pre' ∈ ch.prefixes)
    (hr : pre.round = pre'.round) : pre = pre' := by
  induction ch with
  | first st => rw [mem_prefixes_first.1 h, mem_prefixes_first.1 h']
  | next ch k m ih =>
    rcases mem_prefixes_next.1 h with rfl | h <;> rcases mem_prefixes_next.1 h' with rfl | h'
    · rfl
    · have := round_le_of_mem_prefixes h'
      simp only [round] at hr
      omega
    · have := round_le_of_mem_prefixes h
      simp only [round] at hr
      omega
    · exact ih h h'

theorem mem_prefixes_trans {a b c : Chain T} (hab : a ∈ b.prefixes) (hbc : b ∈ c.prefixes) :
    a ∈ c.prefixes := by
  induction c with
  | first st => rwa [← mem_prefixes_first.1 hbc]
  | next ch k m ih =>
    rcases mem_prefixes_next.1 hbc with rfl | h
    · exact hab
    · exact mem_prefixes_next.2 (Or.inr (ih h))

theorem first_mem_prefixes (ch : Chain T) : first ch.start ∈ ch.prefixes := by
  induction ch with
  | first st => exact mem_prefixes_first.2 rfl
  | next ch k m ih => exact mem_prefixes_next.2 (Or.inr ih)

theorem exists_next {ch pre : Chain T} (h : pre ∈ ch.prefixes) (hne : pre ≠ ch) :
    ∃ k m, next pre k m ∈ ch.prefixes := by
  induction ch with
  | first st => exact absurd (mem_prefixes_first.1 h) hne
  | next ch k m ih =>
    rcases mem_prefixes_next.1 h with rfl | h
    · exact absurd rfl hne
    · by_cases hc : pre = ch
      · subst hc
        exact ⟨k, m, mem_prefixes_self _⟩
      · obtain ⟨k', m', h'⟩ := ih h hc
        exact ⟨k', m', mem_prefixes_next.2 (Or.inr h')⟩

theorem last_ne_hash (ch : Chain T) (s : T.Salt) (l : T.Lab) (w : T.Ws) :
    ch.last ≠ Cell.hash s l w := by
  cases ch <;> simp [last]

end Chain

namespace Game

variable {G : Game T} {D D' : DB (Cell T) T.Val}

theorem Linked.of_mem_prefixes {ch pre : Chain T} (hl : G.Linked D ch) (h : pre ∈ ch.prefixes) :
    G.Linked D pre := by
  induction ch with
  | first st => rw [Chain.mem_prefixes_first.1 h]; exact hl
  | next ch k m ih =>
    rcases Chain.mem_prefixes_next.1 h with rfl | h
    · exact hl
    · exact ih hl.1 h

theorem Linked.last_ne_none {ch pre : Chain T} (hl : G.Linked D ch) (h : pre ∈ ch.prefixes)
    (hne : pre ≠ ch) : D pre.last ≠ none := by
  obtain ⟨k, m, hn⟩ := Chain.exists_next h hne
  obtain ⟨-, u, hu, -⟩ := hl.of_mem_prefixes hn
  simp [hu]

theorem points_cap {ch : Chain T} {i e : ℕ} {dg : T.Dig} :
    G.Points D ch (.cap i e) dg ↔
      ∃ pre ∈ ch.prefixes, pre.round = i ∧ (G.caps pre)[e]? = some dg := by
  constructor
  · intro h
    generalize hp : Pos.cap i e = p at h
    cases h with
    | cap hpre hc =>
      obtain ⟨rfl, rfl⟩ := Pos.cap.inj hp
      exact ⟨_, hpre, rfl, hc⟩
    | kid _ _ _ => cases hp
  · rintro ⟨pre, hpre, rfl, hc⟩
    exact .cap hpre hc

theorem points_kid {ch : Chain T} {p : Pos} {k : ℕ} {dg' : T.Dig} :
    G.Points D ch (.kid p k) dg' ↔ ∃ dg ws, G.Points D ch p dg ∧
      G.Resolves D ch.start p dg ws ∧ (G.kids ws)[k]? = some dg' := by
  constructor
  · intro h
    cases h with
    | kid hp hr hk => exact ⟨_, _, hp, hr, hk⟩
  · rintro ⟨dg, ws, hp, hr, hk⟩
    exact .kid hp hr hk

theorem Linked.mono (hw : D.Within D') : ∀ {ch : Chain T}, G.Linked D ch → G.Linked D' ch
  | .first _, _ => trivial
  | .next _ _ _, ⟨hl, u, hu, hk⟩ => ⟨hl.mono hw, u, hw _ _ hu, hk⟩

theorem Resolves.mono (hw : D.Within D') {st : Start T} {p : Pos} {dg : T.Dig} {ws : T.Ws}
    (h : G.Resolves D st p dg ws) : G.Resolves D' st p dg ws := by
  obtain ⟨lab, u, hs, hu, hd⟩ := h
  exact ⟨lab, u, hs, hw _ _ hu, hd⟩

theorem Points.mono (hw : D.Within D') {ch : Chain T} {p : Pos} {dg : T.Dig}
    (h : G.Points D ch p dg) : G.Points D' ch p dg := by
  induction h with
  | cap hpre hc => exact .cap hpre hc
  | kid _ hr hk ih => exact .kid ih (hr.mono hw) hk

theorem words_mono (hw : D.Within D') (ch : Chain T) (p : Pos) :
    G.words D ch p ⊆ G.words D' ch p := by
  rintro ws ⟨dg, hp, hr⟩
  exact ⟨dg, hp.mono hw, hr.mono hw⟩

theorem msgLists_mono (hw : D.Within D') (st : Start T) (i : ℕ) :
    G.msgLists D st i ⊆ G.msgLists D' st i := by
  rintro ρ ⟨hf, u, hu, hd⟩
  exact ⟨hf, u, hw _ _ hu, hd⟩

theorem Points.of_mem_prefixes {ch pre : Chain T} (hpre : pre ∈ ch.prefixes) {p : Pos}
    {dg : T.Dig} (h : G.Points D pre p dg) : G.Points D ch p dg := by
  induction h with
  | cap h' hc => exact .cap (Chain.mem_prefixes_trans h' hpre) hc
  | kid _ hr hk ih => exact .kid ih (Chain.start_of_mem_prefixes hpre ▸ hr) hk

theorem words_of_mem_prefixes {ch pre : Chain T} (hpre : pre ∈ ch.prefixes) (p : Pos) :
    G.words D pre p ⊆ G.words D ch p := by
  rintro ws ⟨dg, hp, hr⟩
  exact ⟨dg, hp.of_mem_prefixes hpre, Chain.start_of_mem_prefixes hpre ▸ hr⟩

end Game

theorem System.ST.mono {C V : Type} {S : System C V} {D D' : DB C V} (hw : D.Within D')
    (h : S.ST D) : S.ST D' := by
  obtain ⟨c, c', u, u', hne, hu, hu', hl, hk⟩ := h
  exact ⟨c, c', u, u', hne, hw _ _ hu, hw _ _ hu', hl, hk⟩

namespace Game

variable {G : Game T} {D : DB (Cell T) T.Val}

theorem hash_eq (hst : ¬ G.system.ST D) {s s' : T.Salt} {l : T.Lab} {w w' : T.Ws} {u u' : T.Val}
    (hu : D (.hash s l w) = some u) (hu' : D (.hash s' l w') = some u') (hd : G.dig u = G.dig u') :
    (Cell.hash s l w : Cell T) = .hash s' l w' := by
  by_contra hne
  exact hst ⟨_, _, u, u', hne, hu, hu', rfl, congrArg Sum.inl hd⟩

theorem last_eq (hst : ¬ G.system.ST D) {ch ch' : Chain T} {u u' : T.Val}
    (hu : D ch.last = some u) (hu' : D ch'.last = some u') (hk : G.cv u = G.cv u') :
    ch.last = ch'.last := by
  by_contra hne
  refine hst ⟨_, _, u, u', hne, hu, hu', ?_, ?_⟩
  · cases ch <;> cases ch' <;> rfl
  · cases ch <;> cases ch' <;> exact congrArg Sum.inr hk

theorem chain_unique (hst : ¬ G.system.ST D) : ∀ {ch ch' : Chain T},
    G.Linked D ch → G.Linked D ch' → ch.last = ch'.last → ch = ch'
  | .first _, .first _, _, _, h => by rw [Cell.start.inj h]
  | .first _, .next _ _ _, _, _, h => by cases h
  | .next _ _ _, .first _, _, _, h => by cases h
  | .next _ _ _, .next _ _ _, ⟨hl, _, hu, hk⟩, ⟨hl', _, hu', hk'⟩, h => by
    obtain ⟨rfl, rfl⟩ := Cell.step.inj h
    rw [chain_unique hst hl hl' (last_eq hst hu hu' (hk.trans hk'.symm))]

theorem prefix_unique (hst : ¬ G.system.ST D) {ch pre pre' : Chain T} (hl : G.Linked D ch)
    (h : pre ∈ ch.prefixes) (h' : pre' ∈ ch.prefixes) (he : pre.last = pre'.last) : pre = pre' :=
  chain_unique hst (hl.of_mem_prefixes h) (hl.of_mem_prefixes h') he

theorem cells_nodup (hst : ¬ G.system.ST D) {ch : Chain T} (hl : G.Linked D ch) :
    (ch.prefixes.map Chain.last).Nodup := by
  induction ch with
  | first st => simp [Chain.prefixes]
  | next ch k m ih =>
    rw [Chain.prefixes, List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hl.1⟩
    obtain ⟨pre, hpre, he⟩ := List.mem_map.1 hmem
    have hr := Chain.round_le_of_mem_prefixes hpre
    rw [chain_unique hst (hl.1.of_mem_prefixes hpre) hl he] at hr
    simp [Chain.round] at hr

theorem resolves_unique (hst : ¬ G.system.ST D) {st : Start T} {p : Pos} {dg : T.Dig}
    {ws ws' : T.Ws} (h : G.Resolves D st p dg ws) (h' : G.Resolves D st p dg ws') : ws = ws' := by
  obtain ⟨lab, u, hs, hu, hd⟩ := h
  obtain ⟨lab', u', hs', hu', hd'⟩ := h'
  obtain rfl : lab = lab' := (Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))).1
  exact (Cell.hash.inj (hash_eq hst hu hu' (hd.trans hd'.symm))).2.2

theorem points_unique (hst : ¬ G.system.ST D) {ch : Chain T} : ∀ {p : Pos} {dg dg' : T.Dig},
    G.Points D ch p dg → G.Points D ch p dg' → dg = dg'
  | .cap _ _, _, _, h, h' => by
    obtain ⟨pre, hpre, hr, hc⟩ := points_cap.1 h
    obtain ⟨pre', hpre', hr', hc'⟩ := points_cap.1 h'
    obtain rfl := Chain.eq_of_round_eq hpre hpre' (hr.trans hr'.symm)
    exact Option.some.inj (hc.symm.trans hc')
  | .kid _ _, _, _, h, h' => by
    obtain ⟨d, ws, hp, hr, hk⟩ := points_kid.1 h
    obtain ⟨d', ws', hp', hr', hk'⟩ := points_kid.1 h'
    obtain rfl := points_unique hst hp hp'
    obtain rfl := resolves_unique hst hr hr'
    exact Option.some.inj (hk.symm.trans hk')

theorem words_unique (hst : ¬ G.system.ST D) (ch : Chain T) (p : Pos) :
    (G.words D ch p).Subsingleton := by
  rintro ws ⟨dg, hp, hr⟩ ws' ⟨dg', hp', hr'⟩
  obtain rfl := points_unique hst hp hp'
  exact resolves_unique hst hr hr'

theorem msgList_cell_unique (hst : ¬ G.system.ST D) {st : Start T} {i : ℕ} {ρ ρ' : List T.Txt}
    (h : ρ ∈ G.msgLists D st i) (h' : ρ' ∈ G.msgLists D st i) : G.code ρ = G.code ρ' := by
  obtain ⟨-, u, hu, hd⟩ := h
  obtain ⟨-, u', hu', hd'⟩ := h'
  exact (Cell.hash.inj (hash_eq hst hu hu' (Option.some.inj (hd.symm.trans hd')))).2.2

theorem msgLists_unique [Fintype T.Val] {N : Nums} (hR : Rules G N) (hst : ¬ G.system.ST D)
    (st : Start T) (i : ℕ) : (G.msgLists D st i).Subsingleton :=
  fun ρ h ρ' h' => hR.code st ρ ρ' h.1 h'.1 (msgList_cell_unique hst h h')

end Game

theorem define_unique : UniqueStmt := fun _ _ _ _ _ hR hst =>
  ⟨fun _ _ => Game.chain_unique hst, fun _ => Game.cells_nodup hst,
    fun _ _ _ _ h _ h' => Game.resolves_unique hst h h', Game.words_unique hst,
    Game.msgLists_unique hR hst⟩

end Aggregate.Iop.Oracle
