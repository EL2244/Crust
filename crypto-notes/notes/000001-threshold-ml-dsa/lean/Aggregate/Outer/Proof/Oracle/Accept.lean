import Aggregate.Outer.Proof.Oracle.Unique
open Compressed

namespace Aggregate.Iop.Oracle

variable {T : Sorts}

theorem Chain.self_mem_prefixes_acc (ch : Chain T) : ch ∈ ch.prefixes := by
  cases ch <;> simp [Chain.prefixes]

theorem Chain.first_mem_prefixes_acc (ch : Chain T) : Chain.first ch.start ∈ ch.prefixes := by
  induction ch with
  | first st => simp [Chain.prefixes, Chain.start]
  | next c k m ih => exact List.mem_cons_of_mem _ ih

theorem Chain.start_of_mem_prefixes_acc {ch pre : Chain T} (h : pre ∈ ch.prefixes) :
    pre.start = ch.start := by
  induction ch with
  | first st => rw [List.mem_singleton.mp h]
  | next c k m ih =>
    rcases List.mem_cons.mp h with h | h
    · rw [h]
    · exact ih h

theorem Chain.eq_first_of_round_zero_acc {ch pre : Chain T} (h : pre ∈ ch.prefixes)
    (h0 : pre.round = 0) : pre = .first ch.start := by
  induction ch with
  | first st => exact List.mem_singleton.mp h
  | next c k m ih =>
    rcases List.mem_cons.mp h with h | h
    · rw [h] at h0
      simp [Chain.round] at h0
    · exact ih h

theorem _root_.Compressed.DB.within_refl_acc {C V : Type} (D : DB C V) : D.Within D := fun _ _ h => h

theorem System.ST.mono_acc {C V : Type} {S : System C V} {D D' : DB C V} (h : S.ST D)
    (hW : D.Within D') : S.ST D' := by
  obtain ⟨c, c', u, u', hne, hc, hc', hl, hk⟩ := h
  exact ⟨c, c', u, u', hne, hW _ _ hc, hW _ _ hc', hl, hk⟩

namespace Game

variable {G : Game T} {D D' : DB (Cell T) T.Val}

theorem linked_of_mem_prefixes_acc {ch pre : Chain T} (hl : G.Linked D ch) (h : pre ∈ ch.prefixes) :
    G.Linked D pre := by
  induction ch with
  | first st => rw [List.mem_singleton.mp h]; exact hl
  | next c k m ih =>
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact hl
    · exact ih hl.1 h

theorem points_first_acc {ch : Chain T} {p : Pos} {dg : T.Dig} (h : G.Points D ch p dg) :
    p.round = 0 → G.Points D (.first ch.start) p dg := by
  induction h with
  | cap hpre hcap =>
    intro h0
    refine Points.cap ?_ hcap
    rw [Chain.eq_first_of_round_zero_acc hpre h0]
    exact Chain.self_mem_prefixes_acc _
  | kid _ hres hk ih => exact fun h0 => Points.kid (ih h0) hres hk

theorem opened_mem_words_acc {r : Run T} (ht : G.Tied D r) (p : Pos) :
    ∀ ws, r.opened p = some ws → ws ∈ G.words D r.chain p := by
  induction p with
  | cap i e =>
    intro ws hws
    obtain ⟨dg, hres, pre, hpre, hround, hcap⟩ := ht.2.2.2.2 _ _ hws
    subst hround
    exact ⟨dg, Points.cap hpre hcap, hres⟩
  | kid p k ih =>
    intro ws hws
    obtain ⟨dg, hres, ws', hws', hkid⟩ := ht.2.2.2.2 _ _ hws
    obtain ⟨dg', hpts, hres'⟩ := ih ws' hws'
    exact ⟨dg, Points.kid hpts hres' hkid, hres⟩

theorem Resolves.mono_acc {st : Start T} {p : Pos} {dg : T.Dig} {ws : T.Ws}
    (h : G.Resolves D st p dg ws) (hW : D.Within D') : G.Resolves D' st p dg ws := by
  obtain ⟨lab, u, hs, hu, hd⟩ := h
  exact ⟨lab, u, hs, hW _ _ hu, hd⟩

theorem msgLists_mono_acc (hW : D.Within D') (st : Start T) (i : ℕ) :
    G.msgLists D st i ⊆ G.msgLists D' st i := by
  rintro ρ ⟨hf, u, hu, hd⟩
  exact ⟨hf, u, hW _ _ hu, hd⟩

theorem Linked.mono_acc {ch : Chain T} (h : G.Linked D ch) (hW : D.Within D') : G.Linked D' ch := by
  induction ch with
  | first st => trivial
  | next c k m ih =>
    obtain ⟨hc, u, hu, hk⟩ := h
    exact ⟨ih hc, u, hW _ _ hu, hk⟩

theorem Linked.vals_eq_acc {ch : Chain T} (h : G.Linked D ch) (hW : D.Within D') :
    ch.vals D' = ch.vals D := by
  induction ch with
  | first st => rfl
  | next c k m ih =>
    obtain ⟨hc, u, hu, _⟩ := h
    simp only [Chain.vals, ih hc, hu, hW _ _ hu]

theorem Accepted.mono_acc {r : Run T} (h : G.Accepted D r) (hW : D.Within D') : G.Accepted D' r := by
  obtain ⟨⟨hl, hr, hn, hc, ho⟩, u, hu, ha⟩ := h
  refine ⟨⟨hl.mono_acc hW, hr, ⟨hn.1, fun i ρ h => msgLists_mono_acc hW _ _ (hn.2 i ρ h)⟩, hc, ?_⟩,
    u, hW _ _ hu, by rwa [hl.vals_eq_acc hW]⟩
  intro p ws hws
  obtain ⟨dg, hres, hm⟩ := ho p ws hws
  exact ⟨dg, hres.mono_acc hW, hm⟩

variable [Fintype T.Val] {N : Nums}

theorem comIs_of_tied_acc (hR : Rules G N) {r : Run T} (ht : G.Tied D r) :
    G.ComIs D r.chain.start r.com := by
  intro hleaf
  obtain ⟨hder, hop⟩ := ht.2.2.2.1 hleaf
  refine ⟨hder, fun p hp => ?_⟩
  obtain ⟨dg, hpts, hres⟩ := opened_mem_words_acc ht p _ (hop p hp)
  exact ⟨dg, points_first_acc hpts (hR.comFirst _ _ hp), hres⟩

theorem ready_of_tied_acc (hR : Rules G N) {r : Run T} (ht : G.Tied D r) {pre : Chain T}
    (hpre : pre ∈ r.chain.prefixes) : G.Ready D pre := by
  have hs := Chain.start_of_mem_prefixes_acc hpre
  refine ⟨linked_of_mem_prefixes_acc ht.1 hpre, (hR.rounds _ ht.2.1).2 _ hpre, ?_, r.com, ?_⟩
  · intro i hi
    rw [hs] at hi ⊢
    have hi' : i < r.named.length := ht.2.2.1.1 ▸ hi
    exact ⟨r.named[i], ht.2.2.1.2 i _ (List.getElem?_eq_getElem hi')⟩
  · rw [hs]
    exact comIs_of_tied_acc hR ht

theorem before_along_acc (hR : Rules G N) (hst : ¬ G.system.ST D) (hnb : ∀ ch, ¬ G.bad D ch)
    (ch : Chain T) (hext : ¬ G.ext (G.view D (.first ch.start)))
    (hr : ∀ pre ∈ ch.prefixes, G.Ready D pre) : G.before (G.view D ch) := by
  induction ch with
  | first st => exact hR.doomFirst D st hst (hr _ (Chain.self_mem_prefixes_acc _)) hext
  | next c k m ih =>
    have hc := ih hext fun pre h => hr pre (List.mem_cons_of_mem _ h)
    have hn := hr _ (Chain.self_mem_prefixes_acc _)
    obtain ⟨-, u, hu, -⟩ := hn.1
    refine hR.doomKeeps D c k m u hst hn hu (Classical.byContradiction fun hna => ?_)
    exact hnb c ⟨hr c (List.mem_cons_of_mem _ c.self_mem_prefixes_acc), hc, hext, u, hu, hna⟩

theorem ext_of_accepted_acc (hR : Rules G N) (hpp : ¬ G.system.PP D) {r : Run T}
    (ha : G.Accepted D r) : G.ext (G.view D (.first r.chain.start)) := by
  have hst : ¬ G.system.ST D := fun h => hpp (Or.inl h)
  have hnb : ∀ ch, ¬ G.bad D ch := fun ch h => hpp (Or.inr ⟨hst, ch, h⟩)
  by_contra hext
  have hready := ready_of_tied_acc hR ha.1 r.chain.self_mem_prefixes_acc
  have hb := before_along_acc hR hst hnb r.chain hext fun pre h => ready_of_tied_acc hR ha.1 h
  obtain ⟨u, hu, hacc⟩ := ha.2
  refine hR.doomRefuses D r u hst hready ha.1.2.2.1 (opened_mem_words_acc ha.1)
    (Classical.byContradiction fun hna => ?_) hacc
  exact hnb r.chain ⟨hready, hb, hext, u, hu, hna⟩

theorem pp_of_miss_acc (hR : Rules G N) (h : G.Miss D) (hW : D.Within D') : G.system.PP D' := by
  rcases h with hst | ⟨r, ha, hnh⟩
  · exact Or.inl (hst.mono_acc hW)
  · by_contra hpp
    have ha' := ha.mono_acc hW
    exact hnh (hR.extGives D' _ r.com r.named (fun h => hpp (Or.inl h))
      (ready_of_tied_acc hR ha'.1 r.chain.first_mem_prefixes_acc) (comIs_of_tied_acc hR ha'.1) ha'.1.2.2.1
      (ext_of_accepted_acc hR hpp ha'))

end Game

theorem accept_of_unique (hU : UniqueStmt) : AcceptStmt := by
  intro T _ G N D hR
  refine ⟨fun r hpp ha => ?_, fun h D' hW => Game.pp_of_miss_acc hR h hW⟩
  obtain ⟨-, -, -, hwords, hrolls⟩ := hU T G N D hR fun h => hpp (Or.inl h)
  exact ⟨Game.ext_of_accepted_acc hR hpp ha,
    fun i ρ h => (hrolls _ i).eq_singleton_of_mem (ha.1.2.2.1.2 i ρ h),
    fun p ws h => (hwords _ p).eq_singleton_of_mem (Game.opened_mem_words_acc ha.1 p ws h)⟩

theorem define_accept : AcceptStmt := accept_of_unique define_unique

end Aggregate.Iop.Oracle
