import Aggregate.Inner.Proof.Events.Top
import Aggregate.Inner.Proof.OneMessageFold.Top

open Classical Aggregate.Iop.Oracle Aggregate.Iop.Events

namespace Aggregate.Iop.OneMessageFold

variable {T : Sorts} {E : Type} [Field E] [Fintype E] {F : Reader T E} {G : Game T}
  {D : Compressed.DB (Cell T) T.Val}

theorem inner_accepted (hst : ¬ G.system.ST D) {ch : Chain T} {rows : Pos → Option T.Ws}
    {w : Pos → T.Ws} {u : T.Val} (hl : G.inner ch.start) (hptr : G.msgPtrs ch.start = [])
    (hlink : G.Linked D ch) (hruns : G.runs ch) (hrows : Hashed G D ch rows)
    (hreg : Hashed G D (.first ch.start) fun x => if G.isCom ch.start x then some (w x) else none)
    (hder : G.derived ch.start w) (hu : D ch.last = some u)
    (hacc : ∀ opened : Pos → Option T.Ws, (∀ p ws, rows p = some ws → opened p = some ws) →
      G.accepts ⟨ch, [], w, opened⟩ (ch.vals D) u) :
    ∃ opened, (foldGame F G).Accepted D ⟨ch, [], w, opened⟩ := by
  let opened : Pos → Option T.Ws := fun p => if G.isCom ch.start p then some (w p) else rows p
  have hext : ∀ p ws, rows p = some ws → opened p = some ws := fun p ws h => by
    by_cases hc : G.isCom ch.start p
    · have a := hrows.mem_words p ws h
      have c := Game.words_of_mem_prefixes (Chain.first_mem_prefixes ch) p
        (hreg.mem_words p (w p) (if_pos hc))
      simp only [opened, if_pos hc, Game.words_unique hst _ _ a c]
    · simp only [opened, if_neg hc, h]
  have caps : ∀ pre ∈ ch.prefixes, (foldGame F G).caps pre = G.caps pre := fun pre h => by
    simp [foldGame, Chain.start_of_mem_prefixes h, hl]
  refine ⟨opened, ⟨linked_iff.2 hlink, (if_pos hl).mpr hruns, ⟨by simp [foldGame, hl, hptr], by simp⟩,
    fun _ => ⟨hder, fun p hc => if_pos hc⟩, ?_⟩, u, hu, (if_pos hl).mpr (hacc opened hext)⟩
  intro p ws h
  by_cases hc : G.isCom ch.start p
  · obtain ⟨dg, hres, hm⟩ := hreg p ws (by simpa only [opened, if_pos hc] using h)
    refine ⟨dg, (resolves_inner hl).2 hres, ?_⟩
    cases p with
    | cap i e =>
      obtain ⟨pre, hpre, hi, he⟩ := hm
      have hpre' := Chain.mem_prefixes_trans hpre (Chain.first_mem_prefixes ch)
      exact ⟨pre, hpre', hi, caps pre hpre' ▸ he⟩
    | kid p' k =>
      obtain ⟨ws', hw', hk⟩ := hm
      by_cases hc' : G.isCom ch.start p'
      · exact ⟨ws', by simpa only [opened, if_pos hc'] using hw', hk⟩
      · simp only [if_neg hc'] at hw'; cases hw'
  · obtain ⟨dg, hres, hm⟩ := hrows p ws (by simpa only [opened, if_neg hc] using h)
    refine ⟨dg, (resolves_inner hl).2 hres, ?_⟩
    cases p with
    | cap i e =>
      obtain ⟨pre, hpre, hi, he⟩ := hm
      exact ⟨pre, hpre, hi, caps pre hpre ▸ he⟩
    | kid p' k =>
      obtain ⟨ws', hw', hk⟩ := hm
      exact ⟨ws', hext _ _ hw', hk⟩

end Aggregate.Iop.OneMessageFold
