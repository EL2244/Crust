import Aggregate.Circuit.Proof.Fidelity.ModInnerDefs
import Aggregate.Inner.Proof.Events.Top
import Aggregate.Inner.Proof.Game.Fold
open Aggregate.Iop.Mod.InnerGame.FoldProof Aggregate.Iop.Mod.Scheme

open Classical Aggregate.Iop.Oracle Aggregate.Iop.MessageClaim Aggregate.Iop.ClaimFold
open Aggregate.Iop.FoldGame hiding foldGame Miss doomedAfter g_congr linked_iff
open Aggregate.Iop.Events (Index Call digOf regDig climb Hashed Bundle Snd Five inner_path todo_length)
open Aggregate.Iop.Mod.InnerGame (foldGame foldTable Miss)
open Aggregate.Iop.Mod.InnerGame.FoldProof (linked_iff g_congr)

namespace Aggregate.Iop.Mod.Fidelity.Inner

variable {T : Sorts} {E : Type} [Field E] {G : Game T} {D : Compressed.DB (Cell T) T.Val} {X : Index T}

variable [Fintype E] {A : Type} {F : Reader T E} {S : Snd E X A} {b : Events.Bundle E X A}

omit [Fintype E] in
theorem path_of (hst : ¬ G.system.ST D) (hX : X.Ok) (hp : Played G D F S b) (hs : Shown G D F S b) :
    b.call.com (b.shard b.c) = some b.com := by
  obtain ⟨ht, hindex, -⟩ := hp.named b.c hp.words.2.2.2
  exact (inner_path T G D X b.call b.com _ b.free b.root hX (hs.path.1.trans hp.sameClass) ht hindex
    hp.words.2.2.1 (hp.words.2.1 ▸ hs.path.2)).resolve_right hst

theorem inner_accepted (hst : ¬ G.system.ST D) (hX : X.Ok) (hP : Premises G F S)
    (hp : Played G D F S b) (hr : S.rows D b) (h5 : Five b (b.f.inners b.c))
    (hM : (b.f.inners b.c).Mv = MM b.f.ln (Scheme.word ((b.msgList b.c).map F.bytes)) (b.f.inners b.c).zo
      (b.f.inners b.c).zc) :
    ∃ opened, (foldGame F G).Accepted D
      ⟨b.inner, [b.msgList b.c], b.call.word (b.shard b.c), opened⟩ := by
  have hs := hP.fidelity D b hp hr
  obtain ⟨hl, hcom, hw, hptr, hroom⟩ := hs.inner
  obtain ⟨hruns, hrows, hend⟩ := hs.native
  obtain ⟨-, -, -, hlink, hsome, -⟩ := hp.runs
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hL, hpass⟩ := hend u hu
  obtain ⟨ht, hindex, h1, h2, hlen, hd⟩ := hp.named b.c hp.words.2.2.2
  have hsalt : b.inner.start.salt = b.call.salt := hs.salts.1.trans hp.words.2.1
  have hpath : b.call.com (b.shard b.c) = some b.com := path_of hst hX hp hs
  obtain ⟨hder, hreg⟩ := hp.reg hsalt (hcom ▸ hpath)
  set C0 := b.call.word (b.shard b.c)
  let opened : Pos → Option T.Ws := fun p => if G.isCom b.inner.start p then some (C0 p) else b.rows p
  have hext : ∀ p ws, b.rows p = some ws → opened p = some ws := fun p ws h => by
    by_cases hc : G.isCom b.inner.start p
    · have a := hrows.mem_words p ws h
      have c := Game.words_of_mem_prefixes (Chain.first_mem_prefixes b.inner) p
        (hreg.mem_words p (C0 p) (if_pos hc))
      simp only [opened, if_pos hc, Game.words_unique hst _ _ a c]
    · simp only [opened, if_neg hc, h]
  have hzo : (S.left b (b.inner.vals D) u).zo = (b.f.inners b.c).zo := by rw [hL]
  have hzc : (S.left b (b.inner.vals D) u).zc = (b.f.inners b.c).zc := by rw [hL]
  have hpass' := hpass _ hlen (hsalt ▸ hd) (by rw [hzo, hzc, hM])
  have h5' : Five b (S.left b (b.inner.vals D) u) := fun i hi => by
    have := h5 i hi
    rw [hL] at this
    simpa only [claim, hi, if_true] using this
  have caps : ∀ pre ∈ b.inner.prefixes, (foldGame F G).caps pre = G.caps pre := fun pre h => by
    simp [foldGame, FoldGame.foldGame, Chain.start_of_mem_prefixes h, hl]
  refine ⟨opened, ⟨linked_iff.2 hlink, (if_pos hl).mpr hruns, (InnerGame.FoldProof.named_inner hl).2 ⟨by simp [hptr], ?_⟩,
    fun _ => ⟨hder, fun p hc => if_pos hc⟩, ?_⟩, u, hu,
    (if_pos hl).mpr (hP.accept D b hp hr _ u _ hpass' h5' C0 opened hder
      (fun p hc => by simp only [opened, if_pos hc]) hext)⟩
  · intro i ρ hi
    obtain ⟨v, hv, hdv⟩ := Option.map_eq_some_iff.1 hd
    cases i with
    | succ i => simp at hi
    | zero =>
      cases hi
      exact ⟨⟨hlen ▸ h1, by rw [hroom, hlen]; exact h2, fun _ => hlen.trans hw.symm⟩, v,
        hsalt ▸ hv, by rw [hptr, hdv]; rfl⟩
  · intro p ws h
    by_cases hc : G.isCom b.inner.start p
    · obtain ⟨dg, hres, hm⟩ := hreg p ws (by simpa only [opened, if_pos hc] using h)
      refine ⟨dg, (InnerGame.FoldProof.resolves_inner hl).2 hres, ?_⟩
      cases p with
      | cap i e =>
        obtain ⟨pre, hpre, hi, he⟩ := hm
        have hpre' := Chain.mem_prefixes_trans hpre (Chain.first_mem_prefixes b.inner)
        exact ⟨pre, hpre', hi, caps pre hpre' ▸ he⟩
      | kid p' k =>
        obtain ⟨ws', hw', hk⟩ := hm
        by_cases hc' : G.isCom b.inner.start p'
        · exact ⟨ws', by simpa only [opened, if_pos hc'] using hw', hk⟩
        · simp only [if_neg hc'] at hw'; cases hw'
    · obtain ⟨dg, hres, hm⟩ := hrows p ws (by simpa only [opened, if_neg hc] using h)
      refine ⟨dg, (InnerGame.FoldProof.resolves_inner hl).2 hres, ?_⟩
      cases p with
      | cap i e =>
        obtain ⟨pre, hpre, hi, he⟩ := hm
        exact ⟨pre, hpre, hi, caps pre hpre ▸ he⟩
      | kid p' k =>
        obtain ⟨ws', hw', hk⟩ := hm
        exact ⟨ws', hext _ _ hw', hk⟩

omit [Fintype E] in
theorem all_true_iff [CharP E 2] {f : Fold T E} (ok : f.toPinned.Ok) (R : ℕ → MsgList) :
    (∀ j, ClaimFold.Holds (foldTable f R) (f.P j, f.v j)) ↔ ∀ c < f.k,
      (f.inners c).Mv = MM f.ln (Scheme.word (R c)) (f.inners c).zo (f.inners c).zc ∧
      ∀ i < 5, ClaimFold.Holds (entrySum f.MU f.M f.key) (claim f.MU f.M f.Cz f.ln c (f.inners c) i) := by
  obtain ⟨hk, hln, hCz, hM, hkey, -⟩ := ok
  have hk4 : f.k ≤ 4 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have six := fun c hc => message_claim E f.MU f.M f.Cz f.ln f.k f.mu f.sl f.cut f.key
    (fun c => Scheme.word (R c)) c (f.inners c) hk4 hc hln hCz hM hkey
  constructor
  · intro h c hc
    refine ⟨(six c hc).1.1 ?_, fun i hi => ((six c hc).2.1 i hi).1 ?_⟩
    · simpa only [foldTable, Fold.P, Fold.v, show (6 * c + 5) / 6 = c by omega,
        show (6 * c + 5) % 6 = 5 by omega] using h ⟨6 * c + 5, by omega⟩
    · simpa only [foldTable, Fold.P, Fold.v, show (6 * c + i) / 6 = c by omega,
        show (6 * c + i) % 6 = i by omega] using h ⟨6 * c + i, by omega⟩
  · intro h j
    have hj := j.isLt
    have hc : j.val / 6 < f.k := by omega
    by_cases h5 : j.val % 6 = 5
    · simpa only [foldTable, Fold.P, Fold.v, h5] using (six _ hc).1.2 (h _ hc).1
    · exact ((six _ hc).2.1 _ (by omega)).2 ((h _ hc).2 _ (by omega))

end Aggregate.Iop.Mod.Fidelity.Inner
