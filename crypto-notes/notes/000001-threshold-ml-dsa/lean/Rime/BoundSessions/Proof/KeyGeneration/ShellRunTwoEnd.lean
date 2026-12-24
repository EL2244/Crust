import Rime.BoundSessions.Proof.KeyGeneration.ShellRunTwoRun
open Common
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' images)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (eo led_iff mapM_each map_idx map_set mem_above nodup_led)
end Rime.BoundSessions.Keygen.Shell.On
namespace Rime.BoundSessions.Wide
export Rime.Wide (of)
end Rime.BoundSessions.Wide
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G}
  {s b : Box' T} {R : Run G} {p : Description G} {i : Party G} {σs rss : Party G → Dig} {V₁ : Dig} {e₁ : Party G → FirstEntry}
  {mine : SecondEntry G × G.W.identity.Sig} {e : Party G → SecondEntry G × G.W.identity.Sig}
theorem wr_step {α β : Type} {x : W T α} {f : α → W T β} {a b' r} (h : wr g C' ld x b = some (a, b')) (k : wr g C' ld (f a) b' = r) :
    wr g C' ld (x >>= f) b = r := (wr_then h).trans k
theorem pieces_eq {rs sid E} (h : piecesOf (reads g i) i rs sid = some E) : E = (dealtBy i).map (pieceAt g i rs sid) := (mapM_each 0 h).2
attribute [local irreducible] pieceAt
theorem two_run (h : AtTwo g C' ld s R p i σs rss V₁ e₁ mine e) {E} (hE : piecesOf (reads g i) i (rss i) (toss' g V₁ e).2 = some E)
    (tr : i = ld → eo g (triesOf C' (at' g (.pieceKey (at' g (.dealDraw (rss i) (.seed C'))) (toss' g V₁ e).2 C')) (toss' g V₁ e).2
      (List.finRange 64) []) = some (some (pieceAt g i (rss i) (toss' g V₁ e).2 C'))) :
    let V₂ := v₂' g V₁ e; let t := toss' g V₁ e
    let x := thirdOf (reads g i) i (σs i) (rss i) V₂ t.1 t.2 (fun j => (e j).1) E
    let out := (above i).map fun j => outOf (reads g i) i (σs i) (rss i) V₂ j (e j).1.ek
    ∃ L ims, (∀ n ∈ L, n ∈ s.past ∨ n = R.ms i) ∧ wr g C' ld (onRun C' ld p i (R.ms i) R (.two 0 0 V₁ e₁ mine) (.two e)) s =
      some ((.three x (out.map (·.1)) (E.map (·.1)),
        some (.three 0 0 V₁ V₂ e₁ t.1 t.2 (fun j => if ¬ Honest j then (out[(above i).idxOf j]?.map (·.2.2)).getD 0 else 0) x),
        { R with e₂ := some fun j => (e j).1, three := update R.three i (some (x, out.map (·.1)))
                 rest := update R.rest i fun j => if i < j then restAt g C' (rss i) i j else [] }),
      { s with
        seen := some (fun j => (e j).1.coin, t.1, t.2, g (.inl (.a t.1)))
        sent := update s.sent i fun j => if j ∈ above i ∧ Honest j then some (keptAt g i (σs i) V₂ e j) else none
        past := L, piece := if i = ld then some (some (pieceAt g i (rss i) t.2 C')) else s.piece
        image := if i = ld then x.images.map (V₂, ims, ·) else s.image, kidded := i :: s.kidded }) := by
  intro V₂ t x out
  have hi := h.seated.2.2.1; have o := h.o; have hs := h.has i hi
  obtain ⟨cs, hts, hcs⟩ := h.toss
  obtain rfl := pieces_eq hE
  let E' := (dealtBy i).map fun C => if C = C' then ((pieceAt g i (rss i) t.2 C).1, (0 : Pair)) else pieceAt g i (rss i) t.2 C
  let out' := (above i).map (outV g i (σs i) (rss i) V₂ e)
  let L := List.replicate ((above i).countP (¬ Honest ·)) (R.ms i) ++ s.past
  have hL : ∀ n ∈ L, n ∈ s.past ∨ n = R.ms i := fun n k => (List.mem_append.1 k).symm.imp_right List.eq_of_mem_replicate
  have a1 : out'.map (·.2.1) = out.map (·.2.1) := by
    simp only [out', out, List.map_map]; exact List.map_congr_left fun j _ => by simp only [comp, outV]; split_ifs <;> rfl
  have a2 : out'.map (·.1) = out.map (·.1) := by
    simp only [out', out, List.map_map]; exact List.map_congr_left fun j _ => by simp only [comp, outV]; split_ifs <;> rfl
  have a3 : (fun j => (out'[(above i).idxOf j]?.map (·.2.2)).getD 0) =
      fun j => if ¬ Honest j then (out[(above i).idxOf j]?.map (·.2.2)).getD 0 else 0 := by
    funext j; simp only [out', out, map_idx, outV]; split_ifs <;> rfl
  have a4 : (fun j => ((above i).map (restAt g C' (rss i) i)).getD ((above i).idxOf j) []) =
      fun j => if i < j then restAt g C' (rss i) i j else [] := by
    funext j; simp only [List.getD_eq_getElem?_getD, map_idx, mem_above]; split_ifs <;> rfl
  have a5 : E'.map (·.1) = ((dealtBy i).map (pieceAt g i (rss i) t.2)).map (·.1) := by
    simp only [E', List.map_map]; exact List.map_congr_left fun j _ => by simp only [comp]; split_ifs <;> rfl
  refine ⟨if i = ld ∨ dealtBy i = [] then L else R.ms i :: L, (E'.map fun y => Common.image (g (.inl (.a t.1))) y.2).set ((dealtBy ld).idxOf C')
    (Common.image (g (.inl (.a t.1))) (pieceAt g i (rss i) t.2 C').2), fun n k => by
      split_ifs at k; exacts [hL n k, (List.mem_cons.1 k).elim .inr (hL n)], ?_⟩
  simp only [onRun]
  refine (wr_then (two_view h)).trans ((wr_then (wr_keep h.keep s)).trans ((wr_then (op_seen (c := fun j => (e j).1.coin) o hts h.pid
    h.seated.1 (fun j => ?_) h.seen)).trans ((wr_then (wr_mapM fun j _ => wr_rest (by exact o) (by exact hs) j)).trans
    ((wr_then (two_out h _ V₂)).trans ?_))))
  · split_ifs with hj
    exacts [fun n => (hcs j hj n).symm, h.test.2.2.2 j]
  have a6 : i = ld → images C' ld (E'.map fun y => Common.image (g (.inl (.a t.1))) y.2) (Common.image (g (.inl (.a t.1))) (pieceAt g i (rss i) t.2 C').2) =
      ((dealtBy i).map (pieceAt g i (rss i) t.2)).map fun y => Wide.of (Common.image (g (.inl (.a t.1))) y.2) := by
    rintro rfl
    simp only [images, E', List.map_map]
    rw [map_set (f := fun C => Common.image (g (.inl (.a t.1))) (pieceAt g i (rss i) t.2 C).2) (nodup_led i) fun C _ n => by simp only [comp, if_neg n],
      List.map_map]; rfl
  have a7 : i ≠ ld → E' = (dealtBy i).map (pieceAt g i (rss i) t.2) := fun n =>
    List.map_congr_left fun C k => if_neg fun (c : C = C') => n ((led_iff h.lead).1 (c ▸ k))
  let z : (Party G → Key) × Key × Dig × Mat := (fun j => (e j).1.coin, t.1, t.2, g (.inl (.a t.1)))
  refine wr_if (fun c => (wr_then (two_ids (R := R) (rs := rss i) (x := z) (σ := σs i) (V₂ := V₂) (e := e) (by exact o) hi c rfl fun j a a' => by simp [a, mem_above.2 a'])).trans ?_)
    fun c => (wr_then (wr_pure _ _)).trans ?_
  all_goals
    refine wr_step (two_pieces (x := z) (R := R) (σ := σs i) (rs := rss i) (by exact o) h.lead (by exact h.seated) (by exact hs) rfl (by exact fun l => (h.ld l).1) hE tr) ?_
    dsimp only
    refine wr_if (fun l => ?_) fun l => wr_if (fun n => wr_step (wr_pure _ _) ?_) fun n => ?_
    · have nl : dealtBy i ≠ [] := List.ne_nil_of_mem ((led_iff h.lead).2 l)
      subst l
      refine wr_step ((wr_map ..).trans (congrArg _ (op_image (x := z) (ms := R.ms) (σ := σs i) (rs := rss i) (by exact o) (by exact hs)
        (by exact h.seated.1) hi rfl (if_pos rfl) ⟨by exact (h.ld rfl).2, by simp⟩))) ?_
      dsimp only
      refine wr_step (op_kid (x := z) (ms := R.ms) (σ := σs i) (rs := rss i) (by exact o) (by exact hs) (by exact h.seated.1) hi rfl) ?_
      dsimp only
      first
        | refine wr_if (fun _ => wr_step (wr_pure _ _) (Eq.trans (wr_pure _ _) ?_)) fun c' => absurd c c'
        | refine wr_if (fun c' => absurd c' c) fun _ => wr_step ((wr_map ..).trans (congrArg _ (op_vs (ms := R.ms) (σ := σs i) (rs := rss i)
            (by exact o) (by exact hs) (by exact h.seated.1) hi))) (Eq.trans (wr_pure _ _) ?_)
      dsimp only [z, t, toss', V₂, out', E', x, thirdOf, L] at a1 a2 a3 a4 a5 a6 a7 ⊢
      rw [a6 rfl, a1, a2, a3, a4, a5]
      simp only [c, nl, if_true, if_false, true_or, Bool.false_eq_true, out, List.map_map]; rfl
    · refine wr_step (op_kid (x := z) (ms := R.ms) (σ := σs i) (rs := rss i) (by exact o) (by exact hs) (by exact h.seated.1) hi rfl) ?_
      dsimp only
      first
        | refine wr_if (fun _ => wr_step (wr_pure _ _) (Eq.trans (wr_pure _ _) ?_)) fun c' => absurd c c'
        | refine wr_if (fun c' => absurd c' c) fun _ => wr_step ((wr_map ..).trans (congrArg _ (op_vs (ms := R.ms) (σ := σs i) (rs := rss i)
            (by exact o) (by exact hs) (by exact h.seated.1) hi))) (Eq.trans (wr_pure _ _) ?_)
      dsimp only [z, t, toss', V₂, out', E', x, thirdOf, L] at a1 a2 a3 a4 a5 a6 a7 ⊢
      rw [a1, a2, a3, a4, a5]
      simp only [c, n, l, if_true, if_false, or_true, Bool.false_eq_true, out, List.map_map]; rfl
    · rw [text_bind, LawfulMonad.bind_assoc]
      refine wr_step (text_si (σ := σs i) (rs := rss i) (ms := R.ms) (by exact o) (by exact hs) (by exact h.seated) l 0 _) ?_
      dsimp only
      refine wr_step (text_pub (by exact pub_obind (pub_H trivial) fun _ => pub_pure _) i) ?_
      refine wr_step (op_kid (x := z) (ms := R.ms) (σ := σs i) (rs := rss i) (by exact o) (by exact hs) (by exact h.seated.1) hi rfl) ?_
      dsimp only
      first
        | refine wr_if (fun _ => wr_step (wr_pure _ _) (Eq.trans (wr_pure _ _) ?_)) fun c' => absurd c c'
        | refine wr_if (fun c' => absurd c' c) fun _ => wr_step ((wr_map ..).trans (congrArg _ (op_vs (ms := R.ms) (σ := σs i) (rs := rss i)
            (by exact o) (by exact hs) (by exact h.seated.1) hi))) (Eq.trans (wr_pure _ _) ?_)
      dsimp only [z, t, toss', V₂, out', E', x, thirdOf, L] at a1 a2 a3 a4 a5 a6 a7 ⊢
      rw [a5, a7 l, a1, a2, a3, a4]
      simp only [c, n, l, if_true, if_false, or_false, Bool.false_eq_true, out, List.map_map]; rfl
end Rime.BoundSessions.Keygen.Shell.On
