import Refine.NunatakCores.Proof.Honest.Sums
import Refine.NunatakCores.Proof.Honest.Top
import Refine.NunatakCores.Proof.Honest.Tags
/-! # The replies to honest signers -/
noncomputable section
namespace Refine.NunatakCores.Proof.Honest
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ntt intt multiplyNTT)
open Refine.Mldsa (rq read)

theorem took_eq (g : key.Group) (f : Live) (common : Bytes) (sums : List Bytes) :
    (do let (view, passes) ← take g.profile (tOf g) f.view f.sent common
        pure ({ f with common, sums, view }, passes) : Except Abort (Live × Bool)) = f.took g common sums := by
  unfold Live.took
  rcases take g.profile (tOf g) f.view f.sent common with e | ⟨v, b⟩ <;> rfl

theorem cancels_holds : Cancels := by
  intro g S sh layer h d a x f answers i p n
  have en : n = g.profile.stages.val := rfl
  obtain ⟨b1, ⟨n', b2⟩, -, -, b5, -⟩ := h.row.block_eq
  refine ⟨fun z e => ?_, fun h1 h2 hx e => ?_, fun z hx own e len => ?_, fun u ha e => release_sum h d a u answers ha e⟩
  · have r : replyBytes g.profile f.sent = 768 := by rw [z]; rfl
    unfold Live.add
    have t := top_sum h d a
    rw [← e] at t
    generalize le 768 _ = c at t ⊢
    simp only [r, t, if_pos z, if_neg (show ¬ g.profile.stages.val < f.sent by omega)]
    exact took_eq g f c f.sums
  · obtain ⟨e1, e2⟩ := of_mapM e
    have r : replyBytes g.profile f.sent * 8 / 23 = block g.profile := by
      rw [replyBytes, if_neg (by omega), if_pos h2, b2]; omega
    have s := sum_shifted h d (o := (f.sent - 1) * (block g.profile / 256)) (label := "nunatak-cores/block") (i := f.sent) x f.view.c
      (fun j => (sh j).s2.val) (-16) hx fun j hj => by
        have := e1 j (mem_listed.2 hj)
        refine Eq.trans ?_ this
        rw [blockMessage, (h.own j hj).1, (h.own j hj).2]
    unfold Live.add
    simp only [r, if_neg (show ¬ f.sent = 0 by omega), if_neg (show ¬ g.profile.stages.val < f.sent by omega)]
    rw [e2, s]
    exact took_eq ..
  · have parts : ∀ j ∈ members S, ∃ r t, (padsOf (sh j) (layer j) S d).residues "nunatak-cores/nonce" (n + 1)
        (shifted (x j).points.val f.view.c ((sh j).s1.val.drop 0) 8 (weight pointQ 0 S j)) = some r ∧
        tagged (padsOf (sh j) (layer j) S d) (tagTerms (sh j) (a j) f.view.c S (weight pointQ 0 S j) (weight (pointE (deg p)) 0 S j))
          (elF (a j).shown.1, elK (a j).shown.2) = some (t, own j) ∧
        ((answers[(listed S).idxOf j]!).drop i).take 3680 = r ∧ ((answers[(listed S).idxOf j]!).drop (i + 3680)).take (64 * p.f.val) = t := fun j hj => by
      obtain ⟨b, e1, e2⟩ := e j hj
      obtain ⟨r, er, e1⟩ := Option.bind_eq_some_iff.1 e1
      obtain ⟨⟨t, o⟩, et, e1⟩ := Option.bind_eq_some_iff.1 e1
      rw [(h.own j hj).1, (h.own j hj).2] at er et
      cases e1
      have lr : r.length = 3680 := by rw [residues_length er, shifted_length, (hx j hj).1]
      have sb : sentBytes p (n + 1) = 3680 + 64 * p.f.val := by rw [sentBytes, if_neg (by omega), if_pos rfl]
      rw [cut, List.getElem?_map, sb] at e2
      obtain ⟨m, em, e2⟩ := Option.map_eq_some_iff.1 e2
      have em : answers[(listed S).idxOf j]! = m := by rw [List.getElem!_eq_getElem?_getD, em]; rfl
      refine ⟨r, t, er, et, ?_, ?_⟩
      · rw [em, ← List.take_left' (l₂ := t) lr, ← e2, List.take_take]; simp
      · rw [em, ← List.drop_left' (l₂ := t) lr, ← e2, List.drop_take, List.drop_drop]; simp
    choose! r t er et cr ct using parts
    obtain ⟨sums, s1, s2⟩ := tags_add h (fun j hj => (hx j hj).2) d a f.view.c own t answers (i + 3680) len et ct
    refine ⟨sums, ?_, s2⟩
    have rb : replyBytes g.profile f.sent = 3680 := by rw [replyBytes, if_neg (by omega), if_neg (by omega)]
    have ll : (listed S).length = answers.length := by rw [Batch.Proof.listed_length, h.signers.1, len]
    have whole : cut answers i 3680 = (listed S).map r := by
      refine List.ext_getElem (by simp [cut, ll]) fun k h1 h2 => ?_
      have hk : k < (listed S).length := by simpa using h2
      have := cr (listed S)[k] (mem_listed.1 (List.getElem_mem hk))
      rw [(Batch.Proof.listed_nodup S).idxOf_getElem, getElem!_pos answers k (ll ▸ hk)] at this
      simpa [cut] using this
    have s := sum_shifted h d x f.view.c (fun j => (sh j).s1.val) 8 (fun j hj => (hx j hj).1) er
    simp only [zero_add] at s
    unfold Live.add
    simp only [rb, if_neg (show ¬ f.sent = 0 by omega), if_pos (show g.profile.stages.val < f.sent by omega), whole, s1]
    rw [show 3680 * 8 / 23 = 1280 from rfl, s]
    exact took_eq ..

end Refine.NunatakCores.Proof.Honest
