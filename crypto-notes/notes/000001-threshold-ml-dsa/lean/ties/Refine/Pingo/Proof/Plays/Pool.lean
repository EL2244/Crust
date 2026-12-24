import Refine.Pingo.Proof.Plays.Chunks
/-! # Coins, Toss and Ready -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Later Shared)
open _root_.Pingo renaming Stage → MStage, Pool → MPool, Block → MBlock, Roots → MRoots, Pick → MPick, Proof → MProof
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths)
open Common (Prog call sample each Two)
open Common.Threshold (onOracles)
open List (ofFn)
namespace Pl
variable {Γ : Family}

theorem follows_coins : FollowsAt Γ (fun y => ∃ l, y = .coins l) := by
  rintro W ok fresh s z v _ x ⟨l, rfl⟩ A hs - rfl
  cases s <;> cases z <;> try exact hs.elim
  case named.named req fresh' u =>
    obtain ⟨rfl, rfl⟩ := hs
    have e : (W.K.start W.O (.named (request (ofFn W.K.party) W.L.blocks W.L.size) (ofFn u)) (W.request (.coins l))).run = _ := (get_next _ _).trans (need_yes (chunks_length l) _ _ _)
    have c : ((W.request (.coins l)).drop (32 * W.K.j)).take 32 = ofFn u ↔ l W.K.j = u := by
      rw [World.request, chunk_fn, List.ofFn_injective.eq_iff]
    by_cases q : l W.K.j = u
    · rw [need_yes (c.2 q)] at e
      cases w : W.O.start (poolName W.K.kid (request (ofFn W.K.party) W.L.blocks W.L.size) (W.request (.coins l))) W.K.blocks W.K.size with
      | none => exact pool_none (e.trans (by simp only [w]; rfl))
      | some g =>
        refine pool_replies (v' := v) (said := .done) (z' := .started (fix 64 (W.point (.pool W.L l)))) rfl (e.trans (by simp only [w]; rfl)) ?_ ?_ nofun
        · simp only [Pingo.pooling, if_pos q]
          exact (does_dig _).seq ((does_act ((can_ask (.start _ _)).on _)).seq (Does.ret _ _))
        · refine ⟨?_, A.start _ g (by rw [← A.layout.2.1, ← A.layout.2.2.1]; exact w)⟩
          show _ = ofFn (fix 64 (poolName _ _ _))
          rw [poolName, poolName, ofFn_digest, funext (party_eq A)]; rfl
    · rw [need_no (mt c.1 q)] at e
      exact pool_refuses rfl e (by simp only [Pingo.pooling, if_neg q]; exact Does.ret _ _)
  all_goals exact pool_refuses rfl rfl (Does.ret _ _)
theorem decodes_coins : DecodesAt Γ (fun y => ∃ l, y = .coins l) := by
  rintro W ok fresh s z v _ x r s' ⟨l, rfl⟩ A hs h
  obtain ⟨q, h⟩ := pool_ok h
  cases s <;> try cases h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  cases h1
  obtain ⟨_, _, h1, -⟩ := bind_ok h
  obtain ⟨f, e⟩ := chunks 32 _ x (need_ok h1).1
  exact ⟨.coins f, rfl, id, e⟩

theorem follows_toss : FollowsAt Γ (fun y => ∃ m, y = .toss m) := by
  rintro W ok fresh s z v _ x ⟨m, rfl⟩ A hs - ⟨rfl, hm, ho⟩
  cases s <;> cases z <;> try exact hs.elim
  case rooted.rooted x own u m0 =>
    obtain ⟨hp, rfl, hown⟩ := hs
    obtain rfl := ho u m0 rfl
    have f : Fwd ((List.finRange Γ.row.T).mapM fun p => (do
        let b ← if p = W.K.j then pure (W.putRoots (m W.K.j)) else take (W.K.rootsLength p)
        pure (b, ← within b (W.K.readRoots p)) : P (Bytes × Roots))) (ofFn fun p => (W.putRoots (m p), W.readRoots (m p))) (W.request (.toss m)) :=
      fwd_fin _ _ _ fun p r => by
        have w := (fwd_within (fwd_roots A (hm p))).next (fun c => pure (W.putRoots (m p), c)) r
        split
        · subst_vars; exact w
        · exact ((fwd_take (roots_length A (hm p))).next _ r).trans w
    let lst : Dig := fix 64 (W.point (.list u.pid m))
    have el : digest cshake "pingo/list" (x.pid :: (ofFn fun p => (W.putRoots (m p), W.readRoots (m p))).map (·.1)) = ofFn lst := by
      rw [(hp 0).1, List.map_ofFn]; exact (ofFn_digest _ _).symm
    let t (U : Sets Γ.row.T Γ.row.f) : F := drawF (W.K.ofSet "pingo/toss" (ofFn lst) U) 0
    have h : (W.K.toss (.rooted x (W.putRoots (m W.K.j))) (W.request (.toss m))).run = _ := (f.last _).trans (done_nil _)
    simp only [el] at h
    refine pool_replies (v' := v) (said := .point (Γ.places.point t W.K.j)) (z' := .tossed u m lst (Γ.places.point t W.K.j)) rfl h ?_
      ⟨hp, rfl, rfl, by rw [List.map_ofFn]; rfl, hm, hown⟩ rfl
    rw [Pingo.pooling, if_pos ⟨rfl, hm⟩]
    have c : Can (W.table 0 none) (cells W.L (.elem (.toss lst))) t := can_cells _ _ fun _ _ => rfl
    exact (does_dig (.list u.pid m)).seq ((does_act (x := .point lst) (c.on _)).seq (Does.ret _ _))
  all_goals exact pool_refuses rfl rfl (Does.ret _ _)
theorem decodes_toss : DecodesAt Γ (fun y => ∃ m, y = .toss m) := by
  rintro W ok fresh s z v _ x r s' ⟨m, rfl⟩ A hs h
  obtain ⟨q, h⟩ := pool_ok h
  cases s <;> try cases h
  cases z <;> try exact hs.elim
  rename_i u m0
  obtain ⟨-, rfl, hown⟩ := hs
  obtain ⟨l, s1, h1, h⟩ := bind_ok h
  obtain ⟨_, _, h2, -⟩ := bind_ok h
  obtain ⟨rfl, -⟩ := done_ok h2
  obtain ⟨a, -, ha, rfl⟩ := fin_ok _ (fun p a => ∃ mp : MRoots Γ, mp.Shaped W.L p ∧ (p = W.K.j → mp = m0) ∧ (p ≠ W.K.j → a.1 = W.putRoots mp))
    (fun p a => if p = W.K.j then [] else a.1) (fun p s a r e => by
      split at e
      · obtain ⟨_, _, e1, e⟩ := bind_ok e
        obtain ⟨rfl, rfl⟩ := pure_ok e1
        obtain ⟨_, _, e2, e⟩ := bind_ok e
        obtain ⟨rfl, rfl⟩ := pure_ok e
        subst_vars
        exact ⟨⟨m0, hown.1, fun _ => rfl, fun c => absurd rfl c⟩, by rw [if_pos rfl]; exact (within_ok e2).2⟩
      · obtain ⟨b, _, e1, e⟩ := bind_ok e
        obtain ⟨_, _, e2, e⟩ := bind_ok e
        obtain ⟨rfl, rfl⟩ := pure_ok e
        obtain ⟨e3, rfl⟩ := within_ok e2
        obtain ⟨mp, c1, c2⟩ := roots_ok A e3
        exact ⟨⟨mp, c1, fun c => absurd c ‹_›, fun _ => c2⟩, by rw [if_neg ‹_›]; exact (take_ok e1).2⟩) h1
  choose m' h1 h2 h3 using ha
  refine ⟨.toss m', rfl, id, ?_, h1, fun _ _ e => by cases e; exact h2 _ rfl⟩
  rw [List.append_nil, World.request]
  congr 2; funext p
  split
  · rfl
  · exact h3 p ‹_›

theorem follows_ready : FollowsAt Γ (fun y => ∃ a, y = .ready a) := by
  rintro W ok fresh s z v _ x ⟨a, rfl⟩ A hs - rfl
  cases s <;> cases z <;> try exact hs.elim
  case tossed.tossed x lst e n u m lst' e' =>
    obtain ⟨hp, rfl, rfl, rfl, hm, ho⟩ := hs
    have f : Fwd (many (Γ.row.f + 1) element') (ofFn a) (W.request (.ready a)) :=
      (fwd_manyFn element' a putF fun i => fwd_element _).to rfl (flat_ofFn a putF).symm
    have h : (W.K.ready (.tossed x (ofFn lst') e (ofFn fun p => W.readRoots (m p))) (W.request (.ready a))).run = _ :=
      (get_next _ _).trans ((f.last _).trans (done_nil _))
    simp only [ofFn_bang] at h
    by_cases q : Seeds.Passes Γ.places a W.K.j e
    · rw [need_yes q] at h
      refine pool_replies (v' := v) (said := .done) (z' := .ready u m (fix 64 (W.point (.turn lst' u.dig u.coins a)))) rfl h ?_
        ⟨hp _, ?_, rfl, hm, ho⟩ fun _ _ _ _ => rfl
      · simp only [Pingo.pooling, if_pos q]
        exact (does_dig _).seq (Does.ret _ _)
      · rw [(hp 0).2.1, (hp 0).2.2.1]; exact (ofFn_digest _ _).symm
    · rw [need_no q] at h
      exact pool_refuses rfl h (by simp only [Pingo.pooling, if_neg q]; exact Does.ret _ _)
  all_goals exact pool_refuses rfl rfl (Does.ret _ _)
theorem decodes_ready : DecodesAt Γ (fun y => ∃ a, y = .ready a) := by
  rintro W ok fresh s z v _ x r s' ⟨a, rfl⟩ A hs h
  obtain ⟨q, h⟩ := pool_ok h
  cases s <;> try cases h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  cases h1
  obtain ⟨l, s1, h1, h⟩ := bind_ok h
  obtain ⟨_, _, h2, -⟩ := bind_ok h
  obtain ⟨rfl, -⟩ := done_ok h2
  obtain ⟨a', -, -, e⟩ := many_ok element' (fun _ => True) putF (fun _ _ _ e => ⟨trivial, element_ok e⟩) h1
  exact ⟨.ready a', rfl, id, by rw [e, List.append_nil]; exact (flat_ofFn a' putF).symm⟩
end Pl

end Refine.Pingo
