import Refine.OgiveGame.Proof.Commit.Text
import Refine.OgiveGame.Proof.Frame.Bare
import Refine.OgiveGame.Proof.Frame.Steps
/-! # Commit at one keeper -/
noncomputable section
namespace Refine.Ogive.Play.Committing
open Classical Function Common
open Common.Hop (eval)
open Single
open _root_.Ogive (Hash below padsOf ownValues ownCell eval_commit)
set_option maxRecDepth 4000
variable {f : Shape} {Y : Setup f} {W : World Y} {i : Y.Party} {K : Keeper} {k : Kept Y} {b : Bytes} {n : ℕ}

theorem eraseP_set {α : Type} {p : α → Bool} {y : α} (hy : p y) : ∀ (l : List α) (n : ℕ), l.findIdx? p = some n → (l.set n y).eraseP p = l.eraseP p
  | [], _, h => by cases h
  | a :: l, n, h => by
    rw [List.findIdx?_cons] at h
    split at h
    · obtain rfl := Option.some.inj h
      rw [List.set_cons_zero, List.eraseP_cons_of_pos hy, List.eraseP_cons_of_pos ‹_›]
    · obtain ⟨m, e, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [List.set_cons_succ, List.eraseP_cons_of_neg ‹_›, List.eraseP_cons_of_neg ‹_›, eraseP_set hy l m e]
theorem moved_forget (e : K.pool (b.take 16) = .ok n) : (moved K b n).forget (b.take 16) = K.forget (b.take 16) := by
  unfold Keeper.forget moved
  rw [eraseP_set (by simpa [Pool.id] using (pool_ok e).2) _ _ (must_ok.1 e)]
theorem forget_twice (h : (K.pools.map (·.id)).Nodup) (id : Bytes) : (K.forget id).forget id = K.forget id := by
  have : (K.forget id).pools.eraseP (·.id = id) = (K.forget id).pools :=
    List.eraseP_of_forall_not fun x m => by simpa using ((forget_mem h).1 m).2
  rw [Keeper.forget, this]
  simp only [Keeper.forget, List.filter_filter, Bool.and_self]
theorem ids_set {x : Pool} (e : x.id = K.pools[n]!.id) (l : n < K.pools.length) : (K.pools.set n x).map (·.id) = K.pools.map (·.id) := by
  rw [List.map_set, e, getElem!_pos K.pools n l]
  exact List.ext_getElem (by simp) fun m _ _ => by rw [List.getElem_set]; split <;> simp_all
theorem more_next {x pid} {P : Held Y} (h : PoolMore W x pid P) (m : ℕ) : PoolMore W { x with next := m } pid { P with next := m } := by
  cases f <;> exact h

/-- The pool after a Commit that passes, and the notes. -/
def after (K : Keeper) (b : Bytes) (n : ℕ) : Pool := { K.pools[n]! with next := num b 16 2 + num b 18 1 }
def noted (K : Keeper) (b : Bytes) (n : ℕ) : Keeper :=
  { K with pools := K.pools.set n (after K b n), blocks := K.blocks ++ [⟨b.take 16, num b 16 2, num b 18 1, [], [], [], none⟩] }
theorem commit_keeper (H : Holds W i K k) (T : Tidy K) (e : K.admits b = .ok n) : ∃ pid P, k.pools pid = some P ∧ PoolIs W i K.pools[n]! pid P ∧
    hashOf K.pools[n]!.pid = pid ∧ let a := num b 16 2; let c := num b 18 1
    let y := @Request.run (shake W.g) (W.K.φ W.g) K (.commit b); let r := eval W.g (Ogive.commit W.a.2 i k pid a c)
    (r.1 = none ∧ y.1 = none ∧ bare y.2 = (bare K).forget (b.take 16) ∧ Holds W i y.2 r.2) ∨
    ∃ cm parts, r = (some (cm, parts), (k.setPool pid { P with next := a + c }).setBlock (pid, a) (some (.committed c))) ∧
      y.1 = some (bits cm ++ (first c parts).flatMap (Y.ρ.enc <| vals ·) ++
        if f = .three then [] else linkBytes (W.K.φ W.g 0) K K.pools[n]!) ∧ bare y.2 = noted (bare K) b n ∧
      Holds W i y.2 ((k.setPool pid { P with next := a + c }).setBlock (pid, a) (some (.committed c))) := by
  obtain ⟨ep, c1, c2, c3, c4⟩ := admits_all e
  obtain ⟨pid, P, has, px, hh⟩ := H.has ep
  obtain ⟨l, id⟩ := pool_ok ep
  refine ⟨pid, P, has.1, px, hh, ?_⟩
  intro a c y r
  have t := commit_text H.signer e px
  have J := px.counts
  have er : r = _ := eval_commit W.g W.a.2 i k pid has.1 ⟨c1, c2, by omega, by omega⟩
  have px' : PoolIs W i (after K b n) pid { P with next := a + c } :=
    ⟨px.names, px.set, ⟨J.1, rfl, by show a + c ≤ P.J; omega, J.2.2.2⟩, px.links, more_next px.more _⟩
  have moves : Holds W i (moved K b n) (k.setPool pid { P with next := a + c }) := H.setPool T.pools has ep px' (.next P _)
  have ids : ((moved K b n).pools.map (·.id)).Nodup := (ids_set (K := K) (x := { K.pools[n]! with next := a + c }) rfl l).symm ▸ T.pools
  dsimp only at t
  rcases o : padsOf c (ownCell W.g i pid a c).2 with _ | pad <;> rw [o] at t er
  · have ey : y = (none, (moved K b n).forget (b.take 16)) := by simp only [y, Request.run, t, if_true]
    refine .inl ⟨by rw [er]; rfl, by rw [ey], by rw [ey, moved_forget ep, bare_forget], ?_⟩
    rw [ey, er]; exact moves.forget ids _
  rcases o : ownValues W.g W.a.2 pid P a c with _ | v <;> rw [o] at t er
  · have ey : y = (none, (moved K b n).forget (b.take 16)) := by
      simp only [y, Request.run, t, if_true, forget_twice ids]
    refine .inl ⟨by rw [er]; rfl, by rw [ey], by rw [ey, moved_forget ep, bare_forget], ?_⟩
    rw [ey, er, has.name]; exact moves.drop ids pid
  obtain ⟨ds, len, dr, t⟩ := t
  have ey : y = said (K.commit (W.K.φ W.g 0) b) := by simp only [y, Request.run, t, reduceCtorEq, if_false]
  rw [t] at ey
  refine .inr ⟨_, _, er, by rw [ey]; rfl, ?_, ?_⟩
  · rw [ey]
    rw [noted, after, bare_at]
    simp only [said, bare, List.map_set, List.map_append, List.map_cons, List.map_nil]
    rfl
  have stale := moves.staleBlock (pid := pid) (a := a) (fun z m h => by
    obtain ⟨-, -, -, one, -⟩ := H.blocks z m
    have live : 0 < K.live.count (z.pool, z.first) := List.count_pos_iff.2 (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨z, m, List.mem_map.2 ⟨0, List.mem_range.2 one, rfl⟩⟩)))
    have := ((T.live _).2 live).2 K.pools[n]! (by rw [getElem!_pos K.pools n l]; exact List.getElem_mem l) (id.trans (has.name.trans h.1.symm))
    have := h.2
    simp only at *; omega) (some (.committed c))
  rw [ey]
  refine stale.snocBlock ⟨pid, _, ⟨update_self .., _, List.mem_set l _, id, px'⟩, c1, c2, ?_, rfl, rfl, len,
    fun m hm => (dr m hm).alike (.next P _), .inl ⟨rfl, update_self ..⟩⟩
  show a + c ≤ P.J; omega
end Refine.Ogive.Play.Committing
