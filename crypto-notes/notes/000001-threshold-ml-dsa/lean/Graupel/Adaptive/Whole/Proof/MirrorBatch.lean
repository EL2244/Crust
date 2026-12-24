import Graupel.Adaptive.Whole.Proof.MirrorBatchCoin
/-! # The steps B3 and B4, and all steps before signing joined -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Setting Memory At Live Content Fixed Seeds Handle Slot Try handle Grows)
variable {E : Evaluator}
namespace World
variable {G : World E} {m : Memory E} {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N} {γ : Gate.Record} {i : Party} {run x₀ z}

/-- The rest of the real step, once the batch B is known. -/
def commits (G : World E) (i : Party) (s : State E) (run : ℕ) (y : Seed) (B : Fixed E) : Code E (Output × State E) :=
  if (∀ b ∈ B.blocks, E.passes b) ∧ s.batch (B.rid G.P) = none then do
    let v ← forEach (fun a => B.blocks[a.val / 7]?) (commitW (G.sec i) B.t.signers y (B.rid G.P))
    pure (.commitments (B.rid G.P) fun a => (v a).map (·.2),
      (s.put run (.bound (B.rid G.P))).store (B.rid G.P) (.committed B.t fun a => (v a).map fun v => (v.1, v.2.1)))
  else pure (.dropped, s.put run .idle)
theorem real_toss {s : State E} {t y own L o} (sec : s.secrets = G.sec i) (e : s.run run = .coinOpened t y (G.P.tid t) own L)
    (ok : On (· ∈ t.signers) o ∧ o i = some own) (full : On (· ∈ t.signers) L) :
    eval (G.code i) (stepWith s run (.coinOpeners o) z) = (G.D.tossed G.P t L o).elim (.dropped, s.put run .idle)
      (fun B => eval (G.code i) (G.commits i s run y B)) ∧
    ∀ B ∈ G.D.tossed G.P t L o, .batch (G.P.tid B.t) B.L B.coin ∈ hashes (G.code i) (stepWith s run (.coinOpeners o) z) ∧
      (∀ b ∈ B.blocks, .block b ∈ hashes (G.code i) (stepWith s run (.coinOpeners o) z)) ∧
      .blocks (G.F.hash (.batch (G.P.tid B.t) B.L B.coin)) (B.blocks.map fun b => G.F.hash (.block b)) ∈
        hashes (G.code i) (stepWith s run (.coinOpeners o) z) := by
  have op := G.eval_openAll i t.signers (.coin (G.P.tid t)) Prod.fst (commit := fun j o => oracle (.coinCommit (G.P.tid t) j o))
    (fun _ _ => rfl) (fun k u => (full k).2 u) o
  simp only [stepWith, step, e, sec]
  erw [if_neg (not_not.2 ok)]
  rw [eval_bind, hashes_bind, op]
  unfold Data.tossed
  dsimp only
  split_ifs with all
  swap; · exact ⟨rfl, nofun⟩
  have pieces : (t.signers.sort.map fun j => (if j ∈ t.signers then some ((G.D.passes (.coin (G.P.tid t) j) ((L j).getD 0)
      ((o j).getD 0)).getD 0).1 else none).getD 0) = t.signers.sort.map fun j =>
      ((G.D.passes (.coin (G.P.tid t) j) ((L j).getD 0) ((o j).getD 0)).getD 0).1 :=
    List.map_congr_left fun j u => by rw [if_pos ((mem_sort _).1 u)]; rfl
  dsimp only
  rw [pieces]
  generalize (t.signers.sort.map fun j => ((G.D.passes (.coin (G.P.tid t) j) ((L j).getD 0) ((o j).getD 0)).getD 0).1) = p
  have coin : eval (G.code i) (oracle (.coin (G.P.tid t) L p)) = G.D.ground (.coin (G.P.tid t, L, p)) := rfl
  refine ⟨?_, ?_⟩
  · simp only [eval_bind, coin, eval_streams, eval_mapM, eval_hash, Option.elim_some]; rfl
  · rintro _ ⟨⟩
    refine ⟨List.mem_append_left _ (hashed_later _ (hashed_later _ (hashed_first _ (hashed_hash _)))),
      fun b u => List.mem_append_left _ (hashed_later _ (hashed_later _ (hashed_later _ (hashed_first _ (hashed_mapM ?_ (hashed_hash _)))))),
      List.mem_append_left _ (hashed_later _ (hashed_later _ (hashed_later _ (hashed_later _ (hashed_first _ ?_)))))⟩
    · rw [coin, eval_streams]; exact u
    · rw [coin, eval_streams, eval_mapM]; exact hashed_hash _
/-- The commitments to w, attempt by attempt. -/
theorem fix_run (keeps : Keeps) {l A} (apart : Apart G.F l) (low : G.Low l A m γ) (free : m.Free i) {B : Fixed E} {y}
    (bound : m.bound i B = some y) (new : ∀ a, (m.tries i B a).fixed = none) :
    let v (a : Attempt) := B.blocks[a.val / 7]?.map fun b => (b, G.D.fixes G.κ G.P ⟨i, y, B, a, b⟩)
    let r := go G.below (along (fun a => B.blocks[a.val / 7]?) fun a b => Option.map (b, ·) <$> wide (.fix i B a)) (m, γ)
    r.1 = v ∧ G.Low l A r.2.1 r.2.2 ∧ Grows m r.2.1 ∧ ∃ t', r.2.1 = { m with tries := t' } ∧ ∀ j B' a, t' j B' a =
      if j = i ∧ B' = B then { m.tries j B' a with fixed := (v a).map fun f => (f.1, f.2.1) } else m.tries j B' a := by
  intro v r
  have := go_each G.below (f := fun a : Attempt => (B.blocks[a.val / 7]?).elim (pure none) fun b => Option.map (b, ·) <$> wide (.fix i B a))
    (v := v) (fun k u => G.Low l A u.1 u.2 ∧ Grows m u.1 ∧ ∃ t', u.1 = { m with tries := t' } ∧ ∀ j B' a, t' j B' a =
      if j = i ∧ B' = B ∧ a.val < k then { m.tries j B' a with fixed := (v a).map fun f => (f.1, f.2.1) } else m.tries j B' a)
    (s := (m, γ)) ⟨low, .refl m, m.tries, rfl, fun _ _ _ => (if_neg fun c => Nat.not_lt_zero _ c.2.2).symm⟩
    fun a ⟨m₁, γ₁⟩ ⟨h1, h2, t', h3, h4⟩ => by
      dsimp only at h1 h2 h3
      subst h3
      have here : t' i B a = m.tries i B a := (h4 ..).trans (if_neg fun c => lt_irrefl _ c.2.2)
      cases q : B.blocks[a.val / 7]? with
      | none =>
        refine ⟨by simp only [v, q]; rfl, h1, h2, t', rfl, fun j B' a' => (h4 ..).trans ?_⟩
        by_cases c : j = i ∧ B' = B ∧ a' = a
        · obtain ⟨rfl, rfl, rfl⟩ := c
          rw [if_neg fun c => lt_irrefl _ c.2.2, if_pos ⟨rfl, rfl, Nat.lt_succ_self _⟩]
          simp only [v, q, Option.map_none, ← new a']
        · exact if_congr (and_congr_right fun a1 => and_congr_right fun a2 =>
            ⟨Nat.lt_succ_of_lt, fun l => lt_of_le_of_ne (Nat.le_of_lt_succ l) fun e => c ⟨a1, a2, Fin.ext e⟩⟩) rfl rfl
      | some b =>
        obtain ⟨⟨y', a1, a2⟩, -⟩ := low.good.slots.bound bound
        have len := (List.getElem?_eq_some_iff.1 q).1
        rw [(low.good.slots.toss a1 a2).2.2] at len
        obtain ⟨k, hk⟩ := handle_some (k := some (Attempt.position a)) (n := y'.no + a / 7)
          (by have := (low.good.slots.fit a1).2.2.1; have := low.good.slots.cap; omega)
        have e := ans_fix G.D G.κ G.P { m with tries := t' } γ₁ i B a bound a1 q hk free ((congrArg Try.fixed here).trans (new a))
        have lo := keeps _ G l A _ γ₁ (.fix i B a) apart h1 trivial
        have gr := h1.good.grows (G.ask_step _ γ₁ (.fix i B a))
        have gw := (G.go_wide (.fix i B a) _ γ₁).trans e
        simp only [Option.elim_some, go_map]
        erw [gw]
        rw [ask, e] at lo gr
        refine ⟨by simp only [v, q]; rfl, lo, grows_trans h2 gr, _, rfl, fun j B' a' => (Memory.put_tries ..).trans ?_⟩
        by_cases c : j = i ∧ B' = B ∧ a' = a
        · rw [if_pos c]
          obtain ⟨rfl, rfl, rfl⟩ := c
          rw [if_pos ⟨rfl, rfl, Nat.lt_succ_self _⟩]
          simp only [v, q, here, Option.map_some]
        · rw [if_neg c]
          exact (h4 ..).trans (if_congr (and_congr_right fun a1 => and_congr_right fun a2 =>
            ⟨Nat.lt_succ_of_lt, fun l => lt_of_le_of_ne (Nat.le_of_lt_succ l) fun e => c ⟨a1, a2, Fin.ext e⟩⟩) rfl rfl)
  obtain ⟨a, b, c, t', d, e⟩ := this
  exact ⟨a, b, c, t', d, fun j B' x => (e ..).trans (if_congr (and_congr_right fun _ => and_iff_left x.2) rfl rfl)⟩
theorem toss_step {t y tid own L o} (S : G.Starts s h m γ i run x₀ (.coinOpeners o) z)
    (e : (h.state i).run run = .coinOpened t y tid own L) : G.Ends s h m γ i run x₀ (.coinOpeners o) z := by
  obtain ⟨rfl, full, no, c, slot⟩ := S.link.listed _ _ _ _ _ _ e
  have f : (G.fill i (h.state i)).run run = .coinOpened t y (G.P.tid t) own L := by rw [fill_run, e]; rfl
  have mine : y ∈ runString ((h.state i).run run) := by rw [e]; rfl
  by_cases ok : On (· ∈ t.signers) o ∧ o i = some own
  swap
  · refine S.stop ?_ ?_ S.low (.refl ..) rfl rfl rfl rfl mine fun _ _ => rfl
    · simp only [thin, e]; rw [S.id, if_pos ok]; rfl
    · simp only [stepWith, step, f]; exact congrArg _ (if_pos ok)
  obtain ⟨real, hashed⟩ := real_toss (z := z) (fill_sec i _) f ok full
  have a := ans_toss G.D G.κ G.P m γ i y o slot S.free
  have good := S.rel.low.good
  have low := S.keeps _ G _ _ m γ (.toss i y o) S.apart S.low trivial
  have g := good.grows (G.ask_step m γ (.toss i y o))
  rw [ask, a] at low g
  cases q : G.D.tossed G.P t L o with
  | none =>
    rw [q] at real a
    refine S.stop ?_ real S.low (.refl ..) rfl rfl rfl rfl mine fun _ _ => rfl
    simp only [thin, e]; rw [S.id, if_neg (not_not.2 ok), go_bind, go_wide, ask, a]; rfl
  | some B =>
    obtain ⟨h1, h2, h3⟩ := hashed B q
    have bt : B.t = t := by unfold Data.tossed at q; dsimp only at q; split_ifs at q; cases q; rfl
    rw [q] at real a low g
    simp only [Option.elim_some] at real a low g
    have only : Only i m { m with slot := update m.slot i (update (m.slot i) y (some ⟨t, no, c, some L, some B⟩)) } :=
      ⟨g, rfl, rfl, fun j n => ⟨update_of_ne n .., rfl, rfl⟩⟩
    have none' : (G.fill i (h.state i)).batch (B.rid G.P) = none ↔ (h.state i).batch (B.rid G.P) = none := by
      rw [fill_batch, Option.map_eq_none_iff]
    by_cases pass : (∀ b ∈ B.blocks, E.passes b) ∧ (h.state i).batch (B.rid G.P) = none
    swap
    · refine S.stop ?_ (real.trans ?_) low only rfl rfl rfl rfl mine fun _ n => slot_ne n
      · simp only [thin, e]; rw [S.id, if_neg (not_not.2 ok), go_bind, go_wide, ask, a]; dsimp only; rw [if_neg pass]; rfl
      · rw [commits, if_neg fun u => pass ⟨u.1, none'.1 u.2⟩]; rfl
    have apart (B') (u : (m.bound i B').isSome) : B'.rid G.P ≠ B.rid G.P := fun v => S.link.bound B' u (v ▸ pass.2)
    have fresh (a) : (m.tries i B a).fixed = none := by
      cases v : (m.tries i B a).fixed with
      | none => rfl
      | some p => exact absurd rfl (apart B (good.chain.fixed v).1)
    have unasked (a) : (m.tries i B a).asked = none := by
      cases v : (m.tries i B a).asked with
      | none => rfl
      | some p => obtain ⟨-, -, -, ⟨u, w, -⟩, -⟩ := good.chain.asked v; simpa [fresh] using (Wide.at'_data w).2.2.2.2
    generalize hm : ({ m with slot := update m.slot i (update (m.slot i) y (some ⟨t, no, c, some L, some B⟩)) } : Memory E) = m₁
      at a low g only
    have slot₁ : m₁.slot i y = some ⟨t, no, c, some L, some B⟩ := hm ▸ slot_self
    have free₁ : m₁.Free i := hm ▸ S.free
    have b := ans_bind G.D G.κ G.P m₁ γ i y
    simp only [slot₁, Option.bind_some, Option.elim_some] at b
    rw [if_pos ⟨free₁, pass.1, hm ▸ apart⟩] at b
    have low₂ := S.keeps _ G _ _ m₁ γ (.bind i y) S.apart low (by
      rintro _ u _ v
      cases slot₁.symm.trans u; cases v
      exact ⟨bt ▸ (S.low.tasks t (good.slots.fit slot).2.2.2).1, S.hashed h1, fun b u => S.hashed (h2 b u), S.hashed h3⟩)
    have g₂ := low.good.grows (G.ask_step m₁ γ (.bind i y))
    rw [ask, b] at low₂ g₂
    obtain ⟨r1, r2, r3, t', r4, r5⟩ := fix_run (i := i) (B := B) (y := y) S.keeps S.apart low₂ free₁
      (by simp only [update_self]) (hm ▸ fresh)
    generalize hr : go G.below (along (fun a => B.blocks[a.val / 7]?) fun a b => Option.map (b, ·) <$> wide (.fix i B a)) _ = r at r1 r2 r3 r4
    obtain ⟨v, m₃, γ₃⟩ := r
    dsimp only at r1 r2 r3 r4
    have gr := grows_trans (grows_trans g g₂) r3
    subst hm r4
    dsimp only at r5
    have keep {j B' a} (n : ¬ (j = i ∧ B' = B)) : t' j B' a = m.tries j B' a := (r5 ..).trans (if_neg n)
    have here (a) : t' i B a = { m.tries i B a with fixed := (v a).map fun f => (f.1, f.2.1) } := r1 ▸ (r5 ..).trans (if_pos ⟨rfl, rfl⟩)
    have cases (B' a) : (t' i B' a).asked = (m.tries i B' a).asked ∧ (t' i B' a).closed = (m.tries i B' a).closed := by
      by_cases n : B' = B
      · subst n; rw [here]; exact ⟨rfl, rfl⟩
      · rw [keep fun u => n u.2]; exact ⟨rfl, rfl⟩
    have took' (j B' a) : (t' j B' a).asked = (m.tries j B' a).asked := by
      by_cases n : j = i
      exacts [n ▸ (cases B' a).1, by rw [keep fun u => n u.1]]
    let s' := ((h.state i).put run (.bound (B.rid G.P))).store (B.rid G.P) (.committed t fun a => (v a).map fun v => (⟨y, v.1, 0, 0⟩, v.2.1))
    have now : s'.run run = .bound (B.rid G.P) := put_self ..
    refine S.ends (out := .commitments (B.rid G.P) fun a => (v a).map (·.2)) (s' := s') (g' := { noting h.notes i run (.coinOpeners o) z with
        fixed := update h.notes.fixed i (update (h.notes.fixed i) (B.rid G.P) (some B))
        tries := (List.finRange 56).map (i, B, ·) ++ h.notes.tries })
      (by simp only [thin, e]; rw [S.id, if_neg (not_not.2 ok), go_bind, go_wide, ask, a]; dsimp only
          rw [if_pos pass, go_bind, go_wide, ask, b, go_bind]; dsimp only; rw [hr]; rfl)
      (real.trans ?_) rfl r2 (S.rel.tidy.keep good gr rfl rfl fun _ _ _ => by rw [took, took, took'])
      ⟨gr, rfl, rfl, fun j n => ⟨update_of_ne n .., update_of_ne n .., funext₂ fun _ _ => keep fun u => n u.1⟩⟩ rfl
      (fun j n => update_of_ne n ..) ⟨List.subset_append_right .., fun B' a u => ?_⟩
      ⟨List.Subset.refl _, fun B' a W u => S.rel.views i B' a W (by rw [took, ← took']; exact u)⟩ (.inl rfl) (fun y' u => .inl ?_) nofun
      (S.link.change (run := run) (S.sub ..) hashed_sub gr (fun _ => put_ne _ _) (by rw [now]; trivial)
        (fun r n y' u => ⟨slot_ne (S.link.other mine n u), by rw [now]; nofun⟩) (by rw [now]; nofun) (by rw [now]; nofun)
        (fun B' u => ⟨funext fun a => keep fun w => apart B' u (w.2 ▸ rfl), ?_⟩) (fun B' u => ?_) (fun d t' k w => ?_) fun d t' view x k w => .inl ?_)
      (fun B' a _ u => .inl ((cases B' a).1 ▸ u)) fun B' a _ u => .inl ((cases B' a).2 ▸ u)
    · rw [commits, if_pos ⟨pass.1, none'.2 pass.2⟩, ← fill_store, ← fill_put, eval_bind, eval_forEach, r1]
      simp only [eval_commitW]
      simp only [eval_pure, fillBatch, Option.map_map, bt]; rfl
    · by_cases n : B' = B
      · exact List.mem_append_left _ (List.mem_map.2 ⟨a, List.mem_finRange a, n ▸ rfl⟩)
      · exact List.mem_append_right _ (S.rel.tries i B' a (keep (a := a) (fun u => n u.2) ▸ u))
    · by_cases n : y' = y
      exacts [n ▸ Option.isSome_of_mem slot, slot_ne (f := m.slot) n ▸ u]
    · simp only [update_self, update_of_ne (apart B' u)]
    · by_cases n : B'.rid G.P = B.rid G.P
      · rw [n, store_self]; nofun
      · rw [store_ne _ _ n]
        refine S.link.bound B' ?_
        have : update m.bound i (update (m.bound i) B (some y)) i B' = m.bound i B' := by
          rw [update_self, update_of_ne fun v : B' = B => n (by rw [v])]
        exact this ▸ u
    · by_cases n : d = B.rid G.P
      · subst n
        rw [store_self] at w; cases w
        refine .inr ⟨B, ?_, y, ?_, rfl, bt.symm, fun a => ⟨?_, (cases B a).1.trans (unasked a)⟩⟩
        · simp only [update_self]; rfl
        · simp only [update_self]; rfl
        · show _ = (t' i B a).fixed.map _; rw [here, Option.map_map]; rfl
      · rw [store_ne _ _ n] at w; exact .inl w
    · by_cases n : d = B.rid G.P
      · rw [n, store_self] at w; cases w
      · rwa [store_ne _ _ n] at w
end World
set_option maxHeartbeats 1600000 in
theorem batch_steps : Stepped fun r x => ¬ Signing r x := fun E G s h m γ i run x₀ x z S n => by
  have f := World.fill_run (G := G) i (h.state i) run
  cases e : (h.state i).run run <;> cases x <;> rw [e] at n f <;> first
    | exact (n trivial).elim
    | exact World.start_step S e
    | exact World.reveal_step S e
    | exact World.toss_step S e
    | exact World.bodies_step S e
    | exact S.refuse (by simp only [thin, e]) (by simp only [stepWith, step, f, World.fillRun])
end Graupel.Falls.Mirror
