import Graupel.Adaptive.Keys.Proof.MirrorStepBase
import Graupel.Adaptive.Whole.Proof.MirrorBatch
/-! # The steps before signing, for any shares -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Setting Memory At Live Content Fixed Seeds Handle Slot Try handle Grows)
variable {E : Evaluator}
namespace World
variable {G : World E} {m : Memory E} {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N} {γ : Gate.Record} {i : Party} {run x₀ z}
theorem start_step' {t} (S : G.Begins s h m γ i run x₀ (.start t) z) (e : (h.state i).run run = .idle) :
    G.Stops s h m γ i run x₀ (.start t) z := by
  have f : (G.fill i (h.state i)).run run = .idle := by rw [fill_run, e]; rfl
  by_cases c : i ∈ t.signers ∧ G.T ≤ #t.signers ∧ ∀ k ∈ t.signers, k.val < G.N
  swap
  · refine S.refuse ?_ ?_
    · simp only [thin, e, S.id]; exact if_neg c
    · simp only [stepWith, f]; exact if_neg c
  let tid := G.P.tid t; let o := G.D.opC i z tid; let y := (G.D.seal (.coin tid i) o).1
  have code : stepWith (G.fill i (h.state i)) run (.start t) z = (do
      let tid ← hash (.task (G.sec i).handle t)
      let o ← coins (G.sec i) z .coinOpener ⟨tid, 0, 0⟩; let c ← oracle (.coinCommit tid (G.sec i).id o)
      pure (.coinCommitment c.1, (G.fill i (h.state i)).put run (.coinCommitted t z tid o c.1))) := by
    simp only [stepWith, f]; exact if_pos c
  have real : eval (G.code i) (stepWith (G.fill i (h.state i)) run (.start t) z) =
      (.coinCommitment y, G.fill i ((h.state i).put run (.coinCommitted t z tid 0 y))) := by
    rw [code, ← fill_put]
    simp only [eval_bind, eval_pure]
    erw [eval_coins]
    rfl
  have new : m.slot i z = none := by
    by_contra n
    have a1 : (s.g.state i).1.run run = .idle := S.rel.state i ▸ f
    have a2 : ((G.after s i run x₀ (.start t) z).2.g.state i).1.run run = .coinCommitted t z tid o y := by
      rw [after_self, S.rel.state, real, fill_run, put_self]; rfl
    have nd : (drawn G.F G.T G.N s.g (G.after s i run x₀ (.start t) z).2.g (.step i run x₀) ++ s.strings).Nodup := S.fresh
    simp only [drawn, a1, a2, List.singleton_append, List.nodup_cons] at nd
    exact nd.1 (S.rel.strings i z (Option.isSome_iff_ne_none.2 n)).1
  have room : m.next + t.extra < caps.blocks := by
    have a := S.steps.2.1.1; have b := S.rel.next
    obtain rfl := input_start S.input
    simp only [Adaptive.blocks, Log.add, List.map_cons, List.sum_cons] at a b
    show _ < 2 ^ 64; omega
  obtain ⟨k, hk⟩ := handle_some (k := none) (n := m.next) (by omega)
  have a := ans_coin G.D G.κ G.P m γ i z t
  simp only [hk] at a
  rw [if_pos ⟨S.free, new, c.1, c.2.1, room⟩] at a
  have low := S.keeps _ G _ _ m γ (.coin i z t) S.apart S.low ⟨S.hashed (code ▸ hashed_first _ (hashed_hash _)), c.2.2⟩
  have g := S.rel.low.good.grows (G.ask_step m γ (.coin i z t))
  rw [ask, a] at low g
  refine S.quiet (by simp only [thin, e]; rw [S.id, if_pos c, go_map, go_wide, ask, a]; rfl) real rfl low
    ⟨g, rfl, rfl, fun j n => ⟨update_of_ne n .., rfl, rfl⟩⟩ rfl rfl (.inr ⟨t, rfl, rfl⟩) (fun y' u => ?_) nofun
    (S.link.change (run := run) (S.sub ..) hashed_sub g (fun _ => put_ne _ _) (by rw [put_self]; trivial) (fun r _ y' u => ?_)
      (by rw [put_self]; rintro _ _ _ _ _ ⟨⟩; exact ⟨rfl, _, slot_self⟩) (by rw [put_self]; nofun)
      (fun _ _ => ⟨rfl, rfl⟩) S.link.bound (fun _ _ _ => .inl) fun _ _ _ _ _ => .inl)
  · by_cases q : y' = z
    · exact .inr ⟨q, e, _, _, _, _, put_self ..⟩
    · exact .inl (slot_ne (f := m.slot) q ▸ u)
  · have q : y' ≠ z := fun q => by simpa [q, new] using S.link.slot u
    exact ⟨slot_ne q, by rw [put_self]; exact fun v => q (Option.some.inj v).symm⟩
theorem reveal_step' {t y tid o c L} (S : G.Begins s h m γ i run x₀ (.coinCommitments L) z)
    (e : (h.state i).run run = .coinCommitted t y tid o c) : G.Stops s h m γ i run x₀ (.coinCommitments L) z := by
  have f : (G.fill i (h.state i)).run run = .coinCommitted t y tid (G.D.opC i y tid) c := by rw [fill_run, e]; rfl
  have own : y ∈ runString ((h.state i).run run) := by rw [e]; rfl
  by_cases ok : On (· ∈ t.signers) L ∧ L i = some c
  swap
  · refine S.stop ?_ ?_ S.low (.refl ..) rfl rfl rfl rfl own fun _ _ => rfl
    · simp only [thin, e]; rw [S.id, if_neg ok]; rfl
    · simp only [stepWith, step, f]; exact congrArg _ (if_neg ok)
  obtain ⟨rfl, no, slot⟩ := S.link.coin _ _ _ _ _ _ e
  have good := S.rel.low.good
  obtain ⟨k, hk⟩ := handle_some (k := none) (n := no) (by have := (good.slots.fit slot).2.2.1; have := good.slots.cap; dsimp only at *; omega)
  have shut : ¬ m.opened k := fun u => ((good.seals.coin slot hk).2.2 u).elim nofun S.free.2
  have a := ans_reveal G.D G.κ G.P m γ i y L
  simp only [slot, hk] at a
  rw [if_pos ⟨S.free, trivial, shut, ok⟩] at a
  have low := S.keeps _ G _ _ m γ (.reveal i y L) S.apart S.low trivial
  have g := good.grows (G.ask_step m γ (.reveal i y L))
  rw [ask, a] at low g
  refine S.quiet (out := .coinOpener (G.D.opC i y (G.P.tid t))) (s' := (h.state i).put run (.coinOpened t y (G.P.tid t) (G.D.opC i y (G.P.tid t)) L))
    (by simp only [thin, e]; rw [S.id, if_pos ok, go_map, go_wide, ask, a]; rfl)
    (by rw [← fill_put]; simp only [stepWith, step, f]; exact congrArg _ (if_pos ok)) rfl low
    ⟨g, rfl, rfl, fun j n => ⟨update_of_ne n .., rfl, rfl⟩⟩ rfl rfl (.inl rfl) (fun y' u => .inl ?_) nofun
    (S.link.change (run := run) (S.sub ..) hashed_sub g (fun _ => put_ne _ _) (by rw [put_self]; trivial) (fun r n y' u => ?_)
      (by rw [put_self]; nofun) (by rw [put_self]; rintro _ _ _ _ _ ⟨⟩; exact ⟨rfl, ok.1, _, _, slot_self⟩)
      (fun _ _ => ⟨rfl, rfl⟩) S.link.bound (fun _ _ _ => .inl) fun _ _ _ _ _ => .inl)
  · by_cases q : y' = y
    exacts [q ▸ Option.isSome_of_mem slot, slot_ne (f := m.slot) q ▸ u]
  · have q := S.link.other own n u
    exact ⟨slot_ne q, by rw [put_self]; exact fun v => q (Option.some.inj v).symm⟩
theorem bodies_step' {rid x} (S : G.Begins s h m γ i run x₀ (.bodies x) z) (e : (h.state i).run run = .bound rid) :
    G.Stops s h m γ i run x₀ (.bodies x) z := by
  have f : (G.fill i (h.state i)).run run = .bound rid := by rw [fill_run, e]; rfl
  by_cases b : ∃ t kept, (h.state i).batch rid = some (.committed t kept)
  swap
  · refine S.refuse ?_ ?_
    · simp only [thin, e]; split
      · rename_i q; exact (b ⟨_, _, q⟩).elim
      · rfl
    · simp only [stepWith, step, f, fill_batch]
      rcases q : (h.state i).batch rid with _ | _ | _ | _
      exacts [rfl, (b ⟨_, _, q⟩).elim, rfl, rfl]
  obtain ⟨t, kept, b⟩ := b
  have link (out) (Y : Batch E) (no : ∀ t k, Y ≠ .committed t k) (new : ∀ t view x' kept, Y = .ready t view x' kept →
      ∃ B ∈ h.notes.fixed i rid, ∃ y ∈ m.bound i B, rid = B.rid G.P ∧ t = B.t ∧ view = G.F.hash (.bodies rid x') ∧
        .bodies rid x' ∈ hashed' s i run x₀ (.bodies x) z ∧ ∀ a, ∀ k ∈ kept a, ∃ f ∈ (m.tries i B a).fixed, k = ⟨y, f.1, 0, 0⟩ ∧
          (m.tries i B a).asked = none ∧ On (· ∈ t.signers) (x' a).2 ∧ (x' a).2 i = some f.2) :
      G.Link (h.log.add (.step i run x₀ out (notes out))) (hashed' s i run x₀ (.bodies x) z) m i
        (((h.state i).put run .idle).store rid Y) (h.notes.fixed i) := by
    have idle : (((h.state i).put run .idle).store rid Y).run run = .idle := put_self ..
    refine S.link.change (run := run) (S.sub ..) hashed_sub (.refl m) (fun _ => put_ne _ _) (by rw [idle]; trivial)
      (fun _ _ _ _ => ⟨rfl, by rw [idle]; nofun⟩) (by rw [idle]; nofun) (by rw [idle]; nofun) (fun _ _ => ⟨rfl, rfl⟩) (fun B u => ?_)
      (fun d t k q => .inl ?_) fun d t view x' k q => ?_
    all_goals first | by_cases c : d = rid | by_cases c : B.rid G.P = rid
    · rw [c, store_self]; nofun
    · rw [store_ne _ _ c]; exact S.link.bound B u
    · rw [c, store_self] at q; exact (no _ _ (Option.some.inj q)).elim
    · rwa [store_ne _ _ c] at q
    · subst c; rw [store_self] at q; exact .inr (new _ _ _ _ (Option.some.inj q))
    · rw [store_ne _ _ c] at q; exact .inl q
  have fb : (G.fill i (h.state i)).batch rid = some (G.fillBatch i rid (.committed t kept)) := by rw [fill_batch, b]; rfl
  have test (a) : (((kept a).map fun k => (G.kept i k.1.string rid t.signers a k.1.block, k.2)).elim ((x a).1 = 0)
      fun v => (x a).2 i = some v.2) = (kept a).elim ((x a).1 = 0) fun v => (x a).2 i = some v.2 := by cases kept a <;> rfl
  by_cases ok : ∀ a, On (fun k => k ∈ t.signers ∧ t.Has a) (x a).2 ∧ (kept a).elim ((x a).1 = 0) fun v => (x a).2 i = some v.2
  swap
  · refine S.quiet (out := .dropped) (s' := ((h.state i).put run .idle).store rid .dropped) ?_ ?_ rfl S.low (.refl ..) rfl rfl (.inl rfl)
      (fun _ => .inl) nofun (link _ _ nofun nofun)
    · simp only [thin, e, b]; rw [S.id, if_neg ok]; rfl
    · rw [← fill_store, ← fill_put]
      simp only [stepWith, step, f, fb, fillBatch]
      exact congrArg _ (if_neg fun q => ok fun a => ⟨(q a).1, test a ▸ (q a).2⟩)
  have code : stepWith (G.fill i (h.state i)) run (.bodies x) z = (fun view => (.done, ((G.fill i (h.state i)).put run .idle).store rid
      (.ready t view x fun a => ((kept a).map fun k => (G.kept i k.1.string rid t.signers a k.1.block, k.2)).map (·.1)))) <$>
      hash (.bodies rid x) := by
    simp only [stepWith, step, f, fb, fillBatch]
    exact if_pos fun a => ⟨(ok a).1, (test a).symm ▸ (ok a).2⟩
  obtain ⟨B, u, y, v, e1, e2, e3⟩ := S.link.committed _ _ _ b
  refine S.quiet (out := .done) (s' := ((h.state i).put run .idle).store rid (.ready t (G.F.hash (.bodies rid x)) x fun a => (kept a).map (·.1)))
    ?_ ?_ rfl S.low (.refl ..) rfl rfl (.inl rfl) (fun _ => .inl) nofun (link _ _ nofun ?_)
  · simp only [thin, e, b]; rw [S.id, if_pos ok]; rfl
  · rw [code, ← fill_store, ← fill_put, eval_map]
    simp only [fillBatch, Option.map_map]; rfl
  · rintro _ _ _ _ ⟨⟩
    refine ⟨B, u, y, v, e1, e2, rfl, S.hashed (code ▸ hashed_map _ (hashed_hash _)), fun a k q => ?_⟩
    obtain ⟨k', q', rfl⟩ := Option.map_eq_some_iff.1 q
    obtain ⟨p, fx, rfl⟩ := Option.map_eq_some_iff.1 ((e3 a).1.symm.trans q')
    have good := S.rel.low.good
    obtain ⟨⟨y', a1, a2⟩, -⟩ := good.slots.bound v
    have len := (List.getElem?_eq_some_iff.1 (good.chain.fixed fx).2).1
    rw [(good.slots.toss a1 a2).2.2, ← (good.slots.toss a1 a2).1, ← e2] at len
    have has : t.Has a := by unfold Task.Has; omega
    exact ⟨p, fx, rfl, (e3 a).2, fun k => ((ok a).1 k).trans (and_iff_left has), by simpa [q'] using (ok a).2⟩
theorem toss_step' {t y tid own L o} (S : G.Begins s h m γ i run x₀ (.coinOpeners o) z)
    (e : (h.state i).run run = .coinOpened t y tid own L) : G.Stops s h m γ i run x₀ (.coinOpeners o) z := by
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
theorem batch_steps' : Followed fun r x => ¬ Signing r x := fun E G s h m γ i run x₀ x z S n => by
  have f := World.fill_run (G := G) i (h.state i) run
  cases e : (h.state i).run run <;> cases x <;> rw [e] at n f <;> first
    | exact (n trivial).elim
    | exact World.start_step' S e
    | exact World.reveal_step' S e
    | exact World.toss_step' S e
    | exact World.bodies_step' S e
    | exact S.refuse (by simp only [thin, e]) (by simp only [stepWith, step, f, World.fillRun])
end Graupel.Falls.Mirror
