import Graupel.Adaptive.Whole.Proof.MirrorBatchBase
/-! # The steps B1 and B2, and the step on the bodies -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Setting Memory At Live Content Fixed Seeds Handle Slot handle Grows)
variable {E : Evaluator}

theorem handle_some {k n} (h : n < caps.blocks) : ∃ y : Handle, handle k n = some y := ⟨_, dif_pos h⟩
theorem slot_ne {f : Party → Seed → Option (Slot E)} {i z y z'} (n : z' ≠ z) : update f i (update (f i) z y) i z' = f i z' := by
  rw [update_self, update_of_ne n]
theorem slot_self {f : Party → Seed → Option (Slot E)} {i z y} : update f i (update (f i) z y) i z = y := by
  rw [update_self, update_self]
namespace World
variable {G : World E} {m : Memory E} {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N} {γ : Gate.Record} {i run x₀ z}
theorem start_step {t} (S : G.Starts s h m γ i run x₀ (.start t) z) (e : (h.state i).run run = .idle) :
    G.Ends s h m γ i run x₀ (.start t) z := by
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
theorem reveal_step {t y tid o c L} (S : G.Starts s h m γ i run x₀ (.coinCommitments L) z)
    (e : (h.state i).run run = .coinCommitted t y tid o c) : G.Ends s h m γ i run x₀ (.coinCommitments L) z := by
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
theorem bodies_step {rid x} (S : G.Starts s h m γ i run x₀ (.bodies x) z) (e : (h.state i).run run = .bound rid) :
    G.Ends s h m γ i run x₀ (.bodies x) z := by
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
end World
end Graupel.Falls.Mirror
