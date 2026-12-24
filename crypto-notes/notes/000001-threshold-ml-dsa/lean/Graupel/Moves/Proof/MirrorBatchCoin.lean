import Graupel.Moves.Proof.MirrorBatchBase
/-! # Across resharing: the steps B1 and B2, and the step on the bodies -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror.World
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Setting Memory At Live Content Fixed Seeds Handle Slot handle Grows)
variable {E : Evaluator} {L : Line} {kem : Kem} {G : World E L kem} {Γ : Ghost L} {s : Left G.F} {t : G.Right} {i : Seat L} {run : ℕ}
  {x₀ : Input' L kem} {z : Seed} {p : State E}

theorem start_step {k} (S : G.Begins Γ s t i run x₀ z (.start k) p) (e : p.run run = .idle) : G.Ends Γ s t i run x₀ z := by
  let w := t.who i p
  have f : (G.fill w p).run run = .idle := by rw [fill_run, e]; rfl
  obtain ⟨hT, hN⟩ : p.secrets.T = L.t i.1 ∧ p.secrets.N = L.n i.1 := by obtain ⟨_, q⟩ := S.secrets; rw [q]; exact ⟨rfl, rfl⟩
  by_cases c : i.2 ∈ k.signers ∧ L.t i.1 ≤ #k.signers ∧ ∀ j ∈ k.signers, j.val < L.n i.1
  swap
  · refine S.refuse ?_ ?_
    · simp only [thin, e, S.id, hT, hN]; exact if_neg c
    · simp only [stepWith, show (G.fill (t.who i p) p).run run = _ from f]; exact if_neg c
  let tid := G.P.tid (w.job k); let o := G.D.opC i.1 i.2 z tid; let y := (G.D.seal (.coin tid i.2) o).1
  have code : stepWith (G.fill (t.who i p) p) run (.start k) z = (do
      let tid ← hash (.task (G.sec w).handle k)
      let o ← coins (G.sec w) z .coinOpener ⟨tid, 0, 0⟩; let c ← oracle (.coinCommit tid (G.sec w).id o)
      pure (.coinCommitment c.1, (G.fill w p).put run (.coinCommitted k z tid o c.1))) := by
    simp only [stepWith, show (G.fill (t.who i p) p).run run = _ from f]; exact if_pos c
  have real : eval (G.code s.v i) (stepWith (G.fill (t.who i p) p) run (.start k) z) =
      (.coinCommitment y, G.fill w (p.put run (.coinCommitted k z tid 0 y))) := by
    have q := G.eval_coins S.own z .coinOpener ⟨tid, 0, 0⟩
    rw [code, ← fill_put, eval_bind, eval_hash, eval_bind]
    erw [q]
    rfl
  have read : .prf i.2 (.coins i.2 z .coinOpener ⟨tid, 0, 0⟩) ∈ asked (G.code s.v i) (stepWith (G.fill (t.who i p) p) run (.start k) z) :=
    code ▸ called_later _ (called_first _ (List.mem_singleton_self _))
  have began : z ∈ begun (G.code s.v i) (stepWith (G.fill (t.who i p) p) run (.start k) z) := List.mem_filterMap.2 ⟨_, read, rfl⟩
  have new := S.fresh began i.2
  have room : t.m.next + k.extra < caps.blocks := by
    have a := S.steps.2.1.1; have b := S.rel.signs.next
    obtain rfl := input_start S.input
    simp only [blocks, Log.add, List.map_cons, List.sum_cons] at a b
    show _ < 2 ^ 64; omega
  obtain ⟨h, hk⟩ := handle_some (k := none) (n := t.m.next) (by omega)
  obtain ⟨v', t1, t2, t3, t4⟩ := S.tools.coined _ _ _ G _ _ _ _ _ _ _ _ i (rolled t.h.log t.h.roll x₀).1 (t.h.marks.holds i) z _ _
    S.seated S.mid (S.used read)
  have a := G.ans_coin t.m t.b i.2 z (w.job k)
  simp only [hk] at a
  rw [if_pos ⟨S.free, S.named, new, c.1, c.2.1, room⟩] at a
  have mid := t2.ask S.tools S.apart (.coin i.2 z (w.job k)) ⟨S.task (S.hashed (code ▸ hashed_first _ (hashed_hash _))), c.2.2⟩
  have g := S.rel.low.good.grows (G.ask_step t.m t.b (.coin i.2 z (w.job k)))
  rw [a] at mid g
  refine S.quiet (by simp only [thin, e]; rw [S.id, hT, hN, if_pos c, go_bind]; erw [t1]; rw [go_map, go_wide]; erw [a]; rfl) real rfl mid t3
    (code ▸ only_bind (only_hash _) (only_bind (only_coins (t4 _ _)) (only_bind (only_oracle _) (only_pure _))))
    ⟨g, fun _ => rfl, rfl, rfl, slots_set rfl (new ▸ nofun), fun _ _ _ => ⟨rfl, rfl⟩⟩ rfl rfl (.inr ⟨k, rfl, rfl⟩) (fun y' u => ?_)
    (S.link.change (run := run) (G.added_sub ..) S.hashed_sub g rfl (fun _ => put_ne _ _) (by rw [put_self]; trivial) (fun r _ y' u => ?_)
      (by rw [put_self]; rintro _ _ _ _ _ ⟨⟩; exact ⟨rfl, _, slot_self⟩) (by rw [put_self]; nofun)
      (fun _ _ _ => ⟨rfl, rfl⟩) S.link.bound (fun _ _ _ => .inl) fun _ _ _ _ _ => .inl)
  · by_cases q : y' = z
    · exact .inr ⟨q, began, t4⟩
    · exact .inl (slot_ne (f := t.m.slot) q ▸ u)
  · have q : y' ≠ z := fun q => by have := S.link.slot u; rw [q] at this; exact nomatch new ▸ this
    exact ⟨slot_ne q, by rw [put_self]; exact fun v => q (Option.some.inj v).symm⟩
theorem reveal_step {k y tid o c l} (S : G.Begins Γ s t i run x₀ z (.coinCommitments l) p) (e : p.run run = .coinCommitted k y tid o c) :
    G.Ends Γ s t i run x₀ z := by
  have f : (G.fill (t.who i p) p).run run = .coinCommitted k y tid (G.D.opC i.1 i.2 y tid) c := by rw [fill_run, e]; rfl
  have own : y ∈ runString (p.run run) := by rw [e]; rfl
  by_cases ok : On (· ∈ k.signers) l ∧ l i.2 = some c
  swap
  · have code : stepWith (G.fill (t.who i p) p) run (.coinCommitments l) z = pure (.dropped, (G.fill (t.who i p) p).put run .idle) := by
      simp only [stepWith, step, f]; exact if_neg ok
    refine S.stop ?_ (by rw [code]; rfl) S.mid (code ▸ only_pure _) (.refl ..) rfl rfl rfl rfl own fun _ _ => rfl
    simp only [thin, e]; rw [S.id, if_neg ok]; rfl
  obtain ⟨rfl, no, slot⟩ := S.link.coin _ _ _ _ _ _ e
  let job := (t.who i p).job k
  change t.m.slot i.2 y = some ⟨job, no, c, none, none⟩ at slot
  have good := S.rel.low.good
  obtain ⟨h, hk⟩ := handle_some (k := none) (n := no) (by have := (good.slots.fit slot).2.2.1; have := good.slots.cap; dsimp only at *; omega)
  have shut : ¬ t.m.opened h := fun u => ((good.seals.coin slot hk).2.2 u).elim nofun S.free.2
  have a := G.ans_reveal t.m t.b i.2 y l
  simp only [slot, hk] at a
  rw [if_pos ⟨S.free, trivial, shut, ok⟩] at a
  have mid := S.mid.ask S.tools S.apart (.reveal i.2 y l) trivial
  have g := good.grows (G.ask_step t.m t.b (.reveal i.2 y l))
  rw [a] at mid g
  have code : stepWith (G.fill (t.who i p) p) run (.coinCommitments l) z = pure (.coinOpener (G.D.opC i.1 i.2 y (G.P.tid job)),
      (G.fill (t.who i p) p).put run (.coinOpened k y (G.P.tid job) (G.D.opC i.1 i.2 y (G.P.tid job)) l)) := by
    simp only [stepWith, step, f]; exact if_pos ok
  refine S.quiet (out := .coinOpener (G.D.opC i.1 i.2 y (G.P.tid job)))
    (s' := p.put run (.coinOpened k y (G.P.tid job) (G.D.opC i.1 i.2 y (G.P.tid job)) l))
    (by simp only [thin, e]; rw [S.id, if_pos ok, go_map, go_wide, a]; rfl) (by rw [code, ← fill_put]; rfl) rfl mid (List.Subset.refl _)
    (code ▸ only_pure _) ⟨g, fun _ => rfl, rfl, rfl, slots_set rfl (fun _ u => by cases slot.symm.trans u; rfl), fun _ _ _ => ⟨rfl, rfl⟩⟩
    rfl rfl (.inl rfl) (fun y' u => .inl ?_)
    (S.link.change (run := run) (G.added_sub ..) S.hashed_sub g rfl (fun _ => put_ne _ _) (by rw [put_self]; trivial) (fun r n y' u => ?_)
      (by rw [put_self]; nofun) (by rw [put_self]; rintro _ _ _ _ _ ⟨⟩; exact ⟨rfl, ok.1, _, _, slot_self⟩)
      (fun _ _ _ => ⟨rfl, rfl⟩) S.link.bound (fun _ _ _ => .inl) fun _ _ _ _ _ => .inl)
  · by_cases q : y' = y
    exacts [q ▸ Option.isSome_of_mem slot, slot_ne (f := t.m.slot) q ▸ u]
  · have q := S.link.other own n u
    exact ⟨slot_ne q, by rw [put_self]; exact fun v => q (Option.some.inj v).symm⟩
theorem bodies_step {rid x} (S : G.Begins Γ s t i run x₀ z (.bodies x) p) (e : p.run run = .bound rid) : G.Ends Γ s t i run x₀ z := by
  have f : (G.fill (t.who i p) p).run run = .bound rid := by rw [fill_run, e]; rfl
  by_cases b : ∃ k kept, p.batch rid = some (.committed k kept)
  swap
  · refine S.refuse ?_ ?_
    · simp only [thin, e]; split
      · rename_i q; exact (b ⟨_, _, q⟩).elim
      · rfl
    · simp only [stepWith, step, f, fill_batch]
      rcases q : p.batch rid with _ | _ | _ | _
      exacts [rfl, (b ⟨_, _, q⟩).elim, rfl, rfl]
  obtain ⟨k, kept, b⟩ := b
  have link (out) (Y : Batch E) (no : ∀ t k, Y ≠ .committed t k) (new : ∀ k view x' kept, Y = .ready k view x' kept →
      ∃ B ∈ t.h.notes.fixed i rid, ∃ y ∈ t.m.bound i.2 B, rid = B.rid G.P ∧ (t.who i p).job k = B.t ∧ view = G.P.F.hash (.bodies rid x') ∧
        .inl (.bodies rid x') ∈ G.hashed' s i run x₀ z ∧ ∀ a, ∀ j ∈ kept a, ∃ f ∈ (t.m.tries i.2 B a).fixed, j = ⟨y, f.1, 0, 0⟩ ∧
          (t.m.tries i.2 B a).asked = none ∧ On (· ∈ k.signers) (x' a).2 ∧ (x' a).2 i.2 = some f.2) :
      G.Link (t.who i p) (G.added s i run x₀ out) (G.hashed' s i run x₀ z) t.m ((p.put run .idle).store rid Y) (t.h.notes.fixed i) := by
    have idle : ((p.put run .idle).store rid Y).run run = .idle := put_self ..
    refine S.link.change (run := run) (G.added_sub ..) S.hashed_sub (.refl _) rfl (fun _ => put_ne _ _) (by rw [idle]; trivial)
      (fun _ _ _ _ => ⟨rfl, by rw [idle]; nofun⟩) (by rw [idle]; nofun) (by rw [idle]; nofun) (fun _ _ _ => ⟨rfl, rfl⟩) (fun B v u => ?_)
      (fun d t k q => .inl ?_) fun d t view x' k q => ?_
    all_goals first | by_cases c : d = rid | by_cases c : B.rid G.P = rid
    · rw [c, store_self]; nofun
    · rw [store_ne _ _ c]; exact S.link.bound B v u
    · rw [c, store_self] at q; exact (no _ _ (Option.some.inj q)).elim
    · rwa [store_ne _ _ c] at q
    · subst c; rw [store_self] at q; exact .inr (new _ _ _ _ (Option.some.inj q))
    · rw [store_ne _ _ c] at q; exact .inl q
  have fb : (G.fill (t.who i p) p).batch rid = some (G.fillBatch (t.who i p) rid (.committed k kept)) := by rw [fill_batch, b]; rfl
  have test (a) : (((kept a).map fun j => (G.kept (t.who i p) j.1.string rid k.signers a j.1.block, j.2)).elim ((x a).1 = 0)
      fun v => (x a).2 i.2 = some v.2) = (kept a).elim ((x a).1 = 0) fun v => (x a).2 i.2 = some v.2 := by cases kept a <;> rfl
  by_cases ok : ∀ a, On (fun j => j ∈ k.signers ∧ k.Has a) (x a).2 ∧ (kept a).elim ((x a).1 = 0) fun v => (x a).2 i.2 = some v.2
  swap
  · have code : stepWith (G.fill (t.who i p) p) run (.bodies x) z = pure (.dropped, ((G.fill (t.who i p) p).put run .idle).store rid .dropped) := by
      simp only [stepWith, step, f, fb, fillBatch]
      exact if_neg fun q => ok fun a => ⟨(q a).1, test a ▸ (q a).2⟩
    refine S.quiet (out := .dropped) (s' := (p.put run .idle).store rid .dropped) ?_ (by rw [code, ← fill_store, ← fill_put]; rfl) rfl S.mid
      (List.Subset.refl _) (code ▸ only_pure _) (.refl ..) rfl rfl (.inl rfl) (fun _ => .inl) (link _ _ nofun nofun)
    simp only [thin, e, b]; rw [S.id, if_neg ok]; rfl
  have code : stepWith (G.fill (t.who i p) p) run (.bodies x) z = (fun view => (.done, ((G.fill (t.who i p) p).put run .idle).store rid
      (.ready k view x fun a => ((kept a).map fun j => (G.kept (t.who i p) j.1.string rid k.signers a j.1.block, j.2)).map (·.1)))) <$>
      hash (.bodies rid x) := by
    simp only [stepWith, step, f, fb, fillBatch]
    exact if_pos fun a => ⟨(ok a).1, (test a).symm ▸ (ok a).2⟩
  obtain ⟨B, u, y, v, e1, e2, e3⟩ := S.link.committed _ _ _ b
  refine S.quiet (out := .done) (s' := (p.put run .idle).store rid (.ready k (G.P.F.hash (.bodies rid x)) x fun a => (kept a).map (·.1)))
    ?_ ?_ rfl S.mid (List.Subset.refl _) (code ▸ only_map _ (only_hash _)) (.refl ..) rfl rfl (.inl rfl) (fun _ => .inl) (link _ _ nofun ?_)
  · simp only [thin, e, b]; rw [S.id, if_pos ok]; rfl
  · rw [code, ← fill_store, ← fill_put, eval_map]
    simp only [fillBatch, Option.map_map]; rfl
  · rintro _ _ _ _ ⟨⟩
    refine ⟨B, u, y, v, e1, e2, rfl, S.hashed (code ▸ hashed_map _ (hashed_hash _)), fun a j q => ?_⟩
    obtain ⟨k', q', rfl⟩ := Option.map_eq_some_iff.1 q
    obtain ⟨r, fx, rfl⟩ := Option.map_eq_some_iff.1 ((e3 a).1.symm.trans q')
    have good := S.rel.low.good
    obtain ⟨⟨y', a1, a2⟩, -⟩ := good.slots.bound v
    have len := (List.getElem?_eq_some_iff.1 (good.chain.fixed fx).2).1
    rw [(good.slots.toss a1 a2).2.2, ← (good.slots.toss a1 a2).1, ← e2] at len
    have has : k.Has a := by unfold Task.Has; dsimp only at len; omega
    exact ⟨r, fx, rfl, (e3 a).2, fun j => ((ok a).1 j).trans (and_iff_left has), by simpa [q'] using (ok a).2⟩
end Graupel.Reshare.Moves.Mirror.World
