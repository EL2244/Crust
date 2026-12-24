import Refine.MoulinMajorityFull.Proof.BatchCoordinatorRules
import Refine.MoulinMajorityFull.Proof.BatchSetupPre
import Refine.MoulinMajorityFull.Proof.BatchSetupRules
import Refine.MoulinMajorityFull.Proof.LinkK1Data
import MoulinMajority.Proof.PostPut
open Rust
open moulin_majority_full.key_share moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem setup_meets {x : link.Link} {H : Here G} (hx : LinkIs x H .early) (_hn : H.l.n = 0) (_hb : H.bare = false)
    (hhost : x.line.host.isSome) (hshort : ShortLine x.line) (htr : H.l.task.attempts ≠ 0) (hle : H.l.task.attempts ≤ 32)
    (hnt : NoTargets H)
    (d : Duty G) (hdk : d.keys = H.keys) (task1 : task.Task) (ht : task1.attempts.val = H.l.task.attempts)
    {R₀ : ℕ} {no : ℕ → ℕ} (hR : Audit.Rounders x.quorum.val R₀ no) (hrd : (x.place.val < R₀) ↔ H.l.party ∈ H.l.task.rounders)
    (record1 : KeyShare) {k : Moulin.Proof.Class} (hcls : Committee.params record1.committee ⦃ n => n.val = Draw.classNo k ⦄) (h32 : k = .c32)
    {β γ : Type} {f : Unit → Run G β} {R : core.result.Result γ End → link.Link → β × Here G → Prop}
    {Kc : Params → alloc.vec.Vec U8 → secret.Secret (alloc.vec.Vec U8) → link.Link →
      Result (core.result.Result γ End × link.Link)}
    (hk : ∀ (c : Params) (nonce : alloc.vec.Vec U8) (seeds : secret.Secret (alloc.vec.Vec U8)) (l' : Line) (u : MoulinMajority.Stream),
      ClassReads c k → bytes nonce.val = u.read 0 64 → nonce.val.length = 64 →
      bytes seeds.val = (setupState d H (u, 0, [])).seeds.flatten → ShortLine l' →
      LinkIs { x with line := l' } (setupState d H (u, 0, [])) .early →
      Meets X.toTables (·.line) endKind (Kc c nonce seeds { x with line := l' }) ((f ()).run (setupState d H (u, 0, []))) l' R) :
    Meets X.toTables (·.line) endKind (setupPre x task1 record1 Kc) ((setup X.K d >>= f).run H) x.line R := by
  obtain ⟨n, en, hnv⟩ := spec_imp_exists hcls
  obtain ⟨oc, eo, c, rfl, hc⟩ := spec_imp_exists (Coordinator.named_class k n hnv h32)
  have htg : ∀ i ∈ (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party),
      X.K.key (d.hostKey i) := by
    intro i hi
    obtain ⟨f, hf, hi⟩ := List.mem_flatMap.1 hi
    rw [hnt f (List.mem_filter.1 hf).1 (by simpa using (List.mem_filter.1 hf).2)] at hi
    cases hi
  have htt : task1.attempts.val ≤ 32 := by rw [ht]; exact hle
  rcases hfr : Line.fresh x.line 2 with ⟨a0, L1⟩
  have hfr' : Line.fresh x.line (if H.l.task.attempts = 0 then 0 else 2) = (a0, L1) := by rw [if_neg htr]; exact hfr
  have hL1s : ShortLine L1 := by have := shortLine_fresh (pu := 2) x.line hshort; rwa [hfr] at this
  by_cases hy : ∃ y, a0 = some (.fresh (some y))
  ·
    obtain ⟨y, rfl⟩ := hy
    obtain ⟨nonce, seeds, hcode, hn1, hl1, hs1⟩ := setupPre_ok x task1 record1 en eo (L1 := L1) hhost hfr hR hx.group.kind ht htt Kc
    have he1 : exec X.toTables ((setup X.K d).run H).run x.line =
        (.ok (.ok ((), setupState d H (X.toTables.source y, 0, []))), L1) := by
      have := (setup_ends X.toTables X.K d H x.line L1 L1 y y hfr' (fun h => absurd h htr) htg).1
      rwa [if_neg htr, setupH_batch X.K d H _ _ htr hnt] at this
    refine meets_of_ok hcode ?_
    rw [StateT.run_bind]
    refine meets_exec_bind' he1 ?_
    refine hk c nonce seeds L1 _ hc hn1 hl1 ?_ hL1s ?_
    · rw [hs1]
      simp only [setupState, ← hrd]
      rw [← read_flatten (X.toTables.source y) 0]
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hx
      exact ⟨h1, h2, by simpa [setupState, hdk] using h3, h4, h5, h6, h7, (fun e => by cases e), h9,
        (fun e => by cases e), h11, (fun e => by cases e)⟩
  ·
    have ha : ∀ y, a0 ≠ some (.fresh (some y)) := fun y e => hy ⟨y, e⟩
    rw [setupPre_err x task1 record1 en eo (L1 := L1) hhost hfr ha Kc]
    rw [StateT.run_bind]
    by_cases hn : a0 = some (.fresh none)
    · subst hn
      exact meets_exec_halt (setup_source X.toTables X.K d H x.line L1 hfr').1 ⟨_, _, rfl, rfl, by simp [endKind]⟩
    · have hst : ∀ y, a0 ≠ some (.fresh y) := fun y e => by
        rcases y with _ | y
        · exact hn e
        · exact ha y e
      exact meets_exec_stop (setup_stop1 X.toTables X.K d H x.line L1 a0 hfr' hst) ⟨_, _, rfl, rfl, .source, by simp [endKind]⟩

end Refine.MoulinMajorityFull.Batch
