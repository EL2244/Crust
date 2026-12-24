import Refine.MoulinMajorityFull.Proof.LinkK1Tail
import Refine.MoulinMajorityFull.Proof.StartSetup
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem exec_query_fresh_stop {pu : ℕ} (X : Tables) (L0 L1 : Line) (a : Option Answer) (h1 : L0.fresh pu = (a, L1))
    (ha : ∀ y, a ≠ some (.fresh y)) : exec X (query (Query.fresh pu) : Prg _).run L0 = (.stop, L1) := by
  show exec X (Except.ok <$> call (Query.fresh pu)) L0 = _
  rw [exec_map]
  simp only [call, exec, h1]

theorem exec_map_stop (X : Tables) {α β : Type} (p : Prg α) (f : α → β) (l l' : Line)
    (h : exec X p.run l = (.stop, l')) : exec X (f <$> p).run l = (.stop, l') := by
  rw [map_eq_pure_bind, exec_prg_bind, h]

theorem setup_stop1 (X : Tables) (K : Kem) (d : Duty G) (H : Here G) (L0 L1 : Line) (a : Option Answer)
    (h1 : L0.fresh (if H.l.task.attempts = 0 then 0 else 2) = (a, L1)) (ha : ∀ y, a ≠ some (.fresh y)) :
    exec X (Run.prog (setup K d) H) L0 = (.stop, L1) := by
  unfold setup
  rw [exec_run_bind, run_get]
  simp only [exec_pure]
  rw [exec_run_bind, run_lift, exec_map_stop X _ _ L0 L1 (exec_query_fresh_stop X L0 L1 a h1 ha)]

theorem setup_stop2 (X : Tables) (K : Kem) (d : Duty G) (H : Here G) (L0 L1 L2 : Line) (y1 : Bytes) (a : Option Answer)
    (h1 : L0.fresh (if H.l.task.attempts = 0 then 0 else 2) = (some (.fresh (some y1)), L1)) (ht : H.l.task.attempts = 0) (h2 : L1.fresh 1 = (a, L2))
    (ha : ∀ y, a ≠ some (.fresh y))
    (hk : ∀ i ∈ (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap (·.targets H.l.task H.l.party), K.key (d.hostKey i)) :
    exec X (Run.prog (setup K d) H) L0 = (.stop, L2) := by
  unfold setup
  rw [exec_run_bind, run_get]
  simp only [exec_pure]
  rw [exec_run_bind, run_lift, (endsP_map (X := X) (endsP_query (ends_fresh h1)) (fun x => (x, H))).1]
  simp only [Option.map_some]
  rw [exec_run_bind, run_lift, (endsP_map (X := X) (endsP_foldlM_quiet X _
    (fun (acc : List (Party G × Bytes × Coins) × ℕ) i =>
      (acc.1 ++ [(i, (K.enc (d.hostKey i) (fix 32 ((X.source y1).read acc.2 32))).1,
        (K.enc (d.hostKey i) (fix 32 ((X.source y1).read acc.2 32))).2)], acc.2 + 32))
    _ ([], 0) L1 (fun b i hi l => by
      have := endsP_need (X := X) (K.key (d.hostKey i)) Halt.fail l
      rw [if_pos (hk i hi)] at this
      exact endsP_bind_ok this (endsP_pure _ _))) (fun x => (x, H))).1]
  simp only [if_pos ht]
  rw [exec_run_bind, run_lift, exec_map_stop X _ _ L1 L2 (exec_query_fresh_stop X L1 L2 a h2 ha)]
variable [X : MoulinMajority.Rust.Ext] in
theorem k1_takeTail_stop (K : Kem) (y : Landing G) (H : Here G) (l : Line) (hn : y.n = 0) (hb : H.bare = false)
    (hct : ∀ p ∈ y.x.ps, K.ct p.2) (hdecs : ¬ DecsOk l (y.x.ps.map (·.2))) :
    ∃ l'', exec X.toTables (Run.prog (Here.takeTail K y) H) l = (.stop, l'') ∧ l''.out = l.out := by
  obtain ⟨l'', e, h⟩ := k1_keyed_stop K H y.x l hct hdecs
  refine ⟨l'', ?_, h⟩
  unfold Here.takeTail
  rw [exec_run_bind, run_get]
  simp only [exec_pure, hn, hb, true_and, if_true]
  rw [exec_run_bind, run_lift, exec_map_stop X.toTables _ _ l l'' e]
end Refine.MoulinMajorityFull
