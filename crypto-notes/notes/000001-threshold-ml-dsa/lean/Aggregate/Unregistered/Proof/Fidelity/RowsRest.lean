import Aggregate.Circuit.Proof.Fidelity.RowsCopy
import Aggregate.Circuit.Proof.Fidelity.RowsRest
import Aggregate.Unregistered.Proof.Fidelity.RowsRun
import Aggregate.Unregistered.Proof.Fidelity.RowsTable
open Aggregate.Iop.Fidelity.Follow

open Finset hiding val toList

namespace Aggregate.Iop.Fidelity.Rows.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Top hiding GClaims LinkOut Parts
open Aggregate.Iop.Inner hiding Rm LinkOut Machine Parts
open Aggregate.Iop.Inner.Any (Rm LinkOut Machine)

variable {K R E : Type} [Field K] [Algebra (ZMod 2) K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} (φ : R →ₐ[K] E) {σ : ℕ → K} {M : Rm K} {kw0 kw1 : List (ℕ × ℕ)}

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

variable [Fintype E]

noncomputable def rest (M : Rm K) (ch : ℕ → E) (b : Inner.B2 E) (lo : LinkOut E) (t : Items K) :
    Prot (Machine E) :=
  (M.r2 b.pt b.lt).bind fun g => (M.r3 g.1 g.2.1).bind fun c => (M.r45 b lo c).bind fun f =>
  (M.r6 ch f.2.1 f.2.2.1).bind fun x =>
  ret ⟨lo.link0, lo.link2, lo.onC2, ![x.1, x.2.1, f.1, M.r8 t (ch 12)],
    ![g.2.2, f.2.2.2, ⟨3, skip M.lc c.pa, c.lp, c.va⟩, lo.omega], x.2.2.1, x.2.2.2⟩

theorem t_rows (hM : M.Ok) (hW : Words X M kw0 kw1) (ch : Chal R) (b : Top.B2 R) (g : Top.Any.GClaims R)
    (c0 c1 : List (Lc R)) :
    SpecT X σ (rows X.O (shapeOf M kw0 kw1) ch b g c0 c1) fun m o m' =>
      ∀ (c : ℕ → E) (lo : LinkOut E) (t : Items K), (∀ i < 9, c i ≠ 0) → Lists φ σ ch.eta 9 c →
      Lists φ σ ch.zeta (M.lclear + 1) (fun k => c 12 ^ 2 ^ k) →
      (∀ k < M.n + 2, lo.gPt k = vals φ σ g.g.1 k) → lo.half = vals φ σ g.g.1 (M.n + 2) →
      (∀ k < M.n, lo.gkPt k = vals φ σ g.gk.1 k) → lo.half = vals φ σ g.gk.1 M.n →
      (∀ k < M.n + 3, lo.gaPt k = vals φ σ g.ga.1 k) → vals φ σ g.ga.1 (M.n + 3) = 0 →
      lo.gVal = val φ σ g.g.2 → lo.gkVal = val φ σ g.gk.2 → lo.gaVal = val φ σ g.ga.2 →
      Region φ σ (older M) t 0 c0 → Region φ σ (older M) t 1 c1 →
      ∃ s, Runs X (rest M c (valB2 φ σ b) lo t) (r2Steps X φ M ++ (r3Steps X φ M ++
        (r45Steps X φ M ++ r6Steps X φ M))) m s m' ∧ s.link0 = lo.link0 ∧ s.link2 = lo.link2 ∧
        s.onC2 = lo.onC2 ∧ List.Forall₂ (Shows φ σ M) o.c3 (List.ofFn s.onC3) ∧
        (s.u, s.u') = pair (elems X φ (ahead X [4, 4] m')) ∧ ∃ w1 w2 w3,
        o.wires = [w1, w2, w3] ∧ Leaves φ σ w1 (s.wires 0) 1 (M.lmc + 5) M.lc ∧
        Leaves φ σ w2 (s.wires 1) 2 (M.lc + 4) M.lv1 ∧ Leaves φ σ w3 (s.wires 2) 3 (M.lc + 4) (M.l3 + 1) ∧
        s.wires 3 = lo.omega := by
  have H : Steps X σ := Transcript.steps
  have hO := words_older hW
  refine monoT (bindT (t_r2 φ H hM _ _) fun x => bindT (cells_ok (φ := φ) (M := older M) H x.1 x.2.1) fun c =>
    bindT (t_r45 φ H hM b g c) fun f => bindT (t_r6 φ H hM
      (table_ok φ (M := older M) hM.sizes.2.2.2.2.2.2.2.2.1 hW.2.2.2.1) _ _ _) fun t =>
    bindT (liftT (spec_scope (copy_ok hO (weights_ok φ) (ofList ch.zeta) c0 c1))) fun l => pureT _) ?_
  rintro - m _ _ ⟨x, m1, ⟨g', a1, a2, a3, a4⟩, ce, m2, ⟨c', b1, b2, b3, b4, b5, b6, -, b8⟩, f, m3, hf, t, m4, ht,
    z, _, ⟨hz, rfl⟩, rfl, rfl⟩ c lo it e1 e3 e7 g1 g2 g3 g4 g7 g8 g5 g6 g9 r0 r1
  obtain ⟨limb, f1, f2⟩ := hf lo c' g1 g2 g3 g4 g7 g8 g5 g6 g9 b2 (b4 _ (by change M.lc < M.lc + 5; omega)) b6 b8
  obtain ⟨six, t1, t2, t3, t4⟩ := ht c e3 e1
  rw [← a2, ← a3] at b1
  refine ⟨_, Runs.bind a1 (Runs.bind b1 (Runs.bind f2 (Runs.map _ t1))), rfl, rfl, rfl, ?_, t4,
    _, _, _, rfl, a4, ⟨rfl, ⟨V.length_toList _ _, fun k hk => (V.vals_toList φ _ hk).trans ?_⟩,
      ⟨V.length_toList _ _, fun k hk => V.vals_toList φ _ hk⟩, rfl⟩,
    ⟨rfl, ⟨V.length_toList _ _, fun k hk => (V.vals_toList φ _ hk).trans ?_⟩,
      ⟨V.length_toList _ _, fun k hk => (V.vals_toList φ _ hk).trans (congrFun b6 k).symm⟩, b3.symm⟩, rfl⟩
  · exact .cons t2 (.cons t3 (.cons f1 (.cons
      (shows_of_older φ (hz it _ (fun k hk => e7.2 k (Nat.lt_succ_of_le hk)) r0 r1)) .nil)))
  · change val φ σ (if k < M.lc then ce.xp k else ce.xp (k + 1)) = if k < M.lc then c'.xp k else c'.xp (k + 1)
    have b4' : ∀ k < M.lc + 5, c'.xp k = pv φ σ ce.xp k := b4
    split_ifs
    exacts [(b4' k (by omega)).symm, (b4' (k + 1) (by omega)).symm]
  · change val φ σ (if k < M.lc then ce.pa k else ce.pa (k + 1)) = if k < M.lc then c'.pa k else c'.pa (k + 1)
    rw [b5]; exact apply_ite _ _ _ _

section Laws
variable [Fintype K] [Nonempty K] {lb : R → ℕ → R} (L : Laws X lb) (N : Named X φ)
include L N

theorem fo_rest (hM : M.Ok) (ch b lo t) : Follows (rest (E := E) M ch b lo t) (r2Steps X φ M ++
    (r3Steps X φ M ++ (r45Steps X φ M ++ r6Steps X φ M))) := by
  have B := bij φ N
  have h3 := hM.sizes.2.2.2.2.1
  have plain := fo_plainRound X φ lb L B
  refine Follows.bind (.msgE fun lm => (fo_denseWith X φ lb L B E [4] _ _ _ _ _ (by omega)
    (N.lawU_first.law rfl)).bind fun _ => .more 4 (fo_rounds plain _ _ fun _ => .msgE fun _ =>
      fo_check fun _ => .ret _)) fun g => (cells_follow (M := older M) N _ _).bind fun c => Follows.bind
    (Follows.drawE (N.lawU_vec _) fun _ => fo_rounds plain _ _ fun _ => .msgE fun _ =>
      fo_check fun _ => .ret _) fun f => Follows.map _ ((fo_tree4 X φ lb L B _ _ _ _
      hM.sizes.2.2.2.1).bind fun _ => fo_check fun _ => .msgE fun _ =>
      Follows.drawL (later := [4, 4]) N.lawU_first N.lawU_pair fun _ => fo_check fun _ => .ret _)

theorem fo_machine (hM : M.Ok) {xl : (ℕ → E) → E → E → Prot (LinkOut E)}
    (hx : ∀ xi ll nl, Follows (xl xi ll nl) (Link.Any.xlinkS X φ M.n)) (t : Items K) :
    Follows (M.machine xl t) (machineSteps X φ M) :=
  Follows.ground N (now := List.replicate 14 4) (N.lawU_vec 14) fun _ => fo_check fun _ => Follows.bind
    (fo_rounds (fo_polyRound X φ lb L (bij φ N) 4) _ _ fun _ => .msgE fun _ =>
      fo_check fun _ => .ret _) fun _ => (hx _ _ _).bind fun _ => fo_rest φ L N hM _ _ _ _

end Laws

end Aggregate.Iop.Fidelity.Rows.Any
