import Aggregate.Circuit.Proof.Fidelity.RowsCells
import Aggregate.Circuit.Proof.Fidelity.RowsRank
import Aggregate.Circuit.Proof.Fidelity.RowsRun
import Aggregate.Circuit.Proof.Fidelity.RowsTable
import Aggregate.Circuit.Proof.Fidelity.Transcript
import Aggregate.Circuit.Proof.Fidelity.TreeFollows
open Aggregate.Iop.Fidelity.Follow Aggregate.Iop.Inner

open Finset hiding val toList

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Algebra (ZMod 2) K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} (φ : R →ₐ[K] E) {σ : ℕ → K} {M : Rm K} {kw0 kw1 : List (ℕ × ℕ)}

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

variable [Fintype E]

noncomputable def rest (M : Rm K) (ch : ℕ → E) (b : Inner.B2 E) (lo : Inner.LinkOut E) (t : Items K) :
    Prot (Machine E) :=
  (M.r2 b.pt b.lt).bind fun g => (M.r3 g.1 g.2.1).bind fun c => (M.r45 b lo c).bind fun f =>
  (M.r6 ch f.2.1 f.2.2.1).bind fun x => (M.r7 (ch 9) (ch 10) (ch 11)).bind fun r =>
  ret ⟨lo.link0, lo.onC2, ![x.1, x.2, f.1, M.r8 t (ch 12), r.1, r.2],
    ![g.2.2, f.2.2.2, ⟨3, skip M.lc c.pa, c.lp, c.va⟩, lo.omega]⟩

theorem t_rows (hM : M.Ok) (hW : Words X M kw0 kw1) (hC : CopyOk X φ σ M kw0 kw1) (ch : Chal R)
    (b : Top.B2 R) (g : GClaims R) (c0 c1 bits sb : List (Lc R)) :
    SpecT X σ (rows X.O (shapeOf M kw0 kw1) ch b g c0 c1 bits sb) fun m o m' =>
      ∀ (c : ℕ → E) (lo : Inner.LinkOut E) (t : Items K), (∀ i < 9, c i ≠ 0) → c 9 ≠ 1 →
      Lists φ σ ch.eta 9 c → val φ σ ch.chi = c 9 → val φ σ ch.chip = c 10 → val φ σ ch.etap = c 11 →
      Lists φ σ ch.zeta (M.lclear + 1) (fun k => c 12 ^ 2 ^ k) →
      (∀ k < M.n + 2, lo.gPt k = vals φ σ g.g.1 k) → lo.half = vals φ σ g.g.1 (M.n + 2) →
      (∀ k < M.n, lo.gkPt k = vals φ σ g.gk.1 k) → lo.half = vals φ σ g.gk.1 M.n →
      lo.gVal = val φ σ g.g.2 → lo.gkVal = val φ σ g.gk.2 → Region φ σ M t 0 c0 → Region φ σ M t 1 c1 →
      Bits φ σ M bits sb → ∃ s, Runs X (rest M c (valB2 φ σ b) lo t) (r2Steps X φ M ++ (r3Steps X φ M ++
        (r45Steps X φ M ++ (r6Steps X φ M ++ r7Steps X φ M)))) m s m' ∧ s.link0 = lo.link0 ∧
        s.onC2 = lo.onC2 ∧ List.Forall₂ (Shows φ σ M) o.c3 (List.ofFn s.onC3) ∧ ∃ w1 w2 w3,
        o.wires = [w1, w2, w3] ∧ Leaves φ σ w1 (s.wires 0) 1 (M.lmc + 5) M.lc ∧
        Leaves φ σ w2 (s.wires 1) 2 (M.lc + 4) M.lv1 ∧ Leaves φ σ w3 (s.wires 2) 3 (M.lc + 4) (M.l3 + 1) ∧
        s.wires 3 = lo.omega := by
  have H : Steps X σ := Transcript.steps
  refine monoT (bindT (t_r2 φ H hM _ _) fun x => bindT (cells_ok (φ := φ) H x.1 x.2.1) fun c =>
    bindT (t_r45 φ H hM b g c) fun f => bindT (t_r6 φ H hM (table_ok φ hM hW.2.2.2.1) _ _ _) fun t =>
    bindT (t_r7 φ H rankStart_ok (rankEnd_ok hM.sizes.2.2.2.2.2.1 hM.stmt.1) _ _ bits sb) fun r =>
    bindT (liftT (spec_scope (bindM (alg_rankClaims φ hW ch.etap r.1 r.2) fun y =>
      bindM (hC (ofList ch.zeta) c0 c1) fun z => pureM _))) fun l => pureT _) ?_
  rintro - m _ _ ⟨x, m1, ⟨g', a1, a2, a3, a4⟩, ce, m2, ⟨c', b1, b2, b3, b4, b5, b6, -, b8⟩, f, m3, hf, t, m4, ht,
    r, m5, hr, _, _, ⟨⟨y, hy, z, hz, rfl⟩, rfl⟩, rfl, rfl⟩ c lo it e1 e2 e3 e4 e5 e6 e7 g1 g2 g3 g4 g5 g6 r0 r1 hb
  obtain ⟨limb, f1, f2⟩ := hf lo c' g1 g2 g3 g4 g5 g6 b2 (b4 _ (by omega)) b6 b8
  obtain ⟨six, t1, t2, t3⟩ := ht c e3 e1
  have r2 := hr hb (e4 ▸ e2) (c 11)
  rw [e4, e5] at r2
  rw [e6] at hy
  rw [← a2, ← a3] at b1
  refine ⟨_, Runs.bind a1 (Runs.bind b1 (Runs.bind f2 (Runs.bind t1 (Runs.map _ r2)))), rfl, rfl, ?_,
    _, _, _, rfl, a4, ⟨rfl, ⟨V.length_toList _ _, fun k hk => (V.vals_toList φ _ hk).trans ?_⟩,
      ⟨V.length_toList _ _, fun k hk => V.vals_toList φ _ hk⟩, rfl⟩,
    ⟨rfl, ⟨V.length_toList _ _, fun k hk => (V.vals_toList φ _ hk).trans ?_⟩,
      ⟨V.length_toList _ _, fun k hk => (V.vals_toList φ _ hk).trans (congrFun b6 k).symm⟩, b3.symm⟩, rfl⟩
  · exact .cons t2 (.cons t3 (.cons f1 (.cons (hz it _ (fun k hk => e7.2 k (by omega)) r0 r1)
      (.cons hy.1 (.cons hy.2 .nil)))))
  · change val φ σ (if k < M.lc then ce.xp k else ce.xp (k + 1)) = if k < M.lc then c'.xp k else c'.xp (k + 1)
    split_ifs
    exacts [(b4 k (by omega)).symm, (b4 (k + 1) (by omega)).symm]
  · change val φ σ (if k < M.lc then ce.pa k else ce.pa (k + 1)) = if k < M.lc then c'.pa k else c'.pa (k + 1)
    rw [b5]; exact apply_ite _ _ _ _

section Laws
variable [Fintype K] [Nonempty K] {lb : R → ℕ → R} (L : Laws X lb) (N : Named X φ)
include L N

omit [Algebra (ZMod 2) K] [Fintype E] [Fintype K] [Nonempty K] L in
theorem bij : Function.Bijective φ :=
  ⟨V.inj φ, fun e => let ⟨_, h⟩ := N.four.2 e; ⟨_, h⟩⟩

omit [Algebra (ZMod 2) K] L N in
theorem fo_rounds {S : Type} {t : E → Prot (E × E)} {ss : List (Step K)} (h : ∀ c, Follows (t c) ss) (n : ℕ) (c : E)
    {f : E × (ℕ → E) → Prot S} {ts} (hf : ∀ a, Follows (f a) ts) :
    Follows ((machRounds t (List.range n) c).bind f) (times n ss ++ ts) :=
  ((machRounds_follows t h (List.range n) c).congr rfl (by rw [List.length_range])).bind hf

theorem fo_rest (hM : M.Ok) (ch b lo t) : Follows (rest (E := E) M ch b lo t) (r2Steps X φ M ++
    (r3Steps X φ M ++ (r45Steps X φ M ++ (r6Steps X φ M ++ r7Steps X φ M)))) := by
  have B := bij φ N
  have h3 := hM.sizes.2.2.2.2.1
  have plain := fo_plainRound X φ lb L B
  refine Follows.bind (.msgE fun lm => (fo_denseWith X φ lb L B E [4] _ _ _ _ _ (by omega)
    (N.lawU_first.law rfl)).bind fun _ => .more 4 (fo_rounds plain _ _ fun _ => .msgE fun _ =>
      fo_check fun _ => .ret _)) fun g => (cells_follow N _ _).bind fun c => Follows.bind
    (Follows.drawE (N.lawU_vec _) fun _ => fo_rounds plain _ _ fun _ => .msgE fun _ =>
      fo_check fun _ => .ret _) fun f => Follows.bind ((fo_tree4 X φ lb L B _ _ _ _
      hM.sizes.2.2.2.1).bind fun _ => fo_check fun _ => .msgE fun _ => Follows.drawE N.lawU_first
      fun _ => fo_check fun _ => .ret _) fun x => Follows.map _ (fo_check fun _ =>
    fo_rounds (fo_polyRound X φ lb L B 2) _ _ fun _ => .msgE fun _ => fo_check fun _ => .ret _)

theorem fo_machine (hM : M.Ok) (g : Inner.Group) (t : Items K) :
    Follows (M.machine (E := E) (XLink.xlink M.n g) t) (machineSteps X φ M) :=
  Follows.ground N (now := List.replicate 14 4) (N.lawU_vec 14) fun _ => fo_check fun _ => Follows.bind
    (fo_rounds (fo_polyRound X φ lb L (bij φ N) 4) _ _ fun _ => .msgE fun _ =>
      fo_check fun _ => .ret _) fun _ =>
    (fo_xlink X φ lb L (bij φ N) _ _ _ _ _).bind fun _ => fo_rest φ L N hM _ _ _ _

end Laws

end Aggregate.Iop.Fidelity.Rows
