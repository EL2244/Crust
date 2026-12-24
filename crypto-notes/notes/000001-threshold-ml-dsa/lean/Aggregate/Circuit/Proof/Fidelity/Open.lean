import Aggregate.Circuit.Proof.Fidelity.OpenLaw
import Aggregate.Circuit.Proof.Fidelity.OpenRun
import Aggregate.Circuit.Proof.Fidelity.PathAll

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Finset hiding val

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Iop.InnerGame
open Aggregate.Iop.Fidelity.Walk hiding rounds val
open Aggregate.Iop.Fidelity.Top (Tied Vals IsClaim IsPoint PcsClaim)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R}

local notation "val" => Walk.val

theorem t_tape (T : Tied X φ lb) (H : Steps X σ) (J : Joins X σ) (S : Sched) (p0 : 0 < S.pow0)
    (p1 : 0 < S.pow1) (p2 : 0 < S.pow2) : SpecT X σ (tape X.O S) fun m t m' => ∃ m₁ m₂ m₃ m₄,
      CommitOk X φ σ (2 ^ capBits S.a.queries (S.g0.logMsg - S.a.fold + S.a.rate)) S.pow0 S.g0.queries
        S.a.fold m t.b0 m₁ ∧ Draws X σ m₁ [t.zj] m₂ ∧
      CommitOk X φ σ (2 ^ capBits S.b.queries (S.g1.logMsg + 1 - S.b.fold + S.b.rate)) S.pow1
        (S.a.queries + S.g1.queries) S.b.fold m₂ t.b1 m₃ ∧ Listed X φ σ m₃ (2 ^ S.last) t.fin m₄ ∧
      DrawnOk X φ σ S.pow2 S.b.queries S.last m₄ t.b2 m' := by
  refine monoT (bindT (liftT spec_flush) fun _ => bindT (t_commit (φ := φ) T.laws H J _ _ _ _ p0) fun _ =>
    bindT (liftT spec_flush) fun _ => bindT (t_chal H) fun _ =>
    bindT (t_commit (φ := φ) T.laws H J _ _ _ _ p1) fun _ => bindT (liftT spec_flush) fun _ =>
    bindT (t_readList T H _) fun _ => bindT (t_drawn (φ := φ) T.laws H J _ _ _ p2) fun _ =>
    bindT (liftT spec_flush) fun _ => pureT _) ?_
  rintro - m t m' ⟨_, _, ⟨-, rfl⟩, b0, m₁, h0, _, _, ⟨-, rfl⟩, zj, m₂, hz, b1, m₃, h1, _, _, ⟨-, rfl⟩,
    fin, m₄, hf, b2, _, h2, _, _, ⟨-, rfl⟩, rfl, rfl⟩
  exact ⟨_, _, _, _, h0, hz, h1, hf, h2⟩

theorem sum_union_columns {Row : Type} (wd : Row → ℕ → K) {ids₂ ids₃ : Finset ℕ} (hd : Disjoint ids₂ ids₃)
    (kappa : ℕ) (col : ℕ → E4) (a b : Row) :
    ∑ c ∈ ids₂ ∪ ids₃, eqv kappa col c * algebraMap K E4
      (if c ∈ ids₂ then column wd ids₂ a c else column wd ids₃ b c) =
      colSum ids₂ kappa col (wd a) + colSum ids₃ kappa col (wd b) := by
  rw [sum_union hd]
  congr 1
  · exact sum_congr rfl fun c hc => by rw [if_pos hc]; rfl
  · exact sum_congr rfl fun c hc => by rw [if_neg (disjoint_right.1 hd hc)]; rfl

theorem row_ext {Row : Type} {wd : Row → ℕ → K} {a : Row} {row : List K} (h : wd a = fun k => row.getD k 0)
    (n : ℕ) (p : ℕ → E4) : Open.ext n (element wd Ran.e4 a) p = rowExt n row p := by
  unfold element rowExt
  rw [h]

theorem boundaries_run {Row T' : Type} [Inhabited Row] {wd : Row → ℕ → K} {e : Trees K Row} (out : T')
    {S : Sched} {salt c1 c2 c3} {g0 g1 : Red R} {t : Tape R} {r : Out R} {ids₀ ids₂ ids₃ : Finset ℕ}
    (hd : Disjoint ids₂ ids₃) {k0 k1 : Open.Code} {lA lB : Open.Level} {pow : ℕ → ℕ} {G0 G1 : RunQ Row} (zA : E4)
    (hG0 : GrpIs φ σ G0 g0 k0 S.g0.kappa ids₀ 1 1 fun r _ => column wd ids₀ r)
    (hG1 : GrpIs φ σ G1 g1 k1 S.g1.kappa (ids₂ ∪ ids₃) 2 3
      fun r₂ r₃ col => if col ∈ ids₂ then column wd ids₂ r₂ col else column wd ids₃ r₃ col)
    (hne : k1.n ≠ k0.n) (hj1 : k1.n = (lA.code k0.n).n) (fa : lA.fold = S.a.fold) (fb : lB.fold = S.b.fold)
    (n1 : 0 < lA.fold) (n2 : 0 < lB.fold) (pl : 0 < S.last) (eB : (lB.code ((lA.code k0.n).n + 1)).n = S.last)
    {nA nB : ℕ} {m m₃ m₄ m₅ m₆ m' : Mach K}
    (b0 : CommitOk X φ σ nA (pow 0) k0.queries lA.fold m t.b0 m₃) (bz : Draws X σ m₃ [t.zj] m₄)
    (b1 : CommitOk X φ σ nB (pow 1) (lA.queries + k1.queries) lB.fold m₄ t.b1 m₅)
    (bf : Listed X φ σ m₅ (2 ^ S.last) t.fin m₆) (b2 : DrawnOk X φ σ (pow 2) lB.queries S.last m₆ t.b2 m')
    (hcl : ClosingOk X φ σ S salt c1 c2 c3 g0 g1 t ids₀ ids₂ ids₃ k0 k1 (lA.code k0.n)
      (lB.code ((lA.code k0.n).n + 1)) r) (hS : Shows σ wd e r) :
    RunsQ X e (boundariesQ wd Ran.e4 pow out 0 [lA, lB] G0 (some G1) zA)
      (.cap 4 nA :: drawE X φ 1 first :: msgE X φ 1 false first :: drawnSteps X φ k0.queries lA.fold ++
        .more 4 :: .cap 5 nB :: drawE X φ 1 first :: msgE X φ 1 false first ::
          drawnSteps X φ (lA.queries + k1.queries) lB.fold ++
        listed (2 ^ S.last) id :: drawnSteps X φ lB.queries S.last) m out m' := by
  obtain ⟨⟨cA, cB⟩, -, ⟨y0, yA, y1, yB⟩, ⟨z0, z1, z2, z3⟩, last⟩ := hcl
  obtain ⟨e4, e5, hs⟩ := hS
  have d0 := b0.2.choose_spec.2.1
  have d1 := b1.2.choose_spec.2.1
  have d2 := b2.1
  set kB := lB.code ((lA.code k0.n).n + 1) with hkB
  simp only [Out.opened, List.map_append, List.map_map, List.mem_append, List.mem_map, Function.comp_apply]
    at hs
  have t0 := fun j => y0.seen (wd := wd) (e := e) (i := 0) (tr := 1)
    (fun v hv => hs _ (.inl (.inl (.inl (.inl ⟨v, hv, rfl⟩))))) (j := j)
  have tA := fun j => yA.seen (wd := wd) (e := e) (i := 0) (tr := 4)
    (fun v hv => hs _ (.inl (.inl (.inl (.inr ⟨v, hv, rfl⟩))))) (j := j)
  have t2 := fun j => y1.seen (wd := wd) (e := e) (i := 0) (tr := 2)
    (fun v hv => hs _ (.inl (.inl (.inr ⟨v, hv, rfl⟩)))) (j := j)
  have t3 := fun j => y1.seen (wd := wd) (e := e) (i := 1) (tr := 3)
    (fun v hv => hs _ (.inl (.inr ⟨v, hv, rfl⟩))) (j := j)
  have tB := fun j => yB.seen (wd := wd) (e := e) (i := 0) (tr := 5)
    (fun v hv => hs _ (.inr ⟨v, hv, rfl⟩)) (j := j)
  obtain ⟨_, W0, _, _, _, Y0⟩ := G0
  obtain ⟨_, W1, _, _, _, Y1⟩ := G1
  obtain ⟨rfl, hW0, rfl, rfl, rfl, hY0⟩ := hG0
  obtain ⟨rfl, hW1, rfl, rfl, rfl, hY1⟩ := hG1
  obtain ⟨u₀, P0, C0⟩ := b0.runs (Row := Row) (T := T') (e := e) (i := 4) (cA ▸ e4)
  obtain ⟨u₁, P1, C1⟩ := b1.runs (Row := Row) (T := T') (e := e) (i := 5) (cB ▸ e5)
  obtain ⟨-, -, u₂, P2, Q2⟩ := b2
  obtain ⟨ez, wz, hz⟩ := look_eq (φ := φ) bz
  obtain ⟨-, ws, hw, rfl, hv⟩ := bf
  simp only [commitSteps, drawnSteps, List.append_assoc, List.cons_append]
  rw [boundary_waits _ _ _ _ _ _ _ _ (by exact hne)]
  refine C0 _ _ _ _ (runs_opened _ _ _ (fun j hj => ⟨(t0 j hj).1, (t0 j hj).1⟩) fun f0 hf0 => ?_)
  refine P0.checked (by simpa using d0) n1 _ _ ((allowed_waits (by exact hne) _ _).2 z0) ?_
  rw [boundary_joins _ _ _ _ _ _ _ _ (by exact hj1), ez]
  refine .more hz (C1 _ _ _ _ (runs_opened _ _ _ (fun j hj => ⟨(tA j hj).1, (tA j hj).1⟩) fun fA hfA =>
    runs_opened _ _ _ (fun j hj => ⟨(t2 j hj).1, (t3 j hj).1⟩) fun f1 hf1 => ?_))
  refine P1.checked (by simpa using d1) n2 _ _ ((allowed_joins (by exact hj1) _ _).2 z1) ?_
  rw [boundary_last]
  refine .msg ws (by simp [hw, Op.len]) (Runs.after Q2
    (runs_opened _ _ _ (fun j hj => ⟨(tB j hj).1, (tB j hj).1⟩) fun fB hfB => ?_))
  have ef : Open.ext kB.n (fun i => Ran.e4 fun l => ws.getD (2 ^ S.last * l + i) 0)
      (bindPt 0 (ys φ σ t.b2) 0) = Open.ext kB.n (vals φ σ t.fin) (bindPt 0 (ys φ σ t.b2) 0) :=
    ext_congr (fun j hj => hv j (eB ▸ hj)) _
  rw [show roundSteps X φ S.last = roundSteps X φ kB.n ++ [] by rw [eB, List.append_nil]]
  refine P2.checked (o := fun _ _ _ => ()) ((List.length_map _).trans (d2.trans eB.symm))
    (pl.trans_eq eB.symm) _ _
    ?_ (.ret _ _)
  refine ⟨(allowed_last _ _).2 z2, fun h => z3 (ef.symm.trans h), ?_⟩
  refine (congrArg _ ef).trans (last W0 W1 f0 f1 fA fB _ _ hW0 hW1 (fun j hj => ?_) (fun j hj => ?_)
    (fun j hj => ?_) fun j hj => ?_)
  · exact ((hf0 j hj).trans (hY0 _ _)).trans (congrArg (colSum ids₀ _ _) (t0 j hj).2)
  · exact (hfA j hj).trans (fa ▸ row_ext (tA j hj).2 _ _)
  · exact (((hf1 j hj).trans (hY1 _ _)).trans (sum_union_columns wd hd _ _ _ _)).trans
      (congrArg₂ (· + ·) (congrArg (colSum ids₂ _ _) (t2 j hj).2) (congrArg (colSum ids₃ _ _) (t3 j hj).2))
  · exact (hfB j hj).trans (fb ▸ row_ext (tB j hj).2 _ _)

theorem open_rows : OpenRowsStmt := by
  intro R _ _ X lb φ σ S P ids₂ ids₃ salt c1 c2 c3 c cs T hS F
  obtain ⟨H, J, -⟩ := rows_force K R X σ
  obtain ⟨HR, HP, HI, HQ⟩ := path_all.1 K R X lb σ T.laws hS
  obtain ⟨aa, ma, ab, mb, hlv⟩ := F.two_levels
  obtain ⟨n1, n2, n3, n4, -⟩ := Sched.ok_facts F.ok
  obtain ⟨l₁, l₂, l₃, o0, o1, i1, i2, i3, hd, hu⟩ := F.columns
  obtain ⟨⟨κ0, m0, r0, a0⟩, ⟨κ1, m1, r1, a1⟩, ids₀, ids₁, q0, q1, mp0, mp1, levels, pow⟩ := P
  obtain ⟨rfl, rfl, rfl, rfl⟩ := F.g0
  obtain ⟨rfl, rfl, rfl, rfl⟩ := F.g1
  obtain ⟨w0, w1, w2, p0, p1, p2⟩ := F.pow
  dsimp only at hlv hu w0 w1 w2 i1
  subst hlv hu
  have eA : S.g0.logMsg - S.a.fold = S.g1.logMsg := by omega
  have nl : S.last + S.b.fold = S.g1.logMsg + 1 := by unfold Sched.last; omega
  have pl : 0 < S.last := by unfold Sched.last; omega
  let k0 : Open.Code := ⟨S.g0.logMsg, S.g0.rate, S.g0.queries, a0, mp0⟩
  let k1 : Open.Code := ⟨S.g1.logMsg, S.g1.rate, S.g1.queries, a1, mp1⟩
  let kA : Open.Code := ⟨S.g0.logMsg - S.a.fold, S.a.rate, S.a.queries, aa, ma⟩
  let kB : Open.Code := ⟨S.g0.logMsg - S.a.fold + 1 - S.b.fold, S.b.rate, S.b.queries, ab, mb⟩
  have eB : kB.n = S.last := by simp only [kB, eA, Sched.last]
  refine monoT (bindT (liftT (bindM (spec_need _) fun _ => bindM (spec_need _) fun _ => spec_flush)) fun _ =>
    bindT (t_reduce0 T H HR S F.unfrob F.kappas.1 _ _ _ _) fun g0 => bindT (liftT spec_flush) fun _ =>
    bindT (t_reduce1 T H HR S F.unfrob F.kappas.2 cs ⟨_, _, S.g1.rate, a1⟩ rfl rfl) fun g1 =>
    bindT (t_tape T H J S p0 p1 p2) fun t => liftT (spec_closing T HR HP HI HQ salt S c1 c2 c3 g0 g1 t o0 o1
      i1 i2 i3 F.basis k0 k1 kA kB ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨eA, rfl, rfl⟩ ⟨eB, rfl, rfl⟩
      F.sets.1 F.sets.2.1 F.sets.2.2.1 F.sets.2.2.2 n3 nl n2 F.kappas.1 F.kappas.2 pl)) ?_
  rintro - m r m' ⟨_, _, ⟨⟨_, -, _, hc, -⟩, rfl⟩, g0, m₁, ⟨lr0, lc0, h0⟩, _, _, ⟨-, rfl⟩, g1, m₂,
    ⟨lr1, lc1, h1⟩, t, _, ⟨m₃, m₄, m₅, m₆, b0, bz, b1, bf, b2⟩, hcl, rfl⟩
  have d0 := b0.2.choose_spec.2.1
  have d1 := b1.2.choose_spec.2.1
  have hcl := hcl lc0 lr0 lc1 lr1 d0 d1 b2.1
  obtain ⟨⟨cA, cB⟩, ⟨s0, sA, s2, s3, sB⟩, -⟩ := id hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  constructor
  · simp only [Out.opened, List.map_append, List.map_map, List.mem_append, List.mem_map, Function.comp_apply]
    rintro o ((((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩)
    · exact ⟨by simp [Opn.read, Qv.opn], by simp [Opn.read, Qv.opn], s0 v hv hc.1.1⟩
    · exact ⟨by simp [Opn.read, Qv.opn], by simp [Opn.read, Qv.opn], sA v hv (by rw [cA, b0.1, eA]; rfl)⟩
    · exact ⟨by simp [Opn.read, Qv.opn], by simp [Opn.read, Qv.opn], s2 v hv hc.1.2⟩
    · exact ⟨by simp [Opn.read, Qv.opn], by simp [Opn.read, Qv.opn], s3 v hv hc.2⟩
    · exact ⟨by simp [Opn.read, Qv.opn], by simp [Opn.read, Qv.opn], sB v hv (by rw [cB, b1.1]; rfl)⟩
  intro Row T' _ wd e out pc cl ⟨⟨pcol, ec, vc⟩, ⟨pbit, eb, vb⟩, vr, vv⟩ hcs hsh
  rw [ec, eb] at h0
  obtain ⟨G0, R0, hG0⟩ := h0 Row k0 ids₀
    (fun r _ => column wd ids₀ r) pc rfl vc.2 vb.2 vr.2 vv
  obtain ⟨G1, R1, hG1⟩ := h1 Row k1 (ids₂ ∪ ids₃)
    (fun r₂ r₃ col => if col ∈ ids₂ then column wd ids₂ r₂ col else column wd ids₃ r₃ col) cl rfl hcs
  have := boundaries_run out hd (lA := ⟨S.a.fold, S.a.rate, S.a.queries, aa, ma⟩)
    (lB := ⟨S.b.fold, S.b.rate, S.b.queries, ab, mb⟩) (pow := pow) (look X φ m₂) hG0 hG1
    (by dsimp only [k0, k1]; omega) eA.symm rfl rfl n1 n2 pl eB (w0 ▸ b0) bz (w1 ▸ b1) bf (w2 ▸ b2) hcl hsh
  refine (Runs.after R0 (Runs.after R1 this)).congr rfl ?_ rfl rfl rfl
  simp only [steps, commitSteps, List.append_assoc, List.cons_append]
  rfl

theorem open_joint : OpenJointStmt := by
  intro R _ _ X lb φ σ Q Y S c Z salt T hS hY F ⟨z1, z2, z3, z4⟩ c1 main c2 c3 cs
  rw [hY]
  refine monoT (open_rows R X lb φ σ S _ _ _ salt c1 c2 c3 main cs T hS F) ?_
  rintro - m r m' ⟨h1, h2⟩ caps - -
  refine ⟨fun o ho => ?_, fun a cl Row _ wd e out ha hc he hh =>
    h2 Row _ wd e out a cl ha hc ⟨he 4 le_rfl, he 5 (by decide), hh⟩⟩
  obtain ⟨a, b, l, n, -, p⟩ := h1 o ho
  have ec : caps o.tree = ([[], c1, c2, c3, r.capA, r.capB].getD o.tree []).map (vk σ) := by
    generalize o.tree = i at a b
    interval_cases i <;> rfl
  refine ⟨a, _, z4 _ a b, ec ▸ l, n, ?_⟩
  have h0 : o.tree ≠ 0 := by omega
  rw [← T.word _ (z1 ▸ ((Sched.ok_facts F.ok).2.2.2.2.trans (by norm_num))), ← z1, List.reverse_replicate, ec]
  simp only [Ran.Class.doms, Ran.entries, if_neg h0, ← z2, ← z3, l, Nat.mul_div_cancel_left _ (show 0 < 7 by decide)]
  exact p

end Aggregate.Iop.Fidelity.Opening
