import Model.AB.FixBA
/-! The first pass of a batch. -/
namespace E2E.AB.FB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass lawK hk hidK hidB liveOf passOf)
open AW (QS AS kindOf StS Us Lt funZ setU setT)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Par.outAt tab unifT batchDraw
variable {N : Nat} {E : Env} {k : FKey} {n : Nat} {β : Type} {z : ZF N} {τ : Tb}

theorem run_sample {f H xk} (ok : PF2.SampleOk n f 32 z.1.h.kr H (z.1.h.bats.map (·.K))) (lt : z.1.h.bats.length < N) (K : AS → FS' β) (F) :
    exF E k n (.ask (.sample f H xk) K) z τ F = (batchDraw f 32).E fun d => (unifT (Ix → FP)).E fun t =>
      exF E k n (K (.a (.drawn d.sh (PF2.wsOf E k ⟨f, 32, H, xk, d, t⟩))))
        ({ z.1 with h := { z.1.h with bats := z.1.h.bats ++ [⟨f, 32, H, xk, d, t⟩] } }, z.2.1, setT z.2.2 z.1.h.bats.length t) τ F := by
  rw [exF_ask, E_comm]
  simp only [funZ, AW.funS, AW.funG, PB.ex_coin, PB.ex_map, if_neg (not_not_intro (And.intro ok lt)), PB.ex_ret, lt_set lt]
theorem run_ready {b m : Nat} {d V B G} (h1 : z.1.h.bats[b]? = some B) (h2 : z.1.shs[m]? = some G)
    (h : z.1.rd b = none ∧ V.Ok B ∧ V.C = z.1.C m ∧ B.f = G.f) (K : AS → FS' β) (F) :
    exF E k n (.ask (.ready b m d V) K) z τ F = (unifT Raw).E fun r =>
      exF E k n (K (.a (.vec .nil))) ({ z.1 with rd := E2E.upd z.1.rd b (some (m, d, V)) }, setU z.2.1 (true, b) r, z.2.2) τ F := by
  rw [exF_ask]
  simp only [funZ, AW.funS, AW.funG, PB.ex_coin, PB.ex_map, h1, h2, if_pos h, PB.ex_ret]
theorem pass_le {b : LR} {y : HR} {i o cs f0} (kb : b.R.kind = .batch) (cn : b.cs = none) (k : FKey) (G : RunOut × VS → Rat) {x : Rat} (x0 : 0 ≤ x)
    (h : FitS b.R.f olds (b.ext (cs.take (b.R.k + 6))) (b.a0 (cs.take (b.R.k + 6))) → let c0 := cs.take (b.R.k + 6)
      ((batchDraw b.R.f b.R.K).E fun d => (unifT (Ix → FP)).E fun t => (unifT Raw).E fun r =>
        let s := fixed (b, y) c0 ((visB b.R.K (b.R.ykn b.v b.t c0 (b.a0 c0)) d.sh).add
          (hidB k b.R.f b.R.K (liveOf b.R c0) b.R.inX (b.R.xkn b.v b.t c0 (b.a0 c0)) d), fun _ => 0, t) r
        G (.pass ((s.2.O i).add (s.2.W i)) cs (s.1.F i), s)) ≤ x) : (passV lawV (b, y) i o cs f0).E G ≤ x := by
  unfold passV; dsimp only; split
  · rw [E_zero_dist]; exact x0
  rw [if_neg (by rw [kb]; nofun), cn, E_map]; dsimp only; split
  · next ft =>
    refine Rat.le_trans (le_of_eq' ?_) (h ft)
    simp only [lawV, Par.fresh, if_neg (show ¬ b.R.kind = .keygen by rw [kb]; nofun), E_bind, E_map, PB.visB_add]
    exact PB.flip_law k _ _ _ _ _ _ _ _ fun a => (unifT (Ix → FP)).E fun t => (unifT Raw).E fun r =>
      let s := fixed (b, y) (cs.take (b.R.k + 6)) (a, fun _ => 0, t) r; G (.pass ((s.2.O i).add (s.2.W i)) cs (s.1.F i), s)
  · rw [E_zero_dist]; exact x0
theorem _root_.E2E.AB.fix_batch (c : Cx) : StFix c .batch := by
  intro h s σ z τ M f f' n b0 b y y' i rp o cs f0 A gen C e eb kb cn _ hn
  simp only [reduceCtorEq, if_false] at hn ⊢
  have eR : b.R = b0.R := by rw [eb]
  have cn0 : b0.cs = none := by rw [← cn, eb]
  have nk : b0.R.kind ≠ .keygen := by rw [← eR, kb]; nofun
  have ok : b.R.Ok := eR ▸ A.hs.ok n _ (A.par e)
  have K := (ok.K_ok kb).1
  have nn := fun (P : FS' (VA × SE)) => exF_nonneg (E := c.E) (k := c.k) (n := c.cap.blk) P z τ fun r z' τ' => C.nn (.a r.1, (r.2, z')) τ'
  obtain ⟨m, rm, k', x, -, -, -, sh, -, dg, -, ke, -, -, cm, -⟩ := A.loads hn e nk
  obtain ⟨G, g1, g2⟩ := sh.fam
  have p : (σ.C (σ.par n).1).Perm b.R.cOld := (List.perm_ext_iff_of_nodup sh.C.2.1 (cOld_nodup _)).2 (eR ▸ cm)
  have fr := (A.fresh e cn0).2.2
  have bl : ∀ a g, VH.blocks ((.reply n i rp, .out (.pass a cs g)) :: flat h) = (flat h).blocks + 8 := fun a g => by
    rw [A.hs.blocks_new rfl (A.par e) (eR ▸ kb) fun ⟨j, u, q⟩ => (A.unpassed e cn0 (A.r.has n hn _ e).1).1 j u q, ← eR, K]
  have bs := A.r.bsum
  have ln := A.r.len
  refine pass_le kb cn c.k _ (nn _) fun ft => ?_
  generalize cs.take (b.R.k + 6) = c0 at ft ⊢
  dsimp only
  by_cases ov : c.cap.blk < (flat h).blocks + 8
  · refine E_le_const _ (nn _) fun d _ => E_le_const _ (nn _) fun t _ => E_le_const _ (nn _) fun r _ => Rat.le_trans (C.over _ _ _ (fun w q => ?_) ?_) (nn _)
    · exact (List.mem_cons.1 q).elim (fun u => u ▸ id) (gen.1 w)
    · exact bl _ _ ▸ ov
  unfold SE.fix
  simp only [kb]
  rw [run_sample ⟨ok.f_pos, ok.f_le, rfl, by rw [ke]; rfl, side_eq kb ▸ (PB.Tr.set_facts ok).1.sublist List.filter_sublist,
    by have := PB.Tr.hon_len ok; have := ok.f_pos; rw [side_eq kb]; omega, by rw [List.map_map]; exact Nat.le_trans (Nat.add_le_add_right bs _) (by omega)⟩
    (by omega), show batchDraw b.R.f b.R.K = batchDraw b.R.f 32 by rw [K]]
  refine E_mono _ fun d => E_mono _ fun t => ?_
  generalize b.R.xkn b.v b.t c0 (b.a0 c0) = xk
  generalize b.R.ykn b.v b.t c0 (b.a0 c0) = yk
  have hB : (z.1.h.bats ++ [(⟨b.R.f, 32, b.side, xk, d, t⟩ : HBat)])[σ.nb]? = some ⟨b.R.f, 32, b.side, xk, d, t⟩ := by
    rw [← ln.2.1]; exact List.getElem?_concat_length
  have rn : z.1.rd σ.nb = none := byContradiction fun q => Nat.lt_irrefl _ ((A.r.rd _).1 q)
  dsimp only
  refine Rat.le_trans (E_mono _ fun r => ?_) (le_of_eq' (run_ready (G := G) (B := ⟨b.R.f, 32, b.side, xk, d, t⟩) (by exact hB) (by exact g1)
    (by exact ⟨rn, vw_ok ok kb ft p xk d t, sh.C.1, by rw [g2, dg]; exact congrArg Par.f eR⟩) _ _).symm)
  rw [exF_ret, if_neg (show ¬ (b.fixK c0 _).R.kind = .reshare by rw [show (b.fixK c0 _).R = b.R from rfl, kb]; nofun)]
  refine C.le _ _ _ _ (A.fix e cn0 hn nk (r' := fixed (b, y) c0 _ r) (σ' := { σ with nb := σ.nb + 1, blk := E2E.upd σ.blk n (some σ.nb) })
    ⟨eR, rfl, by rw [eb]; rfl, rfl, rfl⟩ ⟨fun m F q => ⟨q, raw_ne (x := (true, σ.nb)) (y := (false, m)) nofun _ _, rfl⟩, fun a B q => ?_, fun a w q => ?_, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl
    (fun _ _ => ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl, rfl, rfl, c0, _, _, kb, rfl, hB, ⟨_, if_pos rfl, rfl⟩, ⟨rfl, rfl, rfl, fun j q => side_eq kb ▸ q⟩,
      ⟨rfl, rfl, rfl, rfl⟩, fun j _ => ?_, yk, ?_, ?_⟩) ⟨ln.1, by simp [ln.2.1]⟩ (fun a => ?_) ?_)
  · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 q).1).trans q
  · have ne : a ≠ σ.nb := fun u => by rw [u, rn] at q; cases q
    exact ⟨(if_neg ne).trans q, raw_ne (x := (true, σ.nb)) (y := (true, a)) (fun u => ne (congrArg Prod.snd u)) _ _⟩
  · rw [show hidB c.k b.R.f b.R.K = hidB c.k b.R.f 32 by rw [K]]
    refine out_eq (kn := fun _ _ => 0) ok kb p (B := ⟨b.R.f, 32, b.side, xk, d, t⟩) ⟨rfl, K.symm, rfl⟩ r y j ⟨?_, rfl, rfl, rfl⟩
    rw [← zero_eq (yk := yk) (st := d.sh) (kn := fun _ _ => 0) ok kb p, ← raw_set (x := (true, σ.nb)) (by dsimp only; omega) z.2.1 r]; rfl
  · show knOf _ _ _ _ = _
    rw [A.r.sd (List.ne_nil_of_mem hn)]; rfl
  · have := PB.Tr.FitS.add (vis_fit ok ft ((visB b.R.K yk d.sh).add (hidB c.k b.R.f b.R.K (liveOf b.R c0) b.R.inX xk d))) (zero_fit (c0 := c0) ok r)
    rw [AW.sz] at this
    exact K ▸ this
  · show E2E.upd z.1.rd σ.nb _ a ≠ none ↔ a < σ.nb + 1
    unfold E2E.upd; split
    · exact iff_of_true nofun (by omega)
    · rw [A.r.rd]; omega
  · rw [bl]; simp only [List.map_append, List.sum_append_nat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

end E2E.AB.FB
