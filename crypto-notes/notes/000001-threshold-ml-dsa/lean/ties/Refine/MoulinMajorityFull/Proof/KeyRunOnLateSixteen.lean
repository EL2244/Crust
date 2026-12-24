import Refine.MoulinMajorityFull.Proof.KeyMakingCap
import Refine.MoulinMajorityFull.Proof.KeyRunOnLateTests
open Common Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable {G : Setup}

theorem masked_congr {b : Bool} {n : ℕ} {P : Pairs Fp} {v v' : ℕ → Fp} (h : ∀ i < n, v i = v' i) :
    (maskedOpen b n P v : Program Fp (ℕ → Fp)) = maskedOpen b n P v' := by
  unfold maskedOpen openRelations
  congr 2
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.1 hi)]

theorem capVals_congr (l : ℕ → ℕ → Fp × Fp) {o o' : ℕ → Fp} (cap : ℕ → ℕ) (h : ∀ i < 2, o i = o' i) :
    ∀ i < 2, capVals l o cap i = capVals l o' cap i := fun i hi => by simp only [capVals, h i hi]

theorem IsMasked.ext {c c' : program.Program} {g : program.Masked} {z : Wv × (ℕ × ℕ) × (ℕ × ℕ)} (h : IsMasked c g z)
    (e : Ext c c') : IsMasked c' g z := ⟨h.1.ext e, h.2⟩

theorem testsAt_zero (T : ℕ → List (Fp × Fp)) : testsAt 0 T = Program.done (segsAt ((List.range 4).map T)) := by
  unfold testsAt
  rw [show (all 4 fun n => (fun l j => l.getD j (0 : Fp × Fp)) <$> mergeRounds 0 (T n)) = all 4 fun n => Program.done fun j => (T n).getD j 0 from
    all_congr fun n _ => rfl, all_done]
  congr 1; funext n j
  by_cases hn : n < 4 <;> simp [hn, segsAt, List.getD_eq_getElem?_getD]

theorem capStage_sends (r : Row) (o : ℕ → Fp) (l : ℕ → ℕ → Fp × Fp) : (capStage r o l).Flies := by
  unfold capStage maskedOpen
  rw [Program.flies_map]; trivial

variable [X : MoulinMajority.Rust.Ext] {Self S : Type}

theorem sixteen_meets (I : prep.Running Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown) (nOf : S → ℕ)
    {t : MoulinMajority.Task G} {i : Party G} (hL : ShowLaws p Rel nOf t i Flight Out Shown)
    (hfl : t.rounds.getD 15 [] = [.sum t.dealers [(false, 2)]]) {o : PartyState G}
    {x : Self} {s : S} (hx : Rel x s) (hn : nOf s = 16) (ho : p.own s = o)
    {c : program.Program} {m : Prog} (hc : Prog.Is c m) (hfolm : i ∈ t.dealers → m.follows = false) (hf : m.Fine (ptsG t i o))
    {tests : circuit.Comparisons} {K : Ys → List (List (Fp × Fp))} (hK : ∀ ys, m.SegsAt ys (segsOf tests) (K ys))
    (hfree : m.SegsFree (segsOf tests)) (hl : (segsOf tests).map (·.length) = [2, 2, 2, 2])
    {ow : alloc.vec.Vec field.Fp} {ov : ℕ → Fp} (hov : Fps ow.val 2 ov) {cls : params.Params}
    (hcls : ClassReads cls (G.params t.committee)) (ht : m.PreTake true 2)
    (hu : ∀ k < 2, m.first true + m.taken true + k ∉ m.used) (hfit : m.Fits 64)
    (hq : m.count + 2 < 2 ^ 31 ∧ m.products + 4 < 2 ^ 32)
    {oF : Ys → ℕ → Fp} (hoF : ∀ v, ∀ u < 2, oF (m.path v) u = ov u)
    {z : Ys → (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp)} {fourth : key.Fourth} {tied half : program.Masked}
    {e16 : PreCommit G (Outputs Affine × List OpenedRelation × ℕ)}
    (hA : ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p
      (keptTw t i o).p (testStage t.row (ptsG t i o true) oF z 1 K) e16 m 16)
    {Rf : core.result.Result key.Outputs End → Self × program.Program → Last (Outputs Affine × List OpenedRelation × ℕ) × S → Prop}
    (hend : ∀ x' s' c' m15 (sums : List Fp) (g : program.Masked) (bitsF : Ys → ℕ → Fp) e', Rel x' s' → nOf s' = 17 →
      p.own s' = o → Prog.Is c' (m15.land sums) → Ext c c' → m.Grows m15 64 → m15.taken true = m.taken true + 2 →
      m15.taken false = m.taken false → m15.count = m.count + 2 → m15.products = m.products + 4 → sums.length = 2 →
      (m15.land sums).Fine (ptsG t i o) →
      IsMasked c' g (wv g.values, (m.taken true, m.taken true + 2), (m.count, m.count + 2)) →
      m15.Has (wv g.values) 2 bitsF →
      (∀ ys k, k < 2 → bitsF ys k = ptsG t i o true (m.taken true + k) + ys (m.count + k)) →
      ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p
        (keptTw t i o).p (fun ys => makingEnd (ptsG t i o true) (z ys) (bitsF ys)) e' (m15.land sums) 17 →
      Meets X.toTables (fun z : Self × program.Program => line z.1) endKind
        (ok (.Ok { tied := tied, half := half, bits := g }, x', c')) ((earlyP p e').run s') (line x') Rf) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind
      (afterEleven I x c tests ow fourth tied half cls) ((earlyP p e16).run s) (line x) Rf := by
  have hp : ptsG t i o false = rd' (plainTw t i o).p := rfl
  have hk : ptsG t i o true = rd' (keptTw t i o).p := rfl
  have hafresh : key.afresh = ok () := by
    obtain ⟨u, e, -⟩ := spec_imp_exists afresh_spec
    cases u; exact e
  have hd : (alloc.vec.Vec.deref ow).val = ow.val := Slice.from_val ..
  have hcap := caps_of_reads hcls
  unfold afterEleven
  refine Check.meets_step (capped_spec hc hf tests hK hfree hl (alloc.vec.Vec.deref ow) ov (by rw [hd]; exact hov.1)
    (fun u hu => by rw [hd]; exact hov.2 u hu) cls t.row ⟨hcap.1, hcap.2.1⟩ ht hu hfit hq) fun zz hz => ?_
  obtain ⟨g, c15⟩ := zz
  obtain ⟨m15, bitsF, hW, htt, htf, hcnt, hmk, hhas, hst, hprod, hform⟩ := hz
  simp only [hafresh, bind_tc_ok]
  let Kc : core.result.Result Unit End → Self × program.Program →
      Result (core.result.Result key.Outputs End × Self × program.Program) := fun r L => do
    let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf9 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok { tied := tied, half := half, bits := g }, L.1, L.2)
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r10 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
      ok (r10, L.1, L.2)
  show Meets _ _ _ (prep.reveal I x c15 >>= fun z => Kc z.1 z.2) _ _ _
  have hlen4 : ∀ ys, (K ys).length = 4 := fun ys => by
    have e := segsAt_lengths (hK ys)
    rw [hl] at e
    simpa using (congrArg List.length e).symm
  have hT : ∀ ys, (List.range 4).map (fun n => (K ys).getD n []) = K ys := fun ys => by
    have := map_getD_range (K ys) id []
    rw [List.map_id, hlen4] at this
    exact this.symm
  refine show_step hI hL.toShowParty hp hk hx ho hn hW.is hA
    (Q' := fun ys => makingEnd (ptsG t i o true) (z ys) (bitsF ys))
    (fun v => ?_) (fun v => ?_)
    (by
      have hw15 : m15.waiting = 2 := by
        simp only [Prog.waiting, hcnt, hW.grows.same.2.2.2.2, hA.2.1]; omega
      rw [hw15]; exact hfl)
    (fun hd => hW.grows.same.1.trans (hfolm hd)) (by norm_num)
    ⟨hW.grows.same.2.2.2.1, hW.grows.same.2.2.2.2⟩
    (fun y σ hyn hσ hσo => hL.quiet y σ hyn (by omega) (by omega)) ?_ ?_
  · show Steps _ _ m m15 [testsAt 0 _ >>= _ >>= _] _
    refine step16 t.row (oF (m.path v)) _ (z (m.path v)) (fun n => (K (m.path v)).getD n []) ?_
    rw [hT, masked_congr (capVals_congr _ _ fun u hu => hoF v u hu)]
    exact hst (m.path v)
  · show (testsAt 0 _ >>= _ >>= _).Flies
    rw [testsAt_zero]
    exact (Program.Flies.bind (capStage_sends _ _ _) _).1
  · intro x' c'' s' e' sums hR hn' ho' hsl his hext hA'
    simp only [Kc, prep_branch_ok, bind_tc_ok]
    have hlen15 : m15.values.length = m.count := by rw [hW.grows.same.2.2.2.2]; exact hA.2.1
    have hsl2 : sums.length = 2 := by rw [hsl]; simp only [Prog.waiting, Prog.count] at hcnt hlen15 ⊢; omega
    exact hend x' s' c'' m15 sums g bitsF e' hR (by rw [hn']) ho' his (hW.ext.trans hext) hW.grows htt htf hcnt hprod hsl2
      (hW.fine.land (by show m15.values.length + sums.length = m15.count; rw [hlen15, hsl2, hcnt]))
      (IsMasked.ext hmk hext) hhas hform hA'
  · intro e' L'
    simp [Kc]

end Refine.MoulinMajorityFull.Key
