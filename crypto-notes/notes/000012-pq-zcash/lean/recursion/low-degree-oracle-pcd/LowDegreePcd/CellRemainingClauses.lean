import LowDegreePcd.CellFullStatement
import LowDegreePcd.AlgorithmRuns
/-! The compiler with cells, remaining clauses: DAG size, simulated statement, N = 0, prover's trace only. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle
variable {F Φ Y Ty Sym Blk Ix St Wit Cl C Pt W Dig N : Type*} [Field F] [AddCommGroup Φ] [Module F Φ]
  [AddCommGroup Y] [Module F Y] [Fintype Y] [Fintype (Φ →ₗ[F] Y)] [Fintype W]
  [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk]
namespace PCDBlocks
variable (Z : PCDBlocks F Φ Y Ty Sym Blk Ix St Wit Cl C Pt W Dig N) (R : LRun Y Z.Lc)

lemma Accept.norm {f X x z ω cs} (ac : Z.Accept (Z.tab f X) x z ω cs) :
    ∃ sk p', Z.M.ChHeads (Z.tab f X) sk ∧ sk.top = ω ∧ X ω ∧ Pre.Rel (Z.M.Under (Z.tab f X)) p' (sk.recoin (Z.cv f)) ∧
      Z.O.V x z p' (cs ω) ∧ sk.recoin cs = sk.recoin (Z.cv f) := by
  obtain ⟨sk, p', k, e, ⟨y, a3⟩, b1, _, a4, a6, _⟩ := ac
  have rc := Pre.recoin_congr (b1.imp (Pr' := fun a => cs a = Z.cv f a) fun a c => funext fun i => by
    obtain ⟨y, c1, c2⟩ := c i
    rw [← c2, ← (tab_some.1 c1).2]; rfl)
  exact ⟨sk, p', k, e, (tab_some.1 a3).1, rc ▸ a4, a6, rc⟩

/-- at most T nodes (x, z, ω) are accepted, if V reads (x, z) from the messages -/
theorem dag_card (hB : R.T ≤ Z.Lc.B) {f} (nc : Z.M.NoColl (Z.fin R f))
    (stmt : Pre (Word Ty Sym) (Blk → C) → St × Cl)
    (bind : ∀ x z p' p ρ, Z.O.V x z p' ρ → Pre.Rel Word.Sub p' p → stmt p = (x, z))
    (s : Finset (St × Cl × W)) (hs : ∀ k ∈ s, ∃ cs, Z.Accept (Z.fin R f) k.1 k.2.1 k.2.2 cs) : s.card ≤ R.T := by
  refine le_trans (card_le_card_of_injOn (fun k => k.2.2) (fun k hk => ?_) ?_)
    (LRun.open_card (hd := Z.hd) hB f le_rfl)
  · obtain ⟨_, ac⟩ := hs k hk
    obtain ⟨sk, _, c, e, o, _⟩ := ac.norm
    rw [Z.round_hd _ (e ▸ c.round)] at o
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, o⟩)
  rintro ⟨x, z, ω⟩ h ⟨x', z', ω'⟩ h' (rfl : ω = ω')
  obtain ⟨_, ac⟩ := hs _ h
  obtain ⟨_, ac'⟩ := hs _ h'
  obtain ⟨sk, p, k, e, _, r, v, _⟩ := ac.norm
  obtain ⟨sk', p', k', e', _, r', v', _⟩ := ac'.norm
  obtain rfl := k.uniq nc k' (e.trans e'.symm)
  cases (bind _ _ _ _ _ v (Fmt1.rel_sub nc r)).symm.trans (bind _ _ _ _ _ v' (Fmt1.rel_sub nc r'))
  rfl
/-- memoising on ω is sound: the extracted trace does not depend on who supplied the coins -/
theorem ext_memo {f} (h : Z.Off R f) {t} (ht : t ≤ R.n) {x z ω cs x' z' cs'} (o : R.Open Z.hd t f (Z.hd ω))
    (a : Z.Accept (Z.fin R f) x z ω cs) (a' : Z.Accept (Z.fin R f) x' z' ω cs') :
    Z.ext (Z.db (R.S t f) f) ω cs = Z.ext (Z.db (R.S t f) f) ω cs' := by
  obtain ⟨sk, p, k, rfl, _, _, _, c⟩ := a.norm
  obtain ⟨sk', p', k', e', _, _, _, c'⟩ := a'.norm
  obtain rfl := k.uniq h.nc k' e'.symm
  unfold ext
  rw [(h.settled ht).parseHeads h.nc k (o.mono (by omega)), (h.settled ht).parseHeads h.nc k (o.mono (by omega))]
  unfold Fmt1.tr; rw [c, c']

theorem sim_binds {q} (nc : Z.M.NoColl q) (encx : St → Word Ty Sym)
    (reads : ∀ x z p' ρ, Z.O.V x z p' ρ → (encx x).Sub p'.first)
    (inj : ∀ x x' m, (encx x).Sub m → (encx x').Sub m → x = x')
    {x z ω cs sk x'} (ac : Z.Accept q x z ω cs) (k : Z.M.ChHeads q sk) (e : sk.top = ω)
    (u : Z.M.Under q (encx x') sk.first) : x = x' := by
  obtain ⟨sk', p, k', e', _, _, _, r, v, _⟩ := ac
  obtain rfl := k.uniq nc k' (e.trans e'.symm)
  have := r.first
  rw [Pre.first_recoin] at this
  exact inj _ _ _ (fun a b c => this.sub nc a b (reads _ _ _ _ v a b c)) (u.sub nc)

/-- **N = 0, prover's trace only.** After t steps the prover names ω and its digest σ (and the coins). -/
theorem strict {η} (hB : R.T ≤ Z.Lc.B) (hB' : Z.O.u' ≤ Z.Lc.B') (h0 : 0 ≤ η) (hη : Z.Eta η) (hδ : 0 ≤ Z.O.δ)
    (np : ∀ j f, R.prog j f = none) {t} (ht : t ≤ R.n) (ω : (Φ →ₗ[F] Y) → W) (σ : (Φ →ₗ[F] Y) → Dig)
    (m : ∀ f g, Agree (R.S t f) f g → ω g = ω f ∧ σ g = σ f) :
    P (fun f => ∃ ixs x z cs, Z.Closed ixs ∧ Z.dig f (ω f) = σ f ∧ Z.Accept (Z.fin R f) x z (ω f) cs ∧
      Z.Indexed (Z.fin R f) ixs (Z.key x) ∧ Z.O.tru f z ∧
      ¬ Z.Unf (Z.db (R.S t f) f) (Z.fin R f) f ixs (fun _ => False) (x, z, ω f, cs)) ≤ Z.κ R.T η + η := by
  have g := master1 (fun f => Z.Lc.e (ω f) ∉ R.S t f) (R.S t) (fun f => Z.Lc.e (ω f))
    (fun f y => Z.hh (ω f) y = σ f) η (fun f g a b => by
      simp only [(m f g b).1, (m f g b).2, R.meas0 t f g b]; exact ⟨a, trivial, trivial, fun _ h => h⟩)
    (fun _ a => a) (fun f _ => Z.fib hη _ _)
  have o := Z.off_le R hB hB' h0 hη hδ (fun i f _ _ s => by simp [np] at s)
    ⟨fun i f s => by simp [np] at s, fun f x ⟨_, _, s, _⟩ => by simp [np] at s,
      fun f x ⟨_, _, s, _⟩ => by simp [np] at s⟩
  rw [R.M_noprog np] at o
  refine le_trans (P_mono ?_) ((P_or _ _).trans (add_le_add o (g.trans (mul_le_of_le_one_right h0 (P_le_one _)))))
  rintro f ⟨ixs, x, z, cs, cl, d, ac, ix, tr, nu⟩
  by_cases c : Z.Lc.e (ω f) ∈ R.S t f
  · refine .inl ⟨fun i _ s => by simp [np] at s, fun gd => nu ?_⟩
    have e : R.ProgdBy t f = fun _ => False := by
      funext x; simp [LRun.ProgdBy, np]
    exact e ▸ gd.unfold cl ht t le_rfl x z _ cs (open_S c) ac ix tr
  · exact .inr ⟨c, d⟩

/-- the index under a key is unique -/
theorem index_binds {q} (nc : Z.M.NoColl q) (inj : ∀ i i' m, (Z.O.enc i).Sub m → (Z.O.enc i').Sub m → i = i')
    {x z ω cs ixs ixs'} (ac : Z.Accept q x z ω cs) (a : Z.Indexed q ixs (Z.key x)) (b : Z.Indexed q ixs' (Z.key x)) :
    ixs (Z.which x) = ixs' (Z.which x) := by
  by_cases pl : Z.plain
  · exact inj _ _ (fun _ => none) (fun p s e => by rw [Z.plain_ok pl] at e; cases e)
      fun p s e => by rw [Z.plain_ok pl] at e; cases e
  obtain ⟨_, _, _, _, _, _, _, _, _, c | ⟨w, _, s⟩⟩ := ac
  · exact absurd c pl
  obtain ⟨r, r1, r2⟩ := a.resolve_left pl (Z.which x)
  obtain ⟨r', r1', r2'⟩ := b.resolve_left pl (Z.which x)
  obtain rfl := nc _ _ _ _ _ s r1 r1'
  exact inj _ _ _ (r2.sub nc) (r2'.sub nc)

/-- the verifier opens x and (Z, v) in full; encodings are injective -/
structure Reads where
  encx : St → Word Ty Sym
  stmt : Pre (Word Ty Sym) (Blk → C) → St × Cl
  reads : ∀ x z p' ρ, Z.O.V x z p' ρ → (encx x).Sub p'.first
  bind : ∀ x z p' p ρ, Z.O.V x z p' ρ → Pre.Rel Word.Sub p' p → stmt p = (x, z)
  injx : ∀ x x' m, (encx x).Sub m → (encx x').Sub m → x = x'
  inji : ∀ i i' m, (Z.O.enc i).Sub m → (Z.O.enc i').Sub m → i = i'
/-- all clauses of the compiler theorem -/
structure Full (H : Z.Reads) (f : Φ →ₗ[F] Y) : Prop where
  good : Z.Good R f
  size : ∀ s : Finset (St × Cl × W), (∀ k ∈ s, ∃ cs, Z.Accept (Z.fin R f) k.1 k.2.1 k.2.2 cs) → s.card ≤ R.T
  memo : ∀ t ≤ R.n, ∀ x z ω cs x' z' cs', R.Open Z.hd t f (Z.hd ω) → Z.Accept (Z.fin R f) x z ω cs →
    Z.Accept (Z.fin R f) x' z' ω cs' → Z.ext (Z.db (R.S t f) f) ω cs = Z.ext (Z.db (R.S t f) f) ω cs'
  /-- if at some time i the statement x' sits under the first head of an accepted claim and its keys are
  indexed by ixs' (as the simulator arranges before it programs), the claim is on the same (C, x) -/
  same : ∀ t ≤ R.n, ∀ i ≤ R.n, ∀ x z ω cs sk ixs x' ixs', Z.Accept (Z.fin R f) x z ω cs →
    Z.Indexed (Z.fin R f) ixs (Z.key x) → Z.M.ChHeads (Z.db (R.S t f) f) sk → sk.top = ω →
    Z.M.Under (Z.db (R.S i f) f) (H.encx x') sk.first → Z.Indexed (Z.db (R.S i f) f) ixs' (Z.key x') →
    x = x' ∧ ixs (Z.which x) = ixs' (Z.which x')
  /-- the table fin holds all points queried or programmed and, by Unf, the rows of the nodes; no two of its heads
  of one type share a digest -/
  distinct : ∀ w w', Z.hd w = w → Z.hd w' = w' → (Z.fin R f w).isSome → (Z.fin R f w').isSome →
    Z.M.ty w = Z.M.ty w' → Z.dig f w = Z.dig f w' → w = w'
/-- **Compiler with cells, all clauses at once.** -/
theorem cell_pcd_extraction_full {Non : Type*} [Fintype Non] [Nonempty Non] (H : Z.Reads) (Q : SimRunNonce Y Non Z.Lc Z.hd Z.hh)
    {η : ℝ} (hB : Q.T ≤ Z.Lc.B) (hB1 : Z.O.u + 1 ≤ Z.Lc.B') (hB2 : Z.O.u' ≤ Z.Lc.B') (h0 : 0 ≤ η) (hη : Z.Eta η)
    (hδ0 : 0 ≤ Z.O.δ) (hδ : Z.O.δ ≤ η) (hN : ∀ s, P (fun v => Q.nn v = s) ≤ η) (hν : ∀ om, (Q.R om).NuFresh Z.Lc.e Z.hh η)
    (so : ∀ om, Z.SimOK (Q.R om)) :
    Q.Pr (fun om f => ¬ Z.Full (Q.R om) H f) ≤
      Q.T * Z.O.ε + Q.T * ((Q.T + 1) / 2 + Z.O.u' + Q.nS * (Z.O.u + 2)) * η := by
  refine (Q.Pr_mono fun om f n o => n ⟨o.good, Z.dag_card _ (by rw [Q.R_T]; exact hB) o.nc H.stmt H.bind,
    fun t ht _ _ _ _ _ _ _ a b c => Z.ext_memo _ o ht a b c, ?_, fun w w' a a' b b' t d => by
      obtain ⟨_, b⟩ := Option.isSome_iff_exists.1 b
      obtain ⟨_, b'⟩ := Option.isSome_iff_exists.1 b'
      by_contra c
      exact o.h1 ⟨w, w', c, t, a ▸ (tab_some.1 b).1, a' ▸ (tab_some.1 b').1, d⟩⟩).trans
    ((Z.cell_pcd_extraction_off Q hB hB1 hB2 h0 hη hδ0 hN hν so).trans ?_)
  swap
  · intro t ht i hi x z ω cs sk ixs x' ixs' ac ix k e u ix'
    obtain rfl := Z.sim_binds o.nc H.encx H.reads H.injx ac (k.mono (o.settled ht).sub) e (u.mono (o.settled hi).sub)
    exact ⟨rfl, Z.index_binds o.nc H.inji ac ix (ix'.imp id fun ix' ν =>
      let ⟨r, a, b⟩ := ix' ν; ⟨r, a.mono (o.settled hi).sub, b.mono (o.settled hi).sub⟩)⟩
  · have := mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg Q.T)
    rw [Nat.cast_choose_two]; linarith
end PCDBlocks

end LowDegreeOracle
#print axioms LowDegreeOracle.PCDBlocks.dag_card
#print axioms LowDegreeOracle.PCDBlocks.ext_memo
#print axioms LowDegreeOracle.PCDBlocks.sim_binds
#print axioms LowDegreeOracle.PCDBlocks.strict
#print axioms LowDegreeOracle.PCDBlocks.cell_pcd_extraction_full
