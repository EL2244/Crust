import Ml87.Common.Tools.Prog
import Ml87.Nilas.Statement.Quantum
import Ml87.Nilas.Proof.Steps.Kept
import Ml87.Nilas.Proof.Quantum
-- A copy of `Nilas.Proof.Steps.Quantum` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The reductions of the bound that pays each rule once are quantum programs around a quantum adversary -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop Quantum ShortLived ShortLived.Layers Nilas.Plan Nilas.Layers Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {qI : ℕ}

/-- A desk that holds the cells and nothing else. -/
def deskOf (t : Layers.Cells P) : Desk P I := { Desk.start P I [] with shareCells := t.1, nonceCells := t.2 }
theorem answerG_cells (d : Desk P I) (x : Point I.PK P.b) :
    answerG P I d x = answerG P I (deskOf (d.shareCells, d.nonceCells)) x := by cases x <;> rfl
theorem reads_core (n U u : ℕ) : (coreLayer P I n U u).Reads Move.isOracle ShortLived.Move.isHash
    (fun s => (s.2.shareCells, s.2.nonceCells)) (fun t => onPoint (answerG P I (deskOf t))) fun k => max k 2 where
  host s x hx := by
    cases x with
    | point x =>
      show (fun r => (r.1, s.1, r.2)) <$> coreHost P I U u s.1 (.point x) s.2 = _
      rw [coreHost_point, answerG_cells]
      exact Functor.map_map ..
    | _ => cases hx
  weigh t x k hx := by
    cases x with
    | point x => exact weigh_answerG _ x k
    | _ => cases hx
theorem coded_core : Coded Move.isOracle ShortLived.Move.isHash
    (fun t : Layers.Cells P => onPoint (P := P) (I := I) (answerG P I (deskOf t))) 2 := fun G _ code => by
  refine ⟨sideOf code, fun u z v => ?_, fun t x hx => ?_⟩
  · cases z with
    | sharePad h i d => exact fun _ _ e => (Prod.mk.inj (u (.point (.share h i 0)) rfl e)).2
    | noncePad h i d => exact fun _ _ e => (Prod.mk.inj (u (.point (.nonce h i 0)) rfl e)).2
    | _ => exact v
  · cases x with
    | point x =>
      cases x with
      | h y => exact .inl ⟨.hash y, id, rfl, rfl, fun _ => rfl⟩
      | share h i op =>
        refine .inr ?_
        simp only [onPoint, answerG]
        split
        · trivial
        · exact ends_two (R := Two ShortLived.Move.Reply Priv.Ans) (o := onSide fun _ => true)
            (x := Sum.inr (Priv.shareDig h i op)) rfl (y := fun d => Sum.inr (Priv.sharePad h i d)) fun _ => rfl
      | nonce h i op =>
        refine .inr ?_
        simp only [onPoint, answerG]
        split
        · trivial
        · exact ends_two (R := Two ShortLived.Move.Reply Priv.Ans) (o := onSide fun _ => true)
            (x := Sum.inr (Priv.nonceDig h i op)) rfl (y := fun d => Sum.inr (Priv.noncePad h i d)) fun _ => rfl
      | _ => exact .inr (ends_one rfl _)
    | _ => cases hx
theorem steps_core (hI : Bounded I qI) (n U u : ℕ) {c kH kP kM w} (m : LowMarks (P := P) (I := I) c kH kP kM)
    (h1 : n * (kH * qI) ≤ w) (h2 : coreCost P.T qI kH kP kM ≤ w) :
    (coreLayer P I n U u).Steps Move.isOracle c (fun s => Kept U s.2) w :=
  ⟨fun a => spends_of (P := fun y : _ × (Rho × Mat) × Desk P I => Kept U y.2.2) ((calls_coreFirst m hI n U u a).mono h1).law
      (leaves_seq _ fun _ => leaves_pure ⟨fun _ _ h => (nomatch h), fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩),
    fun x s hx hs => spends_of (P := fun y : _ × (Rho × Mat) × Desk P I => Kept U y.2.2)
      ((calls_coreHost m hI U u s.1 hx s.2).mono h2).map.law (Leaves.map _ (kept_coreHost hs u s.1 x)),
    fun _ _ _ => trivial⟩
theorem above_core (hI : Bounded I qI) (n U u : ℕ) : ShapedAbove (coreLayer P I n U u) Move.isOracle ShortLived.Move.isHash
    (fun s => (s.2.shareCells, s.2.nonceCells))
    (fun t : Layers.Cells P => {x | t.1 x ≠ none}.encard + {x | t.2 x ≠ none}.encard ≤ (U * (P.cap + 1) : ℕ))
    (fun k => max k 2) (perMove P n qI) 1 2 True :=
  ⟨_, fun s => Kept U s.2, reads_core n U u,
    steps_core hI n U u (.all _) (by unfold perMove; nlinarith) (by unfold perMove coreCost; nlinarith [Nat.zero_le (n * qI)]),
    steps_core hI n U u lowMarks_msg (by simp) (by simp [coreCost]), fun _ hs => hs.small,
    fun _ => ⟨coded_core, fun y hy => by
      cases y with
      | hash y => exact ⟨.point (.h y), rfl, rfl⟩
      | _ => cases hy⟩⟩
/-- A reduction of the one-signer game, run on `toCore U u`. -/
theorem solves_lattice (hI : Bounded I qI) (n U u : ℕ) {α' : Type} [Nonempty α'] {fix : (Rho × Mat) × Vec 8 Fq → Prg Fixed}
    {fin : (Rho × Mat) × Vec 8 Fq → Bytes × List Sig → Sim → Prg α'}
    {F : ShortLived.Adversary (signer P) → (Rho × Mat) × Vec 8 Fq → Prg α'} {k : ℕ} (h2 : 2 ≤ k)
    (hF : ∀ 𝒜, F 𝒜 = (simLayer (signer P) Prod.fst fix fin).run 𝒜) (hf : ∀ i, (fix i).Calls (fun _ => true) k)
    (hl : ∀ i out st, (fin i out st).Calls (fun _ => true) k) :
    Solves P I (laws Priv.law fun e => e.elim) (fun _ : Bytes => true) (fun 𝒜 => F (toCore P I n U u 𝒜)) (Nilas.Small P U)
      (fromTables P I) 2 (perMove P n qI + 2 * k) 3 := by
  have s := (Shaped.comp one_le_two (above_core hI n U u)
    (shaped (signer P) Prod.fst fix fin (c := id) (fun _ => le_rfl) one_le_two True h2 hf hl)).mono
    (w' := perMove P n qI + 2 * k) (fits' := Nilas.Small P U) (by simp) fun _ h => h
  refine pinned ((coreLayer P I n U u).comp (simLayer (signer P) Prod.fst fix fin)) _ (fun x t => ?_)
    (s.reduction (fun 𝒜 => ?_) rfl ⟨fun z => ?_, fun z => ?_⟩ small_moves (small_const _) (.inr (.inl ⟨trivial, le_rfl, le_rfl⟩)))
  · obtain ⟨⟨a, d⟩, c, st⟩ := t
    cases x with
    | h y =>
      dsimp only [Layer.comp, Law.nest, coreLayer]
      rw [coreHost_point]
      dsimp only [answerG, fromTables]
      refine (congrArg _ ((Common.serve_map ..).trans (congrArg _ ((Common.serve_map ..).trans
        (congrArg _ (Common.serve_call ..)))))).trans ?_
      dsimp only [Layer.inner, simLayer, simStep, look]
      cases st.table y <;> rfl
    | share h i op =>
      dsimp only [Layer.comp, Law.nest, coreLayer]
      rw [coreHost_point]
      dsimp only [answerG, fromTables]
      cases d.shareCells (h, i, op) <;> rfl
    | nonce h i op =>
      dsimp only [Layer.comp, Law.nest, coreLayer]
      rw [coreHost_point]
      dsimp only [answerG, fromTables]
      cases d.nonceCells (h, i, op) <;> rfl
    | _ => rfl
  · rw [hF, toCore_eq, composes]
  · rcases z with z | z
    exacts [uniform_priv z, z.elim]
  · rcases z with z | z
    exacts [kinds_priv z, z.elim]
theorem solvers : Solvers := fun P I _ W n U w qI hI =>
  ⟨pointwise, fun 𝒜 h => ⟨cut_same 𝒜 h, fun u => cut_eq w _ (leaves_toCore n U u h)⟩, fun p => solves_euf n p hI,
    solves_msis hI n w, fun u =>
    ⟨solves_lattice hI n U u (by omega) (toKey_eq W w) (fun i => (calls_keyFix W i).mono (by simp; omega)) fun i out st =>
      (calls_keyEnd w i out st).mono (by omega),
    solves_lattice hI n U u (by omega) (toSis_eq W w) (fun i => (calls_sisFix W i).mono (by simp; omega)) fun i out st =>
      (calls_sisEnd w i out st).mono (by omega)⟩⟩
theorem boundQuantum_of (h : BoundRules) : BoundQuantum :=
  fun P I _ W eS μ n qS U w qI q d k 𝒜 fit hI moves caps =>
    h P I W eS μ n qS U w qI 𝒜.shadow _ fit hI moves ((rulesMeet _ _ _ _ _).2 𝒜 q d k caps)
end Nilas.Steps
