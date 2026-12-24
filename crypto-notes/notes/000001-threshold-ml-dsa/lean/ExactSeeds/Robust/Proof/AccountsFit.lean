import ExactSeeds.Robust.Proof.AccountsDefs
import RobustTools.Proof.VeilsSpan
import RobustTools.Proof.Verdict
/-! Stores, masks and veils have degree `f`, split into known and hidden parts, and stay on fixed addresses. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Acc
open Classical Finset Function Common Engine Setup
open RobustTools (Quad Claim Checks Accounting Veiling Affine Lies veil)
open Shares (Rg Place Wire)
open SeedEngine (Points Sets)
open RobustTools (only holding point_add)
open RobustTools.Proof (Veil.veil_add Veil.shares Veil.lies)
open scoped ENNReal

section Split
variable {H K : Type} [Fintype H] [CommRing K] (π : Points H K) {f : ℕ} (a : K) (C : Finset H) (hid kn : Sets H f → K)
  [∀ U : Sets H f, Decidable (C ⊆ U.1)] (j : H) {l : H}
theorem pick_split : (fun U : Sets H f => if C ⊆ U.1 then hid U else kn U) =
    (fun U : Sets H f => if C ⊆ U.1 then 0 else kn U) + only (holding f C) hid := by
  funext U
  by_cases c : C ⊆ U.1 <;> simp [only, c]
/-- A point splits into the part of the known streams and the part of the hidden ones. -/
theorem point_pick : π.point a (fun U : Sets H f => if C ⊆ U.1 then hid U else kn U) l =
    π.point a (fun U : Sets H f => if C ⊆ U.1 then 0 else kn U) l + π.point a (only (holding f C) hid) l := by
  rw [pick_split, point_add]
theorem veil_pick : veil π a j (fun U : Sets H f => if C ⊆ U.1 then hid U else kn U) l =
    veil π a j (fun U : Sets H f => if C ⊆ U.1 then 0 else kn U) l + veil π a j (only (holding f C) hid) l := by
  rw [pick_split, Veil.veil_add]
/-- A corrupt holder reads known streams only. -/
theorem point_known (h : l ∈ C) : π.point a (fun U : Sets H f => if C ⊆ U.1 then hid U else kn U) l = π.point a kn l :=
  π.point_congr a fun _ n => if_neg fun s => n (s h)
theorem veil_known (h : l ∈ C) : veil π a j (fun U : Sets H f => if C ⊆ U.1 then hid U else kn U) l = veil π a j kn l :=
  π.point_congr a fun U n => by simp only [only, if_neg fun s : C ⊆ U.1 => n (s h)]
end Split

variable {X : Setup} {μ : X.G.Streams} {m m' m'' : X.Mem} {st st' st'' : X.St} {j l : X.G.H} {g sm : X.G.Dg} {S : X.G.accounts.Statement}
  {y : X.G.Summary} {w : Masks X} {ω : Veils X} {h h' : X.G.Store} {u : X.G.Sight} {c : Rg}
theorem fine (X : Setup) : X.G.accounts.Fine :=
  ⟨fun c => ⟨Submodule.subset_span Engine.Reads.one, X.fits.engine.nodes c, X.fits.engine.pairs c⟩,
    RobustTools.Proof.allHide X.G.H X.Γ.f X.C ((card_le_card X.fits.corrupt).trans X.G.plus.2.le)
      (by rw [Fintype.card_fin, X.fits.profile.holders]; omega),
    fun c => ⟨(X.G.slots c).slot 0, fun _ => rfl⟩⟩
/-- Uniform streams, with masks of accounts and veils drawn apart. -/
theorem mean_tab (Φ : X.G.Streams → ℝ≥0∞) :
    mean (unif X.G.Streams) Φ = mean (unif X.G.Streams) fun μ => mean (unif (Masks X × Veils X)) fun w => Φ (tab μ w.1 w.2) := by
  let k (p : X.G.Streams × Masks X × Veils X) : X.G.Streams × Masks X × Veils X := (tab p.1 p.2.1 p.2.2, p.1.acct, p.1.veil)
  have inv : Involutive k := fun _ => rfl
  have e := mean_unif_equiv inv.toPerm fun p => Φ p.1
  rw [mean_unif_prod, mean_unif_prod] at e
  simp only [mean_const] at e
  exact e.symm
theorem held_lies {ok ok' F} (q : F ∈ X.G.forms ok ok' c) : Lies (X.G.ptsK c) Set.univ X.Γ.f fun l => F (held μ m st l) :=
  lies_forms _ _ _ q
theorem hands_fit (c : Rg) : RobustTools.Fit (X.G.ptsK c) (X.G.accounts.forms c) Set.univ X.Γ.f (hands μ m st j g S · c) := by
  refine ⟨fun a ha => held_lies ha, fun i => ?_⟩
  have cell (z) : Lies (X.G.ptsK c) Set.univ X.Γ.f fun l => cellsOf μ m 0 l c z := lies_cells _ c z
  cases i <;> simp only [hands, Engine.masks]
  · split
    exacts [cell _, Lies.const _ _ _ 0]
  · split
    exacts [cell _, Lies.const _ _ _ 0]
  · exact cell _
theorem hands_small {i : ℕ} (p : i < (S c).small) : (hands μ m st j g S l c).2 (.input i) ∈ (X.G.emb c).range := by
  simp only [hands, Engine.masks, if_pos p]
  split
  exacts [⟨_, rfl⟩, zero_mem _]
theorem cells_small (i) : cellsOf μ m w l c (j, g, .inl i) = cellsOf μ m 0 l c (j, g, .inl i) +
    X.G.emb c ((X.G.pts c).point ((X.G.slots c).a 0) (only (holding X.Γ.f X.C) ((w j g c).1 i)) l) :=
  (congrArg (X.G.emb c) (point_pick (X.G.pts c) _ X.C ((w j g c).1 i) ((m.streams.acct j g c).1 i))).trans (map_add _ _ _)
theorem cells_whole (i) : cellsOf μ m w l c (j, g, .inr i) = cellsOf μ m 0 l c (j, g, .inr i) +
    (X.G.ptsK c).point ((X.G.slotsK c).a 0) (only (holding X.Γ.f X.C) ((w j g c).2 i)) l :=
  point_pick (X.G.ptsK c) _ X.C ((w j g c).2 i) ((m.streams.acct j g c).2 i)
theorem masked_hands : Accounting.masked w j g S l (hands μ m st j g S l) =
    fun c => (held μ m st l, Engine.masks j g S c (cellsOf μ m w l c)) := by
  funext c
  refine Prod.ext rfl (funext fun a => ?_)
  cases a with
  | input i =>
    simp only [Accounting.masked, hands, Engine.masks]
    split_ifs
    exacts [(cells_small _).symm, (cells_whole _).symm, add_zero _]
  | level n i =>
    simp only [Accounting.masked, hands, Engine.masks]
    split_ifs
    exacts [(cells_whole _).symm, add_zero _]
  | last => exact (cells_whole _).symm
theorem answer_points : Veiling.answer (G := X.G.accounts.veils) ω y.j sm l (points μ m st y sm w l) =
    fun c => y.Δ c (held μ m st l, cellsOf μ m w l c) +
      veil (X.G.ptsK c) ((X.G.slotsK c).a 0) y.j (((tab μ w ω).mix m.streams).veil y.j sm c) l :=
  funext fun c => (add_assoc _ _ _).trans (congrArg (_ + ·)
    (veil_pick (X.G.ptsK c) _ X.C (ω y.j sm c) (m.streams.veil y.j sm c) y.j).symm)
theorem points_corrupt (q : l ∈ X.C) : points μ m st y sm w l =
    fun c => y.Δ c (m.store l, cells m.streams l c) + veil (X.G.ptsK c) ((X.G.slotsK c).a 0) y.j (m.streams.veil y.j sm c) l := by
  funext c
  have a : held μ m st l = m.store l := Total.store_corrupt _ _ _ _ q
  have b : cellsOf μ m w l c = cells m.streams l c := by
    funext ⟨i, d, z⟩
    rcases z with z | z
    · exact congrArg (X.G.emb c) (point_known (X.G.pts c) _ X.C ((w i d c).1 z) ((m.streams.acct i d c).1 z) q)
    · exact point_known (X.G.ptsK c) _ X.C ((w i d c).2 z) ((m.streams.acct i d c).2 z) q
  have d : veiled μ m y.j sm l c = veil (X.G.ptsK c) ((X.G.slotsK c).a 0) y.j (m.streams.veil y.j sm c) l :=
    veil_known (X.G.ptsK c) _ X.C 0 (m.streams.veil y.j sm c) y.j q
  rw [points, a, b, d]
theorem points_lies (a : m.Admits y) (c : Rg) : Lies (X.G.ptsK c) Set.univ X.Γ.f (points μ m st y sm w · c) :=
  (RobustTools.Proof.affineLies _ _ _ _ (X.G.ptsK c) _ _ _ (y.Δ c) (fun l => (held μ m st l, cellsOf μ m w l c)) (a c)
    ⟨fun _ q => held_lies q, lies_cells _ c⟩).add (Veil.lies _)
theorem veiled_shares (c : Rg) : (X.G.ptsK c).Shares ((X.G.ptsK c).x j) Set.univ X.Γ.f (veiled μ m j sm · c) 0 := Veil.shares _

/-! ## Fixed addresses -/

theorem Stays.trans (k : Stays m st m' st') (k' : Stays m' st' m'' st'') : Stays m st m'' st'' where
  known := k'.known
  out c w o :=
    let ⟨a, b, d⟩ := k.out c w o; let ⟨a', b', d'⟩ := k'.out c w a; ⟨a', b'.trans b, fun l => (d' l).trans (d l)⟩
  shown x o :=
    let ⟨a, b, d⟩ := k.shown x o; let ⟨a', b', d'⟩ := k'.shown x a; ⟨a', b'.trans b, fun i => (d' i).trans (d i)⟩
  word := k'.word.trans k.word
  tally := k'.tally.trans k.tally
  acct := k'.acct.trans k.acct
  veil := k'.veil.trans k.veil
theorem Kept.trans (k : Kept m st m' st') (k' : Kept m' st' m'' st'') : Kept m st m'' st'' :=
  fun n => (k n).trans (k' (k n).known)
theorem Level.streams (k : Level m m') : m'.streams = m.streams := by rw [Mem.streams, Mem.streams, k.1]
theorem Level.out (k : Level m m') : m'.Out = m.Out := by
  funext c w
  unfold Mem.Out
  rw [k.2.2.1, k.2.2.2.2.2.2]
theorem Level.kept (k : Level m m') (e : st'.values = st.values) : Kept m st m' st' := fun n =>
  have s := k.streams
  ⟨k.1 ▸ n, fun _ _ o => ⟨k.out ▸ o, by rw [e], fun _ => by rw [k.2.1]⟩,
    fun _ o => ⟨k.2.2.2.2.1 ▸ o, by rw [s], fun _ => by rw [s]⟩, by rw [s], by rw [s], by rw [s], by rw [s]⟩
theorem Level.held (k : Level m m') (e : st'.values = st.values) : held μ m' st' l = held μ m st l := by
  rw [Acc.held, Acc.held, k.streams, k.2.1, e]
theorem Stays.match (k : Stays m st m' st') (l : X.G.H) : Match m (held μ m st l) (held μ m' st' l) := by
  refine ⟨fun c w o => ?_, fun x o => ⟨?_, fun i => ?_⟩, ?_, ?_⟩
  · funext t
    simp only [held, store, wires, (k.out c w o).2.1, (k.out c w o).2.2]
  · simp only [held, store, Streams.mix, (k.shown x o).2.1]
  · simp only [held, store, Streams.mix, (k.shown x o).2.2]
  · simp only [held, store, Streams.mix, k.word]
  · simp only [held, store, Streams.mix, k.tally]
theorem Match.agree (k : Match m h h') (p : Pinned m u) : Agree u h h' :=
  ⟨fun a q => ⟨fun c w r => k.1 c w ((p a q).1 c w r), k.2.1 _ (p a q).2⟩, k.2.2⟩
theorem Stays.pinned (k : Stays m st m' st') (p : Pinned m u) : Pinned m' u :=
  fun a q => ⟨fun c w r => (k.out c w ((p a q).1 c w r)).1, (k.shown _ (p a q).2).1⟩
theorem Stays.back (k : Stays m st m' st') (a : Match m' h h') : Match m h h' :=
  ⟨fun c w o => a.1 c w (k.out c w o).1, fun x o => a.2.1 x (k.shown x o).1, a.2.2⟩
theorem Stays.firm (k : Stays m st m' st') (p : Firm m y) : Firm m' y := fun h h' a => p h h' (k.back a)
/-- A form on fixed addresses has one value on stores that agree there. -/
theorem Match.form (k : Match m h h') {F} (q : F ∈ X.G.forms m.Out m.shown c) : F h = F h' := by
  induction q using Submodule.span_induction with
  | mem F r =>
    cases r with
    | one => rfl
    | wire w s o => exact congrArg (fun z => X.G.emb c (z s)) (k.1 c w o)
    | mask x z s o => exact congrArg (fun v => X.G.emb c (v (.plain c z) s)) (k.2.1 x o).1
    | level x au t i s o => exact congrArg (fun v => v (.level au c t i) s) (k.2.1 x o).1
    | opened x au t s o => exact congrArg (fun v => v (.opened au c t) s) (k.2.1 x o).1
    | blind x i s o => exact congrArg (fun v => v c i s) ((k.2.1 x.1 o).2 x.2)
    | word r d e P σ i => exact congrArg (fun v => e.emb (v r d c e P σ i)) k.2.2.1
    | tally d P i => exact congrArg (fun v => v d c P i) k.2.2.2
  | zero => rfl
  | add F F' _ _ a b => exact congrArg₂ (· + ·) a b
  | smul r F _ a => exact congrArg (r • ·) a
theorem firm_of_admits (a : m.Admits y) : Firm m y := fun h h' k c v => by
  obtain ⟨F, q, L, e⟩ := a c
  rw [e, e, k.form q]
theorem Stays.cellsOf (k : Stays m st m' st') : cellsOf μ m' w l c = cellsOf μ m w l c := by
  funext ⟨i, d, z⟩
  rcases z with z | z <;> simp only [Acc.cellsOf, cells, Streams.mix, k.acct]
theorem Stays.points (k : Stays m st m' st') (p : Firm m y) : points μ m' st' y sm = points μ m st y sm := by
  funext w l c
  have v : veiled μ m' y.j sm l c = veiled μ m y.j sm l c := by simp only [veiled, Streams.mix, k.veil]
  rw [Acc.points, Acc.points, v, k.cellsOf, p _ _ (k.match l)]
end ExactSeeds.Robust.Proof.Acc
