import Refine.Nilas.Proof.Game.Rules
import Refine.Nilas.Proof.Stock.Solve
import Nilas.Proof.LeakWholeQuantum
/-! # The model's reductions as layers that further steps can stand on

The steps for each reduction are those of `Nilas.Proof.SharedQuantum`. -/
noncomputable section
namespace Refine.Nilas.Ready
open Common Common.Hop Quantum ShortLived ShortLived.Layers Classical Function Rust
open _root_.Nilas hiding Move Adversary Output State Solves Solvers
open _root_.Nilas.Plan _root_.Nilas.Layers _root_.Nilas.Steps
open Refine.Nilas.Code (Setting Kept)
variable {Y : Setting} {n qI : ℕ}

/-- The reduction `F` is the run of a layer that answers points by `route`, with `k` calls, and makes `w` calls a step. -/
def Prepared {I' Q α' T Z : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (o' : Q → Bool)
    (F : Nilas.Adversary Y.P Y.I → I' → Prog Q R α') (fits : T → Prop)
    (route : T → (x : Point Bytes Y.P.b) → Prog (Q ⊕ Z) (Two R V) x.Ans) (k w : ℕ) : Prop :=
  ∃ (σ : Type) (first host last : _) (data : σ → T) (c : ℕ → ℕ),
    let L : Layer ((Rho × Mat) × List Bytes) (Nilas.Move.Reply (P := Y.P) (I := Y.I)) (Nilas.Output Y.I) I' R α' :=
      ⟨σ, Z, V, ν, first, host, last⟩
    (∀ x s, host (.point x) s = (·, s) <$> route (data s) x) ∧ 1 ≤ k ∧ Shaped L Nilas.Move.isOracle o' data fits c w k False ∧
      (∀ A, F A = L.run A) ∧ c 1 = k ∧ Uniform ν (kinds Y.P) ∧ Hop.Small o' R
theorem prepared {I' Q α' T : Type} {R : Q → Type}
    (L : Layer ((Rho × Mat) × List Bytes) (Nilas.Move.Reply (P := Y.P) (I := Y.I)) (Nilas.Output Y.I) I' R α') (data : L.σ → T)
    {route o' F fits} (pin : ∀ x s, L.host (.point x) s = (·, s) <$> route (data s) x) {c : ℕ → ℕ} {adds : Prop} {k w : ℕ}
    (hk : 1 ≤ k) (h : Shaped L Nilas.Move.isOracle o' data fits c w k adds) (hF : ∀ A, F A = L.run A) (hc : c 1 = k)
    (u : Uniform L.ν (kinds Y.P)) (sm : Hop.Small o' R) : Prepared L.ν o' F fits route k w :=
  ⟨L.σ, L.first, L.host, L.last, data, c, pin, hk, let ⟨ans, Inv, r, s, f, _⟩ := h; ⟨ans, Inv, r, s, f, False.elim⟩, hF, hc, u, sm⟩
theorem around_euf (hI : Bounded Y.I qI) (p : ℕ) : Prepared Point.law Sum.isLeft (Nilas.toEuf Y.P Y.I n p)
    (fun _ : Unit => True) (fun _ x => byOracle Y.P Y.I p [] (.inl x)) 1 (perMove Y.P n qI) := by
  have one (keys x) : (byOracle Y.P Y.I p keys (.inl x)).Calls (Sum.elim Sum.isLeft fun _ => true) 1 := by
    cases x <;> exact Prog.Calls.call_one _
  have two (keys y) : (byOracle Y.P Y.I p keys (.inr y)).Calls (Sum.elim Sum.isLeft fun _ => true) qI := by
    unfold byOracle
    dsimp only
    refine Prog.Calls.ite (Prog.Calls.call_zero rfl _) ?_
    split
    · simpa using Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (hI.2.1 _ _)
    · trivial
  have hp (k : Bytes × (Rho × Mat) × List (Bytes × Kept)) (x) (g : Nilas.State Y.P Y.I) :
      (eufHost Y.P Y.I p k.2.1 (.point x) g).via (byOracle Y.P Y.I p k.2.2) = (·, g) <$> byOracle Y.P Y.I p [] (.inl x) := by
    refine (point_via _ k.2.1 x g).trans ?_; cases x <;> rfl
  refine prepared (Layers.eufLayer Y.P Y.I n p) (fun _ => ()) (point_playing _ _ _ hp) (c := fun k => max k 1) (adds := False) le_rfl (shaped_playing _ _ _
    (f := fun x => byOracle Y.P Y.I p [] (.inl x)) hp (fun x k => ?_) (fun a => ?_) (fun k x g hx => ?_)
    (fun k out => ?_) False.elim) (Layers.toEuf_eq (P := Y.P) (I := Y.I) n p) rfl ⟨uniform_point, kinds_point⟩
    (small_of_kinds [Out] (fun _ h => List.mem_singleton.1 h ▸ inferInstance) fun | .inl _, _ => List.mem_singleton_self _ | .inr _, h => nomatch h)
  · cases x with
    | h y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
    | _ => exact ⟨by omega, fun _ => trivial⟩
  · exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.each fun _ =>
      Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) hI.1) (fun _ => trivial) (by unfold perMove; nlinarith)
  · cases x with
    | corrupt q =>
      unfold eufHost
      dsimp only
      split
      · trivial
      · exact calls_answered (one _) (two _) k.2.1 hx g n
    | _ => exact calls_answered (one _) (two _) k.2.1 hx g n
  · exact ⟨by unfold perMove; simp; omega, fun _ => trivial⟩
theorem around_msis (hI : Bounded Y.I qI) (w : ℕ) : Prepared Point.law (fun _ : Bytes => true)
    (fun 𝒜 => Nilas.toMsis Y.P Y.I n (Nilas.cut w 𝒜)) (fun _ : Unit => True) (fun _ x => plainly Y.P Y.I [] (.inl x)) 1
    (perMove Y.P n qI + 3 * w) := by
  have hp (k : (Rho × Mat) × List (Bytes × Kept)) (x) (g : Nilas.State Y.P Y.I) :
      (Nilas.host Y.P Y.I k.1 (.point x) g).via (plainly Y.P Y.I k.2) = (·, g) <$> plainly Y.P Y.I [] (.inl x) := by
    rw [point_via]; cases x <;> rfl
  refine prepared (Layers.msisLayer Y.P Y.I n w) (fun _ => ()) (point_playing _ _ _ hp) (c := fun k => max k 1) (adds := False) le_rfl (shaped_playing _ _ _
    (f := fun x => plainly Y.P Y.I [] (.inl x)) hp (fun x k => ?_) (fun a => calls_up' ?_) (fun k x g hx => ?_)
    (fun k out => (calls_up' ?_).law) False.elim) (Layers.toMsis_eq (P := Y.P) (I := Y.I) n w) rfl ⟨uniform_point, kinds_point⟩ (small_const _)
  · cases x with
    | h y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
    | _ => exact ⟨by omega, fun _ => trivial⟩
  · exact (Prog.Calls.each fun _ => hI.1).map.mono (by unfold perMove; nlinarith)
  · exact (calls_answered (calls_plainly hI _).1 (calls_plainly hI _).2 _ hx g n).mono (by omega)
  · exact Prog.Calls.bind_le (b := 0) (calls_list (c := 3 * 1) fun s =>
      (Prog.Calls.recompute (fun _ => Prog.Calls.call_one _) _ _ s).map) (fun _ => trivial)
      (by have := List.length_take_le w out.sigs; omega)

open _root_.Nilas.U in
theorem around_keyT (hI : Bounded Y.I qI) (W : Widths) (σ0 : ℝ × ℝ) (U w u : ℕ) :
    Prepared (laws (Local.law Y.P Y.I) fun e => e.elim) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => Many.toKeyT W σ0 U u (toCoreU Y.P Y.I U n none u (Nilas.cut w 𝒜)) i.1 i.2)
      (SmallU Y.P U) (fromBox Y.P Y.I) 2 (perMoveU Y.P n U w qI) := by
  have s0 := Many.Layers.shaped (signer Y.P) U Prod.fst (Many.Layers.keyMake W σ0 u)
    (fun _ (out : Prop × ℕ × Bytes × List Sig) _ => (pure out.1 : Prg Prop)) (c := id) (fun _ => le_rfl)
    (n := Y.P.cap + 7 * w + 4) (j := 2) one_le_two True (by omega) (fun i => Many.Layers.fresh_keyMake W σ0 u i)
    (fun i k => (Many.Layers.calls_keyMake W σ0 u i k).mono (by simp; omega)) (fun _ _ _ => Prog.Calls.pure _ _)
  have s := (Shaped.comp one_le_two (aboveC hI n ∅ none u w) s0).mono
    (w' := perMoveU Y.P n U w qI) (fits' := SmallU Y.P U) (le_of_eq (by simp only [perMoveU, stepAll, hostAll, Plan.cost]; simp; ring))
    (fun _ h => h)
  have R := (Common.Hop.solves _ _ _ _ _ _ _ _ _ (layerC Y.I (U := U) n ∅ none u u w) _ _ _ _ _
    (readsC n ∅ none u u w)).2.1 _ _ _ _ _ (Many.Layers.manyLayer (signer Y.P) U Prod.fst (Many.Layers.keyMake W σ0 u)
      fun _ (out : Prop × ℕ × Bytes × List Sig) _ => (pure out.1 : Prg Prop)) (fun _ => true) (·.2.table)
    (Many.Layers.reading (signer Y.P)) id (Many.Layers.reads (signer Y.P) U Prod.fst _ _ (fun _ => le_rfl))
  refine prepared _ _ (fun x t => ?_) one_le_two s (fun 𝒜 => ?_) rfl _root_.Nilas.U.uniform_own (small_const _)
  · rw [R.host t (.point x) rfl]
    exact congrArg _ (route_box _ _ x)
  · rw [Common.Hop.composes, layerC_run]
    exact Many.Layers.toKeyT_eq W σ0 u _
open _root_.Nilas.U in
theorem around_sis (hI : Bounded Y.I qI) (W : Widths) (U w : ℕ) (g : ℕ × ℕ) :
    Prepared (laws (Local.law Y.P Y.I) fun e => e.elim) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) =>
        Many.toSisMany W U (Many.cut w (toCoreU Y.P Y.I U n (some g) 0 (Nilas.cut w 𝒜)).out) i.1 i.2)
      (SmallU Y.P U) (fromBox Y.P Y.I) 2 (perMoveU Y.P n U w qI) := by
  have s0 := Many.Layers.shaped (signer Y.P) U Prod.fst (Many.Layers.sisMake W) (Many.Layers.sisFin w) (c := id) (fun _ => le_rfl)
    (n := Y.P.cap + 7 * w + 4) (j := 2) one_le_two True (by omega) (fun i => Many.Layers.fresh_sisMake W i)
    (fun i k => (Many.Layers.calls_sisMake W i k).mono (by simp; omega))
    (fun i out d => (Many.Layers.calls_sisFin w i out d).mono (by omega))
  have s := (Shaped.comp one_le_two (aboveCOut hI n ∅ (some g) 0 w) s0).mono
    (w' := perMoveU Y.P n U w qI) (fits' := SmallU Y.P U) (le_of_eq (by simp only [perMoveU, stepAll, hostAll, Plan.cost]; simp; ring))
    (fun _ h => h)
  have R := (Common.Hop.solves _ _ _ _ _ _ _ _ _ (layerCOut Y.I (U := U) n ∅ (some g) 0 0 w) _ _ _ _ _
    (readsCOut n ∅ (some g) 0 0 w)).2.1 _ _ _ _ _ (Many.Layers.manyLayer (signer Y.P) U Prod.fst (Many.Layers.sisMake W)
      (Many.Layers.sisFin w)) (fun _ => true) (·.2.table) (Many.Layers.reading (signer Y.P)) id
    (Many.Layers.reads (signer Y.P) U Prod.fst _ _ (fun _ => le_rfl))
  refine prepared _ _ (fun x t => ?_) one_le_two s (fun 𝒜 => ?_) rfl _root_.Nilas.U.uniform_own (small_const _)
  · rw [R.host t (.point x) rfl]
    exact congrArg _ (route_box _ _ x)
  · rw [Common.Hop.composes, layerCOut_run]
    exact Many.Layers.toSisMany_eq w W _
theorem around_lattice (hI : Bounded Y.I qI) (U u : ℕ) {α' : Type} [Nonempty α'] {fix : (Rho × Mat) × Vec 6 Fq → Prg Fixed}
    {fin : (Rho × Mat) × Vec 6 Fq → Bytes × List Sig → ShortLived.Sim → Prg α'}
    {F : ShortLived.Adversary (signer Y.P) → (Rho × Mat) × Vec 6 Fq → Prg α'} {k : ℕ} (h2 : 2 ≤ k)
    (hF : ∀ 𝒜, F 𝒜 = (simLayer (signer Y.P) Prod.fst fix fin).run 𝒜) (hf : ∀ i, (fix i).Calls (fun _ => true) k)
    (hl : ∀ i out st, (fin i out st).Calls (fun _ => true) k) :
    Prepared (laws Priv.law fun e => e.elim) (fun _ : Bytes => true) (fun 𝒜 => F (toCore Y.P Y.I n U u 𝒜)) (_root_.Nilas.Small Y.P U)
      (fromTables Y.P Y.I) 2 (perMove Y.P n qI + 2 * k) := by
  have s := (Shaped.comp one_le_two (above_core hI n U u)
    (shaped (signer Y.P) Prod.fst fix fin (c := id) (fun _ => le_rfl) one_le_two True h2 hf hl)).mono
    (w' := perMove Y.P n qI + 2 * k) (fits' := _root_.Nilas.Small Y.P U) (by simp) fun _ h => h
  refine prepared ((coreLayer Y.P Y.I n U u).comp (simLayer (signer Y.P) Prod.fst fix fin)) _ (fun x t => ?_) one_le_two s
    (fun 𝒜 => ?_) rfl ⟨fun z => ?_, fun z => ?_⟩ (small_const _)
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
theorem chain_under (hI : Bounded Y.I qI) (p : ℕ) {J Q α : Type} {R : Q → Type} {o : Q → Bool} (sm : Hop.Small o R)
    (r : (x : Bytes ⊕ Bytes) → Prog Q R (Two (fun _ => Out) (fun _ => Option Bytes) x)) (key : J → Bytes) (out : Bytes × Bytes → α)
    {F : Nilas.Adversary Y.P Y.I → J → Prog Q R α} (hF : ∀ B i, F B i = out <$> (toEuf Y.P Y.I n p B (key i)).via r)
    (route : (x : Nilas.Point Bytes Y.P.b) → Prog (Q ⊕ Nilas.Point Bytes Y.P.b) (Two R Nilas.Point.Ans) x.Ans)
    (hr : ∀ x, (byOracle Y.P Y.I p [] (.inl x)).via (Code.under r) = route x) {k w : ℕ} (c : ℕ → ℕ) (hc : c 1 = k) (hk : 1 ≤ k)
    (hw : ∀ x j, Weigh o j (route x) (c j))
    (calls : ∀ x, (Code.under (V := Nilas.Point.Ans (IK := Bytes) (b := Y.P.b)) r x).Calls (Sum.elim o fun _ => true)
      (k * (Sum.elim Sum.isLeft (fun _ => true) x).toNat)) (le : k * perMove Y.P n qI ≤ w) :
    Prepared Nilas.Point.law o F (fun _ : Unit => True) (fun _ => route) k w := by
  have one (keys x) : (byOracle Y.P Y.I p keys (.inl x)).Calls (Sum.elim Sum.isLeft fun _ => true) 1 := by
    cases x <;> exact Prog.Calls.call_one _
  have two (keys y) : (byOracle Y.P Y.I p keys (.inr y)).Calls (Sum.elim Sum.isLeft fun _ => true) qI := by
    unfold byOracle
    dsimp only
    refine Prog.Calls.ite (Prog.Calls.call_zero rfl _) ?_
    split
    · simpa using Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (hI.2.1 _ _)
    · trivial
  have hp (s : Bytes × (Rho × Mat) × List (Bytes × Kept)) (x) (g : Nilas.State Y.P Y.I) :
      ((eufHost Y.P Y.I p s.2.1 (.point x) g).via (byOracle Y.P Y.I p s.2.2)).via (Code.under r) = (·, g) <$> route x := by
    rw [← hr, ← Common.via_map]
    refine congrArg _ ((point_via _ s.2.1 x g).trans ?_); cases x <;> rfl
  let L := playing (fun i => (eufFirst Y.P Y.I n p (key i)).via (Code.under r))
    (fun s x g => ((eufHost Y.P Y.I p s.2.1 x g).via (byOracle Y.P Y.I p s.2.2)).via (Code.under r))
    fun s o => out <$> (eufEnd Y.P Y.I s o).via (Code.under r)
  have run (B) : F B = L.run B := funext fun i => by
    rw [hF, toEuf_eq, eufLayer, playing_run, playing_run, Code.aside_via, aside, aside, Functor.map_map, Common.via_bind]
    simp only [Common.via_bind, Common.via_serve, ← _root_.map_bind, Common.serve_map, Functor.map_map]
  refine prepared L (fun _ => ()) (point_playing _ _ _ hp) (c := c) (adds := False) hk (shaped_playing _ _ _
    (f := route) hp hw (fun a => ?_) (fun s x g hx => ?_) (fun s z => ?_) False.elim) run hc ⟨uniform_point, kinds_point⟩ sm
  · refine (Prog.Calls.via calls ?_).mono le
    exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.each fun _ =>
      Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) hI.1) (fun _ => trivial) (by unfold perMove; nlinarith)
  · refine (Prog.Calls.via calls ?_).mono le
    cases x with
    | corrupt q =>
      unfold eufHost
      dsimp only
      split
      · trivial
      · exact calls_answered (one _) (two _) s.2.1 hx g n
    | _ => exact calls_answered (one _) (two _) s.2.1 hx g n
  · refine ((Prog.Calls.via calls (m := perMove Y.P n qI) ?_).mono le).map.law
    exact ⟨by unfold perMove; simp; omega, fun _ => trivial⟩
open Fips204 Fips204.Derived Refine.Nilas.Code in
theorem around_forgers (hI : Bounded Y.I qI) (Λ G p) : Prepared Point.law Sum.isLeft (forger (Y := Y) Λ n p) (fun _ : Unit => True)
      (fun _ => byBlock Λ (R := RealReplies) fun x => call (R := Two RealReplies _) (.inl (.inl x))) 1 (perMove Y.P n qI) ∧
    Prepared Point.law Sum.isLeft (fun B => toIdeal false 1000 G Mldsa.used fun pk => forger (Y := Y) Λ n p B pk.1)
      (fun _ : Unit => True) (fun _ => byBlock Λ (R := IdealReplies) fun x =>
        (fun (o : Out) (t : Tail) => (Fin.append o t : Long)) <$> call (R := Two IdealReplies _) (.inl (.inl (.inl x))) <*>
          call (R := Two IdealReplies _) (.inl (.inl (.inr x)))) 2 (2 * perMove Y.P n qI) := by
  constructor
  · refine chain_under hI p (small_of_kinds [Long] (fun _ h => List.mem_singleton.1 h ▸ inferInstance)
      fun | .inl _, _ => List.mem_singleton_self _ | .inr _, h => nomatch h) _ id id (fun B i => (id_map _).symm) _
      (fun x => by cases x <;> rfl) (max · 1) rfl le_rfl (fun x j => ?_) ?_ (one_mul _).le
    · cases x with
      | h y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
      | _ => exact ⟨le_max_right _ _, fun _ => trivial⟩
    · rintro ((y | m) | z) <;> exact ⟨le_rfl, fun _ => trivial⟩
  · refine chain_under hI p (small_of_kinds [Out, Tail] (by simp only [List.forall_mem_cons]; exact ⟨inferInstance, inferInstance, nofun⟩)
      fun | .inl (.inl _), _ => .head _ | .inl (.inr _), _ => .tail _ (.head _) | .inr _, h => nomatch h) _ (fun k => (pkOf false k).1)
      (fun r => (r.1, decodeSig r.2)) (fun B i => (congrFun (toIdeal_eq ..) i).trans (congrArg _ (Common.via_via ..))) _
      (fun x => by cases x <;> rfl) (fun j => max (2 * j) 1) rfl one_le_two (fun x j => ?_) ?_ le_rfl
    · cases x with
      | h y => exact ⟨rfl, by omega, fun _ => ⟨rfl, by omega, fun _ => trivial⟩⟩
      | _ => exact ⟨le_max_right _ _, fun _ => trivial⟩
    · rintro ((y | m) | z)
      exacts [⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨one_le_two, fun _ => trivial⟩]
end Refine.Nilas.Ready
