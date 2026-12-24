import Ml87.Nilas.Proof.LeakWhole
import Ml87.Nilas.Proof.LeakQuantum
import Ml87.Nilas.Proof.UQuantum
-- A copy of `Nilas.Proof.LeakWholeQuantum` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The reductions of Theorem B around `gather` as quantum programs -/
noncomputable section
namespace Nilas.Leak
open Common Common.Hop Quantum ShortLived ShortLived.Layers Nilas.Plan Nilas.Layers Nilas.Steps Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {qI : ℕ}

theorem above_gather (hI : Bounded I qI) (j : ℕ) (adds : Prop) : ShapedAbove (gatherLayer P I) Call.isOracle Move.isOracle
    (fun _ => ()) (fun _ : Unit => True) id (P.T + 5 + qI) 1 j adds := by
  refine ⟨fun _ => onCall fun x => call (R := Two Move.Reply Nothing) (.inl (.point x)), fun _ => True,
    ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩,
    ⟨fun i => trivial, fun x s hx _ => spends_of (P := fun _ => True) (calls_left' (pass_oracles hI hx s.2).map).law
      (leaves_true _), fun _ _ _ => trivial⟩,
    ⟨fun i => trivial, fun x s hx _ => spends_of (P := fun _ => True) (calls_left' (Prog.Calls.map ?_)).law (leaves_true _),
      fun _ _ _ => trivial⟩,
    fun _ _ => trivial, fun _ => ⟨fun G _ code => ⟨fun e => e.elim, fun _ e => e.elim, fun _ x hx => ?_⟩, fun y hy => ⟨.inl y, hy, rfl⟩⟩⟩
  · obtain ⟨x, rfl⟩ := oracle_point hx; rfl
  · obtain ⟨x, rfl⟩ := oracle_point hx; exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · exact calls_pass (k := 1) (j := 0) hx (fun y _ s => quiet_onKept (fun _ => rfl) y s) (fun _ _ _ _ => Bool.toNat_le _)
      (fun _ _ _ => Bool.toNat_le _) s.2
  · obtain ⟨x, rfl⟩ := oracle_point hx; exact .inl ⟨.point x, id, rfl, rfl, fun _ => rfl⟩
theorem right_map {G Z₀ Z β γ : Type} {RG : G → Type} {V₀ : Z₀ → Type} {V : Z → Type} (f : β → γ) (p : Prog (G ⊕ Z) (Two RG V) β) :
    (right (f <$> p) : Prog (G ⊕ Z₀ ⊕ Z) (Two RG (Two V₀ V)) γ) = f <$> right p := by
  induction p with
  | ret x => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask y k ih => cases y <;> exact congrArg (Prog.ask _) (funext ih)
theorem solves_gather (hI : Bounded I qI) {I' Q α' T : Type} {R : Q → Type} [Nonempty α']
    (L : Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) I' R α') (data : L.σ → T) {route o' F fits}
    (pin : ∀ x s, L.host (.point x) s = (·, s) <$> route (data s) x) {c : ℕ → ℕ} {adds : Prop} {k w m : ℕ} (hk : 1 ≤ k)
    (h : Shaped L Move.isOracle o' data fits c w k adds) (hF : ∀ A, F A = L.run A) (hc : c 1 = k) (u : Uniform L.ν (kinds P))
    (sm : Hop.Small o' R) (hm : 2 * k ≤ m ∨ (adds ∧ 2 ≤ k ∧ 2 * k - 1 ≤ m) ∨ (Forwards L Move.isOracle o' ∧ 1 ≤ m)) :
    SolvesAround P I L.ν o' F fits route qI k w m := by
  have s := (Shaped.comp hk (above_gather hI k adds) h).mono (w' := (P.T + 5 + qI) * k + 2 * w)
    (fits' := fun t : Unit × T => fits t.2) (by rw [hc, max_eq_right hk]) fun _ h => h.2
  have e (x) (t : ((gatherLayer P I).comp L).σ) : ((gatherLayer P I).comp L).host (.inl (.point x)) t =
      (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.bind (right (L.host (.point x) t.2)) fun r => Prog.ret ((r.1, t.1), r.2) := rfl
  refine pinnedL ((gatherLayer P I).comp L) _ (fun x t => ?_) (s.reduction (fun 𝒜 => ?_) hc ⟨fun z => ?_, fun z => ?_⟩
    small_movesL sm (hm.imp_right (Or.imp_right fun f => ⟨fun x t hx => ?_, f.2⟩)))
  · rw [e, pin]
    refine (congrArg (fun p => _ <$> Prog.bind p _) (right_map _ _)).trans ?_
    exact (congrArg _ (Law.map_bind ..)).trans (Functor.map_map ..)
  · rw [hF, gather_eq, composes]
  · rcases z with z | z
    exacts [z.elim, u.1 z]
  · rcases z with z | z
    exacts [z.elim, u.2 z]
  · obtain ⟨x, rfl⟩ := oracle_point hx
    rcases f.1 (.point x) t.2 rfl with ⟨r, h⟩ | ⟨y, ey, hy, h⟩
    · exact .inl ⟨r, by rw [e, h]; rfl⟩
    · rcases y with y | y
      · exact .inr ⟨.inl y, ey, hy, by rw [e, h]; rfl⟩
      · exact .inr ⟨.inr (.inr y), ey, rfl, by rw [e, h]; rfl⟩
theorem around_euf [Inhabited I.Sig] (hI : Bounded I qI) (n p : ℕ) : SolvesAround P I Point.law Sum.isLeft (Nilas.toEuf P I n p)
    (fun _ : Unit => True) (fun _ x => byOracle P I p [] (.inl x)) qI 1 (perMove P n qI) 1 := by
  have one (keys x) : (byOracle P I p keys (.inl x)).Calls (Sum.elim Sum.isLeft fun _ => true) 1 := by
    cases x <;> exact Prog.Calls.call_one _
  have two (keys y) : (byOracle P I p keys (.inr y)).Calls (Sum.elim Sum.isLeft fun _ => true) qI := by
    unfold byOracle
    dsimp only
    refine Prog.Calls.ite (Prog.Calls.call_zero rfl _) ?_
    split
    · simpa using Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (hI.2.1 _ _)
    · trivial
  have hp (k : I.PK × (Rho × Mat) × List (I.PK × I.SK)) (x) (g : State P I) :
      (eufHost P I p k.2.1 (.point x) g).via (byOracle P I p k.2.2) = (·, g) <$> byOracle P I p [] (.inl x) := by
    refine (point_via _ k.2.1 x g).trans ?_; cases x <;> rfl
  refine solves_gather hI (Layers.eufLayer P I n p) (fun _ => ()) (point_playing _ _ _ hp) (c := fun k => max k 1) (adds := False) le_rfl (shaped_playing _ _ _
    (f := fun x => byOracle P I p [] (.inl x)) hp (fun x k => ?_) (fun a => ?_) (fun k x g hx => ?_)
    (fun k out => ?_) False.elim) (Layers.toEuf_eq n p) rfl ⟨uniform_point, kinds_point⟩
    (small_of_kinds [Out] (fun _ h => List.mem_singleton.1 h ▸ inferInstance) fun | .inl _, _ => List.mem_singleton_self _ | .inr _, h => nomatch h)
    (.inr (.inr ⟨forwards_playing _ _ _ hp fun x => ?_, le_rfl⟩))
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
  · cases x with
    | h y => exact ⟨.inl (.inl y), rfl, rfl, rfl⟩
    | _ => exact ⟨.inr _, rfl, rfl, rfl⟩
theorem around_msis (hI : Bounded I qI) (n w : ℕ) : SolvesAround P I Point.law (fun _ : Bytes => true)
    (fun 𝒜 => Nilas.toMsis P I n (Nilas.cut w 𝒜)) (fun _ : Unit => True) (fun _ x => plainly P I [] (.inl x)) qI 1
    (perMove P n qI + 3 * w) 1 := by
  have hp (k : (Rho × Mat) × List (I.PK × I.SK)) (x) (g : State P I) :
      (Nilas.host P I k.1 (.point x) g).via (plainly P I k.2) = (·, g) <$> plainly P I [] (.inl x) := by
    rw [point_via]; cases x <;> rfl
  refine solves_gather hI (Layers.msisLayer P I n w) (fun _ => ()) (point_playing _ _ _ hp) (c := fun k => max k 1) (adds := False) le_rfl (shaped_playing _ _ _
    (f := fun x => plainly P I [] (.inl x)) hp (fun x k => ?_) (fun a => calls_up' ?_) (fun k x g hx => ?_)
    (fun k out => (calls_up' ?_).law) False.elim) (Layers.toMsis_eq n w) rfl ⟨uniform_point, kinds_point⟩ (small_const _)
    (.inr (.inr ⟨forwards_playing _ _ _ hp fun x => ?_, le_rfl⟩))
  · cases x with
    | h y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
    | _ => exact ⟨by omega, fun _ => trivial⟩
  · exact (Prog.Calls.each fun _ => hI.1).map.mono (by unfold perMove; nlinarith)
  · exact (calls_answered (calls_plainly hI _).1 (calls_plainly hI _).2 _ hx g n).mono (by omega)
  · exact Prog.Calls.bind_le (b := 0) (calls_list (c := 3 * 1) fun s =>
      (Prog.Calls.recompute (fun _ => Prog.Calls.call_one _) _ _ s).map) (fun _ => trivial)
      (by have := List.length_take_le w out.sigs; omega)
  · cases x with
    | h y => exact ⟨.inl y, rfl, rfl, rfl⟩
    | _ => exact ⟨.inr _, rfl, rfl, rfl⟩

open Nilas.U in
theorem around_keyT (hI : Bounded I qI) (W : Widths) (σ0 : ℝ × ℝ) (n U w u : ℕ) :
    SolvesAround P I (laws (Local.law P I) fun e => e.elim) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 8 Fq) => Many.toKeyT W σ0 U u (toCoreU P I U n none u (Nilas.cut w 𝒜)) i.1 i.2)
      (SmallU P U) (fromBox P I) qI 2 (perMoveU P n U w qI) 3 := by
  have s0 := Many.Layers.shaped (signer P) U Prod.fst (Many.Layers.keyMake W σ0 u)
    (fun _ (out : Prop × ℕ × Bytes × List Sig) _ => (pure out.1 : Prg Prop)) (c := id) (fun _ => le_rfl)
    (n := P.cap + 7 * w + 4) (j := 2) one_le_two True (by omega) (fun i => Many.Layers.fresh_keyMake W σ0 u i)
    (fun i k => (Many.Layers.calls_keyMake W σ0 u i k).mono (by simp; omega)) (fun _ _ _ => Prog.Calls.pure _ _)
  have s := (Shaped.comp one_le_two (aboveC hI n ∅ none u w) s0).mono
    (w' := perMoveU P n U w qI) (fits' := SmallU P U) (le_of_eq (by simp only [perMoveU, stepAll, hostAll, cost]; simp; ring))
    (fun _ h => h)
  have R := (Common.Hop.solves _ _ _ _ _ _ _ _ _ (layerC I (U := U) n ∅ none u u w) _ _ _ _ _
    (readsC n ∅ none u u w)).2.1 _ _ _ _ _ (Many.Layers.manyLayer (signer P) U Prod.fst (Many.Layers.keyMake W σ0 u)
      fun _ (out : Prop × ℕ × Bytes × List Sig) _ => (pure out.1 : Prg Prop)) (fun _ => true) (·.2.table)
    (Many.Layers.reading (signer P)) id (Many.Layers.reads (signer P) U Prod.fst _ _ (fun _ => le_rfl))
  refine solves_gather hI _ _ (fun x t => ?_) one_le_two s (fun 𝒜 => ?_) rfl uniform_own (small_const _)
    (.inr (.inl ⟨trivial, le_rfl, le_rfl⟩))
  · rw [R.host t (.point x) rfl]
    exact congrArg _ (route_box _ _ x)
  · rw [Common.Hop.composes, layerC_run]
    exact Many.Layers.toKeyT_eq W σ0 u _
open Nilas.U in
theorem around_sis (hI : Bounded I qI) (W : Widths) (n U w : ℕ) (g : ℕ × ℕ) :
    SolvesAround P I (laws (Local.law P I) fun e => e.elim) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 8 Fq) =>
        Many.toSisMany W U (Many.cut w (toCoreU P I U n (some g) 0 (Nilas.cut w 𝒜)).out) i.1 i.2)
      (SmallU P U) (fromBox P I) qI 2 (perMoveU P n U w qI) 3 := by
  have s0 := Many.Layers.shaped (signer P) U Prod.fst (Many.Layers.sisMake W) (Many.Layers.sisFin w) (c := id) (fun _ => le_rfl)
    (n := P.cap + 7 * w + 4) (j := 2) one_le_two True (by omega) (fun i => Many.Layers.fresh_sisMake W i)
    (fun i k => (Many.Layers.calls_sisMake W i k).mono (by simp; omega))
    (fun i out d => (Many.Layers.calls_sisFin w i out d).mono (by omega))
  have s := (Shaped.comp one_le_two (aboveCOut hI n ∅ (some g) 0 w) s0).mono
    (w' := perMoveU P n U w qI) (fits' := SmallU P U) (le_of_eq (by simp only [perMoveU, stepAll, hostAll, cost]; simp; ring))
    (fun _ h => h)
  have R := (Common.Hop.solves _ _ _ _ _ _ _ _ _ (layerCOut I (U := U) n ∅ (some g) 0 0 w) _ _ _ _ _
    (readsCOut n ∅ (some g) 0 0 w)).2.1 _ _ _ _ _ (Many.Layers.manyLayer (signer P) U Prod.fst (Many.Layers.sisMake W)
      (Many.Layers.sisFin w)) (fun _ => true) (·.2.table) (Many.Layers.reading (signer P)) id
    (Many.Layers.reads (signer P) U Prod.fst _ _ (fun _ => le_rfl))
  refine solves_gather hI _ _ (fun x t => ?_) one_le_two s (fun 𝒜 => ?_) rfl uniform_own (small_const _)
    (.inr (.inl ⟨trivial, le_rfl, le_rfl⟩))
  · rw [R.host t (.point x) rfl]
    exact congrArg _ (route_box _ _ x)
  · rw [Common.Hop.composes, layerCOut_run]
    exact Many.Layers.toSisMany_eq w W _
theorem solversU_all : SolversU := fun _ _ _ W σ0 n U w _ hI =>
  ⟨fun _ h i => Leaves.map _ (Split.leaves_served (h i) _ _), around_euf hI n, around_msis hI n w, around_keyT hI W σ0 n U w,
    around_sis hI W n U w⟩
theorem boundQuantumU_all : BoundQuantumU := fun P I _ W σ0 eS μ n R qS U w qI q d k 𝒜 fit sp hI moves ranked caps =>
  boundRulesU_all P I W σ0 eS μ n R qS U w qI 𝒜.shadow _ fit sp hI moves ranked ((rulesMeet _ _ _ _ _).2 𝒜 q d k caps)
theorem atRowsU_all : AtRowsU := fun w hw T L n R q qS U m 𝒜 hA hq hR hN hU =>
  let ⟨_, a, _, b⟩ := gathers_all _ _ n 𝒜
  let ⟨mv, c, _⟩ := b qS U m _ (Nilas.Rows.stock_bounded L) hA
  a.trans (Nilas.U.atRows_of Nilas.U.bound_all w hw T L n R _ qS U m _ (fun i => ⟨c q hq i, mv i⟩) (ranked_gather hR) hN hU)
end Nilas.Leak
