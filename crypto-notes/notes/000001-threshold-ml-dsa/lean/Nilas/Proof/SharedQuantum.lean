import Nilas.Statement.SchemeQuantum
import Nilas.Proof.SharedTop
import Nilas.Proof.LeakWholeQuantum
/-! # The reductions around `toGame` as quantum programs -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Nilas.Shared
open Common Common.Hop Quantum ShortLived ShortLived.Layers Nilas.Plan Nilas.Layers Nilas.Steps Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out} [Inhabited I.PK] {n qI : ℕ} (M : Threshold.Model (scheme P I n))

theorem oracle_move {x : Threshold.Move (scheme P I n)} (h : x.isOracle) : ∃ y, x = .oracle y := by
  cases x with
  | oracle y => exact ⟨y, rfl⟩
  | _ => cases h
def onOracle {Q : Type} {R : Q → Type} (f : (x : Point I.PK P.b) → Prog Q R x.Ans) :
    (x : Threshold.Move (scheme P I n)) → Prog Q R x.Reply
  | .oracle x => f x
  | .step .. => pure none
  | .corrupt _ => pure none
  | .ideal .. => pure none
theorem small_shared : Hop.Small (Threshold.Move.isOracle (S := scheme P I n)) Threshold.Move.Reply :=
  let ⟨m, h⟩ := small_moves (P := P) (I := I)
  ⟨m, fun x hx => by obtain ⟨y, rfl⟩ := oracle_move hx; exact h (.point y) rfl⟩
theorem above_relay (j : ℕ) (adds : Prop) : ShapedAbove (layer M) Threshold.Move.isOracle Move.isOracle
    (fun _ => ()) (fun _ : Unit => True) id (P.T + 2) 1 j adds := by
  refine ⟨fun _ => onOracle fun x => call (R := Two Move.Reply Nothing) (.inl (.point x)), fun _ => True,
    ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩,
    ⟨fun i => trivial, fun x s hx _ => spends_of (P := fun _ => True) (Leak.calls_left' (relay_own M hx s)).law
      (leaves_true _), fun _ _ _ => trivial⟩,
    ⟨fun i => trivial, fun x s hx _ => spends_of (P := fun _ => True) (Leak.calls_left' ?_).law (leaves_true _),
      fun _ _ _ => trivial⟩,
    fun _ _ => trivial, fun _ => ⟨fun G _ code => ⟨fun e => e.elim, fun _ e => e.elim, fun _ x hx => ?_⟩, fun y hy => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := oracle_move hx; rfl
  · obtain ⟨x, rfl⟩ := oracle_move hx; exact ⟨rfl, le_rfl, fun _ => trivial⟩
  · exact (calls_relay weighs_moves M x s).mono (by cases x.isOracle <;> simp)
  · obtain ⟨x, rfl⟩ := oracle_move hx; exact .inl ⟨.point x, id, rfl, rfl, fun _ => rfl⟩
  · cases y with
    | point y => exact ⟨.oracle y, rfl, rfl⟩
    | _ => cases hy
theorem solves_relay {I' Q α' T : Type} {R : Q → Type} [Nonempty α']
    (L : Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) I' R α') (data : L.σ → T) {route o' F fits}
    (pin : ∀ x s, L.host (.point x) s = (·, s) <$> route (data s) x) {c : ℕ → ℕ} {adds : Prop} {k w m : ℕ} (hk : 1 ≤ k)
    (h : Shaped L Move.isOracle o' data fits c w k adds) (hF : ∀ A, F A = L.run A) (hc : c 1 = k) (u : Uniform L.ν (kinds P))
    (sm : Hop.Small o' R) (hm : 2 * k ≤ m ∨ (adds ∧ 2 ≤ k ∧ 2 * k - 1 ≤ m) ∨ (Forwards L Move.isOracle o' ∧ 1 ≤ m)) :
    Solves M L.ν o' F fits route k w m := by
  have s := (Shaped.comp hk (above_relay M k adds) h).mono (w' := (P.T + 2) * k + 2 * w)
    (fits' := fun t : Unit × T => fits t.2) (by rw [hc, max_eq_right hk]) fun _ h => h.2
  have e (x) (t : ((layer M).comp L).σ) : ((layer M).comp L).host (.oracle x) t =
      (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.bind (right (L.host (.point x) t.2)) fun r => Prog.ret ((r.1, t.1), r.2) := rfl
  obtain ⟨ans, r⟩ := s.reduction (F := fun A => F (toGame M A)) (kinds := kinds P) (fun 𝒜 => by rw [hF, toGame_eq, composes]) hc
    ⟨fun z => by rcases z with z | z; exacts [z.elim, u.1 z], fun z => by rcases z with z | z; exacts [z.elim, u.2 z]⟩
    small_shared sm (hm.imp_right (Or.imp_right fun f => ⟨fun x t hx => by
      obtain ⟨x, rfl⟩ := oracle_move hx
      rcases f.1 (.point x) t.2 rfl with ⟨r, h⟩ | ⟨y, ey, hy, h⟩
      · exact .inl ⟨r, by rw [e, h]; rfl⟩
      · rcases y with y | y
        · exact .inr ⟨.inl y, ey, hy, by rw [e, h]; rfl⟩
        · exact .inr ⟨.inr (.inr y), ey, rfl, by rw [e, h]; rfl⟩, f.2⟩))
  refine ⟨_, _, _, _, _, ans, fun x t => ?_, r⟩
  refine (e x t).trans ?_
  rw [pin]
  refine (congrArg (fun p => _ <$> Prog.bind p _) (Leak.right_map _ _)).trans ?_
  exact (congrArg _ (Law.map_bind ..)).trans (Functor.map_map ..)
theorem around_euf [Inhabited I.Sig] (hI : Bounded I qI) (p : ℕ) : Solves M Point.law Sum.isLeft (Nilas.toEuf P I n p)
    (fun _ : Unit => True) (fun _ x => byOracle P I p [] (.inl x)) 1 (perMove P n qI) 1 := by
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
  refine solves_relay M (Layers.eufLayer P I n p) (fun _ => ()) (point_playing _ _ _ hp) (c := fun k => max k 1) (adds := False) le_rfl (shaped_playing _ _ _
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
theorem around_msis (hI : Bounded I qI) (w : ℕ) : Solves M Point.law (fun _ : Bytes => true)
    (fun 𝒜 => Nilas.toMsis P I n (Nilas.cut w 𝒜)) (fun _ : Unit => True) (fun _ x => plainly P I [] (.inl x)) 1
    (perMove P n qI + 3 * w) 1 := by
  have hp (k : (Rho × Mat) × List (I.PK × I.SK)) (x) (g : State P I) :
      (Nilas.host P I k.1 (.point x) g).via (plainly P I k.2) = (·, g) <$> plainly P I [] (.inl x) := by
    rw [point_via]; cases x <;> rfl
  refine solves_relay M (Layers.msisLayer P I n w) (fun _ => ()) (point_playing _ _ _ hp) (c := fun k => max k 1) (adds := False) le_rfl (shaped_playing _ _ _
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
theorem around_keyT (hI : Bounded I qI) (W : Widths) (σ0 : ℝ × ℝ) (U w u : ℕ) :
    Solves M (laws (Local.law P I) fun e => e.elim) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => Many.toKeyT W σ0 U u (toCoreU P I U n none u (Nilas.cut w 𝒜)) i.1 i.2)
      (SmallU P U) (fromBox P I) 2 (perMoveU P n U w qI) 3 := by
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
  refine solves_relay M _ _ (fun x t => ?_) one_le_two s (fun 𝒜 => ?_) rfl uniform_own (small_const _)
    (.inr (.inl ⟨trivial, le_rfl, le_rfl⟩))
  · rw [R.host t (.point x) rfl]
    exact congrArg _ (route_box _ _ x)
  · rw [Common.Hop.composes, layerC_run]
    exact Many.Layers.toKeyT_eq W σ0 u _
open Nilas.U in
theorem around_sis (hI : Bounded I qI) (W : Widths) (U w : ℕ) (g : ℕ × ℕ) :
    Solves M (laws (Local.law P I) fun e => e.elim) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) =>
        Many.toSisMany W U (Many.cut w (toCoreU P I U n (some g) 0 (Nilas.cut w 𝒜)).out) i.1 i.2)
      (SmallU P U) (fromBox P I) 2 (perMoveU P n U w qI) 3 := by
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
  refine solves_relay M _ _ (fun x t => ?_) one_le_two s (fun 𝒜 => ?_) rfl uniform_own (small_const _)
    (.inr (.inl ⟨trivial, le_rfl, le_rfl⟩))
  · rw [R.host t (.point x) rfl]
    exact congrArg _ (route_box _ _ x)
  · rw [Common.Hop.composes, layerCOut_run]
    exact Many.Layers.toSisMany_eq w W _
theorem around_lattice (hI : Bounded I qI) (U u : ℕ) {α' : Type} [Nonempty α'] {fix : (Rho × Mat) × Vec 6 Fq → Prg Fixed}
    {fin : (Rho × Mat) × Vec 6 Fq → Bytes × List Sig → ShortLived.Sim → Prg α'}
    {F : ShortLived.Adversary (signer P) → (Rho × Mat) × Vec 6 Fq → Prg α'} {k : ℕ} (h2 : 2 ≤ k)
    (hF : ∀ 𝒜, F 𝒜 = (simLayer (signer P) Prod.fst fix fin).run 𝒜) (hf : ∀ i, (fix i).Calls (fun _ => true) k)
    (hl : ∀ i out st, (fin i out st).Calls (fun _ => true) k) :
    Solves M (laws Priv.law fun e => e.elim) (fun _ : Bytes => true) (fun 𝒜 => F (toCore P I n U u 𝒜)) (Nilas.Small P U)
      (fromTables P I) 2 (perMove P n qI + 2 * k) 3 := by
  have s := (Shaped.comp one_le_two (above_core hI n U u)
    (shaped (signer P) Prod.fst fix fin (c := id) (fun _ => le_rfl) one_le_two True h2 hf hl)).mono
    (w' := perMove P n qI + 2 * k) (fits' := Nilas.Small P U) (by simp) fun _ h => h
  refine solves_relay M ((coreLayer P I n U u).comp (simLayer (signer P) Prod.fst fix fin)) _ (fun x t => ?_) one_le_two s
    (fun 𝒜 => ?_) rfl ⟨fun z => ?_, fun z => ?_⟩ (small_const _) (.inr (.inl ⟨trivial, le_rfl, le_rfl⟩))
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
theorem solvers : Solvers := fun P I _ _ W σ0 n U w qI M hI =>
  ⟨fun x g hx => by obtain ⟨x, rfl⟩ := oracle_move hx; exact ⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩,
    around_euf M hI, around_msis M hI w, fun u =>
    ⟨around_lattice M hI U u (by omega) (toKey_eq W w) (fun i => (calls_keyFix W i).mono (by simp; omega)) fun i out st =>
      (calls_keyEnd w i out st).mono (by omega),
    around_lattice M hI U u (by omega) (toSis_eq W w) (fun i => (calls_sisFix W i).mono (by simp; omega)) fun i out st =>
      (calls_sisEnd w i out st).mono (by omega)⟩, around_keyT M hI W σ0 U w, around_sis M hI W U w⟩
theorem boundQuantum_of (hS : Simulates) : BoundQuantum := by
  intro P I _ _ W eS μ n qS U w qI q d k M A fit hI hA caps v twins
  obtain ⟨mv, pass, le⟩ := carries_of hS P I n qS U w qI M A.shadow _ hI hA ((rulesMeet _ _ _ _ _).2 A q d k caps)
  exact ⟨le.trans (add_le_add (Steps.boundRules_all P I W eS μ n qS U w qI _ v fit hI mv pass) le_rfl), fun σ0 sp nd =>
    le.trans (add_le_add (Nilas.U.boundRules_all P I W σ0 eS μ n 1 qS U w qI _ v fit sp hI mv (fun i =>
      Hop.leaves_bind (leaves_served (nd _) _ _) fun _ h _ k => List.nodup_iff_count_le_one.1 h k) pass) le_rfl)⟩
open ShortLived.Rows Nilas.Rows Finset Real in
theorem atRowsQuantum_of (hS : Simulates) : AtRowsQuantum := by
  intro w hw T L n q d h qS U m N M A caps hA hN hd hU hN' 𝒜
  obtain ⟨mv, pass, le⟩ := carries_of hS _ _ n qS U m (2 * L + 4) M A.shadow _ (stock_bounded L) hA
    ((rulesMeet _ _ _ _ _).2 A q d h caps)
  have b := Steps.boundRules_all _ _ _ _ _ n qS U m _ 𝒜 _ (fit hw T) (stock_bounded L) mv pass
  simp only [rulesSide] at b
  change _ + _ + (_ + ((rowParams w T).T + 2) * qS) ≤ N at hN
  generalize ((rowParams w T).T + 2) * qS = e at *
  have hm : m ≤ own (rowParams w T) n qS m (2 * L + 4) ∧ 40 ≤ own (rowParams w T) n qS m (2 * L + 4) := by
    unfold own; constructor <;> nlinarith [Nat.zero_le (T * L), Nat.zero_le (m * L)]
  set o := own (rowParams w T) n qS m (2 * L + 4)
  obtain ⟨h0, h1⟩ := Steps.handles_le hw T U
  set H := handles (rowParams w T) U
  have c1 := cap_row hw T
  have c0 : (0 : ℝ) ≤ (rowParams w T).cap := Nat.cast_nonneg _
  have c2 : (q + h + (o + e) : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hN.trans hN'
  have c3 : (m : ℝ) ≤ 2 ^ 256 := by exact_mod_cast (show m ≤ 2 ^ 256 by omega)
  have c4 : (40 : ℝ) ≤ N := by exact_mod_cast (show 40 ≤ N by omega)
  have c5 : (U : ℝ) ≤ N := by exact_mod_cast hU
  have c6 : (o : ℝ) ≤ N := by exact_mod_cast (show o ≤ N by omega)
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ N ^ 3 := by positivity
  have dN : (0 : ℝ) ≤ U * d * N := by positivity
  have uN : (U * 40 : ℝ) ≤ U * N := by gcongr
  have hN₁ : q + h + (o + 1 * e) ≤ N := by omega
  have g1 := factor_le (d := d) hN₁
  have g2 := collide_le hN₁ hd
  have g3 : (Rules.quantum q d h).hideX 1 (o + 1 * e) (H / 2 ^ 384) ^ 2 ≤ 4 * (d * N * (U * 4641 / 2 ^ 384)) :=
    (hideX_sq hN₁ (by positivity)).trans (by gcongr)
  have g3' : 0 ≤ (Rules.quantum q d h).hideX 1 (o + 1 * e) (H / 2 ^ 384) := by simp only [Rules.quantum, Gains.quantum]; positivity
  have g4 : (Rules.quantum q d h).hideE 1 (o + 1 * e) (H / 2 ^ 384) ≤ N * (U * 4641 / 2 ^ 384) :=
    (hideE_le hN₁ (by positivity)).trans (by gcongr)
  have g5 : (o * H / 2 ^ 512 : ℝ) ≤ N * (U * 4641) / 2 ^ 512 := by gcongr
  have g6 : (((Rules.quantum q d h).under id e).under (fun k => max k 2) o).set 1 (4 * (rowParams w T).cap + 8 * m + 4) (rowParams w T).cap
      ((rowParams w T).cap * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := by
    refine set_le (d := d) (k := max 1 2) (s := 2 ^ 260) ?_ (by positivity) (by positivity) ?_ (by norm_num)
    · have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
      push_cast
      rw [show max (1 : ℝ) 2 = 2 from max_eq_right one_le_two]
      linarith
    · calc _ ≤ (2 : ℝ) ^ 260 * (4640 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num
  have g7 : H ^ 2 / 2 ^ 385 ≤ U * 4641 * (N * 4641) / 2 ^ 385 := by
    rw [sq]; gcongr; linarith
  have s := Steps.sum_row hw T L n U 𝒜 g6
  have p : 0 ≤ lattice w T L n U 𝒜 := sum_nonneg fun _ _ => add_nonneg (le_max_left _ _) (stmsis_nonneg _)
  have k : ((Rules.quantum q d h).under id e).collide 1 o (1 / 2 ^ 512) = (Rules.quantum q d h).collide 1 (o + 1 * e) (1 / 2 ^ 512) := rfl
  refine le.trans (add_le_add (b.trans ((add_le_add le_rfl (root_le (y := 1.004 * lattice w T L n U 𝒜 + U * (2 * (1 / 2 ^ 361)) +
    N * (U * 4641 / 2 ^ 384) + 27 * N ^ 3 / 2 ^ 512 + N * (U * 4641) / 2 ^ 512)
    (add_le_add (add_le_add (add_le_add s g4) g1) g5) (by positivity) g3')).trans ?_)) (g2.trans (by linarith)))
  rw [show outer w T L n 𝒜 m = outside (rowParams w T) (stock L) n m 𝒜 from rfl]
  linarith
end Nilas.Shared
