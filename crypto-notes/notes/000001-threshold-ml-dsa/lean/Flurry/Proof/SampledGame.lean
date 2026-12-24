import Flurry.Proof.Sampled
import Flurry.Proof.GridStays
/-! # The simulator's draws are counted, and the solvers with samplers serve -/
noncomputable section
open Common
namespace Flurry.Sampled
open Classical Finset Function Hop Setup Strong
variable {G : Setting} {Q Z σ α φ : Type} {R : Q → Type} {V : Z → Type} {f : Sampler} {ε : ℝ}

/-! ## Draws of the simulator -/
/-- The act makes at most `n` draws. -/
def Drawing (n : ℕ) (α : Type) (p : Act σ R α) : Prop := ∀ s, Draws (p.run s) n
theorem graded_drawing : Graded (σ := σ) (R := R) Drawing := by
  refine ⟨fun _ _ _ => trivial, fun _ _ p g a b hp hg s => ?_, fun _ _ _ _ h l s => (h s).mono l⟩
  rw [act_run_bind]
  refine Draws.bind ?_ (hp s)
  rintro ⟨_ | x, s'⟩; exacts [trivial, hg x s']
theorem Drawing.up {p : Prog Q R α} {n : ℕ} (h : Draws p n) : Drawing (σ := σ) n α (up p) := fun _ => by rw [up_run]; exact h.map _
theorem Drawing.get {g : σ → Act σ R α} {n : ℕ} (h : ∀ s, Drawing n α (g s)) : Drawing n α (get >>= g) :=
  fun s => by rw [act_run_bind]; exact h s s
theorem Drawing.act {p : σ → Prog Q R (α × σ)} {n : ℕ} (h : ∀ s, Draws (p s) n) : Drawing n α (act p) := fun s => (h s).map _
theorem draws_readG (x : GIn G) (K : Kept G) : Draws (readG (V := V) x K) 0 := by
  cases x with
  | commit st sd =>
    show Draws ((K.cells (st, sd)).elim _ _) _
    cases K.cells (st, sd); exacts [fun _ _ => trivial, trivial]
  | _ => exact fun _ => trivial
/-- The hash of a core draws nothing, a key draws at most twice, and a nonce or a hint once. -/
def Few (core : Core G V) : Prop := (∀ y, Draws (core.h y) 0) ∧ (∀ t K, Draws (core.key t K) 2) ∧
  (∀ i K, Draws (core.early i K) 1) ∧ ∀ τ i c K, Draws (core.last τ i c K) 1
theorem sim_draws (A : Mat) {core : Core G V} (hc : Few core) (M : Mem G) :
    Parts Drawing (sim A core) ⟨0, 0, 1 + G.N * 1, 3, 0, 1, 1, 3, 1, 0, 0⟩ M := by
  have H := graded_drawing (σ := Kept G) (R := Over G V)
  have n {α} (x : Option α) := H.need α x
  have z {α} (y : α) (k) : Drawing (σ := Kept G) (R := Over G V) k α (pure y) := H.mono _ _ _ _ (H.pure y) (Nat.zero_le _)
  have s {α} (l : PMF α) : Drawing (σ := Kept G) (R := Over G V) 1 α (up (sample l)) := .up ⟨le_rfl, fun _ => trivial⟩
  have o (x : Own G) : Drawing (σ := Kept G) 0 _ (up (own (V := V) x)) := .up fun _ => trivial
  have m (g : Kept G → Kept G) : Drawing (R := Over G V) 0 _ (modify g) := fun _ => trivial
  have e {k α} {g : Fin k → Act (Kept G) (Over G V) α} (h : ∀ i, Drawing 0 α (g i)) : Drawing 0 _ (each k g) := H.each h
  have b (i j x) : Drawing (σ := Kept G) 0 _ (byPair (V := V) M i j x) := .up (by split_ifs <;> exact fun _ => trivial)
  have r (y) (K : Kept G) : Draws (readH core.h y K) 0 := by
    unfold readH; cases K.set y; exacts [hc.1 y, trivial]
  have base (k g sum) : Drawing (σ := Kept G) 0 _ (baseOf (V := V) M k g sum) :=
    H.front (e fun _ => Graded.ite _ (b _ _ _) (z _ _)) fun _ => H.pure _
  exact {
    h := fun x => ⟨fun K => (draws_readG x K).map _, .act fun K => (draws_readG x K).map _⟩
    f := fun y => ⟨fun K => by rw [lift_run, Code.callH, Functor.map_map]; exact (r y K).map _, .act fun K => (r y K).map _⟩
    offer := fun grp i => H.bind _ _ _ _ 1 (G.N * 1) (s _) fun y => H.bind _ _ _ _ (G.N * 1) 0 (H.each fun j => Graded.ite _
      (H.mono _ _ _ _ (b i j (.deal grp i j y.1)) zero_le_one) (s _)) fun _ => H.front (m _) fun _ => H.pure _
    «open» := fun _ _ => H.bind _ _ _ _ 1 2 (s _) fun _ => Graded.ite _ (H.front (H.map (o _) _) fun _ => .get fun _ =>
      H.front (e fun _ => Graded.ite _ (o _) (z _ _)) fun _ => H.bind _ _ _ _ 2 0 (.act (hc.2.1 _)) fun _ =>
      H.front (m _) fun _ => H.pure _)
      (H.bind _ _ _ _ 1 1 (s _) fun _ => H.front (m _) fun _ => z _ _)
    keep := fun _ _ _ _ _ => H.front (base _ _ _) fun _ => H.front (m _) fun _ => b _ _ _
    enter := fun _ _ _ _ _ _ => H.front (base _ _ _) fun _ => .get fun _ => H.front (b _ _ _) fun _ =>
      H.front (n _) fun _ => H.front (m _) fun _ => s _
    commit := fun _ => H.bind _ _ _ _ 1 0 (s _) fun _ => H.front (m _) fun _ => H.pure _
    reveal := fun _ _ _ _ => H.bind _ _ _ _ 1 2 (s _) fun _ => H.front (H.map (o _) _) fun _ => Graded.ite _
      (H.front (n _) fun _ => .get fun _ => H.front (n _) fun _ => H.front
        (e fun _ => Graded.ite _ (o _) (.get fun _ => z _ _)) fun _ => H.bind _ _ _ _ 1 1 (s _) fun _ => .get fun _ =>
        H.front (.up (r _ _)) fun _ => H.bind _ _ _ _ 1 0 (.act (hc.2.2.2 _ _ _)) fun _ =>
        H.front (m _) fun _ => H.front (n _) fun _ => H.front (m _) fun _ => H.pure _)
      (H.bind _ _ _ _ 1 1 (.act (hc.2.2.1 _)) fun _ => H.front (m _) fun _ => z _ _)
    answer := fun _ _ _ _ _ _ _ => .get fun _ => H.front (n _) fun _ => H.front
      (e fun _ => Graded.ite _ (b _ _ _) (z _ _)) fun _ => H.front (H.map (o _) _) fun _ => .get fun _ =>
      Graded.ite _ (z _ _) (H.bind _ _ _ _ 1 0 (s _) fun _ => H.front (fun _ => trivial) fun _ => H.pure _)
    give := fun _ _ _ => b _ _ _
    take := fun _ _ _ _ => H.back (b _ _ _) _ }
theorem few_leaking (A : Mat) (τ t) : Few (leaking (G := G) A τ t) :=
  ⟨fun _ _ => trivial, fun _ K => by
      dsimp only [leaking]; split_ifs; exacts [trivial, ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩],
    fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ K => by
      dsimp only [leaking]; split_ifs; exacts [fun _ => trivial, ⟨le_rfl, fun _ => trivial⟩]⟩
theorem few_solo (make : Maker) : Few (solo (G := G) make) :=
  ⟨fun _ _ => trivial, fun _ _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩,
    fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem close_play (n : f.Near ε) (A : Mat) {core : Core G V} (hc : Few core) {𝒜 : Player G φ} {k qD v : ℕ} (h : Sends 𝒜 k qD v)
    (last : Last G φ (Kept G) (Over G V) α) : Close (((G.N + 3) * k + 1) * ε)
      (aside Own.law (play (guard (sim A core)) A .empty 𝒜 last)) (aside Own.law (playBy f (guard (sim A core)) A .empty 𝒜 last)) := by
  refine (Close.serve (Close.mono ((close_sample n _).bind fun rho => (close_host (o := (!·.isHash)) (d := G.N + 3) n
    (fun x s => ?_) (h rho A).1 _).before _) (le_of_eq (by push_cast; ring))) _ _).map _
  rw [show s = (s.1, s.2) from rfl, step_run]
  refine ((graded_drawing.inner ((sim_draws A hc s.1).guard graded_drawing) rho A x s.2).mono ?_).map _
  cases x <;> simp only [Costs.step, Call.isHash, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] <;> omega
theorem samplersServe : SamplersServe := by
  refine fun G f ε n k qD v τ => ⟨fun Γ a1 a2 E 𝒜 h => ?_, fun w 𝒜 h => ?_⟩
  · have c (a b) : Close (((G.N + 3) * k + 1) * ε) (toKeyGrid Γ a1 a2 E 𝒜 τ a b) (toKeyBy f Γ a1 a2 E 𝒜 τ a b) :=
      Close.after fun x => ((close_play n a.2 (few_leaking a.2 τ _) h _).serve _ _).map _
    have r {β : Type} (χ : PMF β) (g : Rho × Mat → β → Vec 6 Fq) := (Close.after (X := World.rom.matrix) fun a =>
      Close.after (X := sample χ) fun s => c a (g a s)).pr World.rom.env
    have r1 := r Stock.key fun a => image a.2
    have r2 := r (unif _) fun _ t => t
    show |(_ - _) - (_ - _)| ≤ _
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add r1 r2).trans_eq (two_mul _).symm)
  · exact (Close.after (X := World.rom.matrix) fun a => Close.after (X := sample (unif (Vec 6 Fq))) fun t =>
      (close_play n a.2 (few_solo _) h _).before _).pr World.rom.env

/-! ## The solvers as layers -/
theorem run_playBy {J Z' : Type} {W : Z' → Type} (ν : (z : Z') → PMF (W z)) (A : J → Mat) (c : J → Code G σ (Two V W)) (s : σ)
    (last : J → Last G φ σ (Two V W) α) (𝒜 : Rho × Mat → Prog (Call G) Call.Reply φ) (j : J) :
    (redrawn f (playL ν A c (fun _ => pure s) last)).run 𝒜 j = aside ν (playBy f (c j) (A j) s (fun r a => 𝒜 (r, a)) (last j)) := by
  refine congrArg (aside ν) (congrArg (Prog.draw _) (funext fun rho => ?_))
  show (𝒜 (rho, A j)).serve (fun x (u : (J × Rho) × Mem G × σ) => redraw f ((fun r => (r.1, u.1, r.2)) <$>
    (step (c u.1.1) u.1.2 (A u.1.1) x).run u.2)) ((j, rho), .empty, s) >>= (fun r => (fun y => y.1 r.2.2.1 y.2) <$>
      last r.2.1.1 r.2.1.2 r.1 r.2.2.2) = _
  simp only [redraw_map]
  rw [serve_const (fun (t : J × Rho) x u => redraw f ((step (c t.1) t.2 (A t.1) x).run u)) _ (j, rho), bind_map_left]
  simp only [map_eq_pure_bind]
  rfl
theorem samplerSolvers : SamplerSolvers := by
  intro G I _ K S qI w N0 bd f ε nf τ n
  refine ⟨fun Γ a1 a2 => ?_, ?_⟩
  · have one (m : (Bytes ⊕ Ask) ⊕ Own G → Bool) (y n) (l : (m (.inl (.inl y))).toNat ≤ n) :
        Law.Calls (R := Over G (Side Ask fun _ => Option Pair)) m (call (Sum.inl (Sum.inl y))) n := ⟨l, fun _ => trivial⟩
    have s := above_redrawn nf (above_sim (o' := Sum.isLeft) (J := Mat × Vec 6 Fq) (A := (·.1)) (core := fun j => leaking j.1 τ j.2)
      (last := fun j => reading (sim j.1 (leaking j.1 τ j.2)) j.1 (wonAt Past τ)) (w := 7 * 1) (j := 2) _ (fun _ _ => rfl)
      (fun _ _ => ⟨rfl, le_rfl, fun _ => trivial⟩)
      (fun m j => ⟨fun _ => .act fun K h => by dsimp only [leaking]; split_ifs; exacts [h, fun _ _ _ _ => h],
        fun _ => putOff_within _ _, fun _ _ _ => .act fun K h => by
          dsimp only [leaking]; split_ifs; exacts [⟨Bool.toNat_le _, fun _ => h⟩, fun _ _ => h]⟩)
      (fun y => one _ y _ le_rfl) (fun y => one _ y _ le_rfl)
      (fun j rho f s => reading_calls (fun y K => Count.readF_calls (fun y => one _ y _ le_rfl) y K) _ _ _ _ _)
      fun j rho f s => reading_calls (n := 0) (fun y K => Count.readF_calls (fun y => one _ y _ le_rfl) y K) _ _ _ _ _)
    have all := Shaped.comp one_le_two (above_idealL (w := w) S N0 bd) (Shaped.comp one_le_two above_wrapL
      (Shaped.comp one_le_two s (shaped_besideL (α := Prop) (fun _ : (Rho × Mat) × Vec 6 Fq => (G.machine a1 a2).start Γ)
        (fun i x => ((i.1.2, i.2 + image i.1.2 x.1), (), x.2)) (fun _ => (G.machine a1 a2).walk Γ) 2)))
    refine solves_of (Shaped.recode all (fun t => t.2.2.1) (fun t => ((), (), t, ())) (fun _ => rfl) fun _ h => h.2.2.1) rfl
      (by simp only [n, id, show max 1 2 = 2 from rfl, max_self]; ring_nf; omega) (fun 𝒜 => funext fun i => ?_)
      (uniform_comp (uniform_layerOf ..) (uniform_comp (uniform_layerOf ..) (uniform_comp uniform_own (uniform_layerOf ..))))
      (small_const _) (fun _ h => Tables.Finite.size h)
      (Fills.lower (sending_idealL S N0 bd) (Fills.lower sending_wrapL
        (Fills.upper (fills_redrawn (adds_sim (core := fun j : Mat × Vec 6 Fq => leaking j.1 τ j.2)
          (fun j => still_leaking j.1 τ j.2) _)))))
      (local_idealL S (.lower (fun x hx => ⟨x, id, hx, fun _ _ e => e, fun _ => rfl⟩) (.upper (local_redrawn (local_sim _)))))
    rw [composes, composes, composes, run_besideL, run_idealL, run_wrapL]
    simp only [run_playBy]
    rfl
  · have one (m : Bytes ⊕ Own G → Bool) (y n) (l : (m (.inl y)).toNat ≤ n) :
        Law.Calls (R := Over G fun _ => Out) m (call (Sum.inl y)) n := ⟨l, fun _ => trivial⟩
    have s := above_redrawn nf (above_sim (o' := fun _ => true) (J := (Rho × Mat) × Vec 6 Fq) (A := (·.1.2))
      (core := fun i => solo (target i.1.2 i.2 τ))
      (last := fun i => readingAll (w := w) (sim i.1.2 (solo (target i.1.2 i.2 τ))) i.1.2 fun f _ x _ K =>
        (((List.ofFn fun i => ((x i).1, (x i).2.1, (f.sig i).z)).find? fun y => K.set (y.1 ++ w1Encode y.2.1) = none).getD
          ([], 0, 0) : World.Target)) (w := 7 * 1 * w) (j := 2) _ (fun _ _ => rfl) (fun _ _ => ⟨rfl, le_rfl, fun _ => trivial⟩)
      (fun m i => ⟨fun _ => ownKey_within _ _, fun _ => putOff_within _ _, fun _ _ _ => ownHint_within _ _ _ _⟩)
      (fun y => one _ y _ le_rfl) (fun y => one _ y _ le_rfl)
      (fun i rho f s => readingAll_calls (fun y K => Count.readF_calls (fun y => one _ y _ le_rfl) y K) _ _ _ _ _)
      fun i rho f s => Law.calls_mono (readingAll_calls (a := 0) (fun y K => Count.readF_calls (fun y => one _ y _ le_rfl) y K)
        _ _ _ _ _) (by simp))
    refine solves_of (Shaped.recode (Shaped.comp one_le_two (above_idealL (w := w) S N0 bd) (shaped_of_above s)) (·.2)
      (fun t => ((), t)) (fun _ => rfl) fun _ h => h.2) rfl (by simp only [n, show max 1 2 = 2 from rfl]; ring_nf; omega)
      (fun 𝒜 => funext fun i => ?_) (uniform_comp (uniform_layerOf ..) uniform_own) (small_const _)
      (fun _ h => Tables.Finite.size h) (Fills.lower (sending_idealL S N0 bd)
        (fills_redrawn (adds_sim (fun _ => ⟨ownKey_still _, putOff_still, ownHint_still⟩) _)))
      (local_idealL S (local_redrawn (local_sim _)))
    refine Eq.symm ((run_over ..).trans ((run_playBy ..).trans ?_)); rfl

/-! ## The figures -/
set_option exponentiation.threshold 600 in
theorem lattice_by {N T U : ℕ} {C : Finset (Fin N)} (N7 : N ≤ 128) {Γ : Grid} (n : f.Near (1 / 2 ^ 512)) {I K w qS qD v}
    {S : Strings (Rows.setting true N T U C) K} {𝒜 : Adversary _ I K w} (s : Sends (toIdeal S 𝒜) (2 * qS) qD v) (hS : qS ≤ 2 ^ 64)
    (hU : U + v ≤ 2 ^ 64) : lattice (toKeyGrid Γ 25 6) Strong.toSis S 𝒜 ≤ lattice (toKeyBy f Γ 25 6) (toSisBy f) S 𝒜 + 1 / 2 ^ 370 := by
  have N' : (N : ℝ) ≤ 128 := by exact_mod_cast N7
  have S' : (qS : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hS
  have U' : (U : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (by omega : U ≤ 2 ^ 64)
  have e : (((N : ℝ) + 3) * (2 * qS : ℕ) + 1) * (1 / 2 ^ 512) ≤ 1 / 2 ^ 438 :=
    calc _ ≤ (((128 : ℝ) + 3) * (2 * 2 ^ 64) + 1) * (1 / 2 ^ 512) := by push_cast; gcongr
      _ ≤ _ := by norm_num
  have k := sum_le_sum (s := range U) (g := fun τ => |World.rom.mlwe65 (toKeyBy f Γ 25 6 Past (wrap (toIdeal S 𝒜)) τ)| +
      World.rom.stmsis65 (toSisBy f (toIdeal S 𝒜) τ) + 1 / 2 ^ 436)
    (f := fun τ => |World.rom.mlwe65 (toKeyGrid Γ 25 6 Past (wrap (toIdeal S 𝒜)) τ)| +
      World.rom.stmsis65 (Strong.toSis (toIdeal S 𝒜) τ)) fun τ _ => by
    have a := (samplersServe _ f _ n _ qD v τ).1 Γ 25 6 Past _ (sends_wrap s)
    have b := (abs_le.1 ((samplersServe _ f _ n _ qD v τ).2 w _ s)).2
    have c := (abs_sub_abs_le_abs_sub _ _).trans a
    change _ ≤ 2 * ((((N : ℝ) + 3) * _ + 1) * _) at c
    change _ ≤ (((N : ℝ) + 3) * _ + 1) * _ at b
    linarith
  rw [sum_add_distrib (g := fun _ => (1 / 2 ^ 436 : ℝ)), sum_const, card_range, nsmul_eq_mul] at k
  exact k.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right U' (by positivity)).trans (by norm_num)))
set_option exponentiation.threshold 600 in
theorem samplerFigures_of (h : Figures) (H : Adversaries) : SamplerFigures := by
  refine fun Γ ok f n => ⟨?_, ?_⟩
  · intro N T U C h1 h2 h3 G I _ K S qI ap bd w q qS qD v 𝒜 mv c hq hS hD hU
    have s := (counts G I K S qI w 𝒜 qS qD v _ (show 0 < N by omega) bd mv ((Hop.rulesMeet _ _ _ _ _).1 𝒜 q c)).1
    linarith [lattice_serves h1 ok Strong.toSis s hU, lattice_by h3 (Γ := Γ) n s hS hU,
      h N T U C h1 h2 h3 I K S qI ap bd w q qS qD v 𝒜 mv c hq hS hD hU]
  · intro N T U C h1 h2 h3 G I _ K S qI ap bd w q d h qS qD v c 𝒜 caps mv hq hd hc hS hD hU
    have s := (counts G I K S qI w _ qS qD v _ (show 0 < N by omega) bd mv ((Hop.rulesMeet _ _ _ _ _).2 𝒜 q d h caps)).1
    have k : Setup.chance S 𝒜.shadow ≤ outer S 𝒜.shadow 1.01 + 1.64 * lattice (toKey 25 6) Strong.toSis S 𝒜.shadow +
        c ^ 3 / 2 ^ 506 + (d + 1) * c / 2 ^ 245 + 3 / 2 ^ 157 :=
      quantum_of H N T U C h1 h2 h3 I K S qI ap bd w q d h qS qD v c 𝒜 caps mv hq hd hc hS hD hU _ fun _ => le_rfl
    linarith [lattice_serves h1 ok Strong.toSis s hU, lattice_by h3 (Γ := Γ) n s hS hU]
end Flurry.Sampled
