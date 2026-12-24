import GyreHelped.Engine.Proof.Bare.Mid
import GyreHelped.Engine.Proof.Bare.Path
import GyreHelped.Engine.Proof.Bare.Keys
import GyreHelped.Engine.Proof.Bare.Ahead
import GyreHelped.Engine.Proof.Bare.KernelJoint
/-! # The bare layer reduces to the signing layer: the frame

Both games are written as means over the seed, the key and the forger's run up to its ask `keys`, which the two games share:
the bare layer's honest holders answer the asks before it as `early` does. After the keys, the bare layer's run is bounded
by the joint run of `toLayer` above the signing layer plus `Q/|F|` (`CoreLe`, proved in `Core`), for each choice of the
signing layer's key shares. The draws made ahead in the bare game are first made inline (`ahead_inline` in `Ahead`). -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField KeyShare NonceRec W realHost viewOf gameKey KeysFit keysFit_gameKey accP law_accepts
  lawW_pure lawW_bind lawW_sample lawW_map lawW_serve law_game_true mem_law_leaves)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

/-- After the keys: the bare layer's run against the joint run, for keys `K` and key shares `key` that fit. -/
def CoreLe : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (ν : Type) (L : LockField) (N T : ℕ) (a : Rho × Mat)
  (s : Pair) (C P : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)
  (p : Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) (Bytes × Sig)) (tab : Table ν L N) (m : ℕ)
  (acc : Bytes × Sig → Prop),
  N < q → C ⊆ P → #P < T → KeysFit L T a s K key →
  p.Calls (Sum.elim (fun _ => false) Ask.isOracle) m →
  mean (lawWith (bareHost H expandA L T a s C P) p { (State.empty : State ν L N) with K := some K, table := tab })
      (fun r => ind (acc r.1 ∧ ¬ r.2.Signed C r.1.1)) ≤
    mean (lawWith (compHost H expandA L T a s C K key) p (⟨[], tab⟩, Layer.State.empty))
      (fun r => ind (acc r.1 ∧ ¬ r.2.2.Signed C r.1.1)) +
    ({k | tab k ≠ none}.encard + m) * (Fintype.card L.F : ℝ≥0∞)⁻¹

section Frame
variable (H : Bytes → Out) (expandA : Rho → Mat) {ν : Type} (L : LockField) {N : ℕ} (T : ℕ)

/-- The bare game, opened as means. -/
theorem law_bare_true (C P : Finset (Fin N)) (n : ℕ) (B : Forger H expandA ν L N) :
    law (game H expandA T C P n B) True =
      mean (law (W H expandA).matrix) fun a => mean Stock.key fun s =>
        mean (unif (Fin N → Fin L.ℓ → L.F)) fun K₀ => mean (draws n) fun hs =>
          mean (lawWith (fun x st => law (parties (fun y => call (R := (W H expandA).R) y) H L T a.2 s
              (PK.of a (image a.2 s)) C P K₀ hs x st)) (B (a, image a.2 s)) State.empty)
            fun r => ind (accP H expandA (PK.of a (image a.2 s)) r.1.1 r.1.2 ∧ ¬ r.2.Signed C r.1.1) := by
  rw [← mean_ind_true]
  simp only [game, lawW_bind, lawW_sample, mean_bind]
  congr 1; funext a; congr 1; funext s; congr 1; funext K₀; congr 1; funext hs
  rw [lawW_serve]
  congr 1; funext r
  erw [law_accepts, mean_pure, lawW_pure, mean_pure]

/-- A state of the bare layer before the keys: only a table of `G`. -/
def early₀ (tab : Table ν L N) : State ν L N := { (State.empty : State ν L N) with table := tab }

variable (a : Rho × Mat) (s : Pair) (C P : Finset (Fin N))

/-- Before the keys the bare layer's honest holders answer as `early` does. -/
theorem inline_early (x : (W H expandA).Q ⊕ Ask ν L N) (tab : Table ν L N) (hx : isKeys H expandA L x = false) :
    inlineParties H expandA L T a s C P x (early₀ L tab) =
      (fun r => (r.1, early₀ L r.2)) <$> early H expandA L x tab := by
  rcases x with y | x
  · exact y.elim
  cases x with
  | keys K => exact absurd hx (by simp [isKeys, Ask.isKeys])
  | handoff name d S named coord => rfl
  | round1 name j msg => rfl
  | round2 name j e => rfl
  | round3 name j psi psi' => rfl
  | oracle d j g =>
    simp only [inlineParties, parties, early, early₀]
    rw [← bind_pure_comp]

/-- The joint run's host with no own table is `toLayer`'s answer read through the signing layer. -/
theorem law_partiesMid_none (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)
    (y : (W H expandA).Q ⊕ Layer.Ask L N) (st : Layer.State L N) :
    law (partiesMid H expandA L T a s C K key (fun _ => none) y st) = realHost H expandA L T a s C K key y st := by
  rcases y with y | y
  · exact y.elim
  cases y with
  | round3 n j psi psi' => rfl
  | _ => rfl

theorem compHost_eq (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N) :
    (fun x (u : Late ν L N × Layer.State L N) =>
      (lawWith (realHost H expandA L T a s C K key) (late H expandA L (a, image a.2 s) C (viewOf C key) x u.1) u.2).map
        fun r => (r.1.1, r.1.2, r.2)) = compHost H expandA L T a s C K key := by
  funext x u
  simp only [compHost, jointHost, law_partiesMid_none]
end Frame

section Reduce
variable (H : Bytes → Out) (expandA : Rho → Mat) {ν : Type} (L : LockField) {N : ℕ} (T : ℕ)

/-- After the forger's run up to `keys`, for one place: the bare layer's rest of the run against the signing layer's. -/
theorem place_le (hc : CoreLe) (a : Rho × Mat) (s : Pair) (C P : Finset (Fin N)) (hN : N < q) (hCP : C ⊆ P)
    (hPT : #P < T) (p : Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) (Bytes × Sig))
    (w : Path p) (tab : Table ν L N) (hstop : ∀ x, Path.ask p w = some x → isKeys H expandA L x = true) {Q m : ℕ}
    (hm : (Path.rest p w).Calls (Sum.elim (fun _ => false) Ask.isOracle) m) (hQ : {k | tab k ≠ none}.encard + m ≤ Q)
    (acc : Bytes × Sig → Prop) :
    mean (law ((Path.rest p w).serve (inlineParties H expandA L T a s C P) (early₀ L tab)))
        (fun r => ind (acc r.1 ∧ ¬ r.2.Signed C r.1.1)) ≤
      mean (unif (Fin N → Fin L.ℓ → L.F)) (fun K₀ =>
        mean (unif (Fin (T - 1) → Vec 5 Fq)) fun c1 => mean (unif (Fin N → Fin (T - 1) → Fin 256 → L.F)) fun cσ =>
          mean (lawWith (realHost H expandA L T a s C (fun i => if i ∈ C then namedKeys H expandA L (Path.ask p w) i else K₀ i)
              (gameKey L T a s (fun i => if i ∈ C then namedKeys H expandA L (Path.ask p w) i else K₀ i) c1 cσ))
            (Prod.fst <$> (Path.rest p w).serve (late H expandA L (a, image a.2 s) C (viewOf C (gameKey L T a s
              (fun i => if i ∈ C then namedKeys H expandA L (Path.ask p w) i else K₀ i) c1 cσ))) ⟨[], tab⟩)
            Layer.State.empty) fun r => ind (acc r.1 ∧ ¬ r.2.Signed C r.1.1)) +
        Q * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
  rcases rest_shape p w with ⟨y, hr, ha⟩ | ⟨x, k, hr, ha⟩
  · -- the forger ended before it named keys
    rw [hr]
    have hB : ¬ (early₀ L tab).Signed C y.1 := by
      rintro ⟨name, r, h, -⟩; simp [early₀, State.empty] at h
    have hL : ¬ (Layer.State.empty : Layer.State L N).Signed C y.1 := by
      rintro ⟨r, hr', -⟩; exact absurd hr' List.not_mem_nil
    have e1 : mean (law ((Prog.ret y : Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) (Bytes × Sig)).serve
        (inlineParties H expandA L T a s C P) (early₀ L tab))) (fun r => ind (acc r.1 ∧ ¬ r.2.Signed C r.1.1)) =
        ind (acc y) := by
      show mean (law (pure (y, early₀ L tab) : (W H expandA).Prog _)) _ = _
      rw [lawW_pure, mean_pure]; simp only [hB, not_false_eq_true, and_true]
    rw [e1]
    refine le_trans (le_of_eq ?_) le_self_add
    refine (mean_congr _ fun K₀ _ => ?_).trans (mean_const _ _) |>.symm
    refine (mean_congr _ fun c1 _ => ?_).trans (mean_const _ _)
    refine (mean_congr _ fun cσ _ => ?_).trans (mean_const _ _)
    rw [lawWith_map]
    show mean ((PMF.pure ((y, _), _)).map _) _ = _
    rw [PMF.pure_map, mean_pure]; simp only [hL, not_false_eq_true, and_true]
  · -- the forger names keys
    have hx := hstop x ha
    rcases x with y | x
    · exact y.elim
    cases x with
    | keys Kn =>
      rw [ha, hr]
      have eL : ∀ (K₀ : Fin N → Fin L.ℓ → L.F) (held : Fin N → Option (KeyShare L N)),
          (Prog.ask (Sum.inr (Ask.keys Kn)) k).serve (late H expandA L (a, image a.2 s) C held) (⟨[], tab⟩ : Late ν L N) =
            (k ()).serve (late H expandA L (a, image a.2 s) C held) ⟨[], tab⟩ := fun _ _ => rfl
      have eB : law ((Prog.ask (Sum.inr (Ask.keys Kn)) k).serve (inlineParties H expandA L T a s C P) (early₀ L tab)) =
          (unif (Fin N → Fin L.ℓ → L.F)).bind fun K₀ => lawWith (bareHost H expandA L T a s C P) (k ())
            { (State.empty : State ν L N) with K := some fun i => if i ∈ C then Kn i else K₀ i, table := tab } := by
        refine (lawW_serve (H := H) (expandA := expandA) _ _ _).trans ?_
        show (bareHost H expandA L T a s C P (.inr (.keys Kn)) (early₀ L tab)).bind
          (fun r => lawWith (bareHost H expandA L T a s C P) (k r.1) r.2) = _
        rw [inline_keys_none H expandA L T a s C P Kn (st := early₀ L tab) rfl, PMF.bind_map]
        rfl
      rw [eB, mean_bind]
      simp only [namedKeys]
      rw [← mean_add_const]
      refine mean_mono _ fun K₀ _ => ?_
      set K : Fin N → Fin L.ℓ → L.F := fun i => if i ∈ C then Kn i else K₀ i
      have hT : 1 ≤ T := by omega
      rw [← mean_const (unif (Fin (T - 1) → Vec 5 Fq)) (mean _ _), ← mean_add_const]
      refine mean_mono _ fun c1 _ => ?_
      rw [← mean_const (unif (Fin N → Fin (T - 1) → Fin 256 → L.F)) (mean _ _), ← mean_add_const]
      refine mean_mono _ fun cσ _ => ?_
      have hm' : (k ()).Calls (Sum.elim (fun _ => false) Ask.isOracle) m := by
        rw [hr] at hm; simp only [Prog.Calls] at hm; simpa [Ask.isOracle] using hm.2 ()
      have core := hc H expandA ν L N T a s C P K (gameKey L T a s K c1 cσ) (k ()) tab m acc hN hCP hPT
        (keysFit_gameKey L T a s hN hT K c1 cσ) hm'
      rw [lawWith_map, lawWith_serve, compHost_eq, mean_map, mean_map]
      show _ ≤ mean ((compHost H expandA L T a s C K (gameKey L T a s K c1 cσ) (.inr (.keys Kn)) (⟨[], tab⟩, Layer.State.empty)).bind
        fun r => lawWith (compHost H expandA L T a s C K (gameKey L T a s K c1 cσ)) (k r.1) r.2) _ + _
      simp only [compHost, joint_keys, PMF.pure_bind]
      refine core.trans (add_le_add le_rfl ?_)
      gcongr
      have h2 := ENat.toENNReal_le.2 hQ
      simpa using h2
    | _ => simp [isKeys, Ask.isKeys] at hx

/-- The bare layer's run, opened at the ask `keys`: up to it the honest holders answer as `early` does. -/
theorem open_bare (a : Rho × Mat) (s : Pair) (C P : Finset (Fin N))
    (p : Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) (Bytes × Sig)) :
    lawWith (bareHost H expandA L T a s C P) p State.empty =
      (law (upTo (isKeys H expandA L) (early H expandA L) p fun _ => none)).bind fun w =>
        law ((Path.rest p w.1).serve (inlineParties H expandA L T a s C P) (early₀ L w.2)) := by
  refine (lawW_serve (H := H) (expandA := expandA) _ _ _).symm.trans ?_
  rw [show (State.empty : State ν L N) = early₀ L (fun _ => none) from rfl, serve_upTo (isKeys H expandA L),
    upTo_embed (isKeys H expandA L) (inlineParties H expandA L T a s C P) (early H expandA L) (early₀ L)
      (fun x t hx => inline_early H expandA L T a s C P x t hx)]
  show law ((fun w => (w.1, early₀ L w.2)) <$> upTo (isKeys H expandA L) (early H expandA L) p (fun _ => none) >>= fun w =>
    (Path.rest p w.1).serve (inlineParties H expandA L T a s C P) w.2) = _
  erw [lawW_bind (H := H) (expandA := expandA), lawW_map (H := H) (expandA := expandA), PMF.bind_map]
  rfl

/-- The first stage of `toLayer`: the same run up to the ask `keys`. -/
theorem open_first (C : Finset (Fin N)) (B : Forger H expandA ν L N) (pk : (Rho × Mat) × Vec 6 Fq) :
    law ((toLayer H expandA L C B).first pk) =
      (law (upTo (isKeys H expandA L) (early H expandA L) (B pk) fun _ => none)).map fun w =>
        ((C, namedKeys H expandA L (Path.ask (B pk) w.1)), ⟨pk, w.1, w.2⟩) := by
  simp only [toLayer, lawW_bind, lawW_pure]
  rfl

/-- The second stage of `toLayer` at a place. -/
theorem rest_eq (C : Finset (Fin N)) (B : Forger H expandA ν L N) (pk : (Rho × Mat) × Vec 6 Fq) (w : Path (B pk))
    (tab : Table ν L N) (held : Fin N → Option (KeyShare L N)) :
    (toLayer H expandA L C B).rest ⟨pk, w, tab⟩ held =
      Prod.fst <$> (Path.rest (B pk) w).serve (late H expandA L pk C held) ⟨[], tab⟩ := rfl

/-- **The bare layer reduces to the signing layer**, from the step after the keys. -/
theorem reduces_of_core (hc : CoreLe) : Reduces := by
  intro H expandA ν L N T n Q C P B hB hN hCP hPT
  have hCT : #C < T := lt_of_le_of_lt (card_le_card hCP) hPT
  have core : law (game H expandA T C P n B) True ≤
      law (Layer.game H expandA T (toLayer H expandA L C B)) True + Q * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
    rw [law_bare_true, law_game_true, ← mean_add_const]
    refine mean_mono _ fun a _ => ?_
    rw [← mean_add_const]
    refine mean_mono _ fun s _ => ?_
    rw [ahead_inline H expandA L T a s C P _ (hB _).1]
    rw [open_bare, open_first, mean_bind, mean_map, ← mean_add_const]
    refine mean_mono _ fun w hw => ?_
    have hstop := mem_law_leaves (upTo_stops (isKeys H expandA L) (early H expandA L) (B (a, image a.2 s)) (fun _ => none))
      w hw
    obtain ⟨m', hm', hQ⟩ := mem_law_leaves (early_budget H expandA L (hB (a, image a.2 s)).2) w hw
    simp only [rest_eq, if_neg (not_le.2 hCT)]
    exact place_le H expandA L T hc a s C P hN hCP hPT (B (a, image a.2 s)) w.1 w.2 hstop hm' hQ
      (fun y => accP H expandA (PK.of a (image a.2 s)) y.1 y.2)
  have hne : law (Layer.game H expandA T (toLayer H expandA L C B)) True + Q * (Fintype.card L.F : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.2 (by simp))⟩
  have e := ENNReal.toReal_mono hne core
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.inv_ne_top.2 (by simp))), ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast] at e
  simp only [World.Pr, Env.Pr, div_eq_mul_inv]
  exact e
end Reduce
end GyreHelped.Engine.Bare
