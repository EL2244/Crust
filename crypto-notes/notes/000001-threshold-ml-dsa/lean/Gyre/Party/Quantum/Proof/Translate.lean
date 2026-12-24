import Gyre.Party.Quantum.Proof.Twins
import Gyre.Keyed.Quantum.Proof.SplitHops
/-! # The translator plays the game with drawn secrets, up to a collision among looks -/
noncomputable section
namespace Gyre.Party.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Gyre.Party.Bridge Prog Function MeasureTheory
open scoped ENNReal BigOperators
open Gyre.Keyed (Public Seeds Book Path Service)
open Gyre.Keyed.Typed (In drawing lazily under_drawing)
variable {p : Setup} {κ : Fixed} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {α β σ : Type} [Width]

theorem couples_any (𝒜 : Adversary) (NG N : ℕ) (gt : (x : In p (prims κ)) → x.Out) (gp : Table) (hp : p.Ok) (hc : CodedFor wd p) (hk : Sizes κ) :
    mean (Env.closed.law (Drawn.run (p := p) κ H E Ends (glued κ wd gt gp) NG N 𝒜)) (fun r => Common.ind r) ≤
      mean (Env.closed.law (Gyre.Keyed.seeds (prims κ))) fun z => mean (lawWith (fixedN gt (realSvc z)) (tRun κ H E Ends gp z 𝒜) .empty)
        fun r => Common.ind (Keyed.Typed.Won H E NG N (digestOf r.1.1.1.1, r.1.1.1.2) r.1.2 ∨ Twin κ r.1.2 ∨ r.1.1.2.twin) := by
  rw [drawn_law, seeded]
  refine mean_mono _ fun ids _ => mean_mono _ fun kem _ => mean_mono _ fun coins _ => ?_
  rw [← mean_const (unif (Fin p.N → Fin p.N → Gyre.Keyed.Key)) (mean _ _)]
  refine mean_mono _ fun u _ => ?_
  set z := seedsOf κ ids kem coins u
  rw [tRun_law, mean_map, keys_eq κ ids kem coins u]
  have c := run_or_bad (h := hostL κ H E Ends (glued κ wd gt gp) ids) (h' := hostR κ H E Ends gt gp z)
    (Inv := fun s u => Mirror κ H E Ends gt gp z s u.1 u.2.1 u.2.2) (Bad := fun u => (u.1.twin = true ∨ u.2.1.forged = true) ∨ Twin κ u.2.1)
    (fun x s u hs _ => ?_) (fun x u hu r hr => hu.imp (fun hu => hu.imp (twin_stays κ H E Ends gt gp z x u · r hr)
      (forged_stays κ H E Ends gt gp z x u · r hr)) (twinned_stays κ H E Ends gt gp z x u · r hr)) (𝒜 (keysR κ z))
    (s := ⟨[], none, [], [], [], ⟨kem, coins⟩⟩) (t := (.empty, ⟨∅, none, [], [], [], [], false⟩, .empty))
    (.inl (starts p κ H E Ends gt gp ids kem coins u))
  · let G : (Bytes × Bytes × Sig) × Desk p × TState p κ × TBook p κ → ℝ≥0∞ := fun b =>
      Common.ind (Keyed.Typed.Won H E NG N (digestOf b.1.1, b.1.2) b.2.2.1 ∨ Twin κ b.2.2.1 ∨ b.2.1.twin = true)
    refine (c (fun a => Common.ind (WinL H E NG N a)) G (fun _ => ind_le_one _) fun l r hr => ?_).trans (le_of_eq ?_)
    swap; · rw [one_mul, add_zero]; rfl
    rcases hr with hr | ⟨e, hr⟩
    · exact ind_le_one _ |>.trans (by rcases hr with (hr | hr) | hr <;> simp [G, Common.ind, hr, Keyed.Typed.Won])
    · refine ind_mono fun w => ?_
      have := wins p κ H E Ends gt gp z l.2 r.2.1 r.2.2.1 r.2.2.2 NG N l.1 hr w
      rw [e] at this
      exact this
  · have m := moves delivers p κ H E Ends x hp hc hk gt gp ids z s u.1 u.2.1 u.2.2 (fun _ => rfl) hs
    rw [hostL, ← Env.law_fixed, ← Env.closed, hostR, ← PMF.map_id (Env.closed.law _)]
    exact Coupled.map (m.mono (fun l r h => h) le_rfl le_rfl)
def clear (d : Desk p) : Desk p := { d with signed := [] }
theorem hash_clear (y : Label × Input) (s : Desk p) :
    hashB κ wd (y.1, y.2.1) s = (·, s) <$> Prod.fst <$> hashB κ wd (y.1, y.2.1) (clear s) ∧
    hashB κ wd (y.1, y.2.1) (clear s) = (·, clear s) <$> Prod.fst <$> hashB κ wd (y.1, y.2.1) (clear s) := by
  unfold hashB fresh
  rw [dif_pos y.2.2]
  have c : disclosed (clear s) y.1 y.2.1 = disclosed s y.1 y.2.1 := rfl
  constructor <;> refine congrArg (Prog.ask _) (funext fun r => ?_) <;> show (_ : Tr p κ _) _ = _ <$> _ <$> (_ : Tr p κ _) (clear s) <;>
    rcases e : disclosed s y.1 y.2.1 with _ | k <;> simp only [c, e] <;> first | rfl | (cases decode (p := p) κ wd (y.1, y.2.1) <;> rfl)
theorem quiet_eq (keys : Public p.N (prims κ)) (P : Prog Move Move.Reply α) :
    (fun r => (r.1, clear r.2)) <$> P.serve (fun x s => answerM κ wd H E Ends keys x s) .empty =
      (fun r => (r.1, clear r.2)) <$> P.serve (answerQ κ wd H E Ends keys) .empty := by
  let h : (x : Move) → Desk p → Prog (Calls p κ ⊕ Label × Input) (Inner p κ) (x.Reply × Desk p) :=
    fun x s => (fun r => (r.1, clear r.2)) <$> answerQ κ wd H E Ends keys x s
  have two (x s) : (fun r => (r.1, clear r.2)) <$> answerQ κ wd H E Ends keys x s = h x (clear s) := by
    cases x
    case hash y => simp only [h, answerQ]; rw [(hash_clear y s).1, (hash_clear y s).2]; simp only [Functor.map_map]; rfl
    all_goals rfl
  refine (serve_abs clear (h' := h) (fun x s => ?_) P .empty).trans (serve_abs clear two P .empty).symm
  cases x
  case hash y =>
    have : answerM κ wd H E Ends keys (.hash y) s = hashB κ wd (y.1, y.2.1) (clear s) >>= fun r =>
      pure (r.1, { r.2 with twin := r.2.twin || s.twin }) := rfl
    simp only [h, answerQ, this]
    rw [(hash_clear y s).2]
    simp only [Functor.map_map, bind_map_left, _root_.map_bind, map_pure, bind_pure_comp, clear, Bool.or_self]
  all_goals exact two _ s
variable (z : Seeds p.N (prims κ)) (𝒜 : Adversary)
abbrev runQ := (𝒜 (keysOf κ z.public)).serve (answerQ κ wd H E Ends z.public) .empty
theorem split_private (φ : ((Bytes × Bytes × Sig) × Desk p) × Gyre.Keyed.Typed.State p (prims κ) → ℝ≥0∞) :
    mean (unif Table) (fun g => mean (lawWith (lazily In.law (realSvc z)) (((runQ (H := H) (E := E) (Ends := Ends) z 𝒜).via (onTable κ g)).serve
      (Gyre.Keyed.Typed.answer enc (mat E) su H E z.public) ⟨∅, none, [], [], [], [], false⟩) (.empty, fun _ => none)) fun r => φ r.1) =
    mean (lazy Point.law ((𝒜 (keysOf κ z.public)).serve (whole H E Ends z) .start) fun _ => none) fun r => φ ((r.1, r.2.1.1), r.2.1.2) := by
  have e : (𝒜 (keysOf κ z.public)).serve (whole H E Ends z) .start = (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$>
      ((runQ (H := H) (E := E) (Ends := Ends) z 𝒜).serve (below H E z) ⟨∅, none, [], [], [], [], false⟩).serve (drawing (realSvc z)) .empty := by
    rw [serve_serve_pair (answerQ κ wd H E Ends z.public), serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]; exact (id_map _).symm
  rw [e, Gyre.Keyed.Typed.Lifted.split_off (V := fun x : Label × Input => x.1.Out) Point.law In.law (fun y => ⟨y, id⟩) (fun _ _ e => e)
    (by rintro (y | y) <;> exact PMF.map_id _)]
  refine Gyre.Keyed.Typed.Lifted.unif_any fun g => ?_
  have v {γ : Type} (c : Gyre.Keyed.Typed.Code p (prims κ) γ) (b) : ((c.via up).serve (drawing (realSvc z)) b).via
      (Gyre.Keyed.Typed.Lifted.Route.read (O := Point.Out) (V := fun x : Label × Input => x.1.Out) (fun y => ⟨y, id⟩) g) = c.serve (drawing (realSvc z)) b := by
    rw [serve_via, via_serve]; congr 1; funext x b; rcases x with x | x <;> rfl
  have w {γ : Type} (c : Prog (Calls p κ ⊕ Label × Input) (Inner p κ) γ) (s b) : ((c.serve (below H E z) s).serve (drawing (realSvc z)) b).via
      (Gyre.Keyed.Typed.Lifted.Route.read (O := Point.Out) (V := fun x : Label × Input => x.1.Out) (fun y => ⟨y, id⟩) g) =
      ((c.via (onTable κ g)).serve (Gyre.Keyed.Typed.answer enc (mat E) su H E z.public) s).serve (drawing (realSvc z)) b := by
    induction c using Prog.induction_do generalizing s b with
    | hp a => rfl
    | hs γ q k ih => exact congrArg (Prog.draw q) (funext fun a => ih a s b)
    | hc x k ih =>
      rcases x with x | x
      · simp only [serve_seq, serve_call, via_bind, via_call, onTable, ih, Bridge.joined, v]
      · exact ih _ s b
  rw [via_map, w, Late.Chain.lazy_ro, mean_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve (ro _), under_drawing, mean_lawWith_serve]
omit [Width] in
theorem toReal_mean_unif {γ : Type} [Fintype γ] [Nonempty γ] (f : γ → ℝ≥0∞) (h : ∀ a, f a ≠ ⊤) : (mean (unif γ) f).toReal = 𝔼 a, (f a).toReal := by
  rw [mean, tsum_fintype, ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (h a), expect_eq_sum_div_card, sum_div]
  exact sum_congr rfl fun a _ => by simp [unif, div_eq_inv_mul]
omit [Width] in
theorem translatesBy : TranslatesBy := by
  intro wide p κ H E Ends 𝒜 NG N a F G e₁ x e₂ e₃ ok cd sz he m
  letI : Width := ⟨wide⟩
  have _ : ∀ x : In p (prims κ), Countable x.Out := fun x => by cases x <;> infer_instance
  have _ : ∀ x : In p (prims κ), DiscreteMeasurableSpace x.Out := fun _ => ⟨fun _ => trivial⟩
  have real (g : Table) := chance_real (p := p) (enc := enc) (mat := mat E) (Γ := su) (H := H) (E := E) (NG := NG) (N := N) (translatorOn κ wd H E Ends g 𝒜)
  show Drawn.game (p := p) κ H E Ends wd NG N 𝒜 ≤ (𝔼 g, Gyre.Keyed.chance p.C False (Gyre.Keyed.Typed.client enc (mat E) su H E NG N
    (translatorOn κ wd H E Ends g 𝒜))) + e₁
  simp only [real]
  rw [game_eq, ← toReal_mean_unif _ fun _ => mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _) he ?_
  rw [tables p κ wd _ (by have := ok.1; omega)]
  refine (lintegral_mono fun gt => mean_mono _ fun gp _ => couples_any 𝒜 NG N gt gp ok cd sz).trans ?_
  have e := drawn_outer (In.law (p := p)) ((unif Table).bind fun gp => (Env.closed.law (Gyre.Keyed.seeds (n := p.N) (prims κ))).map (gp, ·))
    (fun y => realSvc y.2) (fun y => (tRun κ H E Ends y.1 y.2 𝒜).via drawnNonce) .empty
    fun r => Common.ind (Keyed.Typed.Won H E NG N (digestOf r.1.1.1.1, r.1.1.1.2) r.1.2 ∨ Twin κ r.1.2 ∨ r.1.1.2.twin)
  simp only [mean_bind, mean_map, ← law_fixedN, ← law_freshly] at e
  rw [e, mean_comm, mean_comm (unif Table), ← mean_add_const]
  refine mean_mono _ fun z _ => ?_
  obtain ⟨s, c, -⟩ := m (keysOf κ z.public)
  refine le_trans ?_ (add_le_add le_rfl ((split_private (H := H) (E := E) (Ends := Ends) z 𝒜 fun r => Common.ind (Twin κ r.2 ∨ r.1.2.twin)).trans_le (twins_le z ok he s le_add_self c)))
  rw [← mean_add]
  refine mean_mono _ fun g _ => (fresh_le ((inner κ wd H E Ends 𝒜 z.public).via (onTable κ g)) z.public _ (φ := fun r =>
    Common.ind (Keyed.Typed.Won H E NG N (digestOf r.1.1.1, r.1.1.2) r.2 ∨ Twin κ r.2 ∨ r.1.2.twin)) fun _ => ind_le_one _).trans ?_
  have q (h) (c : Prog (Calls p κ ⊕ Label × Input) (Inner p κ) ((Bytes × Bytes × Sig) × Desk p)) (u) :
      mean (lawWith h ((c.via (onTable κ g)).serve (Gyre.Keyed.Typed.answer enc (mat E) su H E z.public) ⟨∅, none, [], [], [], [], false⟩) u)
        (fun r : _ × Book p.N (prims κ) × Tab (In.Out (p := p) (π := prims κ)) =>
          Common.ind (Keyed.Typed.Won H E NG N (digestOf r.1.1.1.1, r.1.1.1.2) r.1.2 ∨ Twin κ r.1.2 ∨ r.1.1.2.twin)) =
      mean (lawWith h ((((fun r => (r.1, clear r.2)) <$> c).via (onTable κ g)).serve (Gyre.Keyed.Typed.answer enc (mat E) su H E z.public)
        ⟨∅, none, [], [], [], [], false⟩) u) fun r => Common.ind (Keyed.Typed.Won H E NG N (digestOf r.1.1.1.1, r.1.1.1.2) r.1.2 ∨ Twin κ r.1.2 ∨ r.1.1.2.twin) := by
    rw [via_map, serve_map, mean_lawWith_map]; rfl
  have fixedRun : translatorOn κ wd H E Ends g 𝒜 z.public = (fun y => (digestOf y.1.1, y.1.2)) <$> (runQ (H := H) (E := E) (Ends := Ends) z 𝒜).via (onTable κ g) := by
    unfold translatorOn; congr 2
  rw [q, show (fun r => (r.1, clear r.2)) <$> Bridge.inner κ wd H E Ends 𝒜 z.public = _ from quiet_eq z.public (𝒜 (keysOf κ z.public)), ← q,
    Gyre.Keyed.Typed.served, fixedRun, serve_map, mean_lawWith_map, ← mean_add]
  exact mean_mono _ fun r _ => ind_or_le _ _
end Gyre.Party.Lifted
