import Glaze.Centred.Streams.Statement.Controls
import Glaze.Centred.Streams.Proof.Fresh.Fresh
import Glaze.Centred.Game.Proof.Seeded.Hidden
import Glaze.Centred.Game.Witness.Fits

/-! # Control: a known seed gives the secret of a pool away -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {g : Fix Γ} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ}
  {os : Party Γ.ρ → Option Opening} {run : ℕ} {S : Finset (Party Γ.ρ)}
/-- One block at row 0. -/
abbrev single (Γ : Setting) : Order Γ := ⟨1, 0, none, []⟩

theorem Ends.via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {E : α → Prop} {p : Prog Q R α} (h : Ends E p) (H : (x : Q) → Prog Q' R' (R x)) :
    Ends E (p.via H) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact .step _ fun r => ih r (h r)
theorem fixed_true {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (f : (x : Q) → R x) {p : Prog Q R Prop}
    (h : Ends id (p.via fun x => (pure (f x) : Prog Q' R' _))) : fixed f p True = 1 := by
  induction p with
  | ret a => exact (congrArg (fun a => PMF.pure a True) (eq_true h)).trans (PMF.pure_apply_self _)
  | draw l k ih => exact (PMF.bind_apply ..).trans ((mean_congr l fun b hb => ih b (h b hb)).trans (mean_const ..))
  | ask x k ih => exact ih _ h

theorem fixed_le_ends {Q α : Type} {R : Q → Type} (f : (x : Q) → R x) {E : α → Prop} {p : Prog Q R α} (h : Ends E p) {k : α → Prog Q R Prop} {ε}
    (e : ∀ a, E a → fixed f (k a) True ≤ ε) : fixed f (p >>= k) True ≤ ε := by
  induction p with
  | ret a => exact e a h
  | draw l c ih => exact (PMF.bind_apply ..).trans_le (mean_le l fun b hb => ih b (h b hb))
  | ask x c ih => exact ih _ (h _)

/-- Pool1 on coins that wait, with entries that fit. -/
theorem ends_pool1 (u : Supply N) (s : State₂ Γ) (a : P.draws.Store × Low Γ) (c : s.1.2.1.pools 0 = none ∧ i ∈ S ∧ Γ.Δ.listed S 0)
    (flat : ∀ f, P.direction 0 f = 0) {p} (coins : a.2.2.coins 0 = some p) (open' : p.set = S ∧ p.order = single Γ ∧ i ∈ S ∧ i ∉ p.taken) :
    Ends (fun r => ∃ q, r.1.2.2 0 = some q ∧ r.1.1 = .line q.own ∧ q.step = 1 ∧ q.secret = u.secrets 0)
      (body₀ g bad i os u run (.inr (.pool1 0 S (single Γ))) s a) := by
  obtain ⟨-, e₀⟩ := body_inner (N := N) (g := g) (bad := bad) (os := os) (run := run) (x := .inr (.pool1 0 S (single Γ))) (s := s) rfl a
  have top : Ends (fun r => r.1 = true ∧ ∃ q, r.2.2.1 0 = some q ∧ q.step = 1 ∧ q.secret = u.secrets 0) ((fun r => (r.1, r.2.1.1, r.2.2)) <$>
      top₀ g bad i os u s.1.2.2.pair (fun _ => none) s.1.1 (.join 0 S (single Γ)) (((s.1.2.2, a.1), 0), s.2, a.2)) := by
    rw [join_fed]
    have took : Ends (fun r => r.1 = true) (mid₁ N g bad i os s.1.2.2.pair (fun _ => none) (.inr (.join 0 S (single Γ))) (s.2, a.2)) := by
      have : Ends (fun r => r.1 ≠ none) (arg₁ N g bad i os (.inr (.take 0 S (single Γ))) a.2) := by
        simp only [arg₁, Game.argue, serve_map, serve_call, link₁, Functor.map_map]
        refine (Ends.sample (P := fun r => r.1 ≠ none) fun r hr => ?_).map fun _ m => m
        simp only [ideal₂, coins, if_pos open'] at hr
        obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        rw [(PMF.mem_support_pure_iff ..).1 hr]; nofun
      simp only [mid₁, adapt, ask₂, serve_seq, serve_call, _root_.map_bind]
      refine this.bind ?_
      rintro ⟨_ | w, l⟩ h
      · exact absurd rfl h
      simp only [serve_seq, serve_pure, _root_.map_bind, map_pure]
      exact .step _ fun _ => rfl
    refine (took.and (join_ends _)).bind fun r ⟨t, h⟩ => ?_
    obtain ⟨-, -, -, q, e⟩ := h t
    rw [if_pos t, tail, if_pos, enter_fed e]
    · simp only [LawfulMonad.bind_assoc, pure_bind]
      refine .step _ fun _ => ⟨rfl, ?_⟩
      simp only [entered, update_self]
      exact ⟨_, rfl, rfl, rfl⟩
    · intro n y hy t
      beta_reduce at hy
      split at hy
      · obtain rfl := Option.some.inj hy
        simp [entry, flat]
      · cases hy
  have plain : Ends (fun r => r.1 = true ∧ ∃ q, r.2.2.1 0 = some q ∧ q.step = 1 ∧ q.secret = u.secrets 0)
      (top₀ g bad i os u s.1.2.2.pair (fun _ => none) s.1.1 (.join 0 S (single Γ)) (((s.1.2.2, a.1), 0), s.2, a.2)) := by
    revert top
    generalize top₀ g bad i os u s.1.2.2.pair (fun _ => none) s.1.1 (.join 0 S (single Γ)) (((s.1.2.2, a.1), 0), s.2, a.2) = p
    induction p with
    | ret a => exact id
    | draw l k ih => exact fun h b hb => ih b (h b hb)
    | ask x k ih => exact fun h r => ih r (h r)
  rw [e₀ u]
  simp only [inner₀, control, if_pos c, op, serve_seq, serve_call, _root_.map_bind]
  refine plain.bind ?_
  rintro ⟨_, r⟩ ⟨rfl, q, e, h⟩
  exact ⟨q, e, (if_pos rfl).trans (congrArg (fun o : Option (Round Γ) => Said₂.line (o.elim 0 (·.own))) e), h⟩

theorem seeded_body {x} (e : ¬ Empty₃ x) (s z) (seed : B32) {id S B os'} (hx : x = .inr (.pool1 id S B, os')) :
    ((scheme N).step i run x seed s).serve (link₀ N g bad i) z = shaped <$> (call (R := Ans N) (.pool seed id i B.blocks B.K) >>= fun w =>
      body₀ g bad i os' { fixing := along w.1, seeds := along w.2.1, salts := along w.2.2.1, secrets := along w.2.2.2 } run
        (.inr (.pool1 id S B)) s.1.1 (s.2, (s.1.2, none), z)) := by
  subst hx
  have := real_body (N := N) g bad i run e s z
  injection this with _ _ h
  exact congrFun h seed

theorem ends_pool2 (seed : B32) (s : (State₂ Γ × Kept) × P.draws.Store) {q} (e : s.1.1.2 0 = some q) (one : q.step = 1) :
    Ends (fun r => r.1.1.1 = .secret q.secret) ((scheme N).step i run (.inr (.pool2 0 fun _ => q.own, os)) seed s) := by
  dsimp only
  rw [if_neg (by simp [Empty₃])]
  refine .step _ fun u => .map (Ends.serve (P := fun r : (Said₂ Γ × State₂ Γ) × P.draws.Store => r.1.1 = .secret q.secret)
    (I := fun _ => True) ?_ (fun _ _ _ => .all _ fun _ => trivial) trivial) fun _ h => h.1
  refine (Ends.serve (P := fun r : Said₂ Γ × State₂ Γ => r.1 = .secret q.secret) (I := fun _ => True) ?_ (fun _ _ _ => .all _ fun _ => trivial) trivial).mono fun _ h => h.1
  have d : NoDraw (outer i (.inr (.pool2 0 fun _ => q.own)) s.1.1) :=
    noDraw_only (only_pool (run := run) (x := .pool2 0 fun _ => q.own) nofun)
  refine (feed_noDraw _ _ d).symm ▸ Ends.via ?_ _
  rw [e]
  refine .step _ fun tr => .map (P := fun o => ∃ p, o = some (.secret q.secret, p)) ?_ ?_
  · rw [Round.next, if_pos ⟨one, rfl⟩]; exact .step _ fun _ => ⟨_, rfl⟩
  · rintro _ ⟨p, rfl⟩; rfl

variable (N i S) in
/-- Makes the coins for one block, and runs Pool1 and Pool2 at `i`. -/
def front : Prog (Move (scheme N)) Move.Reply (Option (Said₂ Γ)) := do
  let _ ← call (Q := Move (scheme N)) (.ideal none ⟨.make 0 S (single Γ) i 0, rfl⟩)
  let y ← call (Q := Move (scheme N)) (.step i 0 (.inr (.pool1 0 S (single Γ), fun _ => none)))
  let own : Line := match y with | some ((.line own, _), _) => own | _ => 0
  Option.map (·.1.1) <$> call (Q := Move (scheme N)) (.step i 0 (.inr (.pool2 0 fun _ => own, fun _ => none)))
variable (N i S) in
def teller : Adversary (scheme N) Prop := fun _ => do
  let z ← front N i S
  let w ← call (Q := Move (scheme N)) (.oracle (.inr (.pool 0 0 i 1 (single Γ).K)))
  pure (z = some (.secret (w.2.2.2 0)))

theorem tells (h : (z : Ora₅ Γ) → Ans N z) (small : (single Γ).size < 2 ^ 16) (card : #S = (Γ.row 0).T') (hi : i ∈ S) (listed : Γ.Δ.listed S 0)
    (flat : ∀ f, P.direction 0 f = 0) (c : Config (known N)) (log : c.log.events = []) (fresh : (c.state i).1.1.1.2.1.pools 0 = none)
    (none' : c.shared.coins 0 = none) (x) :
    let M : Model (known N) := .static fun c => c.T - 1
    let move (y : Move (known N)) : Prog (Move (known N)) Move.Reply y.Reply := call y
    Ends (·.1) ((((teller N i S x).via fun
      | .oracle y => move (.oracle y) | .step i run y => move (.step i run y) | .ideal c y => move (.ideal c y)
      | .corrupt _ => pure none).serve M.answer c).via (fixing N g) |>.via fun z => (pure (h z) : Open N _)) := by
  intro M move
  have link (bad) : (fun y z => ((known N).link bad i y z).via (fixing N g)) = link₀ N g bad i := by
    funext y z; rcases y with y | y
    · exact (via_map ..).trans (congrArg _ (via_call ..))
    · rfl
  have step (y) (c : Config (known N)) (ok : ¬ c.log.Corrupt i) : (M.answer (.step i 0 (.inr y)) c).via (fixing N g) = sample (pure 0 : PMF B32) >>= fun seed =>
      stepped c i 0 (.inr y) <$> ((scheme N).step i 0 (.inr y) seed (c.state i)).serve (link₀ N g c.log.Corrupt i) c.shared := by
    rw [Model.answer, if_pos ⟨ok, trivial, nofun⟩]
    simp only [Common.via_bind, via_sample, via_serve, link]
    rfl
  have clean : ¬ c.log.Corrupt i := by simp [Log.Corrupt, log]
  simp only [teller, front, move, Common.via_bind, Common.via_map, Common.via_call, serve_seq, serve_map, serve_call, LawfulMonad.bind_assoc,
    bind_map_left, Common.via_pure, serve_pure]
  refine Ends.bind (P := fun r => r.2.log = c.log ∧ r.2.state = c.state ∧ r.2.shared.coins 0 = some { set := S, order := single Γ, last := i, named := 0 })
    (.via (.via ?_ _) _) fun ⟨_, c₁⟩ ⟨l₁, s₁, z₁⟩ => ?_
  · rw [Model.answer, if_pos nofun]
    refine .map (.sample fun r hr => ?_) fun _ h => h
    rw [(PMF.mem_support_pure_iff ..).1 hr, if_pos ⟨rfl, none', card, small, hi, clean⟩]
    exact ⟨rfl, rfl, by simp only [update_self]⟩
  dsimp only at l₁ s₁ z₁ ⊢
  rw [step _ _ (l₁ ▸ clean)]
  refine Ends.bind (P := fun r => ¬ r.2.log.Corrupt i ∧ ∃ q o n, r.1 = some ((.line q.own, o), n) ∧ (r.2.state i).1.1.2 0 = some q ∧ q.step = 1 ∧
    q.secret = (h (.pool 0 0 i 1 (single Γ).K)).2.2.2 0) ?_ fun ⟨_, c₂⟩ ⟨ok, q, o, n, e, r, one, sec⟩ => ?_
  · simp only [Common.via_bind, via_sample]
    refine Ends.bind (P := (· = 0)) (.sample fun _ => (PMF.mem_support_pure_iff ..).1) ?_
    rintro _ rfl
    rw [seeded_body (by simp [Empty₃]) _ _ _ rfl]
    simp only [Common.via_map, Common.via_bind, Common.via_call, pure_bind]
    refine .map (.map ((ends_pool1 _ _ _ ⟨s₁ ▸ fresh, hi, listed⟩ flat z₁ ⟨rfl, rfl, hi, notMem_empty _⟩).via _) (E := fun r => ∃ q,
      r.1.2.1.1.2 0 = some q ∧ r.1.1.1.1 = .line q.own ∧ q.step = 1 ∧ q.secret = (h (.pool 0 0 i 1 (single Γ).K)).2.2.2 0) fun _ m => m) ?_
    rintro r ⟨q, a, b, d⟩
    refine ⟨by simpa [stepped, Log.Corrupt, Log.add, l₁] using clean, q, r.1.1.1.2, r.1.1.2, ?_, by rw [stepped_state, if_pos rfl]; exact a, d⟩
    rw [← b]; rfl
  dsimp only at ok e r ⊢
  subst e
  dsimp only
  refine Ends.bind (P := fun r => r.1.map (·.1.1) = some (.secret q.secret)) (.via ?_ _) fun y e => ?_
  · rw [step _ _ ok]
    refine .step _ fun seed => .map ((ends_pool2 (N := N) (i := i) (run := 0) (os := fun _ => none) seed (c₂.state i) r one).serve (I := fun _ => True)
      (fun _ _ _ => .all _ fun _ => trivial) trivial) fun _ m => ?_
    exact congrArg some m.1
  · exact e.trans (by rw [sec])

theorem one_guess (F : Fintype (Fin 2 → B32)) (z : Option (Said₂ Γ)) :
    mean (Common.unif (Fin 2 → B32)) (fun b => ind (z = some (.secret (b 0)))) ≤ .ofReal (2⁻¹ ^ 256) := by
  rw [inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    ← Seeding.guess_at (0 : Fin 2) (match z with | some (.secret v) => v | _ => 0)]
  refine mean_mono _ fun b _ => ind_mono ?_
  rintro rfl; rfl
theorem misses (g : Fix Γ) : fixed g (Prod.fst <$> (Model.static fun c => c.T - 1 : Model P.draws.scheme).play ∅ (unstreamed (teller N i S))) True ≤
    .ofReal (2⁻¹ ^ 256) := by
  rw [Model.play, _root_.map_bind]
  refine fixed_le_ends g (.all (P := fun _ => True) _ fun _ => trivial) fun ⟨pub, st, sh⟩ _ => ?_
  simp only [unstreamed_eq, teller, serve_seq, serve_map, _root_.map_bind, LawfulMonad.bind_assoc, bind_map_left, serve_call]
  have still : Ends (fun r => r.2 = fun _ => none) ((front N i S).serve answering fun _ => none) := by
    exact fun _ _ _ => rfl
  refine fixed_le_ends g (still.serve (I := fun _ => True) (fun _ _ _ => .all _ fun _ => trivial) trivial) ?_
  rintro ⟨⟨z, _⟩, c⟩ ⟨rfl, -⟩
  simp only [answering, Option.elim_none, serve_map, serve_sample, bind_map_left, serve_pure, map_pure, pure_bind]
  rw [KeyOnly.fixed_bind, fixed_sample, PMF.bind_apply]
  refine le_trans (b := mean (law N (.pool 0 0 i 1 (single Γ).K)) fun w => ind (z = some (.secret (w.2.2.2 0)))) (le_of_eq (tsum_congr fun w => ?_)) ?_
  · refine congrArg _ ((mean_ind_true _).symm.trans ?_)
    exact mean_pure ..
  simp only [law, mean_bind', mean_pure']
  refine mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => ?_
  exact one_guess _ z
theorem knownSeeds : KnownSeeds := by
  intro ρ row
  let Γ : Setting := ⟨ρ, Witness.still, Witness.dealer ρ fun _ _ => True, fun _ _ => .plain true 0 0, fun _ _ _ _ _ => pure (fun _ => ⟨(), 0, 0, 0⟩, 0)⟩
  let P : Routine Γ.Δ Γ.R := ⟨Unit, Unit, 0, 0, 0, 0, fun _ => pure 0, 0, 0, 0, 0⟩
  let N : Tapes P.draws := ⟨Unit, pure (), fun r A x _ q _ => do
    pure (← Common.unif B32, ← each _ fun n => (q n).elim (pure none) fun y => some <$> P.draws.committed r A x y.1 y.2)⟩
  obtain ⟨S, hS⟩ := powersetCard_nonempty (n := ρ.T') (s := (univ : Finset (Party ρ))).2
    (by rw [card_univ, Fintype.card_fin]; exact (rows_signers _ row).2.1)
  have card := (mem_powersetCard.1 hS).2
  obtain ⟨i, hi⟩ : S.Nonempty := card_pos.1 (card ▸ (by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T') _ row)
  refine ⟨Γ, P, N, teller N i S, rfl, fun _ _ _ _ _ => PMF.pure_bind .., fun _ => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  · exact ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩
  intro move
  refine ⟨le_antisymm (ENNReal.toReal_le_of_le_ofReal zero_le_one ((PMF.coe_le_one ..).trans_eq ENNReal.ofReal_one.symm)) ?_, ?_⟩
  · refine le_trans (by rw [Env.Pr, Env.law_random]; simp [lazy, Prog.pure_eq]) ((Argument.Host.random_le (oracles N) (pure True) _ le_rfl fun g _ => ?_).trans_eq (add_zero _))
    rw [add_zero, fixed_true g (p := pure True) (Q' := Ora₅ Γ) (R' := Ans N) trivial, fixed_true g (Q' := Ora₅ Γ) (R' := Ans N)]
    have e : (fun y => (pure (g y) : Open N _)) = fun y => (fixing N (fun y => g (.inl y)) y).via fun z => pure (g (.inr z)) :=
      funext fun y => by cases y <;> rfl
    rw [e, ← via_via]
    simp only [Model.play, onOracles, Common.via_bind, Common.via_map, via_sample, Common.via_pure, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind]
    exact .step _ fun _ => .step _ fun _ => .step _ fun _ =>
      .map (tells (fun z => g (.inr z)) ((one_mul _).trans_lt (Witness.rows_block _ row).2) card hi trivial (fun _ => rfl) _ (by simp) rfl rfl _) fun _ h => h
  · have zero {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (c : ℝ) : (Env.random ν).Pr (pure False) + c ≤ c := by
      rw [Env.Pr, Env.law_random]; simp [lazy, Prog.pure_eq]
    have env : (world₃ Γ).env = .random (OnEngine.glaze Γ).ν :=
      congrArg Env.random (funext fun | .inl _ | .inr (.inl (.inl _)) | .inr (.inl (.inr _)) | .inr (.inr _) => rfl)
    rw [env]
    refine (Argument.Host.random_le _ _ (pure False) (c := 2⁻¹ ^ 256) (by positivity) fun g _ => le_add_of_nonneg_of_le ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)).trans (zero _ _)
    exact misses g

end Glaze.Game.Streams
