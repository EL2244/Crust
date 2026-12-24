import Seed.Proof.KeysOpenPre
/-! # The simulated game, from the call begin on -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.KeysOpen
open Classical Finset Common Seed.Keys Seed.Phase Seed.Phase.Real Seed.KeysSim Seed.Go
open scoped ENNReal
variable {K G Col I Root R C Lb Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ} [Fintype Bs] [Fintype EK] [Fintype Ct]
  {w : Frame (kinds Zp Bs EK Ct f) K G Col I Root R k f C} {kem : Kem Sd Cn EK DK Ct K} [Fintype R] [Fintype Col]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I] [Fintype C] [Fintype Lb] [Nonempty Bs] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Hs] [Nonempty Hs]
  {x : Secrets Zp Bs Sd Cn EK f} {c : Code w.keys Hs} {e : Hashes w.keys Hs} {s : Sealed Lb C} {b : α → ℝ≥0∞}

theorem go_sim (z : (fixed w kem x).keys.Draws) (o : Fin 205 → Zp) (𝒜 : Adversary w Hs Sd Cn Lb α) (L h) :
    go (Frame.host false (z, s, o)) (fun r _ => b r.1) (𝒜.serve (downHost kem x c e) (none, L)) ⟨none, {}, h⟩ =
      pre s b (fun θ v 𝒜 h => go (Frame.host false (z, s, o)) (fun r _ => b r.1)
        (𝒜.serve (downHost kem x c e) (some θ.2.1, L))
        ⟨some (θ.1, θ.2.2, v), ((fixed w kem x).game (θ.1, 0, θ.2.2)).init, h⟩) 𝒜 h := by
  induction 𝒜 generalizing h with
  | ret a => rfl
  | draw q t ih => simp only [Prog.serve, go, pre, ih]
  | ask u t ih =>
    cases u with
    | begin θ v => rfl
    | play u => exact ih _ _
    | «seal» u => exact ih _ _

variable (kem x) in
/-- The table of Seed.Phase.Real.lower. -/
def lowT (θ : Left R) : (u : KCall w.keys) → Prog (fixed w kem x).keys.Call Core.Call.Reply (u.Reply Sd Cn)
  | .act (.corrupt j) => Real.ask (w := w.game θ) kem x (.corrupt j)
  | .act (.erase j) => Real.ask (w := w.game θ) kem x (.erase j)
  | .act (.round j y) => Real.ask (w := w.game θ) kem x (.round j y)
  | .act (.fix t) => Real.ask (w := w.game θ) kem x (.fix t)
  | .peek (.dealt r i s) => (·.getD 0) <$> Real.ask (w := w.game θ) kem x (.coins r i s)
  | .peek (.keySeed a) => pure (x.2.1 a) | .peek (.coins a) => pure (x.2.2 a)
  | .peek (.seed n i) => (·.map fun _ => x.1 n i) <$>
      Real.ask (w := w.game θ) kem x (.coins (n, fun _ => none) i (x.1 n i))
  | .peek .secret => Real.ask (w := w.game θ) kem x .secret
  | .hashStream r b i j c => (·.getD 0) <$> Real.ask (w := w.game θ) kem x (.hashStream r b i j c)
  | .hashWeigh r b i d => Real.ask (w := w.game θ) kem x (.hashWeigh r b i d)
variable (kem x) in
def low (θ : Left R) (p : KAdversary w.keys Sd Cn α) : Prog (fixed w kem x).keys.Call Core.Call.Reply α :=
  lower (w := w.game θ) kem x p
theorem lower_eq (θ : Left R) (p : KAdversary w.keys Sd Cn α) : low kem x θ p = p.via (lowT kem x θ) := by
  unfold low lower
  congr 1
  funext u
  rcases u with (_ | _ | _ | _) | (_ | _ | _ | _ | _) | _ | _ <;> rfl
theorem lowT_plain (θ : Left R) (u : KCall w.keys) : NoDraw (lowT kem x θ u) := by
  rcases u with (_ | _ | _ | _) | (_ | _ | _ | _ | _) | _ | _ <;> first | trivial | exact fun _ => trivial
theorem lowerAt_plain (T : Tails R) (u : KCall w.keys) : NoDraw (lowerAt Lb kem x T u) := by
  rcases u with (_ | _ | _ | _) | (_ | _ | _ | _ | _) | _ | _ <;> first | trivial | exact fun _ => trivial
theorem handle_shape (u : DCall w.keys Hs) (L) : (∃ r, handle (Sd := Sd) (Cn := Cn) c e u L = .ret r) ∨
    ∃ (v : KCall w.keys) (t : v.Reply Sd Cn → _), handle (Sd := Sd) (Cn := Cn) c e u L = .ask v (fun a => .ret (t a)) ∧
      (v = .peek .secret → u = .peek .secret) ∧ ∀ j y, v = .act (.round j y) → ∃ y', u = .act (.round j y') := by
  rcases u with (_ | _ | ⟨j, y⟩ | _) | a | _ | δ | ⟨δ, b, i, d⟩
  case hash => exact .inl ⟨_, rfl⟩
  case hashStream =>
    simp only [handle]
    split
    · exact .inr ⟨_, _, rfl, nofun, nofun⟩
    · exact .inl ⟨_, rfl⟩
  case hashWeigh =>
    simp only [handle]
    split
    · exact .inr ⟨_, _, rfl, nofun, nofun⟩
    · exact .inl ⟨_, rfl⟩
  case act.round => exact .inr ⟨_, _, rfl, nofun, fun _ _ h => by cases h; exact ⟨_, rfl⟩⟩
  case peek => exact .inr ⟨_, _, rfl, fun h => by cases h; rfl, nofun⟩
  all_goals exact .inr ⟨_, _, rfl, nofun, nofun⟩
theorem handle_plain (u : DCall w.keys Hs) (L) : NoDraw (handle (Sd := Sd) (Cn := Cn) c e u L) := by
  rcases handle_shape (c := c) (e := e) (Sd := Sd) (Cn := Cn) u L with ⟨r, h⟩ | ⟨v, t, h, -⟩ <;> rw [h]
  · trivial
  · exact fun _ => trivial

variable (θ : Left R) (z : (fixed w kem x).keys.Draws)
abbrev gameHost (u : (fixed w kem x).keys.Call) (τ : (fixed w kem x).keys.State) :
    u.Reply × (fixed w kem x).keys.State :=
  (Game.reply (w := (fixed w kem x).game θ) z τ false u, Game.step (w := (fixed w kem x).game θ) z τ false u)
/-- The simulator's answers to calls on objects. -/
def kOn (u : KCall w.keys) (τ : (fixed w kem x).keys.State) : u.Reply Sd Cn × (fixed w kem x).keys.State :=
  run (gameHost θ z) (lowT kem x θ u) τ
variable {θ z} {τ : (fixed w kem x).keys.State}
theorem kOn_other (he : Game.Early τ) {u : KCall w.keys} (hu : ∀ j y, u ≠ .act (.round j y)) :
    τ.secret = (kOn θ z u τ).2.secret ∧ Game.Early (kOn θ z u τ).2 := by
  have one : ∀ a : (fixed w kem x).keys.Call, (∀ j y, a ≠ .round j y) →
      τ.secret = (gameHost θ z a τ).2.secret ∧ Game.Early (gameHost θ z a τ).2 := fun a ha =>
    ⟨(Game.secret_other (w := (fixed w kem x).game θ) false ha).symm,
      (Game.gone_step (w := (fixed w kem x).game θ) false he a).1⟩
  rcases u with (j | j | _ | j) | (_ | _ | _ | _ | _) | _ | _
  · exact one (.corrupt j) nofun
  · exact one (.erase j) nofun
  · exact absurd rfl (hu _ _)
  · exact one (.fix j) nofun
  all_goals exact ⟨rfl, he⟩
theorem run_lowerAt (o v h) {u : KCall w.keys} (h1 : u ≠ .peek .secret)
    (h2 : ∀ j y, u = .act (.round j y) → τ.secret ≠ some none) :
    run (Frame.host false (z, s, o)) (lowerAt Lb kem x θ.2.1 u) ⟨some (θ.1, θ.2.2, v), τ, h⟩ =
      ((kOn θ z u τ).1, ⟨some (θ.1, θ.2.2, v), (kOn θ z u τ).2, h⟩) := by
  have one : ∀ a : (fixed w kem x).keys.Call, Frame.Taken (Lb := Lb) ⟨some (θ.1, θ.2.2, v), τ, h⟩ a →
      Frame.host false (z, s, o) (.keys θ.2.1 a) ⟨some (θ.1, θ.2.2, v), τ, h⟩ =
        (some (gameHost θ z a τ).1, ⟨some (θ.1, θ.2.2, v), (gameHost θ z a τ).2, h⟩) := fun a ha => if_pos ha
  rcases u with (j | j | ⟨j, y⟩ | j) | (_ | _ | _ | _ | _) | _ | _
  case act.round =>
    simp only [lowerAt, ask]
    change run _ (.ask _ _) _ = _
    rw [run, one (.round j y) (h2 _ _ rfl)]
    rfl
  case peek.secret => exact absurd rfl h1
  case peek.keySeed => rfl
  case peek.coins => rfl
  all_goals
    simp only [lowerAt, ask]
    change run _ (.ask _ _) _ = _
    rw [run, one _ (by trivial)]
    rfl
theorem step_dgB (h : In w.keys Hs → Hs) (a : Body Zp w.keys.τ) : (dgB h c a).step = a.step := by cases a <;> rfl

theorem sim_rest (o v) (𝒜 : Adversary w Hs Sd Cn Lb α) (L h) :
    go (Frame.host false (z, s, o)) (fun r _ => b r.1) (𝒜.serve (downHost kem x c e) (some θ.2.1, L))
        ⟨some (θ.1, θ.2.2, v), ((fixed w kem x).game (θ.1, 0, θ.2.2)).init, h⟩ =
      go (gameHost θ z) (fun a _ => b a) (low kem x θ (Prod.fst <$> (rest s v 𝒜 h).serve (handle c e) L))
        ((fixed w kem x).game θ).init := by
  rw [lower_eq]
  refine Eq.trans ?_ (go_via (lowT_plain θ) _ _ _).symm
  rw [go_map, go_served handle_plain, rest, go_map]
  refine go_two _ _ _ _ (fun u σ t a => u = (some θ.2.1, a.1) ∧ σ = ⟨some (θ.1, θ.2.2, v), a.2, t.1⟩ ∧
    t.2 = a.2.secret ∧ Game.Early a.2) ?_ b 𝒜 ⟨rfl, rfl, rfl, fun _ => ⟨rfl, fun _ => ⟨Bool.false_ne_true, nofun⟩⟩⟩
  rintro u _ _ ⟨h, _⟩ ⟨L, τ⟩ ⟨rfl, rfl, rfl, he⟩
  have left : ∀ u : DCall w.keys Hs, u ≠ .peek .secret → (∀ j y, u = .act (.round j y) → τ.secret ≠ some none) →
      ∀ g, go (Frame.host false (z, s, o)) g (downHost kem x c e (.play u) (some θ.2.1, L))
        ⟨some (θ.1, θ.2.2, v), τ, h⟩ = g (some (run (kOn θ z) (handle c e u L) τ).1.1, some θ.2.1,
          (run (kOn θ z) (handle c e u L) τ).1.2) ⟨some (θ.1, θ.2.2, v), (run (kOn θ z) (handle c e u L) τ).2, h⟩ :=
    fun u h1 h2 g => by
      rw [downHost.eq_2, go_map]
      unfold downAt
      rw [if_neg (by
        rcases u with _ | (_ | _ | _ | _ | _) | _ | _ | _ <;> first | exact absurd rfl h1 | exact Bool.false_ne_true),
        go_map, go_via (lowerAt_plain _), go_run _ (handle_plain _ _)]
      rcases handle_shape (c := c) (e := e) (Sd := Sd) (Cn := Cn) u L with ⟨r, a⟩ | ⟨a, t, a1, a2, a3⟩
      · rw [a]; rfl
      · simp only [a1, run]
        rw [run_lowerAt o v h (fun b => h1 (a2 b)) fun j y b => (a3 j y b).elim fun y' b' => h2 j y' b']
  have other : ∀ u : DCall w.keys Hs, (∀ j y, u ≠ .act (.round j y)) →
      τ.secret = (run (kOn θ z) (handle c e u L) τ).2.secret ∧ Game.Early (run (kOn θ z) (handle c e u L) τ).2 :=
    fun u h2 => by
      rcases handle_shape (c := c) (e := e) (Sd := Sd) (Cn := Cn) u L with ⟨r, a⟩ | ⟨a, t, a1, a2, a3⟩
      · rw [a]; exact ⟨rfl, he⟩
      · rw [a1]; exact kOn_other he fun j y b => (a3 j y b).elim fun y' b' => h2 j y' b'
  rcases u with _ | ((j | j | ⟨j, y⟩ | r) | (_ | _ | _ | _ | _) | _ | _ | _) | u
  case begin => exact ⟨(), _, _, _, _, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, he⟩
  case «seal» => exact ⟨_, _, _, _, _, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, he⟩
  case play.peek.secret => exact ⟨none, _, _, _, _, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, he⟩
  case play.act.round =>
    by_cases hs : τ.secret = some none
    · refine ⟨some none, (some θ.2.1, L), ⟨some (θ.1, θ.2.2, v), τ, h⟩, (h, τ.secret), (L, τ), fun g => ?_,
        fun g => ?_, rfl, rfl, rfl, he⟩
      · have : Frame.host false (z, s, o) (.keys θ.2.1 (.round j (upX (w := w.keys) e.1 c L j y)))
            ⟨some (θ.1, θ.2.2, v), τ, h⟩ =
            (none, ⟨some (θ.1, θ.2.2, v), τ, h⟩) := if_neg (not_not.2 hs)
        have r : run (Frame.host false (z, s, o)) (lowerAt Lb kem x θ.2.1 (.act (.round j (upX e.1 c L j y))))
            ⟨some (θ.1, θ.2.2, v), τ, h⟩ = (none, ⟨some (θ.1, θ.2.2, v), τ, h⟩) := by
          simp only [lowerAt, ask]
          change run _ (.ask _ _) _ = _
          rw [run, this]
          rfl
        rw [downHost.eq_2, go_map]
        unfold downAt
        rw [if_neg Bool.false_ne_true, go_map, go_via (lowerAt_plain _), go_run _ (handle_plain _ _)]
        rw [show handle (Sd := Sd) (Cn := Cn) c e (.act (.round j y)) L = .ask (.act (.round j (upX e.1 c L j y)))
          fun a => .ret (a.map (·.map fun u => (dgCtx e.1 c u.1, dgB e.1 c u.2.1, u.2.2)),
            L ∪ (a.join.map (shown e.1 c y)).getD ∅) from rfl]
        simp only [run, r]
        change g (some none, some θ.2.1, L ∪ ∅) _ = _
        rw [union_empty]
      · simp only [restAt, if_pos hs]; rfl
    · have gs := Game.gone_step (w := (fixed w kem x).game θ) (z := z) false he
        (.round j (upX (w := w.keys) e.1 c L j y))
      refine ⟨_, _, _, (h, (run (kOn θ z) (handle c e (.act (.round j y)) L) τ).2.secret), (_, _),
        left _ nofun fun _ _ _ => hs, fun g => ?_, rfl, rfl, rfl, gs.1⟩
      simp only [restAt, if_neg hs]
      have dg : (∃ a ∈ (run (kOn θ z) (handle c e (.act (.round j y)) L) τ).1.1.join, a.2.1.step = .digits) ↔
          Game.showsDigits (.round j (upX (w := w.keys) e.1 c L j y))
            (gameHost θ z (.round j (upX (w := w.keys) e.1 c L j y)) τ).1 := by
        change (∃ a ∈ ((gameHost θ z (.round j (upX (w := w.keys) e.1 c L j y)) τ).1.map _).join, _) ↔ ∃ a, _ = _ ∧ _
        rcases (gameHost θ z (.round j (upX (w := w.keys) e.1 c L j y)) τ).1 with _ | _ | a <;> simp [step_dgB]
      change go _ g (ite (τ.secret = none ∧ ∃ a ∈ (run (kOn θ z) (handle c e (.act (.round j y)) L) τ).1.1.join,
        a.2.1.step = .digits) _ _) _ = _
      split_ifs with a
      · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (gs.2.2 (.inr (dg.1 a.2)))
        refine congrArg (fun u => g (_, h, u) _) (?_ : some (Game.step (w := (fixed w kem x).game θ) z τ false
          (.round j (upX (w := w.keys) e.1 c L j y))).secret.join = (Game.step (w := (fixed w kem x).game θ) z τ false
          (.round j (upX (w := w.keys) e.1 c L j y))).secret)
        rw [ht]
        rfl
      · refine congrArg (fun u => g (_, h, u) _) (?_ : τ.secret = (Game.step (w := (fixed w kem x).game θ) z τ false
          (.round j (upX (w := w.keys) e.1 c L j y))).secret)
        by_cases a' : τ.secret = none
        · exact a'.trans (by_contra fun b => (gs.2.1 b).elim (· a') fun b => a ⟨a', dg.2 b⟩ : _ = none).symm
        · exact (Game.frozen_step (w := (fixed w kem x).game θ) false a' _).1.symm
  all_goals exact ⟨_, _, _, (h, τ.secret), (_, _), left _ nofun nofun, fun _ => rfl, rfl, rfl, other _ nofun⟩
end Seed.KeysOpen
