import Gyre.Keyed.Quantum.Proof.HideOk
import Common.OracleGames.Proof.RelayTop
import Common.OracleGames.Proof.Law
import Common.Tools.Prog
/-! # Games 0 and 1 are near, from the rule of Hide

The relay passes each call on, so the player of Hide that it makes is the adversary itself. Its chance in each world is a chance
of a win averaged over the uniform link keys: in world false the host is game 1, and in world true it reads as game 0 until a
clash, after which no run wins. The root form of the bound then passes to the averages over the seeds and the draws. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

/-! ## Programs and their leaves -/
section Leaves
variable {Q Z σ : Type} {R : Q → Type} {V : Z → Type} {β : Type}
theorem leaves_bind_of {P : β → Prop} {c : Prog Z V α} {f : α → Prog Z V β} (h : Leaves (fun a => Leaves P (f a)) c) :
    Leaves P (c >>= f) := by
  induction c with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
theorem leaves_true {P : α → Prop} (c : Prog Z V α) (h : ∀ a, P a) : Leaves P c := by
  induction c with
  | ret a => exact h a
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact fun v => ih v
theorem leaves_mono {P P' : α → Prop} {c : Prog Z V α} (hP : ∀ a, P a → P' a) (h : Leaves P c) : Leaves P' c := by
  induction c with
  | ret a => exact hP a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
theorem lazy_support_leaves (ν : (z : Z) → PMF (V z)) {P : α → Prop} {c : Prog Z V α} (h : Leaves P c) (T : Tab V) :
    ∀ a ∈ (lazy ν c T).support, P a := by
  induction c generalizing T with
  | ret a => intro b hb; rw [lazy, PMF.mem_support_pure_iff] at hb; exact hb ▸ h
  | draw q k ih => intro b hb; obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih c (h c) T b hc
  | ask x k ih =>
    intro b hb
    unfold lazy at hb
    split at hb
    · exact ih _ (h _) T b hb
    · obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih c (h c) _ b hc
/-- Serving from a bad state ends in a bad state, when the host keeps a bad state bad. -/
theorem serve_leaves_bad {h : (x : Q) → σ → Prog Z V (R x × σ)} {Bad : σ → Prop}
    (stays : ∀ x s, Bad s → Leaves (fun r => Bad r.2) (h x s)) (A : Prog Q R α) :
    ∀ s, Bad s → Leaves (fun r => Bad r.2) (A.serve h s) := by
  induction A with
  | ret a => exact fun s hs => hs
  | draw q k ih => exact fun s hs b => ih b s hs
  | ask x k ih =>
    intro s hs
    exact leaves_bind_of (leaves_mono (fun r hr => ih r.1 r.2 hr) (stays x s hs))
/-- **Identical until bad**, as an equality: two hosts that agree until a bad state, which stays bad under both, give the same
mean to a test that is zero on bad ends. -/
theorem mean_serve_eq_until (ν : (z : Z) → PMF (V z)) {h h' : (x : Q) → σ → Prog Z V (R x × σ)} {Bad : σ → Prop}
    (agree : ∀ x s, ¬ Bad s → h x s = h' x s) (stays : ∀ x s, Bad s → Leaves (fun r => Bad r.2) (h x s))
    (stays' : ∀ x s, Bad s → Leaves (fun r => Bad r.2) (h' x s)) (A : Prog Q R α) (F : α × σ → ℝ≥0∞)
    (hF : ∀ r, Bad r.2 → F r = 0) : ∀ s T, mean (lazy ν (A.serve h s) T) F = mean (lazy ν (A.serve h' s) T) F := by
  have zero (h₀ : (x : Q) → σ → Prog Z V (R x × σ)) (st : ∀ x s, Bad s → Leaves (fun r => Bad r.2) (h₀ x s))
      (A : Prog Q R α) (s : σ) (hs : Bad s) (T : Tab V) : mean (lazy ν (A.serve h₀ s) T) F = 0 := by
    rw [← mean_const (lazy ν (A.serve h₀ s) T) 0]
    exact mean_congr _ fun r hr => hF r (lazy_support_leaves ν (serve_leaves_bad st A s hs) T r hr)
  induction A with
  | ret a => intro s T; rfl
  | draw q k ih => intro s T; simp only [Prog.serve, lazy, mean_bind]; exact congrArg _ (funext fun b => ih b s T)
  | ask x k ih =>
    intro s T
    by_cases hs : Bad s
    · rw [zero h stays _ s hs, zero h' stays' _ s hs]
    simp only [Prog.serve]
    rw [agree x s hs, ← Prog.bind_eq, ← Prog.bind_eq, lazy_bind, lazy_bind, mean_bind, mean_bind]
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
end Leaves

/-! ## The relay -/
/-- The call of the game of Hide that the relay makes for a call of the adversary. -/
def pass : (x : In p π ⊕ Move p π) → Prog (Hide.Call (Move p π) (In p π)) (Hide.Call.Reply (fun _ : Move p π => Sent p π) In.Out)
    (Two In.Out (fun _ : Move p π => Sent p π) x)
  | .inl y => call (R := Hide.Call.Reply (fun _ : Move p π => Sent p π) In.Out) (.ask y)
  | .inr mv => call (R := Hide.Call.Reply (fun _ : Move p π => Sent p π) In.Out) (.send mv)
/-- The player of Hide that the relay makes is the adversary with each call passed on. -/
theorem relay_run (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ : Move p π => Sent p π) α) :
    (relay (p := p) (π := π)).run A = A.via pass := by
  induction A with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    cases x with
    | inl y => exact congrArg (Prog.ask (Hide.Call.ask y)) (funext ih)
    | inr mv => exact congrArg (Prog.ask (Hide.Call.send mv)) (funext ih)

variable (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The game host that world b of Hide runs, on the uniform link keys u. -/
def hostG (b : Bool) (u : Party p → Party p → Key) :
    (x : In p π ⊕ Move p π) → Mem p π × Log p π → Tabs p π (Two In.Out (fun _ : Move p π => Sent p π) x × Mem p π × Log p π)
  | .inl y, s => (·, s) <$> hread z b (u, s) y
  | .inr mv, s => host 1 (withU z u) ω enc mat Γ H E (.inr mv) s

/-- The relay answers each read by one read and makes no read for a move. -/
theorem relay_own (c : Hide.Call (Move p π) (In p π) → Bool) (hc : ∀ mv, c (.send mv) = false)
    (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ : Move p π => Sent p π) α) : ∀ s n,
    Law.Own Sum.isLeft (Sum.elim c fun _ => false) (relay (p := p) (π := π)).answer A s n := by
  induction A with
  | ret a => intro s n; trivial
  | draw q k ih => intro s n b _; exact ih b s n
  | ask x k ih =>
    intro s n
    cases x with
    | inl y => exact fun r => ih r s n
    | inr mv =>
      cases s
      have e : Sum.elim c (fun _ : (relay (p := p) (π := π)).Z => false) (Sum.inl (Hide.Call.send mv)) = false := hc mv
      exact ⟨(congrArg Bool.toNat e).le.trans (Nat.zero_le _), fun r => ih r () _⟩
theorem relay_fits (a c : Hide.Call (Move p π) (In p π) → Bool) (ha : ∀ y, a (.ask y) = true) (hc : ∀ mv, c (.send mv) = false)
    (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ : Move p π => Sent p π) α) :
    (relay (p := p) (π := π)).Fits Sum.isLeft a c A 1 0 := by
  refine fits_of_own _ (fun x s hx => ?_) (relay_own c hc A _ _)
  cases x with
  | inr mv => cases hx
  | inl y =>
    cases s
    exact ⟨call (R := Two (Hide.Call.Reply (fun _ : Move p π => Sent p π) In.Out) fun _ : Empty => Unit) (.inl (.ask y)),
      ⟨ha y, Nat.one_pos, fun _ => trivial⟩, rfl⟩

theorem map_apply_true {β : Type} (q : PMF β) (f : β → Bool) : (q.map f) true = mean q fun r => Common.ind (f r = true) := by
  rw [PMF.map_apply]; unfold mean Common.ind
  refine tsum_congr fun r => ?_
  by_cases h : f r = true <;> simp [h, eq_comm]

/-- The first state of the host. -/
def hstart : Tabs p π (HState p π) := do let u ← sample (unif (Party p → Party p → Key)); pure (u, .empty, [])
/-- The host of Hide with its parts in view. -/
abbrev hostH : Hide.Host (fun _ : Move p π => Sent p π) (In.Out (p := p) (π := π)) (Two (Late.In.Out (κ := kinds p π)) (Side.Out (p := p) (π := π))) :=
  ⟨HState p π, law₂, hstart, hsend z ω enc mat Γ H E, hread z, hhit z⟩
theorem hideHost_eq : hideHost z ω enc mat Γ H E = hostH z ω enc mat Γ H E := rfl
theorem lazy_start (K : HState p π → Tabs p π Bool) (T : Tab (Two (Late.In.Out (κ := kinds p π)) Side.Out)) :
    lazy (hostH z ω enc mat Γ H E).ν ((hostH z ω enc mat Γ H E).start >>= K) T =
      (unif (Party p → Party p → Key)).bind fun u => lazy law₂ (K (u, .empty, [])) T := rfl
/-- The chance of the relayed adversary in world b of Hide, as a chance of a win of the game host of that world. -/
theorem chance_eq (b : Bool) (NG N : ℕ) (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ : Move p π => Sent p π) (Digest × Bytes × Sig)) :
    Hide.chance (hostH z ω enc mat Γ H E) b ((relay (p := p) (π := π)).run A) (fun r s => pure (decide (Wins H E NG N r s.2))) =
      (mean (unif (Party p → Party p → Key)) fun u => mean (lazy law₂ (A.serve (hostG z ω enc mat Γ H E b u) (.empty, []))
        fun _ => none) fun r => Common.ind (Wins H E NG N r.1 r.2)).toReal := by
  have key (u : Party p → Party p → Key) : (A.via pass).serve ((hostH z ω enc mat Γ H E).answer b)
      ((u, .empty, []) : HState p π) =
      (fun r => (r.1, ((u, r.2) : HState p π))) <$> A.serve (hostG z ω enc mat Γ H E b u) (.empty, []) := by
    rw [serve_via]
    refine (serve_abs (fun s => ((u, s) : HState p π)) (fun x s => ?_) A (.empty, [])).symm
    rcases x with y | mv
    · simp [hostG, pass, Hide.Host.answer, call, Prog.serve, ← Prog.bind_eq]; rfl
    · simp [hostG, pass, Hide.Host.answer, hsend, call, Prog.serve, ← Prog.bind_eq]; rfl
  unfold Hide.chance
  congr 1
  rw [relay_run, lazy_start, PMF.bind_apply]
  refine tsum_congr fun u => congrArg _ ?_
  rw [← map_eq_bind, lazy_map, map_apply_true, key, lazy_map, mean_map]
  simp only [decide_eq_true_eq]

/-! ## World false is game 1, and world true is game 0 until a clash -/
theorem look_congr (z' : Seeds p.N π) (ν : ℕ → Digest) (m : Mem p π) (y : In p π) {a a' i i' : Prop} (ha : a = a') (hi : i = i') :
    look z' ν a i m y = look z' ν a' i' m y := by subst ha hi; rfl
theorem hostG_false (u : Party p → Party p → Key) : hostG z ω enc mat Γ H E false u = host 1 (withU z u) ω enc mat Γ H E := by
  funext x s
  have e0 : (false = true ∧ ¬ Clash s.2) = ((1 : Stage) = 0) := propext ⟨fun h => absurd h.1 (by decide), fun h => absurd h (by decide)⟩
  have e3 : False = ((1 : Stage) = 3) := propext ⟨False.elim, fun h => absurd h (by decide)⟩
  rcases x with y | mv
  · cases y
    case nonce => rfl
    all_goals simp [hostG, hread, host]
  · rfl
theorem moveAt_01 : moveAt (0 : Stage) z ω enc mat Γ H E = moveAt 1 z ω enc mat Γ H E := by
  have h3 : ((0 : Stage) = 3) = ((1 : Stage) = 3) := propext ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  have h2 : ((0 : Stage).val < 2) = ((1 : Stage).val < 2) := propext ⟨fun _ => by decide, fun _ => by decide⟩
  funext mv m l
  unfold moveAt dealAt
  simp only [h3, h2]
theorem hostG_true (u : Party p → Party p → Key) (x : In p π ⊕ Move p π) (s : Mem p π × Log p π) (hs : ¬ Clash s.2) :
    hostG z ω enc mat Γ H E true u x s = host 0 (withU z u) ω enc mat Γ H E x s := by
  have e0 : (true = true ∧ ¬ Clash s.2) = ((0 : Stage) = 0) := propext ⟨fun _ => rfl, fun _ => ⟨rfl, hs⟩⟩
  have e3 : False = ((0 : Stage) = 3) := propext ⟨False.elim, fun h => absurd h (by decide)⟩
  rcases x with y | mv
  · cases y
    case nonce => rfl
    all_goals simp [hostG, hread, host, hs]
  · show host 1 (withU z u) ω enc mat Γ H E (.inr mv) s = host 0 (withU z u) ω enc mat Γ H E (.inr mv) s
    unfold host; rw [moveAt_01]
theorem leaves_state {β : Type} {P : Mem p π × Log p π → Prop} {s : Mem p π × Log p π} (hs : P s) (c : Tabs p π β) :
    Leaves (fun r => P r.2) ((·, s) <$> c) :=
  leaves_bind_of (leaves_true c fun _ => hs)
theorem host_stays (g : Stage) (z' : Seeds p.N π) (x : In p π ⊕ Move p π) (s : Mem p π × Log p π) (hs : Clash s.2) :
    Leaves (fun r => Clash r.2.2) (host g z' ω enc mat Γ H E x s) := by
  rcases x with y | mv
  · cases y
    case nonce => exact hs
    all_goals exact leaves_state (P := fun s => Clash s.2) hs _
  · show Leaves (fun r => Clash r.2.2) (if Clash s.2 then pure (({} : Sent p π), s) else _)
    rw [if_pos hs]; exact hs
theorem hostG_stays (b : Bool) (u : Party p → Party p → Key) (x : In p π ⊕ Move p π) (s : Mem p π × Log p π) (hs : Clash s.2) :
    Leaves (fun r => Clash r.2.2) (hostG z ω enc mat Γ H E b u x s) := by
  rcases x with y | mv
  · exact leaves_state (P := fun s => Clash s.2) hs _
  · exact host_stays ω enc mat Γ H E 1 _ (.inr mv) s hs

variable (NG N : ℕ) (𝒜 : Adversary p π)
theorem chance_false : Hide.chance (hostH z ω enc mat Γ H E) false ((relay (p := p) (π := π)).run (𝒜 z.public))
    (fun r s => pure (decide (Wins H E NG N r s.2))) =
      (mean (unif (Party p → Party p → Key)) fun u => winsAt 1 (withU z u) ω enc mat Γ H E NG N 𝒜).toReal := by
  rw [chance_eq]
  congr 1; refine congrArg _ (funext fun u => ?_)
  rw [hostG_false]; rfl
theorem chance_true : Hide.chance (hostH z ω enc mat Γ H E) true ((relay (p := p) (π := π)).run (𝒜 z.public))
    (fun r s => pure (decide (Wins H E NG N r s.2))) =
      (mean (unif (Party p → Party p → Key)) fun u => winsAt 0 (withU z u) ω enc mat Γ H E NG N 𝒜).toReal := by
  rw [chance_eq]
  congr 1; refine congrArg _ (funext fun u => ?_)
  exact mean_serve_eq_until law₂ (Bad := fun s : Mem p π × Log p π => Clash s.2) (fun x s hs => hostG_true z ω enc mat Γ H E u x s hs)
    (hostG_stays z ω enc mat Γ H E true u) (host_stays ω enc mat Γ H E 0 _) _ _
    (fun r hr => by simp only [Common.ind, Wins, hr, not_true_eq_false, false_and, if_false]) _ _

/-! ## Averages -/
theorem seeds_again' {n : ℕ} (F : Seeds n π → ℝ≥0∞) : mean (Env.closed.law (seeds π)) F =
    mean (Env.closed.law (seeds π)) fun z => mean (unif (Fin n → Fin n → Key)) fun u => F { z with uniform := u } := by
  simp only [Env.mean_law, seeds, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, mean_const]
/-- The root form of a bound passes to means. -/
theorem near_avg {β : Type} (q : PMF β) (X Y : β → ℝ≥0∞) (hX : ∀ u, X u ≤ 1) (hY : ∀ u, Y u ≤ 1) {x e : ℝ} (hx : 0 ≤ x)
    (he : 0 ≤ e) (h : ∀ u, Near (X u).toReal (Y u).toReal x e) : Near (mean q X).toReal (mean q Y).toReal x e := by
  have fY := mean_ne_top q hY
  have key (t : ℝ) (ht : 0 < t) :
      (mean q X).toReal ≤ (mean q Y).toReal + e + x ^ 2 + x * (t + ((mean q Y).toReal + e) / t) := by
    have h1 : 0 ≤ e + x ^ 2 + x * (t + e / t) := by positivity
    have h2 : 0 ≤ 1 + x / t := by positivity
    have step : mean q X ≤ .ofReal (e + x ^ 2 + x * (t + e / t)) + .ofReal (1 + x / t) * mean q Y := by
      rw [← mean_mul, ← mean_const q (.ofReal (e + x ^ 2 + x * (t + e / t))), ← mean_add]
      refine mean_mono _ fun u _ => ?_
      have fx := ne_top_of_le_ne_top ENNReal.one_ne_top (hX u)
      have fy := ne_top_of_le_ne_top ENNReal.one_ne_top (hY u)
      rw [← ENNReal.ofReal_toReal fx, ← ENNReal.ofReal_toReal fy, ← ENNReal.ofReal_mul h2,
        ← ENNReal.ofReal_add h1 (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have y0 : 0 ≤ (Y u).toReal + e := by positivity
      have sq : (X u).toReal ≤ (√((Y u).toReal + e) + x) ^ 2 := by
        calc (X u).toReal = (√(X u).toReal) ^ 2 := (Real.sq_sqrt ENNReal.toReal_nonneg).symm
          _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h u) 2
      have s2 := Real.sq_sqrt y0
      have am : 2 * √((Y u).toReal + e) ≤ t + ((Y u).toReal + e) / t := by
        rw [← sub_nonneg, show t + ((Y u).toReal + e) / t - 2 * √((Y u).toReal + e) =
          (t - √((Y u).toReal + e)) ^ 2 / t by field_simp; nlinarith]
        positivity
      have e1 : x * (t + ((Y u).toReal + e) / t) = x * (t + e / t) + x / t * (Y u).toReal := by ring
      nlinarith [mul_le_mul_of_nonneg_left am hx]
    have := ENNReal.toReal_mono (by finiteness) step
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal h1,
      ENNReal.toReal_ofReal h2] at this
    have e1 : x * (t + ((mean q Y).toReal + e) / t) = x * (t + e / t) + x / t * (mean q Y).toReal := by ring
    nlinarith
  have m0 : 0 ≤ (mean q Y).toReal + e := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rcases m0.eq_or_lt with z | z
  · rw [← z, Real.sqrt_zero, zero_add]
    refine le_of_forall_pos_le_add fun δ hδ => (key (δ / (x + 1)) (by positivity)).trans ?_
    rw [← z, zero_div, add_zero, zero_add, mul_div_assoc', add_le_add_iff_left, div_le_iff₀ (by positivity)]
    nlinarith
  · refine (key _ (Real.sqrt_pos.2 z)).trans (le_of_eq ?_)
    rw [Real.div_sqrt, add_sq, Real.sq_sqrt m0]
    ring

/-- **Games 0 and 1 are near**, given that the set of the host of Hide is hidden. -/
theorem conceals_of (hh : HidesKeys) : Conceals := by
  unfold Conceals Each
  intro p π enc mat Γ _ H E 𝒜 NG N a _ _ _ inj _ x e hx he res
  have one (g : Stage) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (u : Party p → Party p → Key) :
      winsAt g (withU z u) ω enc mat Γ H E NG N 𝒜 ≤ 1 := mean_le_one _ fun _ => ind_le_one _
  have W (g : Stage) : wins g enc mat Γ H E NG N 𝒜 = (mean (Env.closed.law (seeds (n := p.N) π)) fun z =>
      mean (unif (Late.Draws (kinds p π))) fun ω => Common.ind (Function.Injective ω.2) *
        mean (unif (Party p → Party p → Key)) fun u => winsAt g (withU z u) ω enc mat Γ H E NG N 𝒜).toReal := by
    unfold wins
    rw [seeds_again' (fun z => mean (unif (Late.Draws (kinds p π))) fun ω =>
      Common.ind (Function.Injective ω.2) * winsAt g z ω enc mat Γ H E NG N 𝒜)]
    congr 1
    refine congrArg _ (funext fun z => ?_)
    rw [mean_comm]
    refine congrArg _ (funext fun ω => ?_)
    rw [mean_mul]; rfl
  rw [W 0, W 1]
  have b1 (g : Stage) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) : Common.ind (Function.Injective ω.2) *
      mean (unif (Party p → Party p → Key)) (fun u => winsAt g (withU z u) ω enc mat Γ H E NG N 𝒜) ≤ 1 :=
    (mul_le_mul' (ind_le_one _) (mean_le_one _ fun u => one g z ω u)).trans (by rw [one_mul])
  refine near_avg _ _ _ (fun z => mean_le_one _ fun ω => b1 0 z ω) (fun z => mean_le_one _ fun ω => b1 1 z ω) hx he fun z => ?_
  refine near_avg _ _ _ (b1 0 z) (b1 1 z) hx he fun ω => ?_
  by_cases hω : Function.Injective ω.2
  · simp only [Common.ind, hω, if_true, one_mul]
    have hR := res z.public (Move p π) (In p π) (fun _ => Sent p π) In.Out relay (relay_fits _ _ (fun _ => rfl) (fun _ => rfl) _) _ _ (hostH z ω enc mat Γ H E)
      (fun r s => pure (decide (Wins H E NG N r s.2))) (hideHost_ok z ω enc mat Γ H E) (hh p π z ω enc mat Γ H E inj hω)
    rwa [chance_true, chance_false] at hR
  · simp only [Common.ind, hω, if_false, zero_mul, ENNReal.toReal_zero]
    show √0 ≤ √(0 + e) + x
    rw [Real.sqrt_zero]; positivity
end Gyre.Keyed.Typed.Lifted
