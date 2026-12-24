import Gyre.Records.Quantum.Proof.HideOk
import Gyre.Keyed.Quantum.Proof.ConcealTop
import Common.OracleGames.Proof.RelayTop
import Common.OracleGames.Proof.Law
import Common.Tools.Prog
/-! # Games 0 and 1 are near, from the rule of Hide

The relay passes each call on, so the player of Hide that it makes is the adversary itself. Its chance in each world is a chance
of a win averaged over the uniform link keys: in world false the host is game 1, and in world true it reads as game 0 until a
clash or a touch, which fixes the state and the outcome. The root form of the bound then passes to the averages over the seeds and the draws. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay leaves_bind_of leaves_true leaves_mono lazy_support_leaves serve_leaves_bad map_apply_true near_avg)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

/-- **Identical until a stop**, as an equality: two hosts that agree until a state that neither leaves give the same mean to a
test that reads only the state at such an end. -/
theorem mean_serve_eq_stop {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
    {h h' : (x : Q) → σ → Prog Z V (R x × σ)} {Bad : σ → Prop}
    (agree : ∀ x s, ¬ Bad s → h x s = h' x s) (stays : ∀ x s, Bad s → Leaves (fun r => r.2 = s) (h x s))
    (stays' : ∀ x s, Bad s → Leaves (fun r => r.2 = s) (h' x s)) (A : Prog Q R α) (F : α × σ → ℝ≥0∞) (G : σ → ℝ≥0∞)
    (hF : ∀ r, Bad r.2 → F r = G r.2) : ∀ s T, mean (lazy ν (A.serve h s) T) F = mean (lazy ν (A.serve h' s) T) F := by
  have fix (h₀ : (x : Q) → σ → Prog Z V (R x × σ)) (st : ∀ x s, Bad s → Leaves (fun r => r.2 = s) (h₀ x s))
      (A : Prog Q R α) (s : σ) (hs : Bad s) (T : Tab V) : mean (lazy ν (A.serve h₀ s) T) F = G s := by
    rw [← mean_const (lazy ν (A.serve h₀ s) T) (G s)]
    refine mean_congr _ fun r hr => ?_
    have e : r.2 = s := lazy_support_leaves ν (serve_leaves_bad (Bad := (· = s)) (fun x t ht => by subst ht; exact st x t hs) A s rfl) T r hr
    rw [hF r (e ▸ hs), e]
  induction A with
  | ret a => intro s T; rfl
  | draw q k ih => intro s T; simp only [Prog.serve, lazy, mean_bind]; exact congrArg _ (funext fun b => ih b s T)
  | ask x k ih =>
    intro s T
    by_cases hs : Bad s
    · rw [fix h stays _ s hs, fix h' stays' _ s hs]
    simp only [Prog.serve]
    rw [agree x s hs, ← Prog.bind_eq, ← Prog.bind_eq, lazy_bind, lazy_bind, mean_bind, mean_bind]
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)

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
variable [Inhabited π.kem.EK]
/-- The game host that world b of Hide runs, on the uniform link keys u. -/
def hostG (b : Bool) (u : LinkKeys π) :
    (x : In p π ⊕ Move p π) → Mem p π × Log p π → Tabs p π (Two In.Out (fun _ : Move p π => Sent p π) x × Mem p π × Log p π)
  | .inl y, s => (·, s) <$> hread z b (u, s) y
  | .inr mv, s => host 1 (withU z u) ω enc mat Γ H E (.inr mv) s

omit [Inhabited π.kem.EK] in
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
omit [Inhabited π.kem.EK] in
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

omit [Inhabited π.kem.EK] in
/-- The first state of the host. -/
def hstart : Tabs p π (HState p π) := do let u ← sample (unif (LinkKeys π)); pure (u, .empty, [])
/-- The host of Hide with its parts in view. -/
abbrev hostH : Hide.Host (fun _ : Move p π => Sent p π) (In.Out (p := p) (π := π)) (Two (Late.In.Out (κ := kinds p π)) (Side.Out (p := p) (π := π))) :=
  ⟨HState p π, law₂, hstart, hsend z ω enc mat Γ H E, hread z, hhit z⟩
theorem hideHost_eq : hideHost z ω enc mat Γ H E = hostH z ω enc mat Γ H E := rfl
theorem lazy_start (K : HState p π → Tabs p π Bool) (T : Tab (Two (Late.In.Out (κ := kinds p π)) Side.Out)) :
    lazy (hostH z ω enc mat Γ H E).ν ((hostH z ω enc mat Γ H E).start >>= K) T =
      (unif (LinkKeys π)).bind fun u => lazy law₂ (K (u, .empty, [])) T := rfl
/-- The chance of the relayed adversary in world b of Hide, as a chance of a win of the game host of that world. -/
theorem chance_eq (b : Bool) (NG N : ℕ) (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ : Move p π => Sent p π) (Digest × Bytes × Sig)) :
    Hide.chance (hostH z ω enc mat Γ H E) b ((relay (p := p) (π := π)).run A) (fun r s => pure (decide (Wins 1 (withU z s.1) H E NG N r s.2))) =
      (mean (unif (LinkKeys π)) fun u => mean (lazy law₂ (A.serve (hostG z ω enc mat Γ H E b u) (.empty, []))
        fun _ => none) fun r => Common.ind (Wins 1 (withU z u) H E NG N r.1 r.2)).toReal := by
  have key (u : LinkKeys π) : (A.via pass).serve ((hostH z ω enc mat Γ H E).answer b)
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

/-! ## World false is game 1, and world true is game 0 until a stop -/
theorem hostG_false (u : LinkKeys π) : hostG z ω enc mat Γ H E false u = host 1 (withU z u) ω enc mat Γ H E := by
  funext x s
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
theorem hostG_true (u : LinkKeys π) (x : In p π ⊕ Move p π) (s : Mem p π × Log p π) (hs : ¬ Stopped (withU z u) s) :
    hostG z ω enc mat Γ H E true u x s = host 0 (withU z u) ω enc mat Γ H E x s := by
  rcases x with y | mv
  · cases y
    case nonce => rfl
    all_goals simp [hostG, hread, host, hs]
  · show host 1 (withU z u) ω enc mat Γ H E (.inr mv) s = host 0 (withU z u) ω enc mat Γ H E (.inr mv) s
    unfold host; rw [moveAt_01]
omit [Inhabited π.kem.EK] in
theorem leaves_state {β : Type} (s : Mem p π × Log p π) (c : Tabs p π β) : Leaves (fun r => r.2 = s) ((·, s) <$> c) :=
  leaves_bind_of (leaves_true c fun _ => rfl)
theorem host_stays (g : Stage) (z' : Seeds p.N π) (x : In p π ⊕ Move p π) (s : Mem p π × Log p π) (hs : Stopped z' s) :
    Leaves (fun r => r.2 = s) (host g z' ω enc mat Γ H E x s) := by
  rcases x with y | mv
  · cases y
    case nonce => exact rfl
    all_goals exact leaves_state s _
  · show Leaves (fun r => r.2 = s) (if Clash s.2 ∨ Touch z' s.1.book then pure (({} : Sent p π), s) else _)
    rw [if_pos (show Clash s.2 ∨ Touch z' s.1.book from hs)]; exact rfl
theorem hostG_stays (b : Bool) (u : LinkKeys π) (x : In p π ⊕ Move p π) (s : Mem p π × Log p π) (hs : Stopped (withU z u) s) :
    Leaves (fun r => r.2 = s) (hostG z ω enc mat Γ H E b u x s) := by
  rcases x with y | mv
  · exact leaves_state s _
  · exact host_stays ω enc mat Γ H E 1 _ (.inr mv) s hs
omit [Inhabited π.kem.EK] in
theorem wins_01 (NG N : ℕ) : Wins (0 : Stage) z H E NG N = Wins 1 z H E NG N := by
  have h2 : ((0 : Stage).val < 2) = ((1 : Stage).val < 2) := propext ⟨fun _ => by decide, fun _ => by decide⟩
  funext y s
  unfold Wins
  rw [h2]
omit [Inhabited π.kem.EK] in
theorem wins_stopped (NG N : ℕ) (y : Digest × Bytes × Sig) {s : Mem p π × Log p π} (hs : Stopped z s) :
    Wins 1 z H E NG N y s ↔ ¬ Clash s.2 := by
  refine ⟨And.left, fun hc => ⟨hc, ?_⟩⟩
  rw [if_pos (hs.resolve_left hc)]; decide

variable (NG N : ℕ) (𝒜 : Adversary p π)
theorem chance_false : Hide.chance (hostH z ω enc mat Γ H E) false ((relay (p := p) (π := π)).run (𝒜 z.public))
    (fun r s => pure (decide (Wins 1 (withU z s.1) H E NG N r s.2))) =
      (mean (unif (LinkKeys π)) fun u => winsAt 1 (withU z u) ω enc mat Γ H E NG N 𝒜).toReal := by
  rw [chance_eq]
  congr 1; refine congrArg _ (funext fun u => ?_)
  rw [hostG_false]; rfl
theorem chance_true : Hide.chance (hostH z ω enc mat Γ H E) true ((relay (p := p) (π := π)).run (𝒜 z.public))
    (fun r s => pure (decide (Wins 1 (withU z s.1) H E NG N r s.2))) =
      (mean (unif (LinkKeys π)) fun u => winsAt 0 (withU z u) ω enc mat Γ H E NG N 𝒜).toReal := by
  rw [chance_eq]
  congr 1; refine congrArg _ (funext fun u => ?_)
  unfold winsAt
  rw [wins_01]
  exact mean_serve_eq_stop law₂ (Bad := Stopped (withU z u)) (hostG_true z ω enc mat Γ H E u)
    (hostG_stays z ω enc mat Γ H E true u) (host_stays ω enc mat Γ H E 0 _) _ _ (fun s => Common.ind (¬ Clash s.2))
    (fun r hr => congrArg Common.ind (propext (wins_stopped _ H E NG N r.1 hr))) _ _

/-! ## Averages -/
omit [Inhabited π.kem.EK] in
theorem seeds_again' {n : ℕ} (F : Seeds n π → ℝ≥0∞) : mean (Env.closed.law (seeds π)) F =
    mean (Env.closed.law (seeds π)) fun z => mean (unif (LinkKeys π)) fun u => F { z with uniform := u } := by
  simp only [Env.mean_law, seeds, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, mean_const]

omit [Inhabited π.kem.EK] in
/-- **Games 0 and 1 are near**, given that the set of the host of Hide is hidden. -/
theorem conceals_of (hh : HidesKeys) : Conceals := by
  unfold Conceals Each
  intro p π _ enc mat Γ _ H E 𝒜 NG N a fair _ x e hx he res
  have one (g : Stage) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (u : LinkKeys π) :
      winsAt g (withU z u) ω enc mat Γ H E NG N 𝒜 ≤ 1 := mean_le_one _ fun _ => ind_le_one _
  have W (g : Stage) : wins g enc mat Γ H E NG N 𝒜 = (mean (Env.closed.law (seeds (n := p.N) π)) fun z =>
      mean (unif (Late.Draws (kinds p π))) fun ω => Common.ind (Apart z ∧ Function.Injective ω.2) *
        mean (unif (LinkKeys π)) fun u => winsAt g (withU z u) ω enc mat Γ H E NG N 𝒜).toReal := by
    unfold wins
    rw [seeds_again' (fun z => mean (unif (Late.Draws (kinds p π))) fun ω =>
      Common.ind (Apart z ∧ Function.Injective ω.2) * winsAt g z ω enc mat Γ H E NG N 𝒜)]
    congr 1
    refine congrArg _ (funext fun z => ?_)
    rw [mean_comm]
    refine congrArg _ (funext fun ω => ?_)
    rw [← mean_mul]; rfl
  rw [W 0, W 1]
  have b1 (g : Stage) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) : Common.ind (Apart z ∧ Function.Injective ω.2) *
      mean (unif (LinkKeys π)) (fun u => winsAt g (withU z u) ω enc mat Γ H E NG N 𝒜) ≤ 1 :=
    (mul_le_mul' (ind_le_one _) (mean_le_one _ fun u => one g z ω u)).trans (by rw [one_mul])
  refine near_avg _ _ _ (fun z => mean_le_one _ fun ω => b1 0 z ω) (fun z => mean_le_one _ fun ω => b1 1 z ω) hx he fun z => ?_
  refine near_avg _ _ _ (b1 0 z) (b1 1 z) hx he fun ω => ?_
  by_cases hω : Apart z ∧ Function.Injective ω.2
  · rw [ind_pos hω, one_mul, one_mul]
    have hR := res z.public (Move p π) (In p π) (fun _ => Sent p π) In.Out relay (relay_fits _ _ (fun _ => rfl) (fun _ => rfl) _) _ _ (hostH z ω enc mat Γ H E)
      (fun r s => pure (decide (Wins 1 (withU z s.1) H E NG N r s.2))) (hideHost_ok z ω enc mat Γ H E) (hh p π z ω enc mat Γ H E fair hω.1 hω.2)
    rwa [chance_true, chance_false] at hR
  · rw [ind_neg hω, zero_mul, zero_mul, ENNReal.toReal_zero]
    show √0 ≤ √(0 + e) + x
    rw [Real.sqrt_zero]; positivity
end Gyre.Records.Typed.Lifted
