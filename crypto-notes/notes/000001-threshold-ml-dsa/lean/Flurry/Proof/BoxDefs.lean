import Flurry.Proof.Box
import Flurry.Statement.Vectors
import ShortLived.Commit
import Flurry.Proof.Base.Plan
import Common.Prog
import Common.Laws
import Common.Dist
import Common.OracleGames.Proof.Law
import Common.Tools.Mean
import Common.Oracle
import Common.OracleGames.Statement.Hide
/-! # The host of Hide between the two worlds of the box, a middle world, and the steps of the proof of Carry

Below the host lie a secret opening for each context and number, and values at each context with an opening or with a number. In
world false the host is the late world, with its draws read from these oracles. In world true a point with no written
cell reads the value of the least number whose secret is the point's opening. The middle world is the early world with its
openings read from the secrets. It notes when a new opening equals a secret of a smaller number. -/
noncomputable section
open Common
namespace Flurry.Box
open Classical Function
open scoped ENNReal
variable {St Sd Z Q α σ : Type} {Y : St → Type} {V : Z → Type} {R : Q → Type}

/-! ## The value of a run -/
/-- The mean of fin at the end of a run of p under h on drawn oracles. -/
def lval (μ : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (fin : α → σ → Tab V → ℝ≥0∞)
    (p : Prog Q R α) (s : σ) (T : Tab V) : ℝ≥0∞ := mean (lazyT μ (p.serve h s) T) fun r => fin r.1.1 r.1.2 r.2
section
variable (μ : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (fin : α → σ → Tab V → ℝ≥0∞)
theorem lval_ret (a : α) (s : σ) (T : Tab V) : lval μ h fin (.ret a) s T = fin a s T := mean_pure _ _
theorem lval_draw {β : Type} (p : PMF β) (k : β → Prog Q R α) (s : σ) (T : Tab V) :
    lval μ h fin (.draw p k) s T = mean p fun b => lval μ h fin (k b) s T := mean_bind _ _ _
theorem lval_ask (x : Q) (k : R x → Prog Q R α) (s : σ) (T : Tab V) : lval μ h fin (.ask x k) s T =
    mean (lazyT μ (h x s) T) fun r => lval μ h fin (k r.1.1) r.1.2 r.2 :=
  (congrArg (mean · _) (lazyT_bind (h x s) (fun r => (k r.1).serve h r.2) T)).trans (mean_bind _ _ _)
/-- The mass of a value after a run and a last program. -/
theorem lazy_run {β : Type} (p : Prog Q R α) (s : σ) (T : Tab V) (last : α × σ → Prog Z V β) (b : β) :
    lazy μ (p.serve h s >>= last) T b = lval μ h (fun a s T => lazy μ (last (a, s)) T b) p s T := by
  rw [lazy_bind, PMF.bind_apply]; rfl
theorem lazyT_sample {β : Type} (p : PMF β) (T : Tab V) : lazyT μ (sample p) T = p.map (·, T) := rfl
theorem lazyT_call_none {z : Z} {T : Tab V} (e : T z = none) :
    lazyT μ (call z) T = (μ z).map fun v => (v, update T z (some v)) := lazyT_ask_none _ e
theorem lazyT_call_some {z : Z} {T : Tab V} {v : V z} (e : T z = some v) : lazyT μ (call z) T = .pure (v, T) :=
  lazyT_ask_some _ e
end

/-! ## The host -/
/-- The secrets at the context s with numbers under k. -/
def scan (s : St) : ℕ → Prog (St × ℕ ⊕ Z) (Two (fun _ => Sd) V) (ℕ → Option Sd)
  | 0 => pure fun _ => none
  | k + 1 => do let v ← scan s k; let a ← call (Sum.inl (s, k)); pure (update v k (some a))
/-- Where world true reads the value of p, given the secrets v at its context. -/
def spot (v : ℕ → Option Sd) (p : St × Sd) : St × (Sd ⊕ ℕ) :=
  (p.1, if h : ∃ i, v i = some p.2 then .inr (Nat.find h) else .inl p.2)
abbrev Val (Sd : Type) (Y : St → Type) : St × (Sd ⊕ ℕ) → Type := fun q => Y q.1
abbrev Bot (Sd : Type) (Y : St → Type) : St × ℕ ⊕ St × (Sd ⊕ ℕ) → Type := Two (fun _ => Sd) (Val Sd Y)
variable [Fintype Sd] [Nonempty Sd] (ν : (s : St) → PMF (Y s)) (m : ℕ)
def botLaw : (z : St × ℕ ⊕ St × (Sd ⊕ ℕ)) → PMF (Bot Sd Y z) | .inl _ => unif Sd | .inr q => ν q.1
def send : (x : Msg St) → Box Sd Y → Prog _ (Bot Sd Y) (x.Reply Sd Y × Box Sd Y)
  | .close s n, B => if B.next ≤ n ∧ n < m then do
      let sd ← sample (unif Sd); let v ← call (Sum.inr (s, Sum.inr n))
      pure (some v, { B with next := n + 1, made := update B.made n (some ⟨s, sd, v⟩) })
    else pure (none, B)
  | .reveal n, B => (B.made n).elim (pure (none, B)) fun ⟨s, _, v⟩ => do
      let sd ← call (Sum.inl (s, n))
      pure (some sd, { B with
        made := update B.made n none, shown := (s, sd) :: B.shown, cells := update B.cells (s, sd) (some v) })
def read (b : Bool) (B : Box Sd Y) (p : St × Sd) : Prog _ (Bot Sd Y) (Y p.1) := (B.cells p).elim
  (if b then do let v ← scan p.1 m; call (Sum.inr (spot v p)) else call (Sum.inr (p.1, Sum.inl p.2))) pure
def hit (B : Box Sd Y) (p : St × Sd) : Prog _ (Bot Sd Y) Bool :=
  if B.cells p = none then (fun v => decide (∃ i, v i = some p.2)) <$> scan p.1 m else pure false
def host : Hide.Host (Msg.Reply Sd Y) (Ans Sd Y) (Bot Sd Y) :=
  ⟨Box Sd Y, botLaw ν, pure Box.empty, send m, read m, hit m⟩
def out : Bool → (host ν m (Sd := Sd)).σ → Prog _ (Bot Sd Y) Bool := fun b _ => pure b

/-! ## The middle world -/
abbrev Mid (Sd : Type) (Y : St → Type) : St × ℕ ⊕ St × Sd → Type := Two (fun _ => Sd) (Ans Sd Y)
def midLaw : (z : St × ℕ ⊕ St × Sd) → PMF (Mid Sd Y z) | .inl _ => unif Sd | .inr p => ν p.1
def mid : (c : Hide.Call (Msg St) (St × Sd)) → Box Sd Y × Prop →
    Prog _ (Mid Sd Y) (c.Reply (Msg.Reply Sd Y) (Ans Sd Y) × Box Sd Y × Prop)
  | .send (.close s n), (B, bad) => if B.next ≤ n ∧ n < m then do
      let u ← scan s n; let sd ← call (Sum.inl (s, n)); let v ← call (Sum.inr (s, sd))
      pure (some v, { B with next := n + 1, made := update B.made n (some ⟨s, sd, v⟩) }, bad ∨ ∃ i, u i = some sd)
    else pure (none, B, bad)
  | .send (.reveal n), (B, bad) => (B.made n).elim (pure (none, B, bad)) fun ⟨s, sd, _⟩ =>
      pure (some sd, { B with made := update B.made n none, shown := (s, sd) :: B.shown }, bad)
  | .ask p, s | .look p, s => (·, s) <$> call (Sum.inr p)
/-- The probability of the early world's event, on runs in which no opening equals a secret of a smaller number. -/
def midChance (D : Player Sd Y Bool) : ℝ :=
  (lazy (midLaw ν) ((fun r : Bool × Box Sd Y × Prop => (r.1 = true ∨ ¬ r.2.1.shown.Nodup) ∧ ¬ r.2.2) <$>
    D.serve (mid m) (Box.empty, False)) (fun _ => none) True).toReal

/-! ## The steps -/
def Secret : Prop := ∀ (St Sd : Type) (Y : St → Type) [Fintype Sd] [Nonempty Sd] (ν : (s : St) → PMF (Y s)) (m : ℕ),
  Hide.Hidden (host ν m (Sd := Sd)) (m / Fintype.card Sd)
def Later : Prop := ∀ (St Sd : Type) (Y : St → Type) [Fintype Sd] [Nonempty Sd] (ν : (s : St) → PMF (Y s)) (m : ℕ)
  (D : Player Sd Y Bool), Hide.chance (host ν m) false D (out ν m) ≤ chance ν m true D
def Repeats : Prop := ∀ (St Sd : Type) (Y : St → Type) [Fintype Sd] [Nonempty Sd] (ν : (s : St) → PMF (Y s)) (m : ℕ)
  (D : Player Sd Y Bool), chance ν m false D ≤ midChance ν m D + m ^ 2 / (2 * Fintype.card Sd)
def Composed : Prop := ∀ (St Sd : Type) (Y : St → Type) [Fintype Sd] [Nonempty Sd] [∀ s, Countable (Y s)]
  (ν : (s : St) → PMF (Y s)) (m : ℕ) (D : Player Sd Y Bool), midChance ν m D ≤ Hide.chance (host ν m) true D (out ν m)
end Flurry.Box
