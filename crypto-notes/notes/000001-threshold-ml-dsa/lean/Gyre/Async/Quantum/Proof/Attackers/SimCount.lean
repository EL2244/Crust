import Gyre.Async.Quantum.Proof.Attackers.Code
import Gyre.Async.Quantum.Statement.HashedSimulator
open Gyre.Async.Game Gyre.Async.Hashed Common Common.Coin Quantum
noncomputable section
namespace Gyre.Async.Quantum
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {Q α β γ : Type} {R : Q → Type}
def Cost (p : Coin.Prog Q R α) (n : ℕ) (P : α → Prop) : Prop := Bills (ofCoins p) n P
theorem Cost.pure {a : α} {n} {P : α → Prop} (h : P a) : Cost (Pure.pure a : Coin.Prog Q R α) n P := h
theorem Cost.call (x : Q) : Cost (Coin.call x : Coin.Prog Q R _) 1 fun _ => True := ⟨le_rfl, fun _ => trivial⟩
theorem Cost.mono {p : Coin.Prog Q R α} {n n'} {P P' : α → Prop} (u : Cost p n P) (h : n ≤ n') (i : ∀ a, P a → P' a) :
    Cost p n' P' := Bills.mono u h i
theorem Cost.bind {p : Coin.Prog Q R α} {f : α → Coin.Prog Q R β} {n m} {P : α → Prop} {P' : β → Prop} (u : Cost p n P)
    (v : ∀ a, P a → Cost (f a) m P') : Cost (p >>= f) (n + m) P' := by
  unfold Cost; rw [show p >>= f = p.bind f from rfl, ofCoins_bind]; exact Bills.bind u v
theorem Cost.map {p : Coin.Prog Q R α} {g : α → β} {n} {P : β → Prop} (u : Cost p n fun a => P (g a)) : Cost (g <$> p) n P := by
  unfold Cost; rw [ofCoins_map]; exact Bills.map.2 u
theorem Cost.fold {f : α → γ → Coin.Prog Q R α} {n} {P : α → Prop} (hf : ∀ a x, P a → Cost (f a x) n P) :
    ∀ (l : List γ) a, P a → Cost (l.foldlM f a) (l.length * n) P
  | [], _, h => h
  | x :: l, a, h => by
    rw [List.foldlM_cons]
    exact ((hf a x h).bind fun b hb => Cost.fold hf l b hb).mono (by simp [Nat.succ_mul, Nat.add_comm]) fun _ v => v
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L)
theorem Cost.made {f : Rec L → γ → Game.Sim (Rec L)} {σ : State ℕ (V L)} (hf : ∀ m x, f m x = Pure.pure m ∨
    m.made < p.NC ∧ Cost (f m x) 1 fun m' => m'.made = m.made + 1 ∧ m'.σ = m.σ) :
    ∀ (l : List γ) m, m.σ = σ → Cost (l.foldlM f m) (p.NC - m.made) (·.σ = σ)
  | [], _, h => h
  | x :: l, m, h => by
    rw [List.foldlM_cons]
    rcases hf m x with e | ⟨lt, c⟩
    · rw [e, pure_bind]; exact Cost.made hf l m h
    · refine (c.bind (m := p.NC - (m.made + 1)) fun b hb => ?_).mono (by omega) fun _ v => v
      exact hb.1 ▸ Cost.made hf l b (hb.2.trans h)
theorem cost_steps (κ i : ℕ) : ∀ n, Cost (steps κ i n) n fun _ => True
  | 0 => trivial
  | n + 1 => ((Cost.call _).bind fun _ _ => (cost_steps κ i n).map).mono (by omega) fun _ v => v
variable (u : Public) (H : Bytes → Common.Out) (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ)
  (π : PadName L → V L) (m : Rec L)
theorem cost_before (x s pub st) : Cost (p.before u H τ τ' υ π m x s pub st) (4 + p.NC) (·.σ = m.σ) := by
  cases st
  case w r =>
    simp only [Setup.before]
    split
    · exact ((Cost.call _).bind fun _ _ => (cost_steps _ _ 3).bind (m := 0) fun _ _ => .pure rfl).mono (by omega) fun _ v => v
    · exact .pure rfl
  case coms =>
    refine (Cost.made p (fun m x => ?_) _ m rfl).mono (by omega) fun _ v => v
    dsimp only
    split
    · exact .inr ⟨by tauto, (Cost.call _).bind (m := 0) fun _ _ => .pure ⟨rfl, rfl⟩⟩
    · exact .inl rfl
  case rho =>
    simp only [Setup.before]
    split
    · exact ((Cost.call _).bind fun _ _ => (Cost.call _).bind (m := 0) fun _ _ => .pure rfl).mono (by omega) fun _ v => v
    · exact .pure rfl
  all_goals exact .pure rfl
theorem cost_attempts (s : Sd L) : Cost ((List.range (if s.hd.kind = .sign then 64 else 0)).foldlM (init := m) fun m r =>
    if m.pre (attemptNo s r) = [] then do
      pure { m with pre := Function.update m.pre (attemptNo s r) (← steps (origin s) (attemptNo s r) 28) } else pure m)
    (1792 + p.NC) (·.σ = m.σ) := by
  refine (Cost.fold (n := 28) (P := (·.σ = m.σ)) (fun m r h => ?_) _ m rfl).mono ?_ fun _ v => v
  · split
    · exact (cost_steps _ _ 28).bind (m := 0) fun _ _ => .pure h
    · exact .pure h
  · split <;> simp
theorem cost_opt {o : Option (Game.Sim (Rec L))} (h : ∀ z ∈ o, Cost z (4 + p.NC) (·.σ = m.σ)) :
    Cost (o.getD (pure m)) (1792 + p.NC) (·.σ = m.σ) := by
  cases o with
  | none => exact .pure rfl
  | some z => exact (h z rfl).mono (by omega) fun _ v => v
theorem cost_ahead (a) : Cost (p.ahead u H τ τ' υ ς π m a) (1792 + p.NC) (·.σ = m.σ) := by
  unfold Setup.ahead
  split
  · exact .pure rfl
  split
  · exact cost_attempts p m _
  all_goals first
    | refine cost_opt p m fun z hz => ?_
      simp only [Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz
      obtain ⟨x, -, pub, -, rfl⟩ := hz
      exact cost_before ..
    | exact .pure rfl
variable (h h' : In (V L) → Ans L)
theorem cost_before_real (x s pub st) : Cost (before p u H h τ τ' π m x s pub st) (4 + p.NC) (·.σ = m.σ) := by
  cases st
  case coms =>
    refine (Cost.made p (fun m x => ?_) _ m rfl).mono (by omega) fun _ v => v
    dsimp only
    split
    · exact .inr ⟨by tauto, (Cost.call _).bind (m := 0) fun _ _ => .pure ⟨rfl, rfl⟩⟩
    · exact .inl rfl
  all_goals (simp only [before]; exact cost_before ..)
theorem cost_ahead_real (a way) : Cost (ahead p u H h h' τ τ' ς π m a way) (1792 + p.NC) (·.σ = m.σ) := by
  unfold ahead
  split
  · exact .pure rfl
  split
  · exact cost_attempts p m _
  all_goals first
    | refine cost_opt p m fun z hz => ?_
      simp only [Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz
      obtain ⟨x, -, pub, -, rfl⟩ := hz
      exact cost_before_real ..
    | exact .pure rfl
end Gyre.Async.Quantum
