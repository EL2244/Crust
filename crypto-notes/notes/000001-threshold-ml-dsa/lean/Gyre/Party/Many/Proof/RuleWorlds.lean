import Gyre.Party.Many.Proof.RuleGames
import Gyre.Keyed.Quantum.Proof.ConcealTop
/-! # Two hosts on bytes as the two worlds of the game Hide -/
noncomputable section
namespace Gyre.Party.Many.Seeds.Lifted
open Common Classical Prog Finset Function
open Gyre.Party.Seeds hiding Fresh All Dealt
open Gyre.Party.Seeds.Lifted (Point level Tbl Fresh New only P₂ Hedged)
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open Gyre.Party.Many.Drawn (reply Clash guessed)
open scoped ENNReal
variable {Ω σ α : Type} {p : Setup}

abbrev Said (p : Setup) := Hide.Call.Reply (fun _ : Move p => Except Abort Bytes) fun x : Point => x.1.Out
def pass : (x : Move p) → Prog (Hide.Call (Move p) Point) (Said p) x.Reply
  | .hash y => call (R := Said p) (.ask y) | .link a b c => call (R := Said p) (.send (.link a b c))
  | .join a b c => call (R := Said p) (.send (.join a b c)) | .deliver a b => call (R := Said p) (.send (.deliver a b))
  | .approve a b c => call (R := Said p) (.send (.approve a b c)) | .endorse a b c d => call (R := Said p) (.send (.endorse a b c d))
  | .receive a b c d e f => call (R := Said p) (.send (.receive a b c d e f)) | .erase a b => call (R := Said p) (.send (.erase a b))
def back : (c : Hide.Call (Move p) Point) → Run p (Said p c)
  | .ask y | .look y => call (R := Move.Reply) (.hash y)
  | .send (.hash _) => pure (throw .outOfTurn) | .send (.link a b c) => call (R := Move.Reply) (.link a b c)
  | .send (.join a b c) => call (R := Move.Reply) (.join a b c) | .send (.deliver a b) => call (R := Move.Reply) (.deliver a b)
  | .send (.approve a b c) => call (R := Move.Reply) (.approve a b c) | .send (.endorse a b c d) => call (R := Move.Reply) (.endorse a b c d)
  | .send (.receive a b c d e f) => call (R := Move.Reply) (.receive a b c d e f) | .send (.erase a b) => call (R := Move.Reply) (.erase a b)
def relay : Relay (Move.Reply (p := p)) (Said p) where
  σ := Unit
  Z := Empty
  V := fun _ => Unit
  ν := fun e => e.elim
  start := ()
  answer x _ := (·, ()) <$> (pass x).via fun c => call (R := Two (Said p) fun _ : Empty => Unit) (.inl c)
theorem relay_run (A : Run p α) : (relay.run A).via back = A := by
  induction A with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => cases x <;> exact congrArg (Prog.ask _) (funext ih)
theorem relay_fits (a c : Hide.Call (Move p) Point → Bool) (ha : ∀ y, a (.ask y) = true) (hc : ∀ mv, c (.send mv) = false) (A : Run p α) :
    relay.Fits (· matches .hash _) a c A 1 0 := by
  refine fits_of_own _ (fun x s hx => ?_) ?_
  · cases x <;> first | (cases hx; done) | skip
    exact ⟨call (R := Two (Said p) fun _ : Empty => Unit) (.inl (.ask _)), ⟨ha _, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · generalize (0 : ℕ) = n
    induction A generalizing n with
    | ret a => trivial
    | draw q k ih => exact fun b _ => ih b n
    | ask x k ih =>
      cases x
      case hash => exact fun r => ih r n
      all_goals exact ⟨(congrArg Bool.toNat (hc _)).le.trans (Nat.zero_le _), fun r => ih r _⟩
variable (l : PMF (Ω × σ)) (rd : Ω → Bool → σ → (x : Point) → x.1.Out) (mv : Ω → Move p → σ → PMF (Except Abort Bytes × σ))
def world (ω : Ω) (b : Bool) := both (σ := σ) (fun x u => .pure (rd ω b u x, u)) (mv ω)
abbrev twoWorlds : Hide.Host (fun _ : Move p => Except Abort Bytes) (fun x : Point => x.1.Out) fun _ : Empty => Unit where
  σ := Ω × σ
  ν := fun e => e.elim
  start := sample l
  send x s := match x with
    | .hash _ => pure (throw .outOfTurn, s)
    | x => (fun r => (r.1, s.1, r.2)) <$> sample (mv s.1 x s.2)
  read b s x := pure (rd s.1 b s.2 x)
  hit s x := pure (decide (rd s.1 true s.2 x ≠ rd s.1 false s.2 x))
theorem chance_eq (b : Bool) (P : Prog (Hide.Call (Move p) Point) (Said p) α) (out : α → Ω × σ → Bool) :
    Hide.chance (twoWorlds l rd mv) b P (fun a s => pure (out a s)) = (mean l fun s =>
      mean (lawWith (world rd mv s.1 b) (P.via back) s.2) fun r => ind (out r.1 (s.1, r.2) = true)).toReal := by
  have key (s : Ω × σ) (T) (ψ : Bool → ℝ≥0∞) : mean (lazy (twoWorlds l rd mv).ν (P.serve ((twoWorlds l rd mv).answer b) s >>= fun r => pure (out r.1 r.2)) T) ψ =
      mean (lawWith (world rd mv s.1 b) (P.via back) s.2) fun r => ψ (out r.1 (s.1, r.2)) := by
    induction P generalizing s with
    | ret a => exact (mean_pure _ _).trans (mean_pure (a, s.2) fun r : α × σ => ψ (out r.1 (s.1, r.2))).symm
    | draw q k ih => exact (mean_bind _ _ _).trans ((congrArg _ (funext fun c => ih c s)).trans (mean_bind _ _ _).symm)
    | ask c k ih =>
      rcases c with x | y | y
      · cases x
        case hash => exact ih _ s
        all_goals
          refine (mean_bind _ _ _).trans ((congrArg _ (funext fun r : Except Abort Bytes × σ => ih r.1 (s.1, r.2))).trans ?_)
          rw [Prog.ask_eq, via_bind, via_call, mean_lawWith_seq]
          simp only [back]; erw [lawWith_call]; rfl
      all_goals
        refine (ih _ s).trans ?_
        rw [Prog.ask_eq, via_bind, via_call, mean_lawWith_seq]
        simp only [back]; erw [lawWith_call]
        simp only [world, both, mean_pure]
  unfold Hide.chance
  congr 1
  rw [← mean_ind_eq]
  exact (mean_bind _ _ _).trans (congrArg _ (funext fun s => key s _ _))
theorem hide_near {𝒜 : Run p α} {μ x e : ℝ} (hμ : 0 ≤ μ) (res : Hide.ResistsBy (· matches .hash _) 𝒜 1 0 μ x e)
    (hid : ∀ 𝒩 : Run p (Option Point), (mean l fun s => mean (lawWith (world rd mv s.1 false) 𝒩 s.2) fun r =>
      ind (∃ y ∈ r.1, rd s.1 true r.2 y ≠ rd s.1 false r.2 y)) ≤ .ofReal μ) (φ : α × σ → Prop) :
    Near (mean l fun s => mean (lawWith (world rd mv s.1 true) 𝒜 s.2) fun r => ind (φ r)).toReal
      (mean l fun s => mean (lawWith (world rd mv s.1 false) 𝒜 s.2) fun r => ind (φ r)).toReal x e := by
  have := res (Move p) Point _ _ relay (relay_fits _ _ (fun _ => rfl) (fun _ => rfl) _) _ _ (twoWorlds l rd mv)
    (fun a s => pure (decide (φ (a, s.2)))) ⟨fun _ _ _ => trivial, fun _ _ => trivial, fun g s y h => ?_⟩ fun P => ?_
  · rw [chance_eq l rd mv true _ fun a s => decide (φ (a, s.2)), chance_eq l rd mv false _ fun a s => decide (φ (a, s.2)), relay_run] at this
    simpa only [decide_eq_true_eq] using this
  · have : decide (rd s.1 true s.2 y ≠ rd s.1 false s.2 y) = false := by
      have := congrArg (· false) h
      by_contra c; simp [twoWorlds, fixed, c, pure] at this; simp_all
    exact congrArg PMF.pure (by simpa using this)
  · have e : (fun (o : Option Point) s => o.elim (pure false) ((twoWorlds l rd mv).hit s)) =
        fun o s => pure (decide (∃ y ∈ o, rd s.1 true s.2 y ≠ rd s.1 false s.2 y)) := by
      funext o s; cases o <;> simp [twoWorlds]
    rw [Hide.names, e, chance_eq l rd mv false _ fun o s => decide (∃ y ∈ o, rd s.1 true s.2 y ≠ rd s.1 false s.2 y)]
    simp only [decide_eq_true_eq]
    exact ENNReal.toReal_le_of_le_ofReal hμ (hid _)
end Gyre.Party.Many.Seeds.Lifted
