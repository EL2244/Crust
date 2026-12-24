import Block.Engine.Proof.FormCalcQuiet
import Block.Engine.Proof.FormEnds
import Block.Engine.Proof.FormNormBase
import Moulin.Proof.Engine.FormAskVia
open Common.Coin
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Hiding.Paid Hiding.via Hiding.via_ask Hiding.via_bind Hiding.via_run_bind)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β ι κ : Type}

abbrev AskM (G : Setup) (ι : Type) := OptionT (Prog (Asked G ι) Asked.Reply)
def upA (p : Steps G β) : AskM G ι β :=
  OptionT.mk (Prod.fst <$> p.run.serve (σ := Unit) (fun y _ => (·, ()) <$> call (Asked.port y)) ())
def asked : Hint (AskM G ι) ι := fun j l k d' f => OptionT.lift (call (Asked.hint j l k d' f))
def upH (h : Hint (Steps G) κ) : Hint (AskM G ι) κ := fun j l k d' f => upA (h j l k d' f)

section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
variable (S : (x : Q) → Unit → Prog Q' R' (R x × Unit))
end

structure Reads (φ : ∀ {β : Type}, AskM G ι β → Steps G β) (h : Hint (Steps G) ι) : Prop where
  bind : ∀ {α β : Type} (p : AskM G ι α) (f : α → AskM G ι β), φ (p >>= f) = φ p >>= fun a => φ (f a)
  pure : ∀ {α : Type} (a : α), φ (pure a) = pure a
  up : ∀ {α : Type} (p : Steps G α), φ (upA p) = p
  ask : ∀ j l k d' f, φ (asked j l k d' f) = h j l k d' f
theorem via_up (S : (x : Asked G ι) → Unit → PartyProg G (x.Reply × Unit)) (hS : ∀ y, S (.port y) () = (·, ()) <$> call y)
    (p : PartyProg G α) : via S (via (fun y _ => (·, ()) <$> call (Asked.port y)) p) = p := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext ih)
  | ask x k ih =>
    rw [via_ask, via_bind]
    show via S (.ask (Asked.port x) fun r => .ret (r, ())) >>= _ = _
    rw [via_ask, hS]
    exact congrArg (Prog.ask x) (funext ih)
theorem reads_on (x : ι → O) : Reads (fun p => hintsOn (G := G) x p.run) (hintOn x) where
  bind p f := via_run_bind _ p f
  pure _ := rfl
  up p := via_up _ (fun _ => rfl) p.run
  ask j l k d' f := by
    show via _ (Prog.ask (R := Asked.Reply) (Asked.hint (G := G) j l k d' f) fun (r : Fin k → O) => .ret (some r)) = _
    rw [via_ask]
    show ((fun g => (f x + g, ())) <$> _) >>= _ = ((fun g => f x + g) <$> _) >>= _
    rw [bind_map_left, bind_map_left]; rfl
theorem reads_from [Fintype ι] {d : ι → ℕ} (h : Hidden d) : Reads (fun p => hintsFrom (G := G) h p.run) (hintFrom h) where
  bind p f := via_run_bind _ p f
  pure _ := rfl
  up p := via_up _ (fun _ => rfl) p.run
  ask j l k d' f := by
    obtain ⟨q, _, hq⟩ := hint_lift (G := G) h j l d' f
    show (via _ (Prog.ask (R := Asked.Reply) (Asked.hint (G := G) j l k d' f) fun (r : Fin k → O) => .ret (some r)) :
      PartyProg G (Option (Fin k → O))) =
      (h.hint (G := G) j l d' f).run
    rw [via_ask]
    show ((fun g : Option (Fin k → O) => (g.getD 0, ())) <$> (h.hint (G := G) j l d' f).run) >>= _ = _
    rw [bind_map_left, hq]
    show (q >>= _) >>= _ = q >>= _
    rw [bind_assoc]; rfl

variable [Fintype ι] {d : ι → ℕ} {a : ℕ} {μ : List ℝ} {used : List ℕ} {n : ℕ}
theorem proper_via {post : α → Prop} (k : Option α → Prog (Asked G ι) Asked.Reply β)
    (hk : ∀ x, post x → Proper d a μ (k (some x)) used n) (h0 : Proper d a μ (k none) used n) (p : PartyProg G (Option α))
    (hp : Ends post p) : Proper d a μ (via (fun y _ => (·, ()) <$> call (Asked.port y)) p >>= k) used n := by
  induction p with
  | ret o => cases o with
    | none => exact h0
    | some x => exact hk x (hp x rfl)
  | coin m c ih => exact fun i => ih i (hp i)
  | ask x c ih => exact fun r => ih r (hp r)
theorem proper_up {post : α → Prop} {p : Steps G α} (hp : Ends post p.run) {f : α → AskM G ι β}
    (hf : ∀ x, post x → Proper d a μ (f x).run used n) : Proper d a μ (upA p >>= f).run used n := by
  show Proper d a μ (via _ p.run >>= _) used n
  exact proper_via _ (by exact hf) (by exact trivial) p.run hp
theorem proper_last (p : Steps G α) : Proper d a μ (upA p : AskM G ι α).run used n := by
  rw [← bind_pure (upA p)]; exact proper_up (ends_true p) fun _ _ => trivial
theorem proper_ask {j : ℕ} {l : Dist} {k : ℕ} {d' : Fin k → ℕ} {f : (ι → O) → Fin k → O} (hj : j < μ.length) (hu : j ∉ used)
    (hf : Paid d a (μ.getD j 0) l d' f) (hn : ∑ r, 16384 / d' r ≤ n) {g : (Fin k → O) → AskM G ι β}
    (hg : ∀ r, Proper d a μ (g r).run (j :: used) (n - ∑ r, 16384 / d' r)) :
    Proper d a μ (asked j l k d' f >>= g).run used n :=
  ⟨hj, hu, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hn, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2, hg⟩
end MoulinBlock.Engine.Hiding
