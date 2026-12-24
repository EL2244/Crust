import Moulin.Proof.Engine.TossCount
import Moulin.Proof.Engine.TossTidyBase
import MoulinUnaided.Proof.Whole.Channels.LateFullBase
import MoulinUnaided.Whole.ProtocolBaseView
open _root_.Common Moulin.Engine MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.BaseView
open Classical Finset MoulinUnaided.Whole.DigestLayer
open _root_.Common (ofCoins Two Tab lazyT Leaves laws)
open MoulinUnaided.Whole.LatticeCommit (Tell)
variable {G : Setup} {F : Face G} {It Pad Share Long α β : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long] (V : Keyed F α) (S : Side F It Pad Share Long V.K.σ)

def Later.deed : Later G It → Deed G It Empty | .net r j x => .net r j x | .relay r j L => .relay r j L | .turn c x => .turn c x
def Side.again {σ : Type} (S : Side F It Pad Share Long σ) (k : σ) (view : σ → Sighted G It) (t : Moulin.Engine.Task G) (y : Later G It)
    (r : Option S.Shown × σ) : PMF (Option S.Shown × σ) :=
  match (DigestLayer.moved S.request y.deed (view r.2).2).filter fun w => r.1.any S.padded ∧ S.pads k w.2.1 w.2.2 = none with
  | none => .pure r
  | some (j, g, L) => (unif _).map fun π =>
    let o := S.repad g L j (merge t π ((S.pads r.2 g L).getD (Classical.arbitrary _))) r.2; (some o.1, o.2)
def Side.Stepped {σ : Type} (S : Side F It Pad Share Long σ) (k : σ) (view : σ → Sighted G It) (y : Later G It)
    (r : Option S.Shown × σ) : Prop :=
  match (DigestLayer.moved S.request y.deed (view r.2).2).filter fun _ => r.1.any S.padded with
  | none => S.pads r.2 = S.pads k
  | some (j, g, L) => (∀ g' L', (g', L') ≠ (g, L) → S.pads r.2 g' L' = S.pads k g' L') ∧
    (∃ π ∈ S.pads r.2 g L, (∀ π₀ ∈ S.pads k g L, π = π₀) ∧ ∃ o ∈ r.1, S.repad g L j π r.2 = (o, r.2)) ∧
    match y.deed with | .net g' .. => g = g' | .turn c _ => ∃ w ∈ (view k).2[c]?, g = w.2.1 | _ => True
structure Side.Lawful (Good : V.K.σ → Prop) (view : V.K.σ → Sighted G It) (quiet : F.Q → Bool) : Prop where
  init : ∀ k, Leaves (fun y => Good (V.give k y.2) ∧ ∀ g L, S.pads (V.give k y.2) g L = none) V.K.init
  outer : F.outer S.look ∧ ∀ y, F.outer (S.step y)
  look : ∀ k, ∃ r, V.K.answer S.look k = pure (r, k) ∧ S.seen r = view k
  free : ∀ y k, S.free y → Leaves (·.2 = k) (V.K.answer y k)
  box : ∀ n v, (F.box none (.toss n v)).Calls (!quiet ·) 0
  quiet : ∀ y k, quiet y → Good k → Leaves (fun r => Good r.2 ∧ S.pads r.2 = S.pads k) (V.K.answer y k)
  enter : ∀ v e k, Good k → Leaves (fun r => Good r.2 ∧ S.pads r.2 = S.pads k) (V.K.enter v e k)
  gate : ∀ v e k π₀, Redraws (fun r => if r.1.isSome then (unif _).map fun π =>
    let o := S.refinal e.t.old (merge e.t π π₀) r.2; (some o.1, o.2) else .pure r) (V.K.enter v e k)
  step : ∀ y k, Good k → Leaves (fun r => Good r.2 ∧ S.Stepped k view y (S.shown y r.1, r.2)) (V.K.answer (S.step y) k)
  fresh : ∀ y k t, Redraws (S.again k view t y) ((fun r => (S.shown y r.1, r.2)) <$> V.K.answer (S.step y) k)
  refits : ∀ k g L j π, S.pads (S.repad g L j π k).2 g L = some π ∧ S.padded (S.repad g L j π k).1
  views : ∀ k g L j π, view (S.repad g L j π k).2 = view k

variable (name : Digest G → Piece) (ρ : Rules G)
attribute [local irreducible] answer LatticeCommit.layer crs
variable {V name ρ}

def Early : Move F → Prop | .start .. | .reply .. | .audit _ | .look => True | _ => False
section
variable {c : Moulin.Engine.Top F → Bool} (hd : ∀ e l, c (.draw e l) = false)
include hd
theorem calls_advance (e : Bool) (p : PartyProg G β) : (advance (F := F) e p).Calls c 0 := by
  induction p with
  | ret a => trivial
  | coin n k ih => exact ih
  | ask x k ih =>
    cases x with
    | draw l => exact ⟨by simp [hd], fun z => by rw [Nat.zero_sub]; exact ih z⟩
    | send m => trivial
theorem calls_settle (μ : Mode F) (w : World G) (n a p) : (w.settle μ n a p).Calls c 0 :=
  Toss.calls_bind' (n := 0) (m := 0) (calls_advance hd _ _) fun y => by rcases y with (_ | _) | _ <;> trivial
end
theorem calls_inTop {q : F.Q → Bool} {c : Moulin.Engine.Top F → Bool} (h : ∀ y, c (.base y) = q y) {p : Coin.Prog F.Q F.R β} (hp : p.Calls q 0) :
    (inTop F p).Calls c 0 := by
  refine Toss.calls_bind' (n := 0) (m := 0) ?_ fun _ => trivial
  induction p with
  | ret a => trivial
  | coin n k ih => exact fun i => ih i (hp i)
  | ask x k ih =>
    have e : q x = false := by simpa using hp.1
    exact ⟨by simp [h, e], fun r => by rw [Nat.zero_sub]; exact ih r (by simpa [e] using hp.2 r)⟩
attribute [local irreducible] World.settle advance drawn inTop in
theorem calls_answer {q : F.Q → Bool} {c : Moulin.Engine.Top F → Bool} (hd : ∀ e l, c (.draw e l) = false) (h : ∀ y, c (.base y) = q y)
    (hb : ∀ n v, (F.box none (.toss n v)).Calls q 0) (s) (y : Move F) (hy : Early y)
    (w : World G) : (answer ρ s (real ρ s) y w).Calls c 0 := by
  cases y <;> try exact hy.elim
  · rw [answer]
    dsimp only
    split_ifs
    all_goals first | trivial | exact Toss.calls_bind' (n := 0) (m := 0) (calls_advance hd _ _) fun
      | .inl _ => calls_settle hd .. | .inr _ => trivial
  · rw [answer]; trivial
  · rw [answer]
    split
    · split
      · split_ifs
        all_goals first | trivial | exact calls_settle hd .. | skip
        all_goals
          refine Toss.calls_bind' (n := 0) (m := 0) ?_ fun _ => calls_settle hd ..
          unfold World.four
          split
          exacts [trivial, Toss.calls_bind' (n := 0) (m := 0) (calls_inTop h (hb _ _)) fun _ => trivial]
      · trivial
    · trivial
  · rw [answer]; trivial
end MoulinUnaided.Whole.BaseView
