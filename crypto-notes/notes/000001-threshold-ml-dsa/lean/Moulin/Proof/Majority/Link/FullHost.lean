import Moulin.Proof.Engine.TossCount
import Moulin.Proof.Majority.Keep.Split
import Moulin.Proof.Majority.Link.ComCoin
import Moulin.Proof.Majority.Link.FullBase
import Moulin.Proof.Majority.Link.FullSide
import Moulin.Proof.Majority.Link.Lazy
open Common Common.Coin
noncomputable section
namespace Moulin.Engine.Maj.Full
open Classical Finset Moulin.Engine.Maj.Dig
open _root_.Common (ofCoins Two Tab lazyT Leaves laws)
variable {G : Setup} {F : Face G} {It Pad Share Long α β : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long] (V : MoulinUnaided.Whole.LatticeCommit.Keyed F α) (S : Side F It Pad Share Long V.K.σ)

def Later.deed : Later G It → Deed G It Empty | .net r j x => .net r j x | .relay r j L => .relay r j L | .turn c x => .turn c x
def Side.again {σ : Type} (S : Side F It Pad Share Long σ) (k : σ) (view : σ → Sighted G It) (t : Task G) (y : Later G It)
    (r : Option S.Shown × σ) : PMF (Option S.Shown × σ) :=
  match (Dig.moved S.wave y.deed (view r.2).2).filter fun w => r.1.any S.padded ∧ S.pads k w.2.1 w.2.2 = none with
  | none => .pure r
  | some (j, g, L) => (Common.unif _).map fun π =>
    let o := S.repad g L j (merge t π ((S.pads r.2 g L).getD (Classical.arbitrary _))) r.2; (some o.1, o.2)
def Side.Stepped {σ : Type} (S : Side F It Pad Share Long σ) (k : σ) (view : σ → Sighted G It) (y : Later G It)
    (r : Option S.Shown × σ) : Prop :=
  match (Dig.moved S.wave y.deed (view r.2).2).filter fun _ => r.1.any S.padded with
  | none => S.pads r.2 = S.pads k
  | some (j, g, L) => (∀ g' L', (g', L') ≠ (g, L) → S.pads r.2 g' L' = S.pads k g' L') ∧
    (∃ π ∈ S.pads r.2 g L, (∀ π₀ ∈ S.pads k g L, π = π₀) ∧ ∃ o ∈ r.1, S.repad g L j π r.2 = (o, r.2)) ∧
    match y.deed with | .net g' .. => g = g' | .turn c _ => ∃ w ∈ (view k).2[c]?, g = w.2.1 | _ => True

variable (name : Digest G → Piece) (ρ : Rules G)
attribute [local irreducible] answer
variable {V name ρ}

section
variable {Z : Type} {W : Z → Type} {μ : (z : Z) → PMF (W z)} {σ γ : Type} {F : Face G}
  {h : (x : Top F) → σ → Common.Prog Z W (x.Reply F × σ)}
theorem can_bind {p : Mid F β} {f : β → Mid F γ} {k r} (e : Can μ ((ofCoins (p >>= f)).serve h k) r) :
    ∃ b, Can μ ((ofCoins p).serve h k) b ∧ Can μ ((ofCoins (f b.1)).serve h b.2) r := by
  rw [Bridge.coins_bind, Bridge.fserve_bind] at e; exact e.bind
theorem can_pure {b : β} {k r} (e : Can μ ((ofCoins (pure b : Mid F β)).serve h k) r) : r = (b, k) := Can.pure e
theorem can_map {p : Mid F β} {f : β → γ} {k r} (e : Can μ ((ofCoins (f <$> p)).serve h k) r) : ∃ b, r.1 = f b := by
  rw [← bind_pure_comp] at e
  obtain ⟨b, -, e⟩ := can_bind e
  exact ⟨b.1, by rw [can_pure e]⟩
end
def arcs (w : World G) (a : Run G) (T : Table G) : Keys.Arcs G := fun i => if w.Fresh a i then some (T a.seat i, T i a.seat) else none
def Paired {F : Face G} (ρ : Rules G) : (x : Move F) → World G → x.Reply × World G → Prop
  | .reply c r p, w, y => ∃ z, let y₀ := Maj.post ρ (.reply c r p : Move F) w z
    y = y₀ ∨ ∃ a ∈ y₀.2.runs[c]?, y₀.1.isSome ∧ a.dg.past.length = 1 ∧ ∃ T, y = y₀.2.redeal ρ c (arcs y₀.2 a T)
  | x, w, y => ∃ z, y = Maj.post ρ x w z

def Early {F : Face G} : Move F → Prop | .start .. | .reply .. | .audit _ | .look => True | _ => False
theorem calls_inTop {F : Face G} {q : F.Q → Bool} {c : Top F → Bool} (h : ∀ y, c (.base y) = q y) {p : Coin.Prog F.Q F.R β}
    (hp : p.Calls q 0) : (inTop F p).Calls c 0 := by
  refine Toss.calls_bind' (n := 0) (m := 0) ?_ fun _ => trivial
  induction p with
  | ret a => trivial
  | coin n k ih => exact fun i => ih i (hp i)
  | ask x k ih =>
    have e : q x = false := by simpa using hp.1
    exact ⟨by simp [h, e], fun r => by rw [Nat.zero_sub]; exact ih r (by simpa [e] using hp.2 r)⟩
theorem calls_zero {Q γ : Type} {R : Q → Type} {c : Q → Bool} {p : Coin.Prog Q R β} {f : β → Coin.Prog Q R γ} (hp : p.Calls c 0)
    (hf : ∀ b, (f b).Calls c 0) : (p >>= f).Calls c 0 := Toss.calls_bind' (n := 0) (m := 0) hp hf
theorem calls_each {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Coin.Prog Q R β} (hp : p.Calls c 0) (n : ℕ) :
    (each n fun _ => p).Calls c 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact calls_zero hp fun _ => calls_zero ih fun _ => trivial
theorem calls_family {Q ι : Type} [Fintype ι] {R : Q → Type} {c : Q → Bool} {p : Coin.Prog Q R β} (hp : p.Calls c 0) :
    (family fun _ : ι => p).Calls c 0 := calls_zero (calls_each hp _) fun _ => trivial
attribute [local irreducible] inTop drawLoose Maj.post family in
theorem calls_paired {F : Face G} {q : F.Q → Bool} {c : Top F → Bool} (hd : ∀ e l, c (.draw e l) = false)
    (h : ∀ y, c (.base y) = q y) (hb : ∀ n v, (F.box none (.toss n v)).Calls q 0) (y : Move F) (hy : Early y) (w : World G) :
    (paired ρ true y w).Calls c 0 := by
  have hu {γ : Type} [Fintype γ] [Nonempty γ] : (Coin.unif γ : Mid F γ).Calls c 0 := fun _ => trivial
  have hl : (drawLoose (F := F) false).Calls c 0 := by
    unfold drawLoose
    exact calls_zero hu fun _ => calls_zero (calls_family ⟨by simp [hd], fun _ => trivial⟩) fun _ => trivial
  have ha (y : Move F) (hy : Early y) : (answer ρ (real ρ) y w).Calls c 0 := by
    rw [answer_eq]
    refine calls_zero ?_ fun _ => trivial
    cases y <;> try exact hy.elim
    any_goals trivial
    simp only [pre]
    repeat' first | trivial | exact hu | exact hl | exact calls_inTop h (hb _ _) | refine calls_zero ?_ fun _ => ?_ | split
  cases y <;> try exact ha _ hy
  rw [paired]
  refine calls_zero (ha _ hy) fun _ => ?_
  repeat' first | trivial | exact calls_zero hu fun _ => trivial | split
end Moulin.Engine.Maj.Full
