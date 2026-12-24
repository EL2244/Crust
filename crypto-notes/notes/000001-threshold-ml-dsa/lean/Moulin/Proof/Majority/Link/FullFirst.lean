import Moulin.Proof.Majority.Link.FullStep
noncomputable section
namespace Moulin.Engine.Maj.Full
open Classical Finset Moulin.Engine.Maj.Dig
open _root_.Common (ofCoins Two Tab lazyT Leaves laws)
variable {G : Setup} {F : Face G}
  {ρ : Rules G}

attribute [local irreducible] answer MoulinUnaided.Whole.LatticeCommit.comKeys Maj.post

def looks (w : World G) : List (Party G × Digest G × Option Echo) := w.runs.map fun a => (a.seat, a.dg, a.wait.bind (·.1))
def again (ρ : Rules G) (c : ℕ) (y : Seen G × World G) : Mid F (Seen G × World G) :=
  match y.2.runs[c]? with
  | some a => if true ∧ y.1.isSome ∧ a.dg.past.length = 1 then (fun T => y.2.redeal ρ c (arcs y.2 a T)) <$> Common.Coin.unif _ else pure y
  | _ => pure y
theorem first_wait {w : World G} {c : ℕ} {a : Run G} (h : Firm ρ w) (ha : w.runs[c]? = some a) (hp : a.dg.past = []) :
    ∀ y ∈ a.wait, y.1 = none ∧ ∃ s k, s.echo = none ∧ ∀ r, y.2 r = .fly s k := fun y hy => by
  obtain ⟨l, s, hl, hs, he⟩ := (h c a ha).wait y hy
  obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by rw [hl, hp]; rfl)
  obtain ⟨rest, ⟨s₀, s₁, s₂, e, e₀, e₁, -⟩, -⟩ := End.starts_steps ρ a.dg.t a.seat
  rw [e] at hs
  obtain ⟨rfl, hk⟩ := Flow.fly.inj hs
  exact ⟨he.trans e₀, s₁, _, e₁, fun r => by rw [← hk]⟩
theorem looks_first {w : World G} {c : ℕ} {a : Run G} (h : Firm ρ w) (ha : w.runs[c]? = some a) (hp : a.dg.past = []) :
    (looks w)[c]? = some (a.seat, a.dg, none) := by
  rw [looks, List.getElem?_map, ha, Option.map_some]
  rcases hw : a.wait with _ | y
  · rfl
  · rw [Option.bind_some, (first_wait h ha hp y hw).1]
theorem post_first {F : Face G} {w : World G} {c : ℕ} {a : Run G} (h : Firm ρ w) (ha : w.runs[c]? = some a) (hp : a.dg.past = [])
    (x q z) : let y := Maj.post ρ (.reply c x q : Move F) w z
    y.1 = none ∧ digs y.2 = digs w ∨ y.1.isSome ∧ x.nonces a.seat = .inl c ∧ digs y.2 ≠ digs w ∧ ∃ b, y.2.runs = w.runs.set c b ∧
      b.seat = a.seat ∧ b.dg = ⟨a.dg.t, [x]⟩ ∧ b.log ≠ [] ∧ b.wait.bind (·.1) = none := by
  rcases post_reply (ρ := ρ) (F := F) w c x q z with e | ⟨a', e, k, g, w₁, lo, ha', hw, hA, h1, e'⟩
  · exact .inl e
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
  obtain ⟨-, s, k', hs, hk⟩ := first_wait h ha hp _ hw
  refine .inr ?_
  rw [e', show k _ = _ from hk _]
  refine ⟨rfl, (hA.1 hp).1, fun e => ?_, _, congrArg (List.set · c _) h1, rfl, by simp [Run.took, hp], nofun, hs⟩
  rw [digs_settle, show digs w₁ = digs w from congrArg (List.map _) h1] at e
  have hc : c < (digs w).length := by simpa [digs] using (List.getElem?_eq_some_iff.1 ha).1
  have := congrArg (·[c]?) e
  simp only [List.getElem?_set_self hc] at this
  simp only [digs, List.getElem?_map, ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
  have := congrArg (·.past) this.2
  simp [Run.took, hp] at this
end Moulin.Engine.Maj.Full
