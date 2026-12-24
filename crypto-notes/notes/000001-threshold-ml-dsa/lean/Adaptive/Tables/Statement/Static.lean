import Adaptive.Tables.Statement
/-! # Tables in place of encapsulated keys, for a set that is named ahead

Let a set H of encapsulations be fixed before the run, and let a win count only if no holder of one of them is corrupted.
Then a hybrid argument replaces their secrets by uniform ones, one at a time, and each advantage against the KEM counts
once, outside the root and with no factor for the depth of a quantum player. Only the search for a uniform secret stands
under the root. The table game on the right starts with all other encapsulations exposed, so they cost nothing.

The claims ask that at most one encapsulation may stand in a place, as when an input names sender and receiver. Then
equal secrets and equal ciphertexts do no harm. So H holds each pair that may ever meet, and not only those of one run.
The limits of Adaptive.Tables hold here too. Each solver holds the random oracle itself, and on layers that hold strings
alone it tests nothing in superposition. It tests the win P, so its advantage is that of an efficient program only if P
can be tested. The search term counts classical and quantum finds together: at ν = 1, h = 2^80 and keys of 256 bits the square
4 d T is 2^-110 at q = d = 2^64 and 2^-60 at q = 2^128, and the bound is void from d q = 2^252 or d h = 2^254. -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Function
variable {K G Z α : Type} {RG : G → Type} {M : Box K}
namespace Box
/-- At most one encapsulation may stand in a place. -/
def Apart (M : Box K) : Prop := ∀ pub x j e e', M.may pub x j e → M.may pub x j e' → e = e'
/-- No encapsulation of H is exposed. -/
def State.Intact (s : M.State) (H : Finset M.E) : Prop := ∀ e ∈ H, e ∉ s.seen
/-- The real game, won by an output in P if H stays intact. -/
def intact (H : Finset M.E) (E : Env G RG) (A : M.Player RG α) (P : α → Prop) : ℝ :=
  let L : Layer M.Public (Call.Reply M RG) α Unit RG Prop :=
    ⟨_, _, _, (game State.point α).ν, (game State.point α).first, (game State.point α).host, fun a s => .ret (P a ∧ s.Intact H)⟩
  E.Pr (L.run A.shadow ())
/-- The table game, with all encapsulations outside H exposed at the start. -/
def opened (H : Finset M.E) (α : Type) : Layer M.Public (Call.Reply M RG) α Unit RG α :=
  { game State.entry α with first := fun _ => .draw (unif M.Coins) fun z =>
      let s := M.deal (fun b => (M.gen (z.1 b)).1) z; .ret (s.pub, { s with seen := {e | e ∉ H} }) }
/-- The point of the oracle when the receiver's secret is read as the sender's. -/
def State.agreed (s : M.State) (p : Fin M.ν → M.Place) (x : M.X) : (Fin M.ν → K) × M.X :=
  (fun j => match p j with | .sent e | .got e => s.key e | .str k => k, x)
/-- The secrets of the first j encapsulations, in a fixed order, are replaced by u if they lie in H. -/
def State.blinded (s : M.State) (H : Finset M.E) (j : ℕ) (u : M.E → K) : M.State :=
  { s with key := fun e => if e ∈ H ∧ (Fintype.equivFin M.E e : ℕ) < j then u e else s.key e }
variable [Fintype K] [Nonempty K]
/-- The quantum program that runs the player once, with the challenge at e, uniform secrets before it and true ones after
it. It uses its oracle to decapsulate for the receiver of e, and accepts a win. -/
def hybrid (A : M.Player RG α) (H : Finset M.E) (P : α → Prop) (e : M.E) :
    Attacker (M.EK × M.CT × K) ((G ⊕ M.CT) ⊕ (Fin M.ν → K) × M.X) (Two (Two RG fun _ => Option K) fun _ => M.Y) Prop :=
  ⟨A.S, A.start, fun i => .draw (unif M.Coins) fun z => .draw (unif (M.E → K)) fun u =>
    let s := (plant e i z).blinded H (Fintype.equivFin M.E e) u
    (A.tree s.pub).serve (host State.agreed (fun b c s => if b = M.dest e then
        .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      (fun a s => .ret (P a ∧ s.Intact H)) s⟩
/-- Its advantage against the KEM, with its oracle as a private random oracle. It is signed: true key less uniform key. -/
def edge (E : Env G RG) (A : M.Player RG α) (H : Finset M.E) (P : α → Prop) (e : M.E) : ℝ :=
  (M.kem G RG).cca E fun i => aside (fun _ => unif M.Y) ((hybrid A H P e).shadow i)
end Box
open Box
/-- **The linear form.** The search term T is at most (4 q + 2 h) ν/|K|, whatever the number of encapsulations. At
q = d = 0 the bound is a sum. -/
def Static : Prop := Each fun {K _ α _ _ _} M E A _ q d h => ∀ H P, M.Apart →
  let μ : ℝ := M.ν / Fintype.card K; let T := (√((q + h) * μ) + √(q * μ)) ^ 2
  intact H E A P ≤ ∑ e ∈ H, edge E A H P e + Fintype.card M.E * M.fails +
    (√(Textbook.pr (E.law ((opened H α).run A.shadow ())) P + T) + 2 * √(d * T)) ^ 2
/-- The solver has the player's slots and layers and one call for each query. It makes at most one call for each classical
call, and asks for a decapsulation only when the player opens a ciphertext. -/
def StaticCounts : Prop := Each fun _ _ A a q d _ => ∀ H P e,
  (hybrid A H P e).Meets (fun _ => false) (Law.Plain (Sum.elim (Sum.elim a fun _ => false) fun _ => true) · 1) q d 0 ∧
  (∀ N, (∀ i, Law.Calls (fun _ => true) (A.tree i).skel N) → ∀ i, Law.Calls (fun _ => true) ((hybrid A H P e).tree i).skel N) ∧
  ∀ N, (∀ i, Law.Calls (· matches .open ..) (A.tree i).skel N) →
    ∀ i, Law.Calls (· matches .inl (.inr _)) ((hybrid A H P e).shadow i) N
def StaticClaim : Prop := Static ∧ StaticCounts
end Adaptive.Tables
