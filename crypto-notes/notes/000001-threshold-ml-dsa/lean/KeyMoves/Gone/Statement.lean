import KeyMoves.Statement.Claims

/-! # Moves of a key on rows: a place goes whole, and the key stays

The corollary on mobile corruption in proofs/key-moves-by-rows.md reads the fact that an erased place keeps public values only. This file states it for the memory
and store of the table game. The four keys of a place and the seeds of its deals are symbols outside this state, so their erasure stays a premise, and
no game here lets the adversary read an erased place. The second claim joins `NotLost` with `TruePoints`. -/
namespace KeyMoves
open Finset Common
variable {T : Sorts}

/-- The place holds its list, genesis, count and view, and nothing else. -/
def Local.Blank (x : Local T) : Prop := x = { seat := x.seat, gen := x.gen, gone := true, count := x.count, view := x.view }
/-- **A place goes whole.** At all later times an erased place holds no run, kept secret, row, point, set-up, working key, salt, load, request, claim or cell. -/
def GoesWhole : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T), Always D C fun _ st => ∀ p, (st.place p).gone = true → (st.place p).Blank
/-- The premises of `NotLost`. -/
def Stands (D : Design T) (st : State T) (σ : Setting T) (G : Genesis T) : Prop := st.gens σ = some G ∧ G.first.setting = σ ∧ G.first.Ok D ∧
  (∀ K ∈ voters G.first (st.chain σ), K.setting = σ) ∧ ∀ K, K = G.first ∨ (σ, K) ∈ st.past.triggers → #(K.all.filter fun j => ¬ Sound D st K j) ≤ K.f
/-- `f + 1` sound places of the first committee or of one that has voted have not erased, and the points that they hold under one name interpolate to `key`. -/
def GivesKey (D : Design T) (st : State T) (σ : Setting T) (G : Genesis T) (key : T.V) : Prop :=
  ∃ K R Q, ∃ v : ℕ → T.V, (K = G.first ∨ K ∈ voters G.first (st.chain σ)) ∧ K.f + 1 ≤ #Q ∧ (D.rings K.setting.profile).through Q v 0 = key ∧ ∀ j ∈ Q, j ∈ K.all ∧ Sound D st K j ∧
    ∃ p, K.line j = some (p, p) ∧ (st.place p).seat = some (K, j) ∧ (st.place p).gone = false ∧ (st.place p).Holds R G.key (v j)
/-- **Theorem 6, first part, with truth.** At the end of each course the key can be read from what sound places hold, but for the error of `TruePoints`. -/
def KeyStays : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (e₁ e₂ e₃ : ℝ) (q₁ : ℕ) (A : Environment T Unit),
  D.Ok e₁ e₂ e₃ → C.Ok D → Law.Calls Act.opensCoin A q₁ →
  chance (lazy (fun _ => unif (Val T)) (course D C A) fun _ => none)
    (fun b => ∃ σ G, Stands D b.2.1.1 σ G ∧ ¬ GivesKey D b.2.1.1 σ G (b.2.1.2 G.key)) ≤ q₁ * 128 ^ 2 * e₁

end KeyMoves
