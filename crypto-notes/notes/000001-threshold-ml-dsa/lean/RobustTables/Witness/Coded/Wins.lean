import RobustTables.Proof.Coded
import RobustTables.Witness.SwornWins

/-! # The game on finite data can be won

The forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. Its one move is bare. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Function Classical Firm
open MoulinCores.Wire.Witness.Wins (rob)
open MoulinCores (bits)
open RobustTables.Sworn (forgery sworn_eq)
open Adaptive.Records (Scheme)
open Coded.Sworn
namespace Coding
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party} {α : Type}

/-- A call of the adversary on data. -/
def deed' (x : Deed Y C) : Player Y C x.Reply := call (R := Two (fun _ => Out) Deed.Reply) (.inr x)
variable (Y C) in
/-- The forger. It asks for the key, and then calls the hash alone. -/
def robber : Player Y C (Bytes × Sig) := deed' (.move (.late (.call .key fun _ => {})) ⟨rfl, nofun⟩) >>= fun r =>
  (rob (r.bind Prod.fst)).via fun z => call (R := Two (fun _ => Out) Deed.Reply) (.inl z)
theorem robber_via (T : Y.Streams C) : (robber Y C).via (decoding T) = Robbing.robber Y C := by
  simp only [robber, Robbing.robber, deed', via_bind, via_call, via_via]
  rfl
theorem robber_calls : (robber Y C).Calls 4 0 1 := by
  have four (k : Option Public) : (rob k).Calls (fun _ => true) 4 := by
    cases k with
    | none => trivial
    | some k => exact .bind_le (.digest (k := 1) (fun _ => .call_one _) ..) (fun _ => .bind (b := 0) (.challengeOf (k := 1) (fun _ => .call_one _) ..) fun _ => trivial) le_rfl
  have zero {o : Bytes ⊕ Deed Y C → Bool} (h : ∀ z, o (.inl z) = false) (k : Option Public) :
      ((rob k).via fun z => call (R := Two (fun _ => Out) Deed.Reply) (.inl z)).Calls o 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun z => .call_zero (h z) _) (.none _ 0)
  refine ⟨Prog.Calls.law (.bind_le (a := 0) (b := 4) (.call_zero rfl _) (fun r => ?_) le_rfl),
    Prog.Calls.law (.bind_le (a := 0) (b := 0) (.call_zero rfl _) (fun r => zero (fun _ => rfl) _) le_rfl),
    Prog.Calls.law (.bind_le (a := 1) (b := 0) (.call_one _) (fun r => zero (fun _ => rfl) _) le_rfl)⟩
  exact Prog.Calls.via (o := fun _ => true) (k := 1) (m := 4) (fun z => .call_one _) (four (r.bind Prod.fst))
/-- The chance in the game on data is the chance in the game on functions. -/
theorem chance_eq (game : CodedGame) {C' : Finset p.Party} {ε : ℝ} (fine : X.Fine C C' ε) (ok : Y.Ok C) (Q : ℕ) (ν : Shares → PMF Pair)
    (A : KeyShown → Player Y C (Bytes × Sig)) :
    (Y.Γ.beside p.N False (oraclesBy Y C (fun _ => unif Out) ν)).Pr (sworn C' Q A) = Ledger.chance C' Q ν fun w => decoded (A w) := by
  obtain ⟨same, names, -⟩ := game p X Y C C' Q ε fine ok
  rw [names, Ledger.chance, sworn_eq]
  refine Prog.Same.pr ?_ _
  simp only [sworn, via_bind, via_sample]
  exact .right _ fun key => .right _ fun w => same key _ (A w) (forgery key)
end Coding
open Coding

/-- **The game on finite data can be won.** For each setting that meets the premises, each cap and each sampler, a forger with no bound on its work makes one bare move, four calls of
the hash and no call of the further oracles, and wins exactly as often as a stock key passes the key test. This is at least 0.66. -/
theorem coded_winnable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C C' : Finset p.Party} {ε : ℝ}
    (fine : X.Fine C C' ε) (ok : Y.Ok C) (Q : ℕ) (ν : Shares → PMF Pair) :
    let won := (Y.Γ.beside p.N False (oraclesBy Y C (fun _ => unif Out) ν)).Pr (sworn C' Q fun _ => robber Y C)
    (robber Y C).Calls 4 0 1 ∧ won = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧ 0.66 ≤ won := by
  intro won
  have e : won = Ledger.chance C' Q ν fun _ => Robbing.robber Y C := by
    refine (chance_eq codedGame fine ok Q ν _).trans ?_
    rw [Ledger.chance, Ledger.chance, sworn_eq, sworn_eq]
    refine Prog.Same.pr (.right _ fun key => .right _ fun w => ?_) _
    have s : (decoded (robber Y C)).Same (Robbing.robber Y C) := by
      simp only [decoded, robber_via]; exact .sample_const _ _
    exact .right _ fun t => .left ((s.serve _ _).via _) _
  exact ⟨robber_calls, e ▸ sworn_winnable Y C C' Q ν⟩

end RobustTables.Witness
