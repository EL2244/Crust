import Rime.Reasons.Statement
import Rime.Proof.Top
import Rime.Reasons.Proof.All
import Rime.Reasons.Proof.Formulas
import Rime.Reasons.Proof.AnyReason
import Rime.Reasons.Proof.ShownNumbers
import Rime.Reasons.Proof.Trims
/-! # Rime with reasons: from the claims of the proof to those of the statement -/
noncomputable section
namespace Rime.Reasons
open Classical Finset Function Common

theorem numbers : Numbers := fun ρ hρ W U i w k δ d p c g weak A qH qM calls moves => by
  obtain ⟨a, b⟩ := claims.2.2.2.2.2.2.2.2 ρ hρ W U i p.fit ⟨c.runs, c.offers, c.commits, c.sessions⟩ (.hedged δ d) checks k weak qH qM w A g
    (Or.inl rfl) p.counts p.wired calls moves
  refine ⟨(a (fun h => advantages (W := Model.counting W h) weak U i (innerAt h A) (unit ρ qH qM)
      (hedgedSum (W := Model.counting W h) d (innerAt h A)))
    fun h _ => covers_hedged (W := Model.counting W h) d weak U i _ _).trans (sum_congr rfl fun h _ => ?_).le,
    (b _ (covers_hedged d weak U i (direct A) _)).trans (side_added δ d weak U i _ _ _).le⟩
  exact side_added (W := Model.counting W h) δ d weak U i _ _ _
theorem numbersNamedRnd : NumbersNamedRnd := fun ρ hρ W U i w k p c weak A qH qM calls moves => by
  obtain ⟨a, b⟩ := claims.2.2.2.2.2.2.2.2 ρ hρ W U i p.fit ⟨c.runs, c.offers, c.commits, c.sessions⟩ .named checks k weak qH qM w A trivial
    (Or.inl rfl) p.counts p.wired calls moves
  refine ⟨(a (fun h => advantages (W := Model.counting W h) weak U i (innerAt h A) (unit ρ qH qM) (namedRndTerms (innerAt h A)))
    fun h _ => covers (W := Model.counting W h) weak U i _ _).trans (sum_congr rfl fun h _ => ?_).le,
    (b _ (covers weak U i (direct A) _)).trans ((add_zero _).trans (side_eq weak U i _ _ _)).le⟩
  exact (add_zero _).trans (side_eq (W := Model.counting W h) weak U i _ _ _)
theorem classicalBound : ClassicalBound := fun ρ hρ W U i w k δ s p g y ok weak A qH qM calls moves =>
  (((claims.2.2.2.2.2.2.1.2.1 ρ hρ W U i y p.fit ok (.hedged δ s) checks k weak (Gains.counted qH) qM g (Or.inl rfl) p.counts).2 w
    p.wired).2.1 A ⟨qH, rfl, calls⟩ moves).2
theorem numbersShown : NumbersShown := fun ρ hρ W U i w k p c weak A qH qM calls moves => by
  have H (m) (om) := Tops.shown_closed hρ p.fit ⟨c.runs, c.offers, c.commits, c.sessions⟩ (m := m) om (x := checks) (Or.inl rfl)
    p.counts weak p.wired calls moves
  refine ⟨fun δ d g => ?_, ?_⟩
  · obtain ⟨a, b⟩ := H (.hedged δ d) g
    refine ⟨(a (fun h => advantages (W := Model.counting W h) weak U i (Shown.fromBoth (moved h A)) (unit ρ qH qM)
        (hedgedSum (W := Model.counting W h) d (Shown.fromBoth (moved h A))))
      fun h _ => covers_hedged (W := Model.counting W h) d weak U i _ _).trans (sum_congr rfl fun h _ => ?_).le,
      (b _ (covers_hedged d weak U i (Shown.fromBoth A) _)).trans (side_added δ d weak U i _ _ _).le⟩
    exact side_added (W := Model.counting W h) δ d weak U i _ _ _
  · obtain ⟨a, b⟩ := H .named trivial
    refine ⟨(a (fun h => advantages (W := Model.counting W h) weak U i (Shown.fromBoth (moved h A)) (unit ρ qH qM)
        (namedRndTerms (Shown.fromBoth (moved h A))))
      fun h _ => covers (W := Model.counting W h) weak U i _ _).trans (sum_congr rfl fun h _ => ?_).le,
      (b _ (covers weak U i (Shown.fromBoth A) _)).trans ((add_zero _).trans (side_eq weak U i _ _ _)).le⟩
    exact (add_zero _).trans (side_eq (W := Model.counting W h) weak U i _ _ _)
theorem numbersForRules : NumbersForRules := fun ρ hρ W U i w k p c D g fit weak A qH qM calls moves => by
  obtain ⟨e, n, -⟩ := ((anyReason ρ hρ W).2 w p.wired).2.1 D g _ fit
  obtain ⟨n, q, -⟩ := n A qM moves
  have b := numbersShown ρ hρ W U i w k p c weak _ qH qM (fun vk => Law.calls_mono (q qH calls vk) (by omega)) n
  simpa only [e] using b
theorem quantumBound : QuantumBound := fun ρ hρ W U i w k δ s p g y ok weak F out q d h qM caps moves => by
  obtain ⟨c, -, -, n, e⟩ := trims _ _ _ _ F Sum.isLeft out q d h qM caps moves
  exact (e _ (·, 0) _).symm.trans_le
    (((claims.2.2.2.2.2.2.1.2.2 ρ hρ W U i y p.fit ok (.hedged δ s) checks k weak (Gains.quantum q d h) qM g (Or.inl rfl) p.counts).2 w
      p.wired).2.1 _ ⟨_, q, d, h, rfl, rfl, c⟩ n).2
theorem inner_sends {ρ : Row} {W : World ρ.n} {C : Whole.Coding (Model.signer ρ W)} (A : Player (Model.both C) ShownValues (Model.Output ρ W))
    {N} (n : Sends Sum.isLeft A N) : Sends Wide.mark (Shown.fromBoth A) (2 * N) := fun i => by
  have n₀ := (Shown.relayed ρ W _ _ A (Gains.counted 0) N).2.1 n
  have n₁ : Sends (Wide.Ask.isOra Whole.Ask.isOra) ((Model.toBoth C).run ((down ρ W _).run A)) (2 * N) := by
    unfold Model.toBoth
    refine ((Model.relayed ρ W).2 _ _ _ _ _ _ _ _ Sum.isLeft (Wide.Ask.isOra Whole.Ask.isOra) ?_ _ (Gains.counted 0) _).2 n₀
    rintro ((z | z) | y) <;> rfl
  rw [← one_mul (2 * N)]
  refine Model.Small.calls_run (Wide.toWide C) _ _ 1 (fun _ => trivial) (fun x s => ?_) (fun _ _ => trivial) n₁ i
  rcases x with p | ⟨(y | rho) | ⟨x, f⟩, h⟩
  exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, (h rho rfl).elim, ⟨Bool.toNat_le _, fun _ => trivial⟩]
theorem joined : Joined := by
  intro ρ W w hw F out q d h qM caps moves G read B
  obtain ⟨c, u, s, n, -⟩ := trims _ _ _ _ F Sum.isLeft out q d h qM caps moves
  obtain ⟨e, -, -, l⟩ := ((lifts ρ W).2 w hw).2.1.2 G q d h c
  have e : B.shadow = explain read G.shadow := e
  have m := (((costs ρ W).2 w hw).2.1 _ qM n).1
  refine ⟨e, (l qM s).2.1, fun enc enc' k v => (l qM s).2.2 enc enc' k (u enc v), (l qM s).1, ?_, fun j => ?_⟩
  · rw [e]; exact m
  · unfold innerAt
    refine inner_sends _ ?_
    unfold moved
    exact move_sends j _ qM m
theorem ties : Ties :=
  ⟨fun ρ W w k f weak A hw => (forgets ρ W _ _ _ checks k f weak A ((Model.steadies ρ W).2 w hw).2).1, fun _ _ C y s => sure_why C y s⟩
theorem unforgeable : Claim :=
  ⟨numbers, numbersNamedRnd, ⟨numbersShown, numbersForRules, anyReason, rules, differ⟩, Tops.own_small, classicalBound, quantumBound,
    ⟨hosts, costs, lifts, trims, joined, Shown.lifts⟩, ties, Formulas.values⟩
end Rime.Reasons
