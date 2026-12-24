import Refine.StatelessKeygen.Witness.LoadsText
import Refine.StatelessKeygen.Witness.Reach
import Refine.StatelessKeygen.Proof.RoundTrip
/-! # The signer takes the keys that key generation stores -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Classical nunatak_stateless Named
open Refine.Stateless (Words64 Gives)

/-- new, an answer to a Repair and finish leave a party that holds a pair key, whose pair keys and names are not zero, and
whose stored keys the signer takes. -/
def LoadsMet : Prop := Words64 → ∃ X E u sk f x rq b x' d x'' p c y, @Laws X E.toCalls ∧
  @keygen.Party.new X 0#usize u sk f = ok (.Ok x) ∧ @keygen.Party.answer X x rq = ok (.Ok b, x') ∧
  @keygen.Party.finish X x' d = ok (.Ok (), x'') ∧ Holds E x'' p ∧ (∃ g ∈ p.final, ∃ i, (E.signingPair p.disk g i).isSome) ∧
  (∀ g ∈ p.final, ∀ i, ∀ key ∈ E.signingPair p.disk g i, key ≠ zeros 32 ∧ E.pairName p.disk g i ≠ zeros 64) ∧
  @keygen.Party.stored X x'' = ok (some c) ∧ @party.Party.decode X.toSigning c.val.deref = ok (.Ok y)
theorem loadsMet (h : Claim) : LoadsMet := fun w => by
  have t := roundTrips_hold
  have all := @And.right _ _ (h w) outsideN callsN lawsN
  have steps {x p} (g : Holds envN x p) : @Steps outsideN envN x p := all.2.2.2 _ _ x p g
  obtain ⟨u, e, s⟩ := exPurpose
  obtain ⟨sk, -, k⟩ := exSlice [] (by simp)
  obtain ⟨r, run, g⟩ := spec_imp_exists (@Starts.new outsideN _ _ _ _ (all.2.2.1 0#usize u sk s k) (arr 32#usize 0))
  rw [e, show (0#usize : Usize).val = 0 from rfl, Named.drawn] at g
  obtain ⟨x, rfl, g⟩ := Gives.of_ok g
  obtain ⟨v, lv, ev⟩ := expands
  obtain ⟨⟨z, e⟩, me, part, f, hf, ρ, l, hl, s⟩ := Named.repaired (bytes sk.val) (zeros 64) lv
  obtain ⟨rq, eq, short⟩ := exSlice _ (repairing_length lv)
  obtain ⟨⟨y, x'⟩, run', a, g'⟩ := spec_imp_exists (@Steps.answer outsideN _ _ _ (steps g) rq short)
  have e' : (envN.request (fresh (bytes sk.val) (zeros 64)) (repairing v)).1 = .ok z := e
  simp only [eq, Setting.answer, t.request _ (repairing_whole lv), e', Except.map] at a g'
  obtain ⟨b, rfl, -⟩ := Gives.of_ok a
  obtain ⟨a, st, fin, me', parts⟩ := Named.noted t hf hl (by rw [s]; rfl) (ρ ▸ ev)
  obtain ⟨d, ed, -⟩ := exSlice (Delivery.bytes ⟨[], [], true⟩) (by simp [Delivery.bytes, Sigs.bytes, counted, bit])
  obtain ⟨⟨y, x''⟩, run'', a', g''⟩ := spec_imp_exists (@Steps.finish outsideN _ _ _ (steps g') d)
  rw [ed] at a' g''
  obtain ⟨_, rfl, -⟩ := Gives.of_ok (a ▸ a')
  obtain ⟨c, run₃, ec⟩ := spec_imp_exists (@Steps.stored outsideN _ _ _ (steps g''))
  obtain ⟨c, rfl⟩ : ∃ y, c = some y := Option.isSome_iff_exists.1 (by rw [← Option.isSome_map, ec]; exact st)
  obtain ⟨y, loaded⟩ := @Steps.loads outsideN _ _ _ (steps g'') c run₃ fun g _ i => not_zero _ g i
  refine ⟨outsideN, envN, u, sk, _, x, rq, b, x', d, x'', _, c, y, lawsN, run, run', run'', g'', ⟨f, fin, 1, ?_⟩,
    fun g _ i => not_zero _ g i, run₃, loaded⟩
  rw [Setting.signingPair, Setting.pairKey, Setting.partsOf, Option.isSome_map, Option.isSome_map]
  rw [if_neg fun n => absurd (n.trans (me'.trans me)) (by decide), Option.isSome_map]
  exact (congrFun parts 1) ▸ part

end Refine.StatelessKeygen.Witness
