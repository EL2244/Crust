-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Same.Hashed
import Refine.Flat203.Proof.Same.LinkHeld
/-! # The link beside the sums over keys -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_203
open Aggregate.Flat (Digested)
variable [X : Ext] {c : Ctx} {a k k' : ℕ} {tr : Reader} {s : St c} {m : Prop}

theorem linked_spec {R : Type} (rn : run.Runner R) (u : R) {dig : Bool} {S : Digested} {x : Points Fq Fp} {pts : primes.Rounds}
    {start : Fp → Fp} {st : statement.held.Statement} (h : Rep c a k tr s m) (hst : StIs st dig S)
    (hx : RoundsIs pts S.n 4 dig start x) (hg : GrindOk st.pin.grind_roots.val) (hg0 : st.pin.grind_roots.val ≠ 0)
    (hk : k' + wE * 2 ≤ cap) {r : core.result.Result primes.held.Sides Refusal} (hr : primes.held.sides rn st pts u = ok r) :
    held.linked rn tr st pts u ⦃ o => match r with
      | .Ok sd => Agrees (Rep c a k') m (fun p l => LinkIs p.1 dig S x l ∧ p.2 = sd) o.1 o.2
          ((tape c).link (A.d + if dig then B.d else 0) S.r S.wide st.pin.grind_roots.val dig s)
      | .Err _ => ∃ e, o.1 = .Err e ⦄ := by
  unfold held.linked
  refine WP.spec_bind hst.slots_spec fun i hi => ?_
  refine WP.spec_bind (hst.pin.shape_spec i hi) fun sh hsh => ?_
  refine WP.spec_bind (link_rounds_spec rn u _ h hsh hst.pin.sizes hx hg hg0 hk) ?_
  rintro ⟨r₀, tr'⟩ h1
  simp only [hr, paired_eq, bind_tc_ok]
  rcases r₀ with lk | e <;> rcases r with sd | e' <;> refine (WP.spec_ok _).2 ?_
  · obtain ⟨y, s', m', e, h2, h3⟩ := Agrees.ok.1 h1
    exact Agrees.ok.2 ⟨y, s', m', e, ⟨h2, rfl⟩, h3⟩
  · exact ⟨_, rfl⟩
  · exact Agrees.err.2 (Agrees.err.1 h1)
  · exact ⟨_, rfl⟩

end Refine.Flat203.Code
