import Refine.ChainFields.Statement
/-! # One seed and one leader for a view, and what a field releases

OneSeed bounds the chance that the translated test passes two seeds for one view under one final table of the session's game. Bare and Releases state three tests of the side half on the translated calls:
the epoch, the empty certificate on a view with no seed, and the keys that a field holds. The elector reads the seed of a
certificate that passed (src/elector.rs, which is not translated). That a table which the chain names is final in the game is not claimed. -/
noncomputable section
namespace Refine.ChainFields
open Aeneas Aeneas.Std Aeneas.Std.WP chain_fields Spec Classical
open Common (Bytes)

section
open Refine.Seed Refine.Seed.Bridge _root_.Seed.Session _root_.Seed.Session.Real
variable {st : varve.setup.Setup} {Pr G Col : Type} {A : Kinds} {k : ℕ} {w : Frame (Session.model st) Pr A Key G Col k}
  (ct : A.Ct → List ℕ) (z : Draws w Dig Key) (σ : State w Dig)

/-- At a node that holds the table x, the certificate c passes on the view with a seed, and H(pad; ·) was asked on its keys,
as a verifier's call asks it. -/
def Bears [Ext] (t : Tab w Dig) (x : varve.table.Table) (epoch : U64) (members : Usize) (view : U64) (c : votes.Certificate) :
    Prop :=
  (∃ h e v, votes.Side.verify ⟨epoch, members, .Table ⟨⟨⟨st⟩, x⟩⟩ h⟩ e view c = .ok (some (some v))) ∧
  ∀ (voters : alloc.vec.Vec U16) (fields : alloc.vec.Vec (alloc.vec.Vec U8)),
    varve.setup.set_of c.voters.to_slice 0#usize st.n = .ok (some voters) →
    votes.Prepared.cut ⟨⟨st⟩, x⟩ voters.deref c.fields = .ok (some fields) → ∀ i < voters.length,
    ∀ J ∈ decodeField st x.head voters.val[i]! fields.val[i]!.val, ∀ h ∈ J.1,
      (t.run, (Session.model st).row (v64 view.val), pt voters.val[i]!, h, J.2 h) ∈ σ.asked

variable [Fintype Pr]
/-- Two certificates with different seeds pass on one view, at nodes that hold one final table under the same outside calls, epoch
and size of committee. -/
def TwoSeeds : Prop := ∃ (X : Ext) (O : Calls) (t : Tab w Dig), ∃ x x' epoch members view c c',
  Final O ct z σ X.toVarveKeys.toExt t x ∧ Final O ct z σ X.toVarveKeys.toExt t x' ∧
  Bears σ t x epoch members view c ∧ Bears σ t x' epoch members view c' ∧ c.seed ≠ c'.seed
end

open Refine.Seed Refine.Seed.Bridge _root_.Seed.Session _root_.Seed.Session.Real in
/-- **One seed for a view.** In the session's game with a real KEM and real digests, under the premises of Bridge.Bounds,
TwoSeeds has at most the bound for OtherOpening and one more term for collisions and for the KEM. -/
def OneSeed : Prop := ∀ st, SetupOk st → ∀ (Pr G Col L Sd Cn EK DK Ct : Type) (k : ℕ) [Fintype L] [Fintype EK] [Fintype Ct]
  [Fintype Pr] [Fintype G] [Nonempty G] [Fintype Col] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  (w : Frame (Session.model st) Pr (kinds L Sd Cn EK Ct) Key G Col k) (kem : _root_.Seed.Kem Sd Cn EK DK Ct Key)
  (ct : Ct → List ℕ) N B ε η γ,
  w.base.low = Session.low → (∀ c, (ct c).length ≤ 1568) → w.Ok N B ε η → Spread kem γ → 2 * N < Fintype.card F →
  Fintype.card Dig ≤ Fintype.card (Point (Session.model st) w.τ) → Fintype.card Dig ≤ Fintype.card (Col → F) →
  ∀ real (𝒜 : Common.Prog (KCall w Dig) (KCall.Reply Key) Unit) (q c n l : ℕ), 𝒜.Calls (fun _ => true) q →
    𝒜.Calls (· matches .game (.round ..)) c → 𝒜.Calls (· matches .game (.hashPad ..)) n →
    𝒜.Calls (· matches .game (.hashWeigh ..)) l →
      kPlay real kem 𝒜 (fun _ _ z σ => TwoSeeds ct z σ) ≤
        (n + Fintype.card Pr * Fintype.card (Session.Rows st) * N ^ 2) * ε + 2 * Frame.split (Pr := Pr) N B η l +
          3 * (collide Dig N q c + added real kem N q c γ 𝒜)

/-- With a seed the leader depends on the seed and the size of the committee alone. -/
def OneLeader : Prop := ∀ e e' view view' seed n, votes.elect e view (some seed) n = votes.elect e' view' (some seed) n

/-- A certificate passes only in the epoch of the half. On a half that tests, it passes with no opened value just if the
view has no seed and the certificate is empty, and it bears just the seed that was opened. -/
def Bare [Ext] : Prop := ∀ s S, Is s S → ∀ epoch view c, votes.Side.verify s epoch view c ⦃ r =>
  (r.isSome → epoch = s.epoch) ∧
  (¬S.Stored → (r = some none ↔ epoch = s.epoch ∧ S.table view.val = none ∧ toCert c = {})) ∧
  (¬S.Stored → ∀ o ∈ r, c.seed = o.map (·.1)) ⦄

/-- A field leaves only in the epoch of the half. It is the field of its view, with no keys or, on a view with a seed, with
the voter's keys for this view. Sides says when a field leaves. -/
def Releases [Ext] : Prop := ∀ s S, Is s S → ∀ size voter own epoch view, Owns s voter own →
  votes.Side.sign s size voter epoch view ⦃ r => ∀ b ∈ octets r, epoch = s.epoch ∧
    ∃ keys, field size.val view.val keys = some b ∧
      (keys = [] ∨ (S.table view.val).isSome ∧ own view.val = some keys) ⦄

def Pinned : Prop := OneLeader ∧ (Words64 → ∀ _ : Ext, Bare ∧ Releases)

end Refine.ChainFields
