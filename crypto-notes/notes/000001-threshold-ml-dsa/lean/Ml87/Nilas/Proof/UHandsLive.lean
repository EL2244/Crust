import Ml87.Nilas.Proof.UHandsRel
import Ml87.Nilas.Proof.Steps.LateRel
-- A copy of `Nilas.Proof.UHandsLive` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: run `u` against its signer, and the relation of the two desks -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

/-- A pad that the box may give for a digest under a label: one that it knows, or the table's if it knows none. -/
def PadOK (g : Table P I) (b : Box P U) (x : Label) (d : Dig) (p : x.Pd P.b) : Prop :=
  ⟨x, d, p⟩ ∈ b.known ∨ ((∀ p', ⟨x, d, p'⟩ ∉ b.known) ∧ p = padAt g x d)
/-- The challenge of a session whose other places give `pads` and whose own place gives `pd`. -/
def chWith (g : Table P I) (A : Mat) (o : Opened) (place : ℕ) (β : Binding P.b) (pads : ℕ → Dig → Pad P.b) (pd : Pad P.b) :
    Fin 256 → ℤ :=
  chAt (bare g) β.mu (steered P.R A (dec (β.sum - othersOf pads o.S β.ds β.g place - rot (turn β.g place) pd)))
/-- Run `u` beside the box and signer `u`. `key` and `slots` are the right desk's key and slots of run `u`; `D` holds the
answered slots. -/
structure LiveU (g : Table P I) (u : ℕ) (a : Rho × Mat) (r : Run I.PK P.b) (b : Box P U) (key : Option (Vec 8 Fq))
    (slots : ℕ → ℕ) (mus : ℕ → Option Bytes) (st : ShortLived.State (signer P)) (D : Finset ℕ) : Prop where
  closed : r.opened = none → Holds b u 0 ⟨.share r.h r.i, r.cm, shareBody b u, P.share, image a.2⟩ ∧ st.t = none ∧
    r.key = none ∧ key = none
  opened : ∀ o, r.opened = some o → o.ds[r.place o.S]? = some r.cm ∧ st.s = r.s ∧ st.r = turn o.r (r.place o.S) ∧
    (∀ x ∈ o.S.zip o.ds, (Label.share r.h x.1, x.2) ∈ b.noted) ∧
    ∃ pd pads, ⟨.share r.h r.i, r.cm, pd⟩ ∈ b.known ∧
      (∀ x ∈ o.S.zip o.ds, x.1 ≠ r.i → PadOK g b (.share r.h x.1) x.2 (pads x.1 x.2)) ∧
      st.t = some (o.sum - othersOf pads o.S o.ds o.r (r.place o.S) - rot (turn o.r (r.place o.S)) pd) ∧ key = st.t ∧
      ∀ t, r.key = some t → st.t = some t
  nonces : ∀ n e, r.nonces n = some e → n < r.made ∧ ∃ o, r.opened = some o ∧
    (e.bound = none → Holds b u (n + 1) ⟨.nonce o.kid r.i, e.cm, nonceBody b u n, P.nonce, fun y => enc P.b (image a.2 y)⟩) ∧
    ∀ β, e.bound = some β → β.ds[r.place o.S]? = some e.cm ∧ slots n < r.count ∧ slots n ∉ D ∧
      (∀ x ∈ o.S.zip β.ds, (Label.nonce o.kid x.1, x.2) ∈ b.noted) ∧
      ∃ pd pads, ⟨.nonce o.kid r.i, e.cm, pd⟩ ∈ b.known ∧
        (∀ x ∈ o.S.zip β.ds, x.1 ≠ r.i → PadOK g b (.nonce o.kid x.1) x.2 (pads x.1 x.2)) ∧
        st.sessions (slots n) = some ⟨β.mu, chWith g a.2 o (r.place o.S) β pads pd, e.y.1, turn β.g (r.place o.S)⟩
  inj : ∀ n n' e e', r.nonces n = some e → e.bound ≠ none → r.nonces n' = some e' → e'.bound ≠ none →
    slots n = slots n' → n = n'
  unused : ∀ k, r.count ≤ k → st.sessions k = none
  light : ∀ k e, st.sessions k = some e → Light e.c
  ledger : D ⊆ range r.count ∧ #D = r.answered ∧ ∀ j, ∑ i ∈ D, ((st.sessions i).elim worst fun e => charge e.c j) ≤ r.ledger j
  early : r.key = none → r.count = 0
  recorded : ∀ n e β, r.nonces n = some e → e.bound = some β → mus (slots n) = some β.mu

/-- The box's commitments: a deferred one belongs to a run of the group, under that run's own label; any other holds its
secret and its pad is known. -/
def Made (d : Desk P I U) : Prop := ∀ h x dg body p f, d.b.made h = some ⟨x, dg, body, p, f⟩ →
  (∃ r, d.s.2.runs h.1.val = some r ∧ d.InGroup h.1.val ∧ (x = .share r.h r.i ∨ ∃ o, r.opened = some o ∧ x = .nonce o.kid r.i)) ∨
    ∃ w, p = PMF.pure w ∧ ⟨x, dg, body - f w⟩ ∈ d.b.known

/-- **The relation.** The desks agree but for run `u`'s secrets, its key and slots; the signers agree from `u + 1` on; and
run `u` is live against signer `u` at the table of the points set so far. -/
structure Same (n u : ℕ) (γ : (z : All P I) → All.Ans P I z) (dL dR : Desk P I U) (tL tR : Signers P) : Prop where
  held : dL.s.1 = dR.s.1
  matrix : tL.1 = dL.s.1.1 ∧ tR.1 = dL.s.1.1
  state : dL.s.2.keys = dR.s.2.keys ∧ dL.s.2.corrupt = dR.s.2.corrupt ∧ dL.s.2.next = dR.s.2.next ∧ dL.s.2.log = dR.s.2.log
  runs : ∀ ℓ, ℓ ≠ u → dL.s.2.runs ℓ = dR.s.2.runs ℓ
  runU : (dR.s.2.runs u).map wipe = (dL.s.2.runs u).map wipe
  box : dL.b = dR.b
  grp : dL.grp = dR.grp
  keys : ∀ ℓ, ℓ ≠ u → dL.keys ℓ = dR.keys ℓ
  slots : ∀ ℓ, ℓ ≠ u → dL.slots ℓ = dR.slots ℓ
  mus : dL.mus = dR.mus
  fair : dL.flag = .fair ∧ dR.flag = .fair
  table : tL.2.table = tR.2.table
  many : tL.2.next = tR.2.next ∧ tL.2.shifts = tR.2.shifts ∧ ∀ ℓ, u < ℓ → tL.2.slots ℓ = tR.2.slots ℓ
  early : dL.grp = none → dL.s.2.runs u = none
  group : ∀ g, dL.grp = some g → g ∈ groups n ∧ ∃ r, dL.s.2.runs u = some r ∧ g = (r.p, rank r.L r.i)
  made : Made dL
  keyed : ∀ ℓ r, dL.s.2.runs ℓ = some r → r.L.key r.i = (dL.s.2.keys[r.p]?).map (·.1)
  twins : ¬ Twins dL.s.2
  signer : ∃ st, tR.2.slots u = some (.real st) ∧
    (dL.s.2.runs u = none → st.t = none ∧ (∀ k, st.sessions k = none) ∧ dR.keys u = none) ∧
    ∀ r, dL.s.2.runs u = some r → ∃ D, LiveU (tableOf γ tL.2.table) u dL.s.1.1 r dL.b (dR.keys u) (dR.slots u) (dR.mus u) st D
  targets : ∀ ℓ, u < ℓ → (∀ st, tR.2.slots ℓ ≠ some (.real st)) ∧
    (∀ p t ss, tR.2.slots ℓ = some (.sim p t ss) → ∀ key, dR.keys ℓ = some key → t.map (·.1) = some key) ∧
    (∀ r key, dR.InGroup ℓ → dR.s.2.runs ℓ = some r → r.key = some key → dR.keys ℓ = some key ∧ r.opened ≠ none)
  alive : ∀ r, dL.s.2.runs u = some r → u < dL.s.2.next ∧ r.p ∉ dL.s.2.corrupt
  fresh : ∀ ℓ, dL.s.2.next ≤ ℓ → dL.s.2.runs ℓ = none
  count : dL.s.2.keys.length = n
  used : ∀ h ∈ dL.b.used, ∃ r, dL.s.2.runs h.1.val = some r ∧ h.2.val ≤ r.made
  good : dL.s.2.Good
  written : ∀ x n dg pd, dL.b.cells (x, n) = some (dg, pd) → ⟨x, dg, pd⟩ ∈ dL.b.known
end Nilas.U.Hands
