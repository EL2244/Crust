import Refine.GraupelKeygen.Statement.Reading
/-! # What the steps of honest parties give together -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Finset Common _root_.Moulin Refine.MoulinUnaided.Wire
open _root_.MoulinUnaided (Held group el)
open _root_.Graupel (ZQ)
open Refine.GraupelReshare (limbBytes)

/-- An uploader's points lie on one polynomial of degree below T with the dealt value at 0, and its streams are points. -/
def Deals : Prop := ∀ U (s : Late) f k, s.com.Valid U → s.ch.place < s.com.N → ∃ p : Polynomial ZQ, p.degree < s.com.T ∧
  p.eval 0 = dealt f k ∧ ∀ j < s.com.N, p.eval ((j + 1 : ℕ) : ZQ) = s.dealing U f (j + 1) k ∧
    (s.com.Streamed s.ch.place j → s.dealing U f (j + 1) k = s.stream U false s.ch.place j k)
/-- An uploader a and another party b hold one pair key, sid and digest. Then what b adds for a, a stream or the point that
came less its pad, is a's point for b. -/
def Lands : Prop := ∀ U (a b : Late) f, a.com.Valid U → b.com = a.com → a.ch.place < a.com.N → b.ch.place < a.com.N →
  a.ch.place ≠ b.ch.place → b.ch.key a.ch.place = a.ch.key b.ch.place → b.ch.sid = a.ch.sid → b.ch.dg = a.ch.dg →
  let i := a.ch.place; let j := b.ch.place; let y := limbBytes 15420 (a.dealing U f (j + 1) + a.stream U true i j)
  Fits (formsQ 15420) y ∧ ∀ k < 15420, a.dealing U f (j + 1) k = if a.com.Streamed i j then b.stream U false i j k else
    ofLimbs (fun l => ((read (formsQ 15420) y).getD l []).getD k 0) - b.stream U true i j k
/-- On rows and on t, the masks of a claim join to 0 modulo its prime. -/
def Joins : Prop := ∀ f, ∀ c < 188, ((∑ j ∈ range (target c).digits, 3 ^ j * digitMask f c j : ℤ) : ZMod (target c).p) = 0
/-- Let N parties agree on the public values and the returned forms, with one least party, and let their rows sum to rows
with the keys Δ and Δ' and the values m and m'. Then their shares of a form sum to the form on z = m + shift, and their shares of
the check value K6 sum to the keys times the weighted errors of the returned forms and coins. -/
def Binds : Prop := ∀ U N (s : Fin N → Late) (v : Public) (forms : List Fp) Δ (Δ' : Fin 16 → F) (m : Fin At.long → Fp)
  (m' : Fin 16 → Fin 3 → Fp), (∀ j, (s j).pub = v ∧ (s j).forms = forms) → ∑ j, (s j).one = 1 →
  ∑ j, (s j).rows.1.held (s j).least 0 = Held.whole Δ (fun i => el (m i)) →
  (∀ r, ∑ j, (s j).rows.2.held (s j).least r = Held.whole (Δ' r) fun k => el (m' r k)) →
  let z (i : ℕ) := m (.ofNat _ i) + v.shift i
  let w := group fun i : Fin (3 * 5390) => U.forms v.sid (v.coin 3) i
  (∀ f, ∑ j, (s j).share U f = v.form U z 1 f) ∧
  ∑ j, (s j).checkShare U = Δ * ∑ f ∈ range 5390, w f * el (v.form U z 1 f - forms.getD f 0) +
    ∑ r, Δ' r * (coords.symm (m' r) - group (chunk 48 v.omega 0) r)
/-- The coordinator takes the form of each message that a party sends in rounds 23 to 32. Once all messages have come, each
reply has the form that its party asks. -/
def Carries : Prop :=
  let Taken (c : Committee) (r j : ℕ) (m : Bytes) := (Open.take ⟨c, r, fun _ => none⟩ j m).isOk
  (∀ O U (ch : Chan) coins rows masks (c : Committee) hk m, c.Valid U → ch.party → ch.parties = first c.N → ch.place < c.N →
    (Late.begin O ch coins rows masks c hk).1 = .send m → Taken c 23 ch.place m) ∧
  (∀ O U s st y, LateIs U s st → (∀ m st', st.step O U y = .ok (.send m, some st') → Taken st.com st'.round st.ch.place m) ∧
    ∀ z o, st.step O U y = .ok (.store z, o) → Taken st.com 32 st.ch.place z.sent) ∧
  ∀ U (g : Open), g.com.Valid U → 23 ≤ g.round → g.round ≤ 32 → g.owing = [] →
    (∀ j y, g.came j = some y → Fits (g.own j ++ g.middle j ++ [.bytes g.points]) y) → ∀ j < g.com.N, let y := g.common ++ g.apart j
    if g.round = 24 ∨ g.round = 26 then
      let fs := (ofUploaders g.round).map (·.summed g.com.T) ++ (ofAll g.round).flatMap (·.common (first g.com.N))
      Fits fs (y.take (len fs)) ∧ y.length = len fs + if g.round = 24 then pointBytes * #{i ∈ range g.com.T | g.com.Travels i j} else 0
    else (land (ofAll g.round) (first g.com.N) j y).isSome
end Refine.GraupelKeygen
