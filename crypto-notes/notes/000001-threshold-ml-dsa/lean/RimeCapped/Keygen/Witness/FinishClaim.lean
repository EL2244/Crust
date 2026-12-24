import RimeCapped.Statement.Keygen.Signer
/-! # Witness: honest key generation finishes

The ceremony is a program on the steps of Protocol, and no claim ties it to the moves of the game. The conditions of Ends are asked at all inputs, so a random table
seldom meets them, and no rate of success follows. -/
noncomputable section
namespace RimeCapped.Keygen.Finish
open Classical Finset Function Common
variable {G : Setting} {T : Signer G} {α : Type}

/-- All parties run their code, and the whole fails if one of them fails. -/
def every (f : Party G → Y T α) : Y T (Party G → α) := do
  let v ← OptionT.lift (each G.n fun i => (f i).run)
  need (if h : ∀ i, (v i).isSome then some fun i => (v i).get (h i) else none)
/-- All parties take one step of their runs. -/
def turn (p : Description G) (seed : Party G → Key) (a : Party G → Option (Run G)) (r : Party G → Reply G) :
    Y T (Party G → Message G × Option (Run G)) := every fun i => do (← need (a i)).step p (seed i) i (r i)
/-- Rounds 2 to 4, the certification and Recover, with a coordinator that passes all messages on. It takes the view and the public values from j₀. -/
def rounds (p : Description G) (seed : Party G → Key) (j₀ : Party G) (m₁ : Party G → Message G × Run G) : Y T (Party G → Group G × Held G) := do
  let e₁ ← every fun i => need (match (m₁ i).1 with | .one e => some e | _ => none)
  let m₂ ← turn p seed (fun i => some (m₁ i).2) fun _ => .one e₁
  let e₂ ← every fun i => need (match (m₂ i).1 with | .two e => some e | _ => none)
  let m₃ ← turn p seed (fun i => (m₂ i).2) fun _ => .two e₂
  let e₃ ← every fun i => need (match (m₃ i).1 with | .three e x _ => some (e, x) | _ => none)
  let m₄ ← turn p seed (fun i => (m₃ i).2) fun i => .three (fun j => (e₃ j).1) fun j =>
    (e₃ j).2[(above j).idxOf i]?.getD ((G.W.kem.enc (e₂ j).1.ek 0).1, [])
  let e₄ ← every fun i => need (match (m₄ i).1 with | .four e => some e | _ => none)
  let m₅ ← turn p seed (fun i => (m₄ i).2) fun _ => .four e₄
  let e₅ ← every fun i => need (match (m₅ i).1 with | .certification V P x => some (V, P, x) | _ => none)
  every fun i => recover p (seed i) i ⟨(e₅ j₀).1, (e₅ j₀).2.1, fun j => (e₅ j).2.2⟩
/-- A whole key generation among honest parties. -/
def ceremony (p : Description G) (seed : Party G → Key) (j₀ : Party G) : Y T (Party G → Group G × Held G) :=
  every (fun i => start p (seed i) i) >>= rounds p seed j₀

/-- The results that code can give on the table τ. -/
def Gives (τ : (z : Ora T) → z.Ans) (q : Y T α) (o : Option α) : Prop := o ∈ (fixed τ q.run).support
/-- Under the identity key of x, the digest m gets a signature in the context c that verifies. -/
def Signs (G : Setting) (x : Key) (c : String) (m : Dig) (rnd : Key) : Prop :=
  ∃ s ∈ G.W.identity.sign (G.W.identity.gen x).2 (context c) m.bytes rnd, G.W.identity.verify (G.W.identity.gen x).1 (context c) m.bytes s
/-- The encapsulation key of d is valid, and its ciphertext on the coins m decapsulates. -/
def Opens (G : Setting) (d : Dig) (m : Key) : Prop := let K := G.W.kem
  K.valid (K.gen d).1 ∧ K.dec (K.gen d).2 (K.enc (K.gen d).1 m).1 = (K.enc (K.gen d).1 m).2
/-- The identity scheme and the key encapsulation work at the keys, digests and coins that the table τ holds. They may fail elsewhere. -/
structure Works (τ : (z : Ora T) → z.Ans) : Prop where
  round : ∀ x V k j e σ V', Signs G (τ (.h (.identity x))) "round" (τ (.h (.round V k j e))) (τ (.h (.draw σ V' .sig)))
  certify : ∀ x gid j b σ V, Signs G (τ (.h (.identity x))) "certify" (τ (.h (.certify gid j b))) (τ (.h (.draw σ V .sig)))
  opens : ∀ σ V σ' V' j ek, Opens G (τ (.h (.draw σ V .kem))) (τ (.h (.draw σ' V' (.m j ek))))
/-- Each search finds a piece, no opening or pad of images is zero, and no pad of a box begins with a zero byte. -/
structure Clean (τ : (z : Ora T) → z.Ans) : Prop where
  finds : ∀ x sid C, ¬ Gives τ (piece x sid C) none
  opening : ∀ rs V, τ (.h (.dealDraw rs (.opening V))) ≠ 0
  pads : ∀ V i si k, (τ (.h (.image V i si))).2 k ≠ 0
  box : ∀ x mac, (B.bytes (τ (.h (.box x mac)))).head? ≠ some 0

/-- On each table, a run that ends leaves all parties with one group, whose vector t is the image of the sum of the key parts of their pieces. -/
def Agrees : Prop := ∀ (ρ : Row) S W (D : Draws ρ) (τ : (z : Ora (signer S W D)) → z.Ans) p seed j₀ m, Gives τ (ceremony p seed j₀) (some m) →
  ∃ g, (∀ i, (m i).1 = g ∧ (m i).2.i = i) ∧ g.key = image g.A (∑ i, whole ((m i).2.E (rest S W i)))
/-- On a clean table at whose values the primitives work, each run on a description of the parties' own identity keys ends, and each party holds a piece
that a search found and that passed the key check. -/
def Ends : Prop := ∀ (ρ : Row) S W (D : Draws ρ) (τ : (z : Ora (signer S W D)) → z.Ans) (p : Description (setting S W)) seed j₀, Works τ → Clean τ →
  (∀ i, p.keys i = (W.identity.gen (τ (.h (.identity (seed i))))).1) → ∀ o, Gives τ (ceremony p seed j₀) o → ∃ m ∈ o, ∀ i, ∃ x sid y,
    Gives τ (piece x sid (rest S W i)) (some (y, (m i).2.E (rest S W i))) ∧ ∃ s ∈ y.2, ρ.check ((m i).2.E (rest S W i)) s
/-- The primitives work at a few inputs: distinct identity keys of the parties each sign one digest in each of the two contexts, one ciphertext
decapsulates, and under one key F gives a piece that passes the key check. -/
structure Once (G : Setting) : Prop where
  signs : ∃ x : Party G → Key, Injective (fun i => (G.W.identity.gen (x i)).1) ∧ ∃ m m' rnd, ∀ i, Signs G (x i) "round" m rnd ∧ Signs G (x i) "certify" m' rnd
  opens : ∃ d m, Opens G d m
  finds : ∃ key lab lab', ∃ E ∈ G.draw (G.W.prf.use key (.piece lab)), G.check E (G.samples (G.W.prf.use key (.check lab')))
/-- For all primitives that work at these inputs, the premises of Ends hold at a description with distinct keys and a table with values that the oracles can
give. The table in the proof repeats the inputs, so all parties have one encapsulation key and one piece. Toy primitives work at such inputs for up to 256 parties, if
some strings give a piece that passes the check on the samples of some tape. -/
def Met : Prop := ∀ (ρ : Row) (S : Samplers ρ) (D : Draws ρ),
  (∀ W, Once (setting S W) → ∃ (τ : (z : Ora (signer S W D)) → z.Ans) (p : Description (setting S W)) (seed : Fin ρ.T → Key), Works τ ∧ Clean τ ∧
    (∀ i, p.keys i = (W.identity.gen (τ (.h (.identity (seed i))))).1) ∧ Injective p.keys ∧ ∀ z, τ z ∈ z.law.support) ∧
  ∀ C h a b, ρ.T ≤ 256 → (∃ x, ∃ E ∈ S.piece x, ∃ t : Tape, ρ.check E fun s => S.pair (t (.ofNat _ s))) →
    ∃ I K F, Once (setting S ⟨C, h, I, K, F, a, b⟩)
end RimeCapped.Keygen.Finish
