import ExactSeeds.SlotBatch.Proof.Joined.WholePlan
/-! # The whole protocol: worlds on one table of hidden streams, beside worlds that are apart -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call KCall hiddenKeys)
open SeedEngine.Keyed (fetch)
open SeedEngine.Setup.Setting (Serves Wire Look Draw gate onNames wiredSimulator)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool)
  {P : SeedEngine.Setup.Setting} (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring)

/-- The streams of hidden keys that were read so far. -/
abbrev Hid := (y : S.E.KeyName × Y.keying.Other) → Option (Y.keying.Out y.2)
abbrev Draws (P : SeedEngine.Setup.Setting) := (z : P.Draw) → Option (Draw.Ans P z)
/-- The calls of an environment that names keys, over the engine. -/
def soil : (c : KCall Y.keying ⊕ P.Draw) → Draws P × Hid Y →
    Prog S.E.Call (Call.Ans S.E) (Two (KCall.Ans Y.keying) (Draw.Ans P) c × Draws P × Hid Y)
  | .inl (.read a x), (d, h) => (fun y => (some y.1, d, y.2)) <$>
      fetch (fun y : S.E.KeyName × Y.keying.Other => unif (Y.keying.Out y.2)) (a, x) h
  | c, (d, h) => (fun y => (y.1, y.2, h)) <$> floor Y call c d
/-- A call of set-up or engine, or a read of a stream. -/
def rooted (c : Above Y W) (u : Front Y W × Hid Y) : Prog S.E.Call (Call.Ans S.E) (c.Ans × Front Y W × Hid Y) :=
  let up := call (R := Two (Two Wire.Ans Look.Ans) (SeedEngine.Setup.Setting.Down.Ans (K := Y.keying)))
  (fun y => (y.1.1.1, ⟨y.1.1.2, y.1.2, y.2.1⟩, y.2.2)) <$> ((gate T (fun c => up (.inl c)) (fun c => up (.inr c)) c u.1.gate).serve
    (onNames T F Wire.opens (wiredSimulator W) {S.E.plus}) u.1.step).serve (soil Y) (u.1.draws, u.2)
abbrev Cells := (kid : S.Kid) → Option (Cell Y kid)
def storesOf (w : Cells Y) : S.Stores := fun kid => ((w kid).getD (Cell.start Y kid)).1
def hidOf (w : Cells Y) : Hid Y := fun y =>
  let x : (kid : S.Kid) × Label kid := y.2
  if y.1 = Y.name x.1 x.2 then (w x.1).bind (·.2.1 x.2) else none

/-- One call under a key gives the same on one table of hidden streams as in a world apart. -/
def StoreStep : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H)
  (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) k δ apart cap strong,
  Given Y C k δ apart → ∃ Sound : (kid : S.Kid) → Y.keying.Named → Cell Y kid → Prop,
    (∀ kid named, Sound kid named (Cell.start Y kid)) ∧
    (∀ kid named named' c, Sound kid named c → c.1.1.known = none → Sound kid named' c) ∧
    ∀ (ε : Type) (engine : (c : S.E.Call) → ε → PMF (Call.Ans S.E c × ε)) (kid : S.Kid) key (x : kid.J.Calls) (f : Front Y W)
      (w : Cells Y) (e : ε), Sound kid f.step.2 ((w kid).getD (Cell.start Y kid)) →
      (∀ y, x = .inr y → ∀ i ∈ y.party, (f.gate.runs (S.holder i)).isSome) →
      let apart := LowerBounds.Exact.law (retold (M := fun α => Prog Empty (fun _ => Unit) (α × Cells Y)) (told Y f.step.2 kid)
        (fun x => sample ((cells Y H C cap strong).call kid key x w)) x)
      (∀ r ∈ apart.support, Sound kid f.step.2 ((r.2 kid).getD (Cell.start Y kid))) ∧
      apart.map (fun r => (((r.1, storesOf Y r.2), f, hidOf Y r.2), e)) =
        lawWith engine ((onStore Y H C kid (streamed Y W kid) key x (storesOf Y w)).serve (rooted Y T F W) (f, hidOf Y w)) e

variable (S) in
/-- An engine for key generation with a further state, which may take the calls under some key itself. -/
structure Stand (ε : Type) where
  engine : (c : S.E.Call) → ε → PMF (Call.Ans S.E c × ε)
  Takes : S.Kid → ε → Prop
  takes : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → ε → PMF (kid.J.Answers x × ε)
variable {ε : Type} (E : Stand S ε)
def Stand.alone : (c : S.Down) → ε → PMF (c.Ans × ε)
  | .inl c, e => E.engine c e
  | .inr ⟨kid, key, x⟩, e => E.takes kid key x e
/-- A party takes an input only with a salt, which only its own draw gives. -/
structure Stand.Salts (Salted : ε → S.E.H → Prop) : Prop where
  start : ∀ j x e, ∀ r ∈ (E.engine (.start j x ()) e).support, r.1 ≠ none → Salted e j
  engine : ∀ c e j, ∀ r ∈ (E.engine c e).support, Salted r.2 j → Salted e j ∨ c = .draw j
  takes : ∀ kid key x e j, ∀ r ∈ (E.takes kid key x e).support, Salted r.2 j → Salted e j
/-- With worlds apart. -/
def Stand.apart : (c : S.Down) → ε × Cells Y → PMF (c.Ans × ε × Cells Y)
  | .inl c, (e, w) => (E.engine c e).map fun r => (r.1, r.2, w)
  | .inr ⟨kid, key, x⟩, (e, w) => if E.Takes kid e then (E.takes kid key x e).map fun r => (r.1, r.2, w)
    else ((cells Y H C cap strong).call kid key x w).map fun r => (r.1, e, r.2)
/-- With worlds on one table. -/
def Stand.shared : (c : Below Y W) → ((Front Y W × Hid Y) × S.Stores) × ε → PMF (c.Ans × ((Front Y W × Hid Y) × S.Stores) × ε)
  | .inl c, ((u, w), e) => (lawWith E.engine (rooted Y T F W c u) e).map fun r => (r.1.1, (r.1.2, w), r.2)
  | .inr ⟨kid, key, x⟩, ((u, w), e) =>
    if E.Takes kid e then (lawWith E.alone (retold (M := Prog S.Down Down.Ans) (told Y u.1.step.2 kid)
      (fun x => call (R := Down.Ans) (.inr ⟨kid, key, x⟩)) x) e).map fun r => (r.1, (u, w), r.2)
    else (lawWith E.engine ((onStore Y H C kid (streamed Y W kid) key x w).serve (rooted Y T F W) u) e).map
      fun r => (r.1.1.1, (r.1.2, r.1.1.2), r.2)

/-- The two give one law of result, memory, stores and further state. -/
def Grounded : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H)
  (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) k δ apart cap strong
  (B : S.Attacker W) (ε : Type) (E : Stand S ε) (e : ε), Given Y C k δ apart →
  ∀ Salted, E.Salts Salted → (∀ j, ¬ Salted e j) →
  (lawWith (E.apart Y H C cap strong) (outer Y C T F W B) (e, fun _ => none)).map
      (fun r => (r.1, storesOf Y r.2.2, r.2.1)) =
    (Front.start Y W).bind fun f => (lawWith (E.shared Y H C T F W) (B.serve (atop Y C W) (Keys.memory₀ S))
      (((f, fun _ => none), Stores.start), e)).map fun r => (r.1, r.2.1.2, r.2.2)
end ExactSeeds.SlotBatch.Joined.Proof.Whole
