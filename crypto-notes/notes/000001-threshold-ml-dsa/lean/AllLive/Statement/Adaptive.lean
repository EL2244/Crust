import AllLive.Statement
/-! # The all-live signer: adaptive corruption with no erasure

All parties start honest. At any time the adversary may corrupt a party, and it then learns the
seed of that party's key and all fresh bytes that the party ever drew. With the oracles these give the party's piece,
keys and states. The game answers no further request to that party, and at Deal the adversary names the keys of the
parties that it has corrupted by then. A forgery counts if fewer than `T` parties were corrupted and no session on its
message was bound by `h` parties that stayed honest.

For each set `C` of `T - 1` parties, the layer `guess` turns the adversary into one against the game with the fixed corrupt
set `C`. It runs the parties of `C` on real secrets and passes all other requests on. The model is otherwise that of
`Claim`, and the field `C` of the setting is not read. -/
noncomputable section
namespace AllLive
open Classical Common Finset Function

/-- The setting with the corrupt set `C`. -/
abbrev Setting.under (G : Setting) (C : Finset G.Party) : Setting := ⟨G.r, G.κ, C, G.qc, G.qs⟩
namespace Adaptive
variable {G : Setting}
/-- A request to the dealer or to a party, or a corruption. -/
inductive Act (G : Setting) | ask (x : Req (G.under ∅)) | corrupt (i : G.Party)
abbrev Act.Rep : Act G → Type | ask x => x.Rep | corrupt _ => Dig × List Seed
abbrev Reply (G : Setting) : Ora G.r G.κ ⊕ Act G → Type := Two Ora.Ans Act.Rep
/-- The adversary first sees the keys of all parties. -/
abbrev Adversary (G : Setting) := (G.Party → G.κ.EK) → Prog (Ora G.r G.κ ⊕ Act G) (Reply G) Output
/-- The seeds, the dealer's bytes, the fresh bytes that each party drew, the corrupted parties, and the state of the
dealer and the parties. -/
structure State (G : Setting) where
  (seeds : G.Party → Dig) (bytes : Dig) (fresh : G.Party → List Seed) (taken : Finset G.Party) (s : AllLive.State (G.under ∅))
/-- The party that a request addresses. -/
def owner (s : AllLive.State (G.under ∅)) : Req (G.under ∅) → Option G.Party
  | .deal _ => none | .load i _ | .commit i => some i
  | .reveal n .. | .flag n _ | .respond n _ => s.states[n]?.map (·.1.i)
def refused : (x : Req (G.under ∅)) → x.Rep
  | .load .. => false | .deal _ | .commit _ | .reveal .. | .flag .. | .respond .. => none
/-- The keys to which the dealer encrypts: the adversary's at the places of corrupted parties. -/
def State.keys (t : State G) : Req (G.under ∅) → G.Party → G.κ.EK
  | .deal ek, i => if i ∈ t.taken then ek i else (G.κ.gen (t.seeds i)).1
  | _, i => (G.κ.gen (t.seeds i)).1
/-- The answer to a request, as in the game with fixed corruption. A Commit also records its fresh bytes. -/
def run : (x : Req (G.under ∅)) → State G → G.Code (x.Rep × State G)
  | .commit i, t => match t.s.signers i with
    | some a => if t.s.states.length < G.qc then do
        let u ← sample (unif Seed); let c ← commit a u
        pure (c.map fun c => (c.1.cm, c.2), { t with
          fresh := update t.fresh i (t.fresh i ++ [u])
          s := { t.s with states := t.s.states ++ [(a, c.elim .spent (.committed ·.1))] } })
      else pure (none, t)
    | none => pure (none, t)
  | x, t => let D (u : Use G.r) : G.Code u.Ans := H (.deal t.bytes u)
    (fun y => (y.1, { t with s := y.2 })) <$> answer (G := G.under ∅) (t.keys x) (fun ek => deal D (encapsulate D ek) ek)
      (fun d i => load d.record i (G.κ.gen (t.seeds i)).2) x t.s
/-- The answer to a move. -/
def step : (x : Act G) → State G → G.Code (x.Rep × State G)
  | .corrupt i, t => pure ((t.seeds i, t.fresh i), { t with taken := insert i t.taken })
  | .ask x, t => if ∃ i ∈ owner t.s x, i ∈ t.taken then pure (refused x, t) else run x t
/-- Each session on this context and message was bound by fewer than `h` parties that stayed honest. -/
def Unbound (t : State G) (ctx msg : Bytes) : Prop := ∀ ssid, #{i | i ∉ t.taken ∧ (i, ssid, ctx, msg) ∈ t.s.bound} < G.r.h
def verdict (o : Output) (t : State G) : G.Code Bool := match t.s.dealt with
  | some d => do
    let pk : PK := ⟨d.record.rho, ← H (.expandA d.record.rho), d.record.t1⟩
    let ok ← accepts fips 55 pk (format o.1 o.2.1) o.2.2
    pure (decide (ok ∧ o.1.length < 256 ∧ #t.taken < G.r.T ∧ Unbound t o.1 o.2.1))
  | none => pure false
def start (seeds : G.Party → Dig) (bytes : Dig) : State G := ⟨seeds, bytes, fun _ => [], ∅, .start⟩
variable (G) in
/-- The game with adaptive corruption. -/
def game : Game (G.Party → G.κ.EK) (Reply G) Output :=
  .on Ora.law
    (do let seeds ← sample (unif (G.Party → Dig)); let bytes ← sample (unif Dig)
        pure (fun i => (G.κ.gen (seeds i)).1, start seeds bytes))
    (fun | .inl z, t => (·, t) <$> call z | .inr x, t => step x t) verdict

/-! ## The layer that runs the parties of a guessed set -/
variable (C : Finset G.Party)
abbrev Below := Prog (Ora G.r G.κ ⊕ Req (G.under C)) (AllLive.Reply (G.under C))
def send (x : Req (G.under C)) : Below C x.Rep := call (R := AllLive.Reply (G.under C)) (.inr x)
/-- What the layer keeps for a party outside `C`: its number alone. -/
def blank (i : G.Party) : Signer G.r := ⟨⟨0, ⟨0, 0, 0⟩, 0⟩, i, 0, 0⟩
/-- The number that state `n` has among the states of parties outside `C`. -/
def place (t : State G) (n : ℕ) : ℕ := (t.s.states.take n).countP (·.1.i ∉ C)
/-- The layer runs a move itself, on the oracles of the game below. -/
def own (x : Act G) (t : State G) : Below C (x.Rep × State G) := (step x t).via fun z => call (Sum.inl z)
/-- Deal, or a request to a party outside `C`, goes to the game below. -/
def forward : (x : Req (G.under ∅)) → State G → Below C (x.Rep × State G)
  | .deal ek, t => if t.s.asked then pure (none, t) else
      (fun d => (d, { t with s := { t.s with asked := true, dealt := d.map fun d => ⟨d.1, d.2, 0, 0⟩ } }))
        <$> send C (.deal (t.keys (.deal ek)))
  | .load i p, t => (fun b => (b, if b then { t with s := { t.s with signers := update t.s.signers i (some (blank i)) } } else t))
      <$> send C (.load i p)
  | .commit i, t => if (t.s.signers i).isSome ∧ t.s.states.length < G.qc then
      (·, { t with s := { t.s with states := t.s.states ++ [(blank i, .spent)] } }) <$> send C (.commit i)
    else pure (none, t)
  | .reveal n ctx msg cms sum, t => (·, t) <$> send C (.reveal (place C t n) ctx msg cms sum)
  | .flag n sds, t => (·, t) <$> send C (.flag (place C t n) sds)
  | .respond n want, t => (·, t) <$> send C (.respond (place C t n) want)
/-- The layer runs corruptions and requests to parties of `C` itself, and passes the rest on. -/
def relay : (x : Act G) → State G → Below C (x.Rep × State G)
  | .ask x, t => if ∃ i ∈ owner t.s x, i ∈ C then own C (.ask x) t else forward C x t
  | .corrupt i, t => own C (.corrupt i) t
/-- Code on the game below, as code of a layer with no oracle of its own. -/
def plain {α : Type} (p : Below C α) : Prog ((Ora G.r G.κ ⊕ Req (G.under C)) ⊕ Empty) (Two (AllLive.Reply (G.under C)) Nothing) α :=
  p.via fun y => call (Sum.inl y)
/-- The layer draws the seeds of the parties of `C`, and shows their keys beside those of the game below. -/
def guess : Layer (G.Party → G.κ.EK) (Reply G) Output (Input (G.under C)) (AllLive.Reply (G.under C)) Output where
  σ := State G
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first ek := (fun seeds => (fun i => (ek i).getD (G.κ.gen (seeds i)).1, start seeds 0)) <$> sample (unif (G.Party → Dig))
  host
    | .inl z, t => (·, t) <$> plain C (call (Sum.inl z))
    | .inr x, t => plain C (relay C x t)
  last o _ := pure o

/-- The adversary makes at most `q` calls of oracles and `M` moves. -/
def Counted (A : Adversary G) (q M : ℕ) : Prop := (∀ i, Law.Calls Sum.isLeft (A i) q) ∧ Sends Sum.isLeft A M
end Adaptive

/-- **The step to fixed corruption.** The chance is at most the sum, over the sets of `T - 1` parties, of the
chance of the layer's run in the game with that set. The run adds at most `work` calls for a move, and no request. -/
def Adaptive : Prop := ∀ (G : Setting) (A : Adaptive.Adversary G), G.r.Ok →
  (Adaptive.game G).chance A ≤ ∑ C ∈ powersetCard (G.r.T - 1) univ, (game (G.under C)).chance ((Adaptive.guess C).run A) ∧
  ∀ q M C, Adaptive.Counted A q M → Counted ((Adaptive.guess C).run A) (q + G.r.work * M) M
/-- **The step joined with Theorem 1 of proofs/all-live.md**: a sum of `N` choose `T - 1` bounds, each with all `h` honest pieces hidden. -/
def AdaptiveBound : Prop := ∀ (G : Setting) (α : ℝ) (F : ∀ C : Finset G.Party, Figures G.r #Cᶜ α) (A : Adaptive.Adversary G)
  (q M Qh : ℕ), G.r.Ok → 2 ≤ α → 0 < G.r.π → 1 ≤ G.qs → Adaptive.Counted A q M → G.qc ≤ M → q + 2 * G.r.work * (M + 1) ≤ Qh →
  (Adaptive.game G).chance A ≤
    ∑ C ∈ powersetCard (G.r.T - 1) univ, bound (G.under C) Cᶜ ((Adaptive.guess C).run A) Qh (F C)
end AllLive
