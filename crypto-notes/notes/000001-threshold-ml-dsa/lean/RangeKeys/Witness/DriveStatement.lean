import RangeKeys.Statement.Progress
/-! # Range keys: an honest coordinator as a program

`drive` is the coordinator of one key generation and one signing request. It forms each request from earlier replies and from
its own calls of the hashes: the deal from the digests, the sums from the bodies, the openings and the response by decoding the
shares, the key and the commitment by taking the pads off, and the hints from public values. It stops at the first refusal. It
counts the honest dealers and asks the honest parties, so the corrupt ones are silent. It skips the tests of degree and of spares.
The games on lists, on digests and on shapes run it through their own hosts. -/
noncomputable section
namespace RangeKeys.Drive
open Common ShortLived Witness Progress Classical Finset Function
variable {G : Setting}

/-- A call of `H`, a call of `G` at a lot of the session, or a request to a party. -/
inductive Call (G : Setting) | hash (x : Bytes) | commit (e : Party G × Lot G) (op : Op) | ask (l : Party G) (x : Ask G)
abbrev Call.Reply : Call G → Type | hash _ => Out | commit .. => Dig × Cover G | ask _ x => Option x.Value
abbrev Line (G : Setting) := Prog (Call G) Call.Reply
/-- Code that stops at a refusal. -/
abbrev Desk (G : Setting) := OptionT (Line G)
def ask (l : Party G) (x : Ask G) : Desk G x.Value := OptionT.mk (call (Call.ask l x))
def callH (x : Bytes) : Line G Out := call (Call.hash x)
/-- One request to each party of a list. The replies stand by party, with `d` for the others. -/
def askAll (x : Ask G) (d : x.Value) : List (Party G) → Desk G (Party G → x.Value)
  | [] => pure fun _ => d
  | l :: ls => do let r ← ask l x; let u ← askAll x d ls; pure (update u l r)
def takes : List (Party G × Party G) → Desk G Unit
  | [] => pure ()
  | x :: xs => do ask x.1 (.take x.2); takes xs
/-- The value at 0 of a polynomial of degree `f` that `2f + 1` replies fit. It is unique (`Progress.Robust`). -/
def decode {M : Type} [AddCommGroup M] [Module Fq M] (u : Party G → M) : Desk G M :=
  if h : ∃ v, Fits u v then pure h.choose else failure
/-- The sum of the pads of `D` openings. -/
def pads (π : Plan G) (w : Option ℕ) (ops : Fin G.D → Op) : Desk G (Cover G) := OptionT.lift do
  let o : Fin G.D → Dig × Cover G ← each G.D fun i => call (Call.commit (π.place w i) (ops i))
  pure (∑ i, (o i).2)
/-- The coordinator's choices: the kept lots, the passing dealers, the key dealers, the index and the formatted message. -/
structure Job (G : Setting) where
  (key : Party G → Lot G) (kept : Party G → ℕ → Lot G) (r : ℕ) (P : Fin (r + 1) ↪ Party G) (K : Fin G.D ↪ Party G) (v : ℕ) (msg : Bytes)
/-- The plan on the digests and bodies `o`. -/
def Job.plan (j : Job G) (o : Party G → Lot G → Dig × Cover G) : Plan G :=
  ⟨⟨G.Cᶜ, fun i b => (o i b).1, j.key, j.kept⟩, j.r, j.P, j.K, ∑ i, (o (j.K i) (j.key (j.K i))).2.1⟩
/-- The coordinator. It returns the key and a signature. -/
def drive (a : Rho × Mat) (j : Job G) : Desk G (PK × Sig) := do
  let hs := G.Cᶜ.toList
  let dealt ← askAll .deal 0 hs
  let π := j.plan fun i => (dealt i).1
  takes (hs ×ˢ hs)
  let _ ← askAll (.echoDeal π.deal) () hs
  let _ ← askAll .spares 0 hs
  let _ ← askAll (.echoPlan π) () hs
  let ko ← decode (← askAll .openKey 0 hs)
  let _ ← askAll (.vouch ko []) () hs
  let t := π.sum - (← pads π none ko).1
  let sum := ∑ i, ((dealt (π.place (some j.v) i).1).1 (π.place (some j.v) i).2).2.2
  let _ ← askAll (.request j.v j.msg sum) () hs
  let no ← decode (← askAll (.open j.v) 0 hs)
  let W := dec (sum - (← pads π (some j.v) no).2)
  let c ← OptionT.lift (digest callH (PK.of a t) j.msg >>= fun mu => challengeOf callH mu (steered G.R a.2 W))
  let z := (← decode (← askAll (.answer j.v no) 0 hs)) + modq (Nilas.unit (pick G.R a.2 W))
  pure (PK.of a t, ⟨c.1, z, Nilas.hintsFor (a.2.app z - scale c.2 (scaleUp (high t))) (steered G.R a.2 W)⟩)

variable (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U) (j : Job G)
/-- The choices are well formed, the dealers in use are honest, and the index fits the plan and the budget. -/
def Job.Ok : Prop := (j.plan 0).deal.Ok ∧ (j.plan 0).Ok ∧ j.v < (j.plan 0).size ∧ (j.v + 1) * 2402 ≤ G.B
/-- The sum of the key lots, or of the lots of the nonce, under the coins of `g`. -/
abbrev Job.secret : Pair := total g κ (j.plan 0) none
abbrev Job.nonce : Pair := total g κ (j.plan 0) (some j.v)
/-- The signature of an honest run under the functions `g`: its response is `y₁ + c s₁ + X^κ`. -/
def Job.sig : Sig :=
  let H (x : Bytes) : Out := g (.h x); let t := image a.2 (j.secret g κ); let W := dec (rounded g a κ (j.plan 0) j.v)
  let ct := take 48 (H (take 64 (H (take 64 (H (PK.of a t).encode) ++ j.msg)) ++ w1Encode (steered G.R a.2 W)))
  let c := sampleInBall (H ct)
  let z := modq ((j.nonce g κ).1 + scale c (j.secret g κ).1) + modq (Nilas.unit (pick G.R a.2 W))
  ⟨ct, z, Nilas.hintsFor (a.2.app z - scale c (scaleUp (high t))) (steered G.R a.2 W)⟩
/-- The three conditions of `Progress.Signs`. -/
def Job.Quiet : Prop := let σ := j.sig g a κ
  size (centred (noise a.2 (sampleInBall (g (.h σ.ct))) (j.secret g κ) (j.nonce g κ) (dec (rounded g a κ (j.plan 0) j.v)))) < 261888 ∧
  size (centred σ.z) < 524288 - 196 ∧ weight σ.h ≤ 55
/-- A short key, and a nonce that is 0 but for one coefficient, which cancels the shift of the steering. -/
def Job.Calm : Prop := size (j.secret g κ).1 ≤ 10000 ∧ size (j.secret g κ).2 ≤ 1080 ∧
  ∀ i, (lot g κ ((j.plan 0).place (some j.v) i)).x = if i = 0 then (-Nilas.unit 0, 0) else 0
/-- Such draws are quiet, under each matrix and each function for `H`. The nonce is far from typical. -/
def CalmIsQuiet : Prop := ∀ (G : Setting) (g : Oracles G) a κ (j : Job G), 9 ≤ G.b → G.R ≤ 250000 → j.Calm g κ → j.Quiet g a κ
/-- Each honest party has charged the challenge of the signature `σ` at the index `v`. -/
def Charged (H : Bytes → Out) (s : State G) (v : ℕ) (σ : Sig) : Prop :=
  ∀ l ∉ G.C, (s.proc κ l).known v = some (sampleInBall (H σ.ct))
end RangeKeys.Drive
