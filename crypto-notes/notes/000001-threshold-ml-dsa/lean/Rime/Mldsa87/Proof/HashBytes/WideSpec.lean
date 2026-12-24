import Common.Hops.Statement.Solver
import Common.Standard.Transform
import Rime.Mldsa87.Proof.HashBytes.GameSpec
import Rime.Mldsa87.Proof.KeyGeneration.Spec
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
/-! # Rime at ML-DSA-87: both hashes, with SHAKE128 under ExpandA

A random function from (ρ, row, column) to 8 blocks of 168 bytes stands for SHAKE128 at the 34-byte inputs that
ExpandA reads. Honest code and the final check compute A from 56 streams by RejNTTPoly, as FIPS 204 does, and take the
inverse NTT of each entry. A stream that holds fewer than 256 values under q gives zeros in their place, where FIPS
204 reads on. This has probability at most 2^-1400 for one stream (Facts). The adversary calls the function and does
not get A by one call. The game both adds this to the game of Rime.Mldsa87.Proof.HashBytes.GameSpec, whose limits
hold here.

*The bound.* terms is the right side of key generation with the price of heads, inside one use of hiding on the
streams that run out. The layer toWide sorts each string into a typed point. The terms of key generation stand at the
program that toMat makes, where one call gives a whole matrix. The terms after key generation stand at the program
that planted makes, which keeps 56 streams as data.

*Limits.* Other inputs of SHAKE128, the bytes after the eighth block, and the calls of SHAKE128 inside the identity
scheme and ML-KEM-1024 stay outside the oracle. The reductions draw private streams that are uniform among those that
do not run out, with no term for a sampler. A row gives a reduction as a quantum program with counted calls. The rows
have the form Solver of Common.Hops.Statement.Solver, without its clause on the usual model of quantum calls, and
their counts of own calls are loose. Sides says that the private oracles of the new layers are uniform. -/
open Common.Hop Rime.Mldsa87.Encoding
noncomputable section
namespace Rime.Mldsa87.Wide
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Keygen
open Common.Hop (Solver Flat)
variable {I Q α Z : Type} {R : Q → Type} {V : Z → Type} {G : Setting} {T : Signer G}

/-- Eight blocks of SHAKE128, 1,344 bytes. -/
abbrev Stream := B 1344
abbrev Poly := Fin 256 → Fq
/-- An input of SHAKE128 in ExpandA: ρ, the row and the column. -/
abbrev Spot := Key × Fin 8 × Fin 7
def byte (x : Stream) (j : Fin 448) (e : Fin 3) : ℕ := (x ⟨3 * j + e, by omega⟩).val
/-- The number that CoeffFromThreeBytes reads from triple j of the stream. -/
def triple (x : Stream) (j : Fin 448) : ℕ := byte x j 0 + 2 ^ 8 * byte x j 1 + 2 ^ 16 * (byte x j 2 % 128)
/-- The triples whose numbers lie under q, in order. -/
def taken (x : Stream) : List (Fin 448) := (List.finRange 448).filter (triple x · < q)
/-- RejNTTPoly on the stream: the first 256 numbers under q, with zeros where the stream runs out. -/
def rej (x : Stream) : Poly := fun k => (Standard.accepted x)[k.val]?.getD 0
/-- BitRev8 (Algorithm 43) on the low eight bits. -/
def brv (i : ℕ) : ℕ := Standards.Fips204.BitRev8 (.ofNat 256 i)
/-- The root of X^256 + 1 at place i of the NTT, a power of 1753. -/
def zeta (i : Fin 256) : Fq := 1753 ^ (2 * brv i + 1)
/-- NTT (Algorithm 41), which lists the values of the polynomial at the 256 roots. -/
def ntt (w : Poly) : Poly := Standard.ntt w
/-- Its inverse (Algorithm 42). -/
def intt (a : Poly) : Poly := Standard.intt a

/-! The same functions in closed form. Proofs unfold the names to these. -/
theorem rej_form (x : Stream) (k) : rej x k = (((taken x)[k.val]?.map (triple x)).getD 0 : ℕ) :=
  Standard.Transform.accepted_eq x (triple x) (fun _ => rfl) k
theorem brv_form (i : ℕ) : brv i = ∑ b ∈ range 8, if i.testBit b then 2 ^ (7 - b) else 0 :=
  (Standard.Transform.bitRev8_eq i).trans (Standard.Transform.brv_eq i)
theorem zeta_root (i : Fin 256) : zeta i = Standard.Transform.root i := by
  rw [zeta, brv, Standard.Transform.bitRev8_eq]; rfl
theorem ntt_form (w : Poly) (i) : ntt w i = ∑ j, w j * zeta i ^ j.val := by
  rw [ntt, Standard.Transform.ntt_eq, zeta_root]; rfl
theorem intt_form (a : Poly) (j) : intt a j = 8347681 * ∑ i, a i * zeta i ^ (512 - j.val) := by
  simp only [intt, Standard.Transform.intt_eq, zeta_root]
theorem rej_fun : rej = fun x k => ((((taken x)[k.val]?.map (triple x)).getD 0 : ℕ) : Fq) := funext₂ rej_form
theorem brv_fun : brv = fun i => ∑ b ∈ range 8, if i.testBit b then 2 ^ (7 - b) else 0 := funext brv_form
theorem ntt_fun : ntt = fun w i => ∑ j, w j * zeta i ^ j.val := funext₂ ntt_form
theorem intt_fun : intt = fun a j => 8347681 * ∑ i, a i * zeta i ^ (512 - j.val) := funext₂ intt_form
/-- ExpandA, with each of the 56 streams given by read. The matrix is kept in the coefficient domain. -/
def expandA (read : Spot → Prog Z V Stream) (rho : Key) : Prog Z V Mat :=
  each 8 fun r => each 7 fun s => (fun x => intt (rej x)) <$> read (rho, r, s)
/-- The streams that do not run out. -/
abbrev Full := {x : Stream // 256 ≤ (taken x).length}
instance : Nonempty Full := ⟨⟨0, by decide +kernel⟩⟩
/-- The stream u with its first 256 numbers under q set to the values of a. All other bits stay. -/
def fill (a : Poly) (u : Stream) : Stream := fun i =>
  let j : Fin 448 := ⟨i / 3, by omega⟩; let k := (taken u).idxOf j
  if h : k < 256 ∧ triple u j < q then
    .ofNat 256 ((a ⟨k, h.1⟩).val / 256 ^ (i.val % 3) % 256 + if i.val % 3 = 2 then 128 * ((u i).val / 128) else 0)
  else u i

/-- The adversary calls SHAKE128, or makes a call c of the earlier game that ok allows. -/
inductive Ask (ok : Q → Prop) | x (p : Spot) | send (c : Q) (h : ok c)
abbrev Ask.Reply (R : Q → Type) {ok : Q → Prop} : Ask ok → Type | x _ => Stream | send c _ => R c
def Ask.isOra (o : Q → Bool) {ok : Q → Prop} : Ask ok → Bool | x _ => true | send c _ => o c
abbrev With (V : Z → Type) : Spot ⊕ Z → Type := Two (fun _ => Stream) V
/-- One call of SHAKE128. -/
def shake (p : Spot) : Prog (Spot ⊕ Z) (With V) Stream := call (Sum.inl p)
/-- The game Γ with SHAKE128 as a further oracle. The code of Γ reads its oracles through τ. -/
def widen (Γ : Game I R α) (ok : Q → Prop) (τ : (z : Γ.Z) → Prog (Spot ⊕ Γ.Z) (With Γ.V) (Γ.V z)) :
    Game I (Ask.Reply R (ok := ok)) α :=
  .on (laws (fun _ => unif Stream) Γ.ν) ((raise (Γ.first ())).via τ)
    (fun | .x p, s => (·, s) <$> shake p | .send c _, s => (raise (Γ.host c s)).via τ) fun a s => (raise (Γ.last a s)).via τ
/-- The calls of the inner game other than a call of ExpandA as one function. -/
def Plain : Call T → Prop := fun c => ∀ rho, c ≠ .ora (.a rho)
/-- An adversary that calls SHAKE128 and the typed points of the inner game. -/
abbrev Attacker (T : Signer G) := (Party G → Option G.W.identity.VK) → Prog (Ask (Plain (T := T))) (Ask.Reply Call.Reply) (Forgery G)
/-- The layer into the earlier game, where ask ρ is the call for A. It answers a call of SHAKE128 by two calls: it asks
for the matrix, and sets a private stream to the entry's values. It forwards all other calls. -/
def narrow (I : Type) (R : Q → Type) (α : Type) (ok : Q → Prop) (ask : Key → Q) (read : (rho : Key) → R (ask rho) → Mat) :
    Layer I (Ask.Reply R (ok := ok)) α I R α where
  σ := Unit
  Z := Spot
  V _ := Full
  ν _ := unif _
  first i := pure (i, ())
  host
    | .x p, s => .ask (.inl (ask p.1)) fun A => .ask (.inr p) fun u => .ret (fill (ntt (read p.1 A p.2.1 p.2.2)) u.1, s)
    | .send c _, s => .ask (.inl c) fun r => .ret (r, s)
  last a _ := pure a
/-- The layer narrow into the inner game on typed points. -/
abbrev toMat (T : Signer G) := narrow (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) Plain (.ora <| .a ·) fun _ A => A

/-- The private oracles of planted: streams that do not run out, and those of toDealt. -/
abbrev Side (T : Signer G) : Spot ⊕ Empty ⊕ Ora T ⊕ Cell G → Type := Two (fun _ => Full) (Two Nothing (Below T))
/-- How planted answers the calls of toDealt. A matrix at a seed other than ρ₀ is computed by ExpandA from private
streams, and all other calls pass on. -/
def streamed (rho₀ : Key) : (z : Dealt.Call T ⊕ Empty ⊕ Ora T ⊕ Cell G) → Prog (Dealt.Call T ⊕ Spot ⊕ Empty ⊕ Ora T ⊕ Cell G)
    (Two Dealt.Call.Reply (Side T)) (Two Dealt.Call.Reply (Two Nothing (Below T)) z)
  | .inl y => .ask (.inl y) .ret
  | .inr (.inr (.inl (.a rho))) => if rho = rho₀ then .ask (.inr (.inr (.inr (.inl (.a rho))))) .ret
      else expandA (fun p => .ask (.inr (.inl p)) fun u => .ret u.1) rho
  | .inr z => .ask (.inr (.inr z)) .ret
/-- The 56 streams at one ρ. -/
abbrev Patch := Fin 8 → Fin 7 → Stream
/-- The private streams at ρ, read once and set to the values of A. -/
def patch (rho : Key) (A : Mat) : Prog (Spot ⊕ Empty ⊕ Ora T ⊕ Cell G) (Side T) Patch :=
  each 8 fun r => each 7 fun s => .ask (.inl (rho, r, s)) fun u => .ret (fill (ntt (A r s)) u.1)
/-- The layer toDealt for run r, for an adversary that calls SHAKE128. Its first step makes the streams for the given ρ₀
and A₀ and keeps them. It answers a call of SHAKE128 from these streams at ρ₀, and by one private stream elsewhere. -/
def planted (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Layer (Party G → Option G.W.identity.VK)
    (Ask.Reply (Call.Reply (T := T)) (ok := Plain)) (Forgery G) (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output where
  σ := (toDealt T C' ld r).σ × Patch
  Z := Spot ⊕ Empty ⊕ Ora T ⊕ Cell G
  V := Side T
  ν := laws (fun _ => unif Full) (toDealt T C' ld r).ν
  first i := ((patch i.1 i.2.1).via fun z => .ask (.inr z) .ret) >>= fun P =>
    (fun y => (y.1, y.2, P)) <$> ((toDealt T C' ld r).first i).via (streamed i.1)
  host
    | .x p, s => if p.1 = s.1.2.1.rho₀ then .ret (s.2 p.2.1 p.2.2, s) else .ask (.inr (.inl p)) fun u => .ret (u.1, s)
    | .send c _, s => (fun y => (y.1, y.2, s.2)) <$> ((toDealt T C' ld r).host c s.1).via (streamed s.1.2.1.rho₀)
  last a s := ((toDealt T C' ld r).last a s.1).via (streamed s.1.2.1.rho₀)
/-- What an oracle call reads of the state of planted: the data of toDealt and the 56 streams. -/
def stored {C' : PieceSet G} {ld : Party G} {r : ℕ} (s : (planted T C' ld r).σ) : Data G × Patch := (s.1.2.1.data, s.2)

variable (C : Whole.Coding T) (whole : Bool)
/-- The calls of the game on bytes other than a call of ExpandA as one function. -/
def Bare : Whole.Ask C → Prop := fun c => ∀ rho, c ≠ .hash (.a rho)
/-- How the game on bytes reads its oracles here: ExpandA is computed from SHAKE128, and SHAKE256 is called as it is. -/
def bytes : (z : Whole.Hash) → Prog (Spot ⊕ Whole.Hash) (With (Whole.Hash.Ans C.L)) (z.Ans C.L)
  | .a rho => expandA shake rho | .o y => .ask (.inr (.o y)) .ret
/-- An adversary that calls SHAKE256 and SHAKE128 on bytes and sends messages of the inner game. -/
abbrev Both := (Party G → Option G.W.identity.VK) → Prog (Ask (Bare C)) (Ask.Reply Whole.Ask.Reply) (Forgery G)
/-- The inner game on both hashes, with the last step l. -/
def both (l : Whole.Last T) := widen (Whole.game C whole l) (Bare C) (bytes C)
/-- The calls of the two hashes. -/
abbrev hashes : Ask (Bare C) → Bool := Ask.isOra Whole.Ask.isOra
/-- The calls of SHAKE128 and of the typed oracles. -/
abbrev mark : Ask (Plain (T := T)) → Bool := Ask.isOra Call.isOra
/-- The layer from strings to typed points. It asks the typed point that a string stands for and writes the answer as
bytes. For whole streams it reads the other bytes from a private table. It forwards messages and calls of SHAKE128. -/
def toWide : Layer (Party G → Option G.W.identity.VK) (Ask.Reply Whole.Ask.Reply (ok := Bare C)) (Forgery G) (Party G → Option G.W.identity.VK)
    (Ask.Reply (Call.Reply (T := T)) (ok := Plain)) (Forgery G) where
  σ := Unit
  Z := Bytes
  V _ := B C.L
  ν _ := unif _
  first vk := pure (vk, ())
  host
    | .x p, s => .ask (.inl (.x p)) fun a => .ret (a, s)
    | .send (.hash (.o y)) _, s => .ask (.inl (.send (.ora (C.sort y)) fun _ e => by
        unfold Whole.Coding.sort at e; split_ifs at e with h _
        · have := h.choose_spec.1; injection e with e; rw [e] at this; exact this
        all_goals cases e)) fun a => if whole then .ask (.inr y) fun r => .ret (C.fill _ a r, s) else .ret (C.fill _ a 0, s)
    | .send (.hash (.a rho)) h, _ => (h rho rfl).elim
    | .send (.send x h) _, s => .ask (.inl (.send x fun _ e => by subst e; exact h)) fun a => .ret (a, s)
  last f _ := pure f
/-- The calls that toWide makes for one call, if a call below weighs k. -/
def weight (k : ℕ) : ℕ := if whole then k + 1 else k

/-- One use of hiding around x, on the streams of SHAKE128 that run out, with n calls of honest code. -/
def hidden (v : Gains) (n : ℕ) (x : ℝ) : ℝ := (√(x + v.hideE 1 n (1 / 2 ^ 1400)) + v.hideX 1 n (1 / 2 ^ 1400)) ^ 2
/-- The gains at the inner game on typed points, behind toWide and toMat. -/
def typedGains (v : Gains) : Gains := (v.under (weight whole) 0).under (· + 1) 0
/-- The gains in the game after key generation, behind toWide and planted, for N messages and session steps of at most w
calls. -/
def dealtGains (G : Setting) (w : ℕ) (v : Gains) (N : ℕ) : Gains :=
  (v.under (weight whole) 0).under (max · (width G)) ((w + 1) * (N + 2))
/-- The bound on the game both for the win c, for a signer whose step makes at most w calls. rest bounds the game after
key generation in each run, and more is a further term of the typed game. Each form fixes these two. -/
def terms (w : ℕ) (c : Win) (C' : PieceSet G) (ld : Party G) (A : Both C) (v : Gains) (N : ℕ)
    (rest : (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → ℝ) (more : ℝ) : ℝ :=
  let B := (toWide C whole).run A; let D := (toMat T).run B; let u := typedGains whole v
  hidden v (56 * calls G w N) (solvers.terms T c C' ld w D u N (fun r => rest ((planted T C' ld r).run B)) + more +
    Whole.heading D u (2 * calls G w N))

/-- The reduction F behind toWide, as a quantum program: its layer L, the data that it reads at a call with their cap, k
calls of L for a call and w own calls of L for a message. -/
def Behind {D : Type} (L : Layer (Party G → Option G.W.identity.VK) (Ask.Reply (Call.Reply (T := T)) (ok := Plain)) (Forgery G) I R α)
    (o : Q → Bool) (F : Attacker T → I → Prog Q R α) (data : L.σ → D) (fits : D → Prop) (k w : ℕ) : Prop :=
  Solver ((toWide C whole).comp L) (hashes C) o (fun A => F ((toWide C whole).run A)) (fun s => ((), data s.2)) (fits ·.2)
    (weight whole k) (2 * w) False
/-- The own calls of a step of planted, over a layer with c calls for a call and w' own calls for a message. -/
def atop (G : Setting) (w c w' : ℕ) : ℕ := 56 * (work G w * (work G w + width G + 1) + 1) * c + 2 * w'
/-- The rows of the forgers of identity keys, the distinguishers of ML-KEM-1024 and of F in run r, and the forgers in the
price of heads. The distinguisher of ML-KEM-1024 is the one that draws a seed for each of the qRun runs in its first
step. -/
def RowsKey (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let M := toMat T; let U := upper C' ld T r; let n := work G w * (work G w + 2)
  (∀ i, Behind C whole (M.comp ((Shell.toEuf T).comp (toSigner G.W.identity i))) (fun _ => false)
    (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run (M.run A))) (fun _ => ((), (), ())) (fun _ => True) 2 (2 * work G w + 1)) ∧
  (∀ c j i, Behind C whole (M.comp ((U.comp (toKem T c C' ld)).comp (toPair G.W.kem (G.n ^ 2) j i))) (fun _ => false)
    (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run (M.run A)))) (fun _ => ((), (), ())) (fun _ => True) 2
    (2 * n + 1)) ∧
  (∀ c i, Behind C whole (M.comp ((U.comp (toPrf T c C' ld)).comp (toKey G.W.prf i))) (fun _ => false)
    (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run (U.run (M.run A)))) (fun s => ((), s.2.1.2.data, ())) (·.2.1.Fits ld) 2
    (4 * n + 3)) ∧
  ∀ i, Behind C whole (M.comp ((Whole.toRec T).comp ((Shell.toEuf T).comp (toSigner G.W.identity i)))) (fun _ => false)
    (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run ((Whole.toRec T).run (M.run A)))) (fun _ => ((), (), (), ()))
    (fun _ => True) 2 (4 * work G w + 1)
/-- The private oracles of the new layers are uniform on finite types, and the layers down to the typed game add no
message. -/
def Sides (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  (Flat (toWide C whole).ν ∧ Flat (toMat T).ν ∧ Flat (planted T C' ld r).ν ∧ Flat (Whole.toRec T).ν) ∧
  ∀ A N, Sends (hashes C) A N → let D := (toMat T).run ((toWide C whole).run A)
    Sends Call.isOra D N ∧ Sends Call.isOra ((Whole.toRec T).run D) N

/-- The maps ntt and intt are inverse. On a stream that does not run out, fill keeps the places of the numbers under q,
sets the values that RejNTTPoly reads, and can be undone. A uniform stream runs out with probability at most 2^-1400. -/
def Facts : Prop := (LeftInverse intt ntt ∧ RightInverse intt ntt) ∧
  (∀ a (u : Full), taken (fill a u.1) = taken u.1 ∧ rej (fill a u.1) = a ∧ fill (rej u.1) (fill a u.1) = u.1) ∧
  (unif Stream).toOuterMeasure {x | (taken x).length < 256} ≤ .ofReal (1 / 2 ^ 1400)
/-- The game answers a call of either hash by one call at the same point, with no draw and no change of state. A whole
stream is shown as it is. -/
def Host : Prop := ∀ G (T : Signer G) (C : Whole.Coding T) whole l s,
  (∀ p, (both C whole l).host (.x p) s = .ask (.inr (.inl p)) fun r => .ret (r, s)) ∧
  (∀ y h, (both C whole l).host (.send (.hash (.o y)) h) s =
    .ask (.inr (.inr (.o y))) fun r => .ret (Whole.shown C whole y r, s)) ∧ ∀ y r, Whole.shown C true y r = r
/-- No two points that Own allows have the same string. A uniform stream gives each point's law, and each stream is the
fill of its own reading. Each head k that ok names begins the string of some point that Own allows. -/
def Framed (ok : ℕ → Prop) : Prop := Set.InjOn C.code {z | C.Own z} ∧
  (∀ z : Ora T, (∀ rho, z ≠ .a rho) → (unif (B C.L)).map (fun o => C.reading (Whole.stream o) z) = z.law ∧
    ∀ o, C.fill z (C.reading (Whole.stream o) z) o = o) ∧
  ∀ k, ok k → ∃ z p, C.Own z ∧ C.code z = frame (head k) p
end Rime.Mldsa87.Wide
