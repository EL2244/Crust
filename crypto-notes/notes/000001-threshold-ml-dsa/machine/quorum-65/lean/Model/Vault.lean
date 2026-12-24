import Model.Run
import Model.Skel.Multi
namespace E2E
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (Rq coef toq)
attribute [local instance] Semiring.natCast Ring.intCast

/-- Flat vectors as polynomials. -/
def polyP (v : Nat → FP) (o i : Nat) : Sig.NP FP := .ofCoeffs fun j => v (o + 256 * i + j)

/-- The degree, the holders and the own place. -/
structure PartySlot where
  f : Nat
  W : List Id
  i : Id
def PartySlot.peers (G : PartySlot) : List Id := G.W.filter (· ≠ G.i)
/-- Nonce, side and challenge by challenge index. -/
abbrev Rows := List (Nat × Nat × Sig.NP Int)
/-- An entry to be formed after the commit point, with its public coefficients. -/
inductive What
  /-- round 25: sd -/
  | seed
  /-- round 26: Ā ŝ_q. The Sum d of round 24 enters no value. -/
  | tz (ρ : Rho) (d : Vec)
  /-- round 27, beside the symbols: the two values of the key test, V s + b̂, and V ŝ_q + b̂_q -/
  | tee (V : List (List Int))
  /-- round 18: s − ŝ, and Ā ŷ for the K nonces -/
  | load (ρ : Rho) (K : Nat)
  /-- the late coin of the phase with the items I. M' enters no value. -/
  | psi (I : List Nat) (M : Bytes)
  /-- v by challenge: nonce, side 2t + s of kit t and challenge, under s̃ as read -/
  | v (st : List FP) (I : List Nat) (L : Rows)
  /-- part 0, for the sides with their opened v -/
  | row (G : PartySlot) (I : List Nat) (L : List (Nat × FP))
  /-- the tests of terms of row j: x' and ten values for each peer -/
  | chk (G : PartySlot) (I : List Nat) (j : Nat) (ys : List FP)
  /-- the test of the key x of challenge j -/
  | key (I : List Nat) (j : Nat) (x : List FP)

/-- A list holds the items a + 32 g of its nonces (g counts reclaims) and then the item 1024 + p of its phase number. -/
def nonces (I : List Nat) : List Nat := I.dropLast.map (· % 32)
def phNo (I : List Nat) : Nat := I.getLastD 0 - 1024
def Shape (I : List Nat) : Prop := I.Pairwise (· < ·) ∧ 2 ≤ I.length ∧ I.length ≤ 4 ∧ 1024 ≤ I.getLastD 0 ∧ phNo I < 32 ∧
  (∀ c ∈ I.dropLast, c < 1024) ∧ (nonces I).Nodup
/-- The items under which the nonces after the place of challenge j are reclaimed. -/
def back (I : List Nat) (j : Nat) : List Nat := ((I.dropLast.drop (j / 2 + 1)).map (· + 32)).filter (· < 1024)

def rowV {F : Type} [Field F] (V : List (List Int)) (x : Nat → F) (l : Nat) : F :=
  MM.lsum (List.range 2816) fun n => (((V.getD l []).getD n 0 : Int) : F) * x n
/-- The place of attempt a among the outputs modulo P. -/
def base (a : Nat) : Nat := 2816 + 3710 * a
/-- The place of side t mod 2 of kit ⌊t/2⌋. -/
def side (t : Nat) : Nat := base (t / 2) + 3464 + 123 * (t % 2)
/-- u = u' + ∑ x_i s̃*_i, and v = E + r − ⟨c, u⟩ − ⟨c c*, Γ⟩ on shares. -/
noncomputable def uShare (o : Sec) (st : Nat → FP) (a : Nat) : Sig.NP FP :=
  unslot (fun k => o.p (base a + 2816 + k)) + Sig.sumTo 11 fun i => polyP o.p (base a) i * (polyP st 0 i).conj
noncomputable def vShare (o : Sec) (key : Nat → FP) (st : Nat → FP) (a t : Nat) (c : Sig.NP Int) : FP :=
  let cc := toL (c * c.conj)
  o.p (side t) - (Sig.NP.ip (toL c) (uShare o st a) + cc.coeff 0 * key 2816 + 2 * Sig.sum127 cc (polyP key 2816 0))
/-- B over the cells of side x.1 that the opened value x.2 admits, and ν_g − 1 = ∑_{j < ⌊g/2⌋} 3^(j+1) b_j ∓ b_⌊g/2⌋, b_j = B_2j − B_2j+1. -/
noncomputable def bShare (o : Sec) (x : Nat × FP) : FP :=
  Sig.sumTo 122 fun j => if rowL.Admits x.2.val (2 ^ 27 * j : Nat) then o.p (side x.1 + 1 + j) else 0
def bOf (b : List FP) (j : Nat) : FP := b.getD (2 * j) 0 - b.getD (2 * j + 1) 0
def nuOf (b : List FP) (g : Nat) : FP :=
  MM.lsum (List.range (g / 2)) (fun j => 3 ^ (j + 1) * bOf b j) + if g % 2 = 0 then - bOf b (g / 2) else bOf b (g / 2)
/-- Values of phase number p: of the keys, of the own rows toward k, and of the rows of l. Row j has a at 20 j and z at 20 j + 10. -/
def xiAt (o : Sec) (p n : Nat) : FP := o.p (pv + 8192 * p + 7680 + n)
def ownAt (o : Sec) (p : Nat) (k : Id) (n : Nat) : FP := o.p (pd + (8192 * p + 60 * k.val + n))
def farAt (o : Sec) (p : Nat) (l : Id) (n : Nat) : FP := o.p (pd + (262144 + 8192 * p + 60 * l.val + n))
/-- K_j(s) = s ka_j + kz_0 + … + kz_j; the key of challenge g; and the first part of ŷ_a plus c s_1. -/
def keyO (o : Sec) (p j : Nat) (s : FP) : List FP :=
  tab 10 fun e => s * xiAt o p (20 * j + e) + MM.lsum (List.range (j + 1)) fun u => xiAt o p (20 * u + 10 + e)
def keyOf (o : Sec) (p g : Nat) : List FP := keyO o p (g / 2) (if g % 2 = 0 then 1 else -1)
noncomputable def zShare (o key : Sec) (a : Nat) (c : Sig.NP Int) : List Fq :=
  tab 1280 fun n => o.q (2816 * a + n) + (toq c * polyQ key.q 0 (n / 256)).coeff (n % 256)
/-- s modulo q after the conversion: ŝ_q + d + d_q with d centred. -/
def dOf (d : Vec) (n : Nat) : Fq := ((cenP (d.p.getD n 0) : Int) : Fq) + d.q.getD n 0
def conved (o : Sec) (d : Vec) (n : Nat) : Fq := o.q n + dOf d n
/-- t from the opened Ā ŝ_q: the vector x moved by Ā e. -/
noncomputable def moveT (A : Mat) (x : List Fq) (e : Nat → Fq) : List Fq :=
  tab 1536 fun n => x.getD n 0 + (abar A (polyQ e 0) (n / 256)).coeff (n % 256)
/-- The value at y of the polynomial through (0, u) and the values v at the places l. -/
def ptO : Option Id → FP | none => 0 | some k => ptP k
def through (l : List Id) (u : FP) (v : Id → FP) (y : FP) : FP := interp ptO (none :: l.map some) (fun k => k.elim u v) y
/-- A (d = f, n = 20 j + e) and Z (d = 2f, n = 20 j + 10 + e) at place k. -/
def curve (G : PartySlot) (o : Sec) (p d n : Nat) (k : Id) : FP := through (G.peers.take d) (xiAt o p n) (ownAt o p · n) (ptP k)
def rests (G : PartySlot) (o : Sec) (p d n : Nat) : List FP :=
  (G.peers.drop d).flatMap fun k => tab 10 fun e => curve G o p d (n + e) k - ownAt o p k (n + e)
/-- Part j on the share x of b_j: x, the terms, the own point and the corrections. -/
def partAt (G : PartySlot) (o : Sec) (p j : Nat) (x : FP) : List FP :=
  x :: (G.peers.flatMap fun l => tab 10 fun e => farAt o p l (20 * j + e) * x + farAt o p l (20 * j + 10 + e)) ++
    (tab 10 fun e => curve G o p G.f (20 * j + e) G.i * x + curve G o p (2 * G.f) (20 * j + 10 + e) G.i) ++
    rests G o p G.f (20 * j) ++ rests G o p (2 * G.f) (20 * j + 10)
noncomputable def partOf (G : PartySlot) (o : Sec) (I : List Nat) (L : List (Nat × FP)) (j : Nat) : List FP :=
  partAt G o (phNo I) j (bOf (L.map (bShare o)) j)
/-- The eleven values y, x' first, are a term of k in the own row j. -/
def TermOk (o : Sec) (p j : Nat) (k : Id) (y : List FP) : Prop :=
  y.tail = tab 10 fun e => ownAt o p k (20 * j + e) * y.headD 0 + ownAt o p k (20 * j + 10 + e)
def slot11 (ys : List FP) (u : Nat) : List FP := (ys.drop (11 * u)).take 11
/-- The entry, from the outputs o of the run and the loaded share key. -/
noncomputable def form (E : Env) (o key : Sec) : What → Vec
  | .seed => ⟨tab 12 fun n => o.p (4482 + n), []⟩
  | .tz ρ _ => ⟨[], tab 1536 fun n => (abar (E.xa ρ) (polyQ o.q 0) (n / 256)).coeff (n % 256)⟩
  | .tee V => ⟨tab 2 (fun n => o.p (4480 + n)) ++ tab 86 fun l => rowV V o.p l + o.p (4494 + l),
      tab 86 fun l => rowV V o.q l + o.q (2816 + l)⟩
  | .load ρ K => ⟨tab 2816 fun n => key.p n - o.p n,
      (List.range K).flatMap fun a => tab 1536 fun n => (abar (E.xa ρ) (polyQ o.q (2816 * a)) (n / 256)).coeff (n % 256)⟩
  | .psi I _ => ⟨tab 10 fun e => o.p (xb + 8192 * phNo I + e), []⟩
  | .v st _ L => ⟨L.map fun x => vShare o key.p (st.getD · 0) x.1 x.2.1 x.2.2, []⟩
  | .row G I L => ⟨partOf G o I L 0, []⟩
  | .chk G I j ys => ⟨G.peers.zipIdx.map fun x => if TermOk o (phNo I) j x.1 (slot11 ys x.2) then 0 else 1, []⟩
  | .key I j x => if x = keyOf o (phNo I) j then ⟨[1], []⟩ else .nil

/-- The stored vector: s and Γ modulo P (2,944), s_1 modulo q (1,280). [s_1]_q = [ŝ_q] + d + d_q with d centred
(specs/moulin-majority.md, section 6, Algorithm 4, step 7), and [k̂]' + d (section 11, Algorithm 14, step 7). d is the Sum of round 24 or of round 4. -/
def stored (k : Kind) (o : Sec) (d : Vec) : Vec :=
  if k = .keygen then
    ⟨tab 2944 o.p, tab 1280 (conved o d)⟩
  else ⟨tab 2944 fun n => o.p n + d.p.getD n 0, tab 1280 fun n => o.q n + d.q.getD n 0⟩
def Vec.sec (v : Vec) : Sec := ⟨(v.p.getD · 0), (v.q.getD · 0)⟩

/-- The 32 best offsets, and the inputs of H for them on μ and w̃. -/
def best32 (A : Mat) (wt : Nat → Nat → Int) : List Nat :=
  ((List.range (2 ^ 13)).mergeSort (Sig.Assemble.before (Sig.Assemble.score A wt))).take 32
def pickPts (A : Mat) (μ : Y) (wt : Nat → Nat → Int) : List Bytes :=
  (best32 A wt).map fun k => bytesOf μ ++ Sig.Encode.w1Encode (Sig.Assemble.w1Of A wt k)
/-- The input of H for the late shift of place j, and the late shift: 512 bits in polynomials 2 and 3. -/
def six (x : List FP) : Bytes := x.flatMap fun y => tab 5 fun k => y.val / 256 ^ k % 256
def gPt (ψ : List FP) (j : Nat) : Bytes := 255 :: six ψ ++ [j]
def offs (y : Y) (n : Nat) : Int := if 512 ≤ n ∧ n < 1024 ∧ ((bytesOf y).getD ((n - 512) / 8) 0).testBit (n % 8) then 1 else 0
/-- w̃ = rd(w + A d). -/
noncomputable def wShift (A : Mat) (w : Nat → Fq) (y : Y) (i j : Nat) : Int :=
  Sig.Pack.rd (w (256 * i + j) + (Sig.Assemble.matVec A (polysQ (offs y)) i).coeff j).val
def askAll : List Bytes → Prog Bytes Y (List Y)
  | [] => .ret []
  | x :: l => (askH x).bind fun y => (askAll l).map (y :: ·)
/-- The first pair among the challenges that pass the filter. Equal points give no pair. -/
noncomputable def firstPair : List (Sig.NP Int) → List (Sig.NP Int) → Option (Sig.NP Int × Sig.NP Int)
  | _, [] => none
  | seen, c :: l => match seen.find? fun c' => decide (rowL.Pairs c' c) with
    | some c' => some (c', c)
    | none => firstPair (seen ++ [c]) l
noncomputable def selOf (E : Env) (pts : List Bytes) (ys : List Y) : Option (Sig.NP Int × Sig.NP Int) :=
  if pts.Nodup then firstPair [] ((ys.map E.chal).filter fun c => decide (rowL.Passes c)) else none
def flatP {α : Type} (l : List (α × α)) : List α := l.flatMap fun x => [x.1, x.2]

/-- The late shift and the pair for each place, with the commitment w of its nonce. -/
noncomputable def pickSeed (E : Env) (A : Mat) (μ : Y) (ψ : List FP) : List ((Nat → Fq) × Nat) → Prog Bytes Y (List (Option (Sig.NP Int × Sig.NP Int)))
  | [] => .ret []
  | x :: l => (askH (gPt ψ x.2)).bind fun y => (askAll (pickPts A μ (wShift A x.1 y))).bind fun ys =>
      (pickSeed E A μ ψ l).map (selOf E (pickPts A μ (wShift A x.1 y)) ys :: ·)

/-- 64 zero bytes and the share z under the stream of the key x of challenge g: 61 answers of H. -/
def encRespPt (g : Nat) (x : List FP) (c : Nat) : Bytes := (254 - g) :: six x ++ [c]
def encRespText (z : List Fq) : Bytes := List.replicate 64 0 ++ z.flatMap fun y => tab 3 fun k => y.val / 256 ^ k % 256
def encRespProg (g : Nat) (x : List FP) (z : List Fq) : Prog Bytes Y Bytes :=
  (askAll (tab 61 (encRespPt g x))).map fun ys => List.zipWith (· ^^^ ·) (encRespText z) (ys.flatMap bytesOf)
/-- Two values modulo P take 9 bytes, a last odd one 5. 64 zero bytes and part j > 0 under the stream of the key x. -/
def packP : List FP → Bytes
  | a :: b :: l => (tab 9 fun k => (a.val + 2 ^ 34 * b.val) / 256 ^ k % 256) ++ packP l
  | [a] => tab 5 fun k => a.val / 256 ^ k % 256
  | [] => []
def partPt (j : Nat) (x : List FP) (c : Nat) : Bytes := (250 - 2 * j - c / 256) :: six x ++ [c % 256]
def partProg (j : Nat) (x v : List FP) : Prog Bytes Y Bytes :=
  let t := List.replicate 64 0 ++ packP v
  (askAll (tab ((t.length + 63) / 64) (partPt j x))).map fun ys => List.zipWith (· ^^^ ·) t (ys.flatMap bytesOf)
/-- A string under a key: the share of the response at challenge g for the challenge c, or part j. -/
inductive Shut
  | encResp (g : Nat) (c : Sig.NP Int)
  | part (G : PartySlot) (L : List (Nat × FP)) (j : Nat)
noncomputable def shut (o key : Sec) (I : List Nat) : Shut → Prog Bytes Y Bytes
  | .encResp g c => encRespProg g (keyOf o (phNo I) g) (zShare o key ((nonces I).getD (g / 2) 0) c)
  | .part G L j => partProg j (keyO o (phNo I) (j - 1) 0) (partOf G o I L j)

/-- A party: the number of its committee's description, and its index less one. An operator in two committees runs two parties. -/
abbrev Party := Nat × Fin 128

/-- A guess of a share, with the key, the degree and the parties whose shares fix the secret. -/
structure Gs where
  v : Vec
  k : Key
  f : Nat
  L : List Id
inductive VQ
  | hash (x : Bytes)
  | new (R : Par)
  /-- place i of run n joins; src names the disk whose share Admit loaded -/
  | join (n : Nat) (i : Id) (link : Id → Bool) (known : Strm) (src : Option Party)
  | reply (n : Nat) (i : Id) (x : Reply)
  | fin (n : Nat) (i : Id)
  | peek (n : Nat) (i : Id) (link : Id → Bool) (known : Strm)
  | form (n : Nat) (i : Id) (w : What)
  | encResp (n : Nat) (i : Id) (I : List Nat) (x : Shut)
  | store (n : Nat) (i : Id) (p : Party) (k : Key) (d : Vec)
  /-- the end of a game: a signature under the key k of run n, or a guess of the share on a disk -/
  | forge (n : Nat) (k : Key) (M σ : Bytes)
  | guess (n : Nat) (p : Party) (g : Gs)
inductive VA
  | y (y : Y)
  | out (o : RunOut)
  | vec (v : Vec)
  | bit (b : Bool)
  | bytes (b : Bytes)

/-- Kinds of the runs so far, outputs and loaded shares by run and place, and stored shares. -/
structure VSt where
  kinds : List Kind
  out : Nat → Id → Sec
  key : Nat → Id → Vec
  disk : Party → Vec
def VSt.init : VSt := ⟨[], fun _ _ => Vec.nil.sec, fun _ _ => .nil, fun _ => .nil⟩
def upd2 {β : Type} (g : Nat → Id → β) (n : Nat) (i : Id) (b : β) : Nat → Id → β := upd g n (upd (g n) i b)

/-- Calls below the vault: H, and the runs. -/
abbrev LQ := Bytes ⊕ (Nat × EngQ)
abbrev LA := Y ⊕ RunOut
def liftL {α : Type} : Prog Bytes Y α → Prog LQ LA α
  | .ret x => .ret x
  | .ask x k => .ask (.inl x) fun a => match a with | .inl y => liftL (k y) | .inr _ => Prog.fail
  | .coin d k => .coin d fun b => liftL (k b)
/-- A step of run n. Outputs stay in the vault. -/
def callRun (s : VSt) (n : Nat) (i : Id) (q : EngQ) : Prog LQ LA (VA × VSt) :=
  .ask (.inr (n, q)) fun a => match a with
    | .inr (.pass o cs first) => .ret (.out (.pass Vec.nil.sec cs first), { s with out := upd2 s.out n i o })
    | .inr r => .ret (.out r, s)
    | .inl _ => Prog.fail
/-- Never holds, so the game `rguessed` cannot be won and bounds on it say nothing. A guess of a share is judged by `Hit2`. -/
def Hit (_ _ : Vec) : Prop := False
/-- The guess holds the share of s_1 modulo P or the share of s_1 modulo q. -/
def Hit2 (k g : Vec) : Prop := g.p.take 1280 = k.p.take 1280 ∨ g.q = k.q
/-- The guess hits, and the shares modulo P of L are those of a short x with t = Ā x. -/
def Gs.Ok (G : Gs) (E : Env) (disk : Party → Vec) (p : Party) : Prop :=
  G.L ≠ [] ∧ Hit2 (disk p) G.v ∧ ∃ x, Short x ∧ tOf (E.xa G.k.ρ) x = G.k.t ∧
    ∀ n, n < 2816 → Fit ptP G.f G.L (fun i => (disk (p.1, Fin.ofNat 128 i.val)).p.getD n 0) (x n : FP)
noncomputable def vault (E : Env) (s : VSt) : VQ → Prog LQ LA (VA × VSt)
  | .hash x => (liftL (askH x)).map fun y => (.y y, s)
  | .new R => callRun { s with kinds := s.kinds ++ [R.kind] } s.kinds.length 0 (.init R)
  | .join n i link known src =>
    let k := match src with | some p => s.disk p | none => .nil
    callRun { s with key := upd2 s.key n i k } n i (.act (.join i ⟨link, known, k⟩))
  | .reply n i x => callRun s n i (.act (.reply i x))
  | .fin n i => callRun s n i (.act (.fin i))
  | .peek n i link known => callRun s n i (.act (.peek i ⟨link, known, .nil⟩))
  | .form n i w => .ret (.vec (form E (s.out n i) (s.key n i).sec w), s)
  | .encResp n i I x => (liftL (shut (s.out n i) (s.key n i).sec I x)).map fun b => (.bytes b, s)
  | .store n i p _ d => .ret (.bit true, { s with disk := upd s.disk p (stored (s.kinds.getD n .batch) (s.out n i) d) })
  | .forge _ k M σ => (liftL (verifyProg E k M σ)).map fun b => (.bit b, s)
  | .guess _ p g => .ret (.bit (decide (g.Ok E s.disk p)), s)

/-- H as a lazily sampled table. -/
noncomputable def oracleH (A : Type) : Sys Bytes (Y ⊕ A) where
  σ := Table Bytes Y
  init := .pure []
  step τ x := (lazy (univ Y) τ x).map fun r => (.inl r.1, r.2)
def ansR {Q A : Type} (S : Sys Q A) : Sys Q (Y ⊕ A) := ⟨S.σ, S.init, fun s q => (S.step s q).map fun r => (.inr r.1, r.2)⟩
/-- H beside n runs. A call to a run beyond the cap ends the game. -/
noncomputable def low (S : Sys EngQ RunOut) (n : Nat) : Sys LQ LA := par (oracleH RunOut) (ansR (vec S n))
/-- A wrapper on a system, as a system. -/
def over {τ Q A Q' A' : Type} (impl : τ → Q → Prog Q' A' (A × τ)) (t : τ) (S : Sys Q' A') : Sys Q A :=
  ⟨τ × S.σ, S.init.map fun s => (t, s), Prog.wrap impl S.step⟩
noncomputable def vaultSys (E : Env) (S : Sys EngQ RunOut) (n : Nat) : Sys VQ VA := over (vault E) .init (low S n)

end E2E
