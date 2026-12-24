import Model.Legal
import Model.Fun
/-! The functionality of the online phase. It holds the hidden parts of all shares and forms the entries of honest holders whole. -/
namespace E2E
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (toq)
attribute [local instance] Semiring.natCast Ring.intCast

/-- A batch: degree, size, honest holders, the known part of the nonces, the draw and the late streams. -/
structure HBat where
  f : Nat
  K : Nat
  H : List Id
  xk : Nat → FP
  d : BatchDraw
  lt : Ix → FP
namespace HBat
variable (E : Env) (k : FKey) (B : HBat)
def yb (a : Nat) : Nat → Int := lifted B.f (fun m => B.d.nonce a m - (B.xk (2816 * a + m)).val) (B.d.dt a)
noncomputable def w (a m : Nat) : Fq := (abar (E.xa k.rho) (polysQ (B.yb a)) (m / 256)).coeff (m % 256)
/-- The opened value, the bit and the response for nonce a, side t mod 2 of kit ⌊t/2⌋ and the challenge c. -/
def v (a t : Nat) (c : Sig.NP Int) : FP := ((rowL.expo k.s (B.d.nonce a) c + (B.d.nonceKit (t / 2)).kept (t % 2) : Int) : FP)
def bit (a t : Nat) (c : Sig.NP Int) : FP :=
  Sig.iv (liveU (sideU (B.d.nonceKit (t / 2)).u (t % 2)) ∧ rowL.Admits (B.v k a t c).val ((B.d.nonceKit (t / 2)).r (t % 2)))
noncomputable def z (a : Nat) (c : Sig.NP Int) (n : Nat) : Fq := (B.yb a n : Fq) + (toq c * polysQ k.s (n / 256)).coeff (n % 256)
/-- The streams between honest holders, and the hidden part of value e of the keys of i in phase p. -/
def st : Lab → Id → Id → Nat → FP := rdS B.lt (.inl ())
def xi (p : Nat) (i : Id) (e : Nat) : FP := keyAmong B.st B.H i (8192 * p + 7680 + e)
end HBat
namespace PB
/-- The hidden part of every stored share in the line of the target: s and Γ modulo P, s_1 modulo q. -/
def hk (k : FKey) : Sec :=
  ⟨fun n => if n < 2816 then (k.s n : FP) else if n < 2944 then (((rowL.Gam k.s).coeff (n - 2816) : Int) : FP) else 0,
   fun n => if n < 1280 then (k.s n : Fq) else 0⟩
/-- The draw with ŝ = s − s̃, when d.sh holds s̃. -/
def flip (k : FKey) (d : BatchDraw) : BatchDraw := { d with sh := fun n => ((k.s n - d.sh n) % 16291530649).toNat }
def hidB (k : FKey) (f K : Nat) (live ins : Nat → Bool) (xk : Nat → FP) (d : BatchDraw) : Sec :=
  ⟨fun n => if n < 2816 then (k.s n : FP) else (newB f K live ins xk (fun _ => 0) (flip k d)).p n,
   (newB f K live ins xk (fun _ => 0) (flip k d)).q⟩
end PB

/-- What the caller knows of a batch that is ready: the visible parts of outputs and keys, the corrupt places, the holders, the
kits that are not empty, the places of uniform values, and the known parts of the commitments. -/
structure Views where
  a : Id → Sec
  kv : Id → Sec
  C : List Id
  W : List Id
  vt : List Nat
  live : Nat → Bool
  ins : Nat → Bool
  kn : Nat → Nat → Fq
namespace Views
variable (V : Views) (k : FKey) (B : HBat)
structure Ok : Prop where
  sets : V.W.Nodup ∧ V.C.Nodup ∧ (∀ i ∈ V.W ++ V.C, i.val < 128) ∧ 2 * B.f < V.W.length ∧ V.C.length ≤ B.f ∧ B.H = V.W.filter (· ∉ V.C)
  vt : V.vt.Nodup ∧ ∀ t ∈ V.vt, t < nKit B.K ∧ V.live t = true
  ins : (∀ p e, p < nPh → e < 10 → V.ins (xb + (8192 * p + e)) = true) ∧ ∀ n, pv ≤ n → V.ins n = false
  fit : ∀ n, 2816 ≤ n → n < pv → Fit ptP B.f B.H (fun i => (V.a i).p n) 0
  zero : ∀ i ∈ B.H, ∀ l ∈ B.H, ∀ p n, p < 32 → n < 60 → ownAt (V.a i) p l n = 0 ∧ farAt (V.a i) p l n = 0
/-- The true outputs, the true key and the party at place i; the rows of a phase, and its sides with their true values. -/
def out (i : Id) : Sec := ((V.a i).add ((PB.hidB k B.f B.K V.live V.ins B.xk B.d).at V.C i)).add ⟨privAt B.st B.H i, fun _ => 0⟩
def key (i : Id) : Sec := (V.kv i).add ((PB.hk k).at V.C i)
def partySlot (i : Id) : PartySlot := ⟨B.f, V.W, i⟩
def rows (I : List Nat) (cs : List (Sig.NP Int)) : Rows := withKits I ((V.vt.drop (3 * phNo I)).take (nonces I).length) cs
def opens (I : List Nat) (cs : List (Sig.NP Int)) : List (Nat × FP) := (V.rows I cs).map fun x => (x.2.1, B.v k x.1 x.2.1 x.2.2)
end Views
/-- A phase, with its challenges once they were asked for. -/
structure PhH where
  b : Nat
  I : List Nat
  M : Bytes
  y : Option (List (Sig.NP Int)) := none
structure StH where
  kr : KSt := {}
  bats : List HBat := []
  vw : Nat → Option Views := fun _ => none
  phs : List PhH := []
  /-- reclaimed items, by batch, and signed messages -/
  ret : List (Nat × Nat) := []
  msgs : List Bytes := []
/-- What place i of a batch that is ready forms. -/
inductive Job
  | psi (I : List Nat) (M : Bytes)
  | test (I : List Nat) (cs : List (Sig.NP Int))
  | row (I : List Nat)
  | part (I : List Nat) (j : Nat)
  | encResp (I : List Nat) (g : Nat)
  | key (I : List Nat) (g : Nat) (x : List FP)
  | chk (I : List Nat) (j : Nat) (ys : List FP)
inductive QH
  | hash (x : Bytes)
  | kg (q : KQ)
  | sample (f K : Nat) (H : List Id) (xk : Nat → FP)
  | ready (b : Nat) (V : Views)
  | job (b : Nat) (i : Id) (w : Job)
inductive AH
  | y (y : Y)
  | kg (a : KA)
  /-- s − ŝ and the hidden parts of all commitments -/
  | drawn (st : Nat → Nat) (w : List Fq)
  | vec (v : Vec)
  | bytes (b : Bytes)
abbrev AdvH := Prog QH AH (Bytes × Bytes)
/-- A string under a key counts as the calls of H that it may take. -/
def QH.isHash : QH → Nat | .hash _ => 1 | .job _ _ (.part ..) => 268 | .job _ _ (.encResp ..) => 268 | _ => 0
def QH.isMsg : QH → Nat | .hash _ => 0 | _ => 1
noncomputable def StH.at (s : StH) (b : Nat) (I : List Nat) : Option (PhH × Nat) := s.phs.zipIdx.find? fun x => x.1.b = b ∧ x.1.I = I

noncomputable def work (E : Env) (k : FKey) (sh : Nat → Fq) (s : StH) (b : Nat) (B : HBat) (V : Views) (i : Id) (w : Job) : Prog Bytes Y (AH × StH) :=
  let fm := fun x => AH.vec (form E (V.out k B i) (V.key k i) x); let G := V.partySlot B i
  let after := fun (I : List Nat) (c : Prop) (f : List (Sig.NP Int) → Prog Bytes Y (AH × StH)) => match (s.at b I).bind (·.1.y) with
    | some cs => if c then f cs else Prog.fail
    | none => Prog.fail
  let str := fun I x => (shut (V.out k B i) (V.key k i) I x).map fun z => (AH.bytes z, s)
  match w with
  | .psi I M => match s.at b I with
    | some (φ, _) => if φ.M = M then .ret (fm (.psi I M), s) else Prog.fail
    | none => if ¬ (Shape I ∧ phNo I < min nPh (V.vt.length / 3) ∧ (∀ φ ∈ s.phs, φ.b = b → ∀ c ∈ I, c ∉ φ.I) ∧
          ∀ c ∈ I.dropLast, 32 ≤ c → (b, c) ∈ s.ret) then Prog.fail else
        .ret (fm (.psi I M), { s with phs := s.phs ++ [{ b := b, I := I, M := M }], msgs := M :: s.msgs })
  | .test I cs => match s.at b I with
    | some (φ, u) => (muProg (k.key E sh) φ.M).bind fun μ =>
        (pickSeed E (E.xa k.rho) μ (tab 10 fun e => (B.d.ex (8192 * phNo I + e) : FP))
          (((nonces I).map fun a m => B.w E k a m + V.kn a m).zipIdx)).bind fun o => if (o.mapM id).map flatP ≠ some cs then Prog.fail else
          .ret (fm (.v (tab 2816 fun n => (B.d.sh n : FP)) I (V.rows I cs)), { s with phs := s.phs.set u { φ with y := some cs } })
    | none => Prog.fail
  | .row I => after I True fun cs => .ret (fm (.row G I (V.opens k B I cs)), s)
  | .part I j => after I (0 < j ∧ j < (nonces I).length) fun cs => str I (.part G (V.opens k B I cs) j)
  | .encResp I g => after I (g < 2 * (nonces I).length) fun cs => str I (.encResp g (cs.getD g 0))
  | .key I g x => after I (g < 2 * (nonces I).length) fun _ =>
      .ret (fm (.key I g x), if x = keyOf (V.out k B i) (phNo I) g then { s with ret := (back I g).map (b, ·) ++ s.ret } else s)
  | .chk I j ys => after I (j < (nonces I).length) fun _ => .ret (fm (.chk G I j ys), s)
/-- The functionality for the key k with n blocks. A call outside its rules ends the game. -/
noncomputable def funH (E : Env) (k : FKey) (n : Nat) (s : StH) : QH → Prog Bytes Y (AH × StH)
  | .hash x => (askH x).map fun y => (.y y, s)
  | .kg q => .coin (k.kr E s.kr q) fun r => .ret (.kg r.1, { s with kr := r.2 })
  | .sample f K H xk =>
    if ¬ (1 ≤ f ∧ f ≤ 63 ∧ K = 32 ∧ s.kr.e.isSome ∧ H.Nodup ∧ 2 ≤ H.length ∧ (s.bats.map (·.K / 4)).sum + K / 4 ≤ n) then
      Prog.fail else
    .coin (batchDraw f K) fun d => .coin (unifT (Ix → FP)) fun lt => let B : HBat := ⟨f, K, H, xk, d, lt⟩
      .ret (.drawn d.sh ((List.range K).flatMap fun a => tab 1536 (B.w E k a)), { s with bats := s.bats ++ [B] })
  | .ready b V => match s.bats[b]? with
    | some B => if s.vw b = none ∧ V.Ok B then .ret (.vec .nil, { s with vw := upd s.vw b (some V) }) else Prog.fail
    | none => Prog.fail
  | .job b i w => match s.bats[b]?, s.vw b, s.kr.e with
    | some B, some V, some sh => if i ∈ B.H then work E k sh s b B V i w else Prog.fail
    | _, _, _ => Prog.fail

/-- Success against it, under the shifted key. A key that fails the test counts as a loss. -/
noncomputable def succFH (E : Env) (n : Nat) (A : AdvH) : Rat :=
  fkey.E fun k => if k.pass then (((A.via (funH E k n) {}).bind fun r => match r.2.kr.e with
    | some e => if r.1.1 ∈ r.2.msgs then .ret false else verifyProg E (k.key E e) r.1.1 r.1.2
    | none => .ret false).out sysH).Pr id else 0
/-- Guessed seeds and keys; keys that meet; values of H that meet, for n blocks, qH calls of H and qM
other calls. -/
def δ2 (n qH qM : Nat) : Rat := ((qH : Rat) + 512 * qM + 1) * (n + 1) / 2 ^ 324 + ((n : Rat) + 1) ^ 2 / 2 ^ 306 +
  ((qH : Rat) + 1024 * qM + 4) ^ 2 / 2 ^ 512

end E2E
