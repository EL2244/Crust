import Honest.Coordinator
import Honest.Rare
import Model.Cons
/-! What is claimed of honest sessions of the specification. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable (o : Ops) (U : Setup)

/-- The places G hold stored shares of the name y and the key k, with equal keys at both ends of a pair, and with shares of degree f of a short
x that passes the key test, with t = Ā x. -/
def Kept (G : List Place) (f : Nat) (fl : Place → Option File) (y : Y) (k : Key) (x : Nat → Int) : Prop :=
  Short x ∧ rowL.KeyTest x ∧ k.t = tOf (o.E.xa k.ρ) x ∧ ∃ F : Place → File, FitS f G (fun i => (F i).share.sec) (keySec x) ∧
    ∀ i ∈ G, fl i = some (F i) ∧ (F i).name = y ∧ (F i).key = k ∧ (F i).share.Len (2944, 1280) ∧
      ∀ j ∈ G, j ≠ i → (F i).pk j = (F j).pk i ∧ Octs 64 ((F i).pk j)
/-- No party is corrupt, and seeds, hedges and salts have 64 bytes. -/
def Crew.Sound (C : Crew) : Prop := AllHonest (U.par C.hd) ∧ TaskOk C.hd ∧
  (∀ i, Octs 64 (C.kem i) ∧ Octs 64 (C.hedge i) ∧ C.per i < 2 ^ 64) ∧ ∀ r, Octs 64 (C.salt r)

/-! The rare events. -/
/-- A decapsulation gives another secret. -/
def KemErr (C : Crew) : Prop := ∃ i ∈ (U.par C.hd).places, ∃ x ∈ (C.start o U i).2.cts, bytesOf (K.dec (C.start o U x.1).2.dk x.2.1) ≠ x.2.2
/-- The run identifier, the pair keys and the streams modulo P, from the first messages and the stored shares alone. -/
def Crew.rid (C : Crew) : Y := pubH o (.rid C.hd C.name ((U.par C.hd).places.map fun i => (C.start o U i).2.nonce))
def Crew.pk (C : Crew) (i j : Place) : Bytes :=
  let x := fun a b => (((C.start o U a).2.cts.lookup b).getD ([], []))
  if j ∈ keyPlaces (U.par C.hd) i then pairKey o (x i j).2 (x j i).2 i j
    (if C.hd.kind = .keygen then .inl C.hd.desc else .inr (pubH o (.task C.hd C.name))) (x (lo i j) (hi i j)).1 (x (hi i j) (lo i j)).1
  else (C.start o U i).2.pk j
def Crew.lanes (C : Crew) : Ix → FP := fun ⟨_, l, a, b, n⟩ => let R := U.par C.hd
  if a ∉ R.places then 0 else (Spec.fetch o R a (C.rid o U) (C.pk o U a) ((partners R a).map fun j => (j, derive o (C.pk o U a j) (.run (C.rid o U) (lo a j) (hi a j))))).p l a b n
/-- The sum of the wide integers. -/
def wides (G : List Place) (P : Place → SP) (n : Nat) : Int :=
  (G.map fun i => Par.wide (vw (omOf [o.ro (.key (derive o (P i).sv (.seed (P i).th i 0)) .wide)]) i) n).sum
/-- A masked value of the conversion leaves (−P/2, P/2). P is the state after round 23, and P' the last one. -/
def Wraps (G : List Place) (x : Nat → Int) (P P' : Place → SP) : Prop := let V := tieOf (((P' (G.headD 0)).cs.getD []).getD 23 .nil).word
  (∃ n, n < 2816 ∧ 8145765324 < (x n - wides o G P n).natAbs) ∨ ∃ l, l < 86 ∧
    8145765324 < (Sig.sumTo 2816 (fun n => (V.getD l []).getD n 0 * x n) + wides o G P (2816 + l)).natAbs

/-- **Key generation.** All parties report one name and key, and hold sound stored shares. -/
def Keygen : Prop := ∀ o U (C : Crew), C.Sound U → C.hd.kind = .keygen → C.hd.kh = none → C.name = none →
  let R := U.par C.hd; let s := session o U C 28; let x := keyK R (C.lanes o U)
  ¬ KemErr o U C → ¬ FewK R (C.lanes o U) → rowL.KeyTest x → ¬ Wraps o R.S x (session o U C 23).P s.P →
  ∃ y k, Kept o R.S R.f s.file y k x ∧ ∀ i ∈ R.S, s.out i = .report C.hd.desc y k none
/-- **Resharing.** All new parties report one name, and hold sound stored shares of the same key and secret. -/
def Reshare : Prop := ∀ o U (C : Crew) y k x, C.Sound U → C.hd.kind = .reshare → C.hd.desc ≠ C.hd.newDesc → C.hd.kh = some k → C.name = some y →
  let R := U.par C.hd; let s := session o U C 7
  Kept o R.S R.f C.file y k x → (∀ j ∈ R.N, C.file j = none) → ¬ KemErr o U C →
  ∃ y', Kept o (R.N.map (· - 128)) R.f' (fun i => s.file (i + 128)) y' k x ∧ ∀ j ∈ R.N, s.out j = .report C.hd.newDesc y' k (some y)

/-- The holders of a batch are ready: they hold shares of x, and of the values a of the ideal batch on the draw d, and
agree with the coordinator on all public values. -/
structure Ready (hd : E2E.Head) (k : Key) (x : Nat → Int) (d : BatchDraw) (a : Sec) (rs : RS) (wh : List Fq) (P : Place → SP) : Prop where
  ok : AllHonest (U.par hd) ∧ hd.kind = .batch ∧ hd.kh = some k
  key : Short x ∧ rowL.KeyTest x ∧ k.t = tOf (o.E.xa k.ρ) x ∧ FitS (U.par hd).f (U.par hd).S (fun i => (P i).share.sec) (keySec x)
  draw : (batchDraw (U.par hd).f 32).Supp d ∧ ∀ n, n < pv →
    a.p n = (newB (U.par hd).f 32 (fun t => ((U.par hd).cand rs.cs t).isSome) (U.par hd).inX (fun _ => 0) (fun _ => 0) d).p n
  fit : (∀ n, n < pv → Fit ptP (U.par hd).f (U.par hd).S (fun i => (P i).out.p n) (a.p n)) ∧
    ∀ n, Fit ptQ (U.par hd).f (U.par hd).S (fun i => (P i).out.q n) (a.q n)
  pairs : ∀ i ∈ (U.par hd).S, ∀ j ∈ (U.par hd).S, j ≠ i → ∀ p n, p < 32 → n < 60 → ownAt (P i).out p j n = farAt (P j).out p i n
  /-- the commitment of nonce c is Ā (ŷ + y^pub) -/
  commit : ∀ c m, c < 32 → m < 1536 → wFull (o.E.xa k.ρ) (U.par hd) rs.cs wh c m =
    (abar (o.E.xa k.ρ) (polyQ (fun n => a.q (2816 * c + n) + ypub (U.par hd) rs.cs rs.h c n) 0) (m / 256)).coeff (m % 256)
  /-- a nonce modulo q is a sum of rounded shares of the nonce modulo P, under the dithers of the dealers -/
  round : ∀ c, c < 32 → ∀ n, n < 2816 → ∃ (X : Place → FP) (δ : FP), lsum (U.par hd).D X + δ = (d.nonce c n : FP) ∧
    a.q (2816 * c + n) + ypub (U.par hd) rs.cs rs.h c n = lsum (U.par hd).D (fun i => ((roundL n (X i).val
      ((U.par hd).dither (vw (P i).ω i) (2816 * (U.par hd).live rs.cs c + n)) : Int) : Fq)) + ((roundL n δ.val 0 : Int) : Fq)
  codes : ∀ i ∈ (U.par hd).S, (∀ c ∈ (P i).unused, c ∉ (P i).phases.flatMap (·.I) ∧ (1024 ≤ c → c - 1024 < (U.par hd).nph rs.cs)) ∧
    (∀ φ ∈ (P i).phases, Shape φ.I) ∧ (P i).psk.length = (P i).phases.length
  partySlot : ∀ i ∈ (U.par hd).S, (P i).hd = hd ∧ (P i).i = i ∧ (P i).dead = false ∧ (P i).rid.isSome ∧ (P i).name.isSome ∧ (P i).th = rs.th ∧
    (∃ c c', (P i).cs = some (rs.cs ++ [c, c'])) ∧ rs.cs.length = 17 ∧ (P i).wh = wh ∧ (P i).st = tab 2816 (fun n => (x n : FP) - (d.sh n : FP)) ∧
    ∀ j ∈ (U.par hd).S, j ≠ i → (P i).pk j = (P j).pk i ∧ Octs 64 ((P i).pk j)
/-- The blocks for the dithers of dealer i, and Ā ŷ as the coordinator reads it from the messages b of round 20. -/
def Crew.dithers (C : Crew) (i : Place) : Om := omOf (tab 40 fun c =>
  o.ro (.key (derive o (C.start o U i).2.sv (.seed (session o U C 1).rs.th i c)) (.dither (C.rid o U) (C.salt 0) i c)))
def loaded (hd : E2E.Head) (s : RS) (b : Place → Bytes) : List Fq := let R := U.par hd
  readLong ptQ R.f R.S (fun j => ((postForm R.S (post R 1) j).read (inside o (fun i => peers U hd i 20) b s.th false 0 j)).m.ent.q) (1536 * 32)
/-- **A batch.** The holders are ready, on the draw that the streams give, and all items are unused. -/
def Batch : Prop := ∀ o U (C : Crew) y k x, C.Sound U → C.hd.kind = .batch → C.hd.kh = some k → C.name = some y →
  let R := U.par C.hd; let s := session o U C 20
  Kept o R.places R.f C.file y k x → (side o U C.hd C.salt (C.rid o U)).wd 1 ≠ .none → ¬ FewP R (C.lanes o U) →
  ∃ d a wh, Ready o U C.hd k x d a s.rs wh s.P ∧ (∀ i ∈ R.S, (s.P i).unused = R.codes s.rs.cs) ∧ Drawn R (C.lanes o U) s.rs.cs d ∧
    wh = loaded o U C.hd (session o U C 19).rs (fun i => outOf ((session o U C 19).out i)) ∧ ∀ i ∈ R.D, (s.P i).ω = C.dithers o U i

/-- A phase of the specification. -/
def phase (R : Par) (rs : RS) (q : Req) (P : Place → SP) : Said × (Place → SP) :=
  drive o R rs q (fun Q e inp msg => ((call o U Q e inp msg).2.1, outOf (call o U Q e inp msg).1)) P
/-- The form of a request. -/
def Req.Form (q : Req) (R : Par) : Prop := Shape q.I ∧ IsBytes q.ms ∧ IsBytes q.M ∧ q.X3 ⊆ q.X2 ∧ q.X2 ⊆ q.X1 ∧ q.X1 ⊆ R.S ∧
  ∀ i, q.lk i < 4 ^ (nonces q.I).length
/-- Those who take the request hold its items, pass its masks and are a quorum for A; more than 2f go on to the end; more than f
encrypted shares of the response come for each challenge. -/
structure Asked (hd : E2E.Head) (q : Req) (P : Place → SP) : Prop where
  form : q.Form (U.par hd)
  head : q.M.head? ≠ some 255
  nodup : q.X1.Nodup ∧ q.X2.Nodup ∧ q.X3.Nodup
  wide : ∀ i ∈ q.X1, Masks U hd i q.ms ∧ Wide U hd i q.ms q.X1 ∧ ∀ c ∈ q.I, c ∈ (P i).unused
  many : 2 * (U.par hd).f < q.X3.length ∧ ∀ g, g < 2 * (nonces q.I).length → (U.par hd).f < (q.lockers g).length
/-- The test of the layer accepts the challenge c for the nonce and the side in z; the challenge that the tests select. -/
def Accepts (x : Nat → Int) (d : BatchDraw) (z : Nat × Nat × Sig.NP Int) : Prop :=
  let τ := d.nonceKit (z.2.1 / 2); let s := z.2.1 % 2
  liveU (sideU τ.u s) ∧ rowL.Admits ((rowL.expo x (d.nonce z.1) z.2.2 + τ.kept s) % 16291530649) (τ.r s)
def selected (x : Nat → Int) (d : BatchDraw) (L : List (Nat × Nat × Sig.NP Int)) : Option Nat :=
  (List.range L.length).find? fun g => decide (Accepts x d (L.getD g (0, 0, 0)) ∧ ¬ Accepts x d (L.getD (g + 1 - 2 * (g % 2)) (0, 0, 0)))
/-- The items of those who took the request are spent, and those after challenge g return at X3. -/
def Spends (q : Req) (g : Option Nat) (P P' : Place → SP) : Prop := ∀ i, let rest := (P i).unused.filter (· ∉ q.I)
  if i ∉ q.X1 then P' i = P i else (P' i).unused = match g with
    | some g => if i ∈ q.X3 then returns ((P i).phases.flatMap (·.I) ++ q.I) rest q.I g else rest
    | none => rest
/-- Without a pair at each place no message 2 leaves. Else the coordinator finds the challenge that the tests select and its keys, the response z
at this challenge is y_1 + c s_1 + δ for the shift δ, so A z − c t + (y_2 + c s_2) = w + A δ, c is the challenge at the offset that goes to
Assemble, the later nonces return, and more holds. -/
def Ends (R : Par) (k : Key) (x : Nat → Int) (d : BatchDraw) (a : Sec) (rs : RS) (wh : List Fq) (q : Req) (m : Said) (P P' : Place → SP)
    (more : Nat → Sig.NP Int → Prop) : Prop :=
  let ψ := psiOf o R rs q m; let A := o.E.xa k.ρ
  ψ = tab 10 (fun e => (d.ex (8192 * phNo q.I + e) : FP)) ∧ match evalH o.H (picksOf o.E A R rs.cs wh (evalH o.H (muProg k q.M)) ψ q.I) with
  | none => (∀ i, m.m2 i = []) ∧ Spends q none P P'
  | some L => let sel := selected x d (withKits q.I (R.kits rs.cs q.I) L)
    chalIxOf o R q m.m3 = sel ∧ Spends q sel P P' ∧ ∀ g, sel = some g →
      let c := L.getD g 0; let e := (nonces q.I).getD (g / 2) 0; let wt := wtAt o R k rs wh q.I ψ g; let z := response o R rs q m g
      (∀ i ∈ q.X3, keyUp o R q m.m3 (g / 2 + 1) i = keyOf (P i).out (phNo q.I) g) ∧
      chalAt o k q.M wt (offsetOf o k q.M wt c) = c ∧ offsetOf o k q.M wt c ∈ best32 A wt ∧
      (∀ n, n < 1280 → z n = a.q (2816 * e + n) + ypub R rs.cs rs.h e n +
        (toq c * polysQ x (n / 256)).coeff (n % 256) + ((offs (shiftAt o ψ g) n : Int) : Fq)) ∧ (∀ i, i < 6 →
        matVec A (polyQ z 0) i - toq c * polyQ (k.t.getD · 0) 0 i +
          (polyQ (fun n => a.q (2816 * e + n) + ypub R rs.cs rs.h e n) 0 (5 + i) + toq c * polysQ x (5 + i)) =
        polyQ (wFull A R rs.cs wh e) 0 i + matVec A (polysQ (offs (shiftAt o ψ g))) i) ∧ more g c
/-- **A phase**, with silent holders. All holders are ready for further requests. -/
def Phase : Prop := ∀ o U hd k x d a rs wh P (q : Req), Ready o U hd k x d a rs wh P → Asked U hd q P →
  let s := phase o U (U.par hd) rs q P
  Ready o U hd k x d a rs wh s.2 ∧ Ends o (U.par hd) k x d a rs wh q s.1 P s.2 fun _ _ => True
end
end Threshold.Moulin.Hon
