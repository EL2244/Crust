import Model.PW.Defs
/-! The steps. -/
namespace E2E.PW
open Lean.Grind MM Fields Classical Skel Skel.U PF2
attribute [local instance] Semiring.natCast Ring.intCast

/-- The batch B holds the late coins κ and the cells c. -/
structure Fits (k : FKey) (B : HBat) (V : Views) (κ : Nat → List FP) (c : Nat × Nat → Cell) : Prop where
  rng : ∀ t, t < 80 → ∀ s, (B.d.nonceKit t).r s < 16291530649
  ph : ∀ p, p < min nPh (V.vt.length / 3) → κ p = (tab 10 fun e => (B.d.ex (8192 * p + e) : FP)) ∧
    (c (p, 0)).er = ((V.vt.drop (3 * p)).take 3).map B.d.nonceKit ∧ ∀ i ∈ B.H, ∀ n, n < 60 →
      (c (p, 1)).T i i n = xiAt (V.out k B i) p n ∧ ∀ l ∈ B.H, l ≠ i → (c (p, 1)).T i l n = rowAt B.st i l p n
def BatOk (B : HBat) : Prop := 1 ≤ B.f ∧ B.K = 32 ∧ B.H.Nodup ∧ 2 ≤ B.H.length
/-- The challenge that opens gives b_j up to its place. -/
def Dat.Ok (y : Dat) : Prop := (∀ g, y.js = some g → g < 6) ∧ ∀ j, j < 3 → sOf y.js j / 3 = j → y.bf j = cOf (sOf y.js j)
noncomputable def valO (T : Prog (CQ (Nat × Nat)) Cell Bool) : Rat := (T.run (once cellLaw cell0 cellIx) fun _ _ => none).E fun r => ind r.1
noncomputable def valF (T : Prog (CQ (Nat × Nat)) Cell Bool) : Rat := (T.run (fresh cellLaw cell0) ()).E fun r => ind r.1
noncomputable def realV (E : Env) (k : FKey) (n : Nat) (A : AdvH) : Prog Bytes Y Bool := (rowPool n).realGame (play (srcV datOf) E k n A)
noncomputable def idealV (dat : Ch → List Row → Tb → Dat) (E : Env) (k : FKey) (n : Nat) (A : AdvH) : Prog Bytes Y Bool :=
  (rowPool n).idealGame (univ Y) (play (srcV dat) E k n A)

def StLate : Prop := ∀ E k n A O, (under O (gameH E k n A)).E ind ≤ (under O (gameR E k n A)).E ind
/-- The draw at ready, in other coordinates. -/
def StDeal : Prop := ∀ (k : FKey) (B : HBat) (V : Views), BatOk B → V.Ok B →
  ∀ (f : Base → Rat) (f' : (Nat → List FP) → (Nat × Nat → Cell) → Rat), (∀ x κ c, Fits k (glue B x) V κ c → f x ≤ f' κ c) →
    baseLaw.E f ≤ keyTab.E fun κ => (prodF (fun _ => cellLaw) (fun _ => cell0) cellIx).E fun c => f' κ c
/-- The entries of funH are those of the first dealer. -/
def StForms : Prop := ∀ (E : Env) (k : FKey) (B : HBat) (V : Views) κ c, BatOk B → V.Ok B → Fits k B V κ c → ∀ i ∈ B.H,
  ∀ (I : List Nat), Shape I → phNo I < min nPh (V.vt.length / 3) →
    let o := V.out k B i; let fm := fun x => AH.vec (form E o (V.key k i) x); let p := phNo I
    (∀ M, fm (.psi I M) = psiAns E V I i M (κ p)) ∧ ∀ cs : Ch, cs.length = 2 * (nonces I).length →
      let y := datOf cs (rowsOf k B I (tsOf I) ((c (p, 0)).er.take (nonces I).length) cs) (c (p, 1)).T
      fm (.v (tab 2816 fun n => (B.d.sh n : FP)) I (V.rows I cs)) = vAns E B V I y i ∧
      (∀ j, j < (nonces I).length → partOf (V.partySlot B i) o I (V.opens k B I cs) j = partY B V I y i j) ∧
      (∀ u, u < 8 → keyO o p (pos u) (sgn u) = keyX (y.T i i) u) ∧
      (∀ g, g < 2 * (nonces I).length → encRespText (zShare o (V.key k i) ((nonces I).getD (g / 2) 0) (cs.getD g 0)) = text B V I y i g) ∧
      ∀ j, j < 3 → ∀ l ∈ (V.partySlot B i).peers, ∀ z, TermOk o p j l z ↔ z.tail = termA (acc V B.H y.T p i) j l (z.headD 0)
/-- Texts are bytes, fit their streams, and have lengths that the data do not change. -/
def StText : Prop := ∀ (B : HBat) (V : Views), BatOk B → V.Ok B → ∀ I y i u, (∀ x ∈ text B V I y i u, x < 256) ∧
  (i ∈ B.H → (text B V I y i u).length ≤ 64 * if u < 6 then 61 else 268) ∧ ∀ y', (text B V I y' i u).length = (text B V I y i u).length
def StBits : Prop := ∀ k B I ts er cs T, (datOf cs (rowsOf k B I ts er cs) T).Ok
/-- The hidden values leave the parts as they are, and move keys and terms. -/
def StAlg : Prop := ∀ (B : HBat) (V : Views), BatOk B → V.Ok B → ∀ I (y : Dat), y.Ok → ∀ d, ∀ i ∈ B.H,
  let y' : Dat := { y with T := shiftT V I y d }
  (∀ j, j < 3 → partY B V I y' i j = partY B V I y i j) ∧
  (∀ u, u < 8 → keyX (y'.T i i) u = moved (keyX (y.T i i) u) (d (i, sOf y.js (pos u))) (cf (sOf y.js (pos u)) u)) ∧
  ∀ j, j < 3 → ∀ l ∈ (V.partySlot B i).peers, ∀ x, termA (acc V B.H y'.T (phNo I) i) j l x = moved (termA (acc V B.H y.T (phNo I) i) j l x)
    (d (i, sOf y.js j)) (if l ∈ B.H ∧ sOf y.js j / 3 = j then ell ptP V.C (ptP l) * (x - xOf V I y l j) else 0)
/-- Over the true pool the answers are those on the moved table. -/
def StServe : Prop := StAlg → ∀ n O κ m (B : HBat) (V : Views) b (y : Dat) i (w : Job), BatOk B → V.Ok B → Shape w.codes → y.Ok → i ∈ B.H → w.Late →
  look m (b, phNo w.codes) = some y.T → (∀ s, s < 9 → (κ ((b, phNo w.codes), i, s)).length = 10) → ∀ g,
    (under O ((serveY B V b y i w).via ((rowPool n).real κ) m)).E g =
      g (ans0 O B V { y with T := shiftT V w.codes y fun x => κ ((b, phNo w.codes), x) } i w, m)
def StTop : Prop := StDeal → StForms → StText → ∀ E k n A O, (under O (gameR E k n A)).E ind ≤ valO (play (src0 O) E k n A)
def StShift : Prop := StBits → StAlg → StServe → ∀ E k n A O, valF (play (src0 O) E k n A) ≤ (under O (realV E k n A)).E ind
def StShut : Prop := StBits → StText → ∀ E k n A O, (under O (idealV datOf E k n A)).E ind ≤ (under O (idealV shownOf E k n A)).E ind
def StLow : Prop := ∀ E k n A O, (under O (idealV shownOf E k n A)).E ind ≤ (under O ((pool n).realGame (prog3 E k n (twoOf E A)))).E ind
/-- The steps before and after the pool of rows, this pool, and the budgets. -/
def StFront : Prop := ∀ E k n A O, (under O (gameH E k n A)).E ind ≤ (under O (realV E k n A)).E ind
def StMid : Prop := ∀ E k n A O, (under O (idealV datOf E k n A)).E ind ≤ (under O ((pool n).realGame (prog3 E k n (twoOf E A)))).E ind
def StRows : Prop := ∀ n, (rowPool n).Good (((n : Rat) + 1) / 2 ^ 325) (1 / 2 ^ 339) (((n : Rat) + 1) ^ 2 / 2 ^ 308)
def StBud : Prop := (∀ E s q, Prog.Budget Q2.isHash (low E s q) q.isHash ∧ Prog.Budget Q2.isMsg (low E s q) q.isMsg) ∧
  (∀ dat E k n s q, Prog.Budget isAsk (deal (srcV dat) E k n s q) (q.isHash + 101 * q.isMsg) ∧
    Prog.Budget isTry (deal (srcV dat) E k n s q) (128 * q.isMsg)) ∧
  ∀ E k kr o l, Prog.Budget isAsk (liftT (finish E k kr o l)) 3 ∧ Prog.Budget isTry (liftT (finish E k kr o l)) 0

end E2E.PW
