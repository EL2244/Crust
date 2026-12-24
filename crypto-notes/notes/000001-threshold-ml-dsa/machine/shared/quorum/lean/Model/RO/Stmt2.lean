import Model.RO.BoxI
import Model.Stmt
namespace E2E.RO
open MM Fields Classical Skel E2E

def KemQ.isDec (K : Kem) : KemQ K → Nat | .dec .. => 1 | _ => 0
/-- KEM: cca T u t is the explicit adversary that plants its challenge in ciphertext number t for key number u. -/
def StmtKem (K : Kem) (cca : (nk cm : Nat) → Prog (KemQ K) (KemA K) Bool → Nat → Nat →
    K.EK → K.CT → (Fin 32 → Fin 256) → Prog K.CT (Fin 32 → Fin 256) Bool) : Prop :=
  ∀ (δ γ : Rat), K.Good δ γ → ∀ (nk cm nd : Nat) (T : Prog (KemQ K) (KemA K) Bool), Prog.Budget (KemQ.isDec K) T nd →
    (T.out (kemSys K nk cm true)).Pr id ≤ (T.out (kemSys K nk cm false)).Pr id +
      Skel.lsum (List.range nk) (fun u => Skel.lsum (List.range cm) fun t => advCCA K (cca nk cm T u t)) +
      nk * cm * (δ + ((cm : Rat) + nd) * γ)

variable {K : Kem1}
def BQ.isCheck : BQ K → Nat | .check .. => 1 | _ => 0
def BQ.isDec : BQ K → Nat | .dec .. => 1 | _ => 0
/-- The oracle calls that a call of the store makes, and those of calls that only honest parties make. -/
def BQ.isCall : BQ K → Nat
  | .hash _ => 0 | .vkey _ _ _ l => l.length + 1 | .pair .. => 2 | .seal _ _ _ _ _ hs => hs.length + 2 | _ => 1
def BQ.isOwn : BQ K → Nat | .ro _ => 0 | q => q.isCall
/-- The draw is ideal: guessed or colliding secrets of 64 bytes, colliding nonces and hashes, equal ciphertexts. -/
def δDraw (γ : Rat) (ne nd n : Nat) : Rat := 3 * n * n / 2 ^ 512 + ne * ((ne : Rat) + nd) * γ
def StmtDraw (K : Kem1) : Prop := ∀ (cd : Codec) (δ γ : Rat), K.toKem.Good δ γ → ∀ (nk cm nd n : Nat) (T : BP K Bool),
  Prog.Budget BQ.isDec T nd → Prog.Budget BQ.isCall T n →
  (T.out (fair cd (boxSys K cd nk cm))).Pr id ≤ (T.out (fair cd (boxISys K cd nk cm false true))).Pr id + δDraw γ (nk * cm) nd n
/-- Pairwise keys, seeds and the seal are ideal: guessed KEM keys, echo tags, view tags and sums, and secrets of 64 bytes. -/
def δBox (γ : Rat) (nc m n : Nat) : Rat :=
  1 * n / 2 ^ 256 + (2 * nc : Nat) / 2 ^ 256 + 2 * m * n * γ / 2 ^ 256 + 4 * m * n / 2 ^ 512 + 1 * n * n / 2 ^ 512
def Never {Q A : Type} : Prog Q A Bool → Prop
  | .ret b => b = false
  | .ask _ k => ∀ a, Never (k a)
  | .coin _ k => ∀ b, Never (k b)
/-- T' runs as T, but it has won where a key without bytes is asked for, unless T has lost for good. -/
inductive Cuts : BP K Bool → BP K Bool → Prop
  | win (T) : Cuts T (.ret true)
  | lose {T} (T') : Never T → Cuts T T'
  | coin {β : Type} (d : Dist β) {f g : β → BP K Bool} : (∀ b, d.Supp b → Cuts (f b) (g b)) → Cuts (.coin d f) (.coin d g)
  | ask (q) {f g} : (∀ h, q ≠ .tell h) → (∀ a, Cuts (f a) (g a)) → Cuts (.ask q f) (.ask q g)
  | tell (h) {f g} : (∀ v, Cuts (f (.bytes v)) (g (.bytes v))) → g (.bit false) = .ret true → Cuts (.ask (.tell h) f) (.ask (.tell h) g)
def StmtBox (K : Kem1) : Prop := ∀ (cd : Codec) (δ γ : Rat), K.toKem.Good δ γ → ∀ (nk cm nc m n : Nat) (T T' : BP K Bool), Cuts T T' →
  Prog.Budget BQ.isCheck T nc → Prog.Budget BQ.isOwn T m → Prog.Budget BQ.isCall T n →
  (T.out (fair cd (boxISys K cd nk cm false false))).Pr id + nc / 2 ^ 256 ≤ (T'.out (fair cd (boxISys K cd nk cm true false))).Pr id + δBox γ nc m n
/-- Tags that are tested before they are made. -/
def StmtEarly (K : Kem1) (S S' : Sys (BQ K) (BA K)) : Prop := ∀ (nc : Nat) (T : BP K Bool), Prog.Budget BQ.isCheck T nc →
  (T.out S).Pr id ≤ (T.out S').Pr id + nc / 2 ^ 256
def RCmd.isHear : RCmd K → Bool | .hear .. => true | _ => false
def RAns.isCut : RAns K → Bool | .cut => true | _ => false
/-- The adversary stops when a call with hr is answered by cut, and this counts as a win. -/
def stop {Q α : Type} (hr : Q → Bool) : Prog Q (RAns K) α → Prog Q (RAns K) (Option α)
  | .ret x => .ret (some x)
  | .ask q k => .ask q fun a => if hr q && a.isCut then .ret none else stop hr (k a)
  | .coin d k => .coin d fun b => stop hr (k b)
def orCut {α : Type} (fin : Env → α → RWorld K → BP K Bool) (E : Env) (o : Option α) (s : RWorld K) : BP K Bool :=
  match o with | some x => fin E x s | none => .ret true
/-- B' runs as B until a dispute is answered by cut. -/
inductive Stops {α : Type} : Prog (RCmd K) (RAns K) α → Prog (RCmd K) (RAns K) (Option α) → Prop
  | ret (x) : Stops (.ret x) (.ret (some x))
  | coin {β : Type} (d : Dist β) {f g} : (∀ b, Stops (f b) (g b)) → Stops (.coin d f) (.coin d g)
  | ask (q) {f g} : (∀ a, (q.isHear && a.isCut) = false → Stops (f a) (g a)) → Stops (.ask q f) (.ask q g)
def StmtNoCut (K : Kem1) (S : Codec → Nat → Nat → Sys (BQ K) (BA K)) : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat)
    (named : Bool) (α : Type) (A : RAdv K α) (A' : RAdv K (Option α)) (fin : Env → α → RWorld K → BP K Bool), np ≤ 2 ^ 120 →
  (∀ E, Stops (A E) (A' E)) →
  rplay U cap np named (Borne U) A' (orCut fin) (S cd nk cm) ≤ rplay U cap np named (Borne U) A fin (S cd nk cm)

def RCmd.isHash : RCmd K → Nat | .hash _ => 1 | _ => 0
def RCmd.isRo : RCmd K → Nat | .ro _ => 1 | _ => 0
def RCmd.isMsg : RCmd K → Nat | .hash _ => 0 | .ro _ => 0 | _ => 1
/-- Approvals of key runs and clones: each lets one more process decapsulate. -/
def RCmd.isKeyed : RCmd K → Nat | .okRun .. => 1 | .copy _ => 1 | _ => 0
def OnlyH {α : Type} (fin : Env → α → RWorld K → BP K Bool) : Prop := ∀ E o s, Prog.Budget BQ.isCall (fin E o s) 0
def StmtFair (K : Kem1) : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (pr : RWorld K → Prop) (α : Type)
    (A : RAdv K α) (fin : Env → α → RWorld K → BP K Bool), OnlyH fin →
  (∀ nk cm, rplay U cap np named pr A fin (boxSys K cd nk cm) ≤ rplay U cap np named pr A fin (fair cd (boxSys K cd nk cm))) ∧
  ∀ E qR qM qA, Prog.Budget RCmd.isRo (A E) qR → Prog.Budget RCmd.isMsg (A E) qM → Prog.Budget RCmd.isKeyed (A E) qA →
    Prog.Budget BQ.isCheck (rprog U cap np named pr A fin E) (256 * qM) ∧
    Prog.Budget BQ.isOwn (rprog U cap np named pr A fin E) (2 ^ 15 * qM) ∧
    Prog.Budget BQ.isCall (rprog U cap np named pr A fin E) (qR + 2 ^ 15 * qM) ∧
    Prog.Budget BQ.isDec (rprog U cap np named pr A fin E) (255 * qA)

def StmtGood (K : Kem1) : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) (α : Type) (A : RAdv K α)
    (fin : Env → α → RWorld K → BP K Bool),
  rplay U cap np named (HoldsGood U) A fin (boxISys K cd nk cm true false) ≤
    rplay U cap np named (Borne U) A fin (boxISys K cd nk cm true false) ∧
  ∀ S, rplay U cap np named (FewHits U) A fin S ≤ rplay U cap np named (HoldsGood U) A fin S

/-- One copy of each description for each run, so that each run that stores finds empty disks. -/
def wide (U : Setup) (cap : Caps) : Setup := ⟨fun n => U.com (n / (cap.run + 1)), fun n => U.fit _, fun n => U.fit2 _⟩
def StmtRef (K : Kem1) (sim : Codec → (U : Setup) → Caps → (np nk cm : Nat) → Bool → {α : Type} → RAdv K α → Adv α) : Prop :=
  ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool), np ≤ 2 ^ 120 →
    (∀ A, rplay U cap np named (Borne U) A (rforged (RSigned U)) (boxESys K cd nk cm) ≤
      succUF (wide U cap) cap false (Signed (wide U cap)) (sim cd U cap np nk cm named A)) ∧
    (∀ A, rplay U cap np named (Borne U) A rkeyed (boxESys K cd nk cm) ≤
      succKey (wide U cap) cap (sim cd U cap np nk cm named A)) ∧
    ∀ (α : Type) (A : RAdv K α) E qH qM, Prog.Budget RCmd.isHash (A E) qH → Prog.Budget RCmd.isMsg (A E) qM →
      Prog.Budget Cmd.isHash (sim cd U cap np nk cm named A E) (qH + 600 * qM) ∧
      Prog.Budget Cmd.isMsg (sim cd U cap np nk cm named A E) (2 ^ 18 * qM)
def StmtRefS (K : Kem1) (simS : Codec → (U : Setup) → Caps → (np nk cm : Nat) → RAdv K ((Party × Nat) × Vec) → Adv (Party × Vec)) :
    Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (A : RAdv K ((Party × Nat) × Vec)), np ≤ 2 ^ 120 →
  rplay U cap np false (Borne U) A rguessed (boxESys K cd nk cm) ≤ succShare (wide U cap) cap (simS cd U cap np nk cm A) ∧
  ∀ E qH qM, Prog.Budget RCmd.isHash (A E) qH → Prog.Budget RCmd.isMsg (A E) qM →
    Prog.Budget Cmd.isHash (simS cd U cap np nk cm A E) (qH + 600 * qM) ∧ Prog.Budget Cmd.isMsg (simS cd U cap np nk cm A E) (2 ^ 18 * qM)

end E2E.RO
