import Model.S2.BoxG
import Model.QT.Defs
namespace E2E.S2
open MM Fields Classical Skel Skel.Q E2E.RO E2E.SB
variable {K : Kem1}
abbrev Reg' (K : Kem1) := Reg2 Bytes Y (Call K) Big
variable {R : Reg' K} {α : Type}
abbrev Adv2 (R : Reg' K) (α : Type) := Env → QP2 R (RCmd K) (RAns K) α
/-- At most qH calls of H, classical or in superposition; q superposition calls and qR classical calls of the protocol's oracle;
qM other commands, among them qA approvals of key runs and clones. -/
def Within2 (A : Adv2 R α) (qH q qR qM qA : Nat) : Prop :=
  ∀ E, (A E).Budget RCmd.isHash 1 0 qH ∧ (A E).Budget (fun _ => 0) 0 1 q ∧ (A E).Budget RCmd.isRo 0 0 qR ∧
    (A E).Budget RCmd.isMsg 0 0 qM ∧ (A E).Budget RCmd.isKeyed 0 0 qA
/-- No hit, as RO.Once. -/
def Once2 : List Drawn → QP2 R (RCmd K) (RAns K) α → Prop
  | _, .ret _ => True
  | l, .ask q k => (∀ h, q ≠ .copy h) ∧ (∀ d, q.drawn = some d → d ∉ l) ∧ ∀ a, Once2 (q.drawn.toList ++ l) (k a)
  | l, .coin _ k => ∀ b, Once2 l (k b)
  | l, .meas _ k => ∀ o, Once2 l (k o)
  | l, .qry _ k => Once2 l k
  | l, .qry' _ k => Once2 l k
def NoHit2 {K : Kem1} {R : Reg' K} {α : Type} (A : Adv2 R α) : Prop := ∀ E, Once2 [] (A E)

section
variable (pr : RWorld K → Prop) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) (A : Adv2 R α)
  (fin : Env → α → RWorld K → BP K Bool)
/-- The honest parties and the end of the game around the adversary, on the table h of H. -/
noncomputable def gameT (E : Env) (h : Bytes → Y) : QP R.snd (BQ K) (BA K) Bool :=
  (((A E).fixFst h).via (rctrl U cap E c.np named) (fun _ => []) {}).bind fun r => .ofProg (if pr r.2 then fin E r.1 r.2 else .ret false)
/-- E is drawn, H is read on the points of its register, and the store starts with that table. -/
noncomputable def around (R : Reg' K) (F : Env → (Bytes → Y) → Table Bytes Y → Rat) : Rat :=
  envLaw.E fun E => ((readAll R.y0 R.toReg.pts).run (lazy (univ Y)) []).E fun u => F E u.1 u.2
noncomputable def qsucc : Rat :=
  around R fun E h τ => val (univ Big) [] (realU cd c.nk c.cm (gameT pr U cap c named A fin E h) { τ := τ })
def inL {β : Type} : OP K β → OK K β
  | .ret x => .ret x
  | .ask c k => rd c fun b => inL (k b)
  | .coin d k => .coin d fun b => inL (k b)
noncomputable def ownT (t : Tab K) : Call K ⊕ KemQ K.toKem → KP K ((Big ⊕ KemA K.toKem) × Tab K)
  | .inl c => .coin (lazy (univ Big) t c) fun r => .ret (.inl r.1, r.2)
  | .inr q => .ask q fun a => .ret (.inr a, t)
/-- The game over the plain store as a program over the KEM, with both oracles as spare oracles. -/
noncomputable def kemProg2 : KP K Bool :=
  .coin envLaw fun E => .coin ((readAll R.y0 R.toReg.pts).run (lazy (univ Y)) []) fun u =>
    (((plainK cd (gameT pr U cap c named A fin E u.1) (fun _ => True) [] { τ := u.2 }).den inL).via ownT []).map Prod.fst
/-- The term of the KEM: the gap in the game with many keys and ciphertexts, or single-challenge advantages. -/
noncomputable def kemQ (gap : Bool) (δ γ : Rat) (qA : Nat) : Rat :=
  let T := kemProg2 pr cd U cap c named A fin
  if gap then (T.out (kemSys K.toKem c.nk c.cm true)).Pr id - (T.out (kemSys K.toKem c.nk c.cm false)).Pr id
  else Skel.lsum (List.range c.nk) (fun u => Skel.lsum (List.range c.cm) fun t => advCCA K.toKem (ccaOf K.toKem c.nk c.cm T u t)) +
    c.nk * c.cm * (δ + ((c.cm : Rat) + (255 * qA : Nat)) * γ)
noncomputable def idealVal (g : Call K → Big) : Rat :=
  around R fun E h τ => ev g ind (idealT cd c.nk c.cm true (gameT pr U cap c named A fin E h) [] ({ τ := τ }, {})) R.snd.v0
end

def readRo : List (Call K) → Prog (RCmd K) (RAns K) (Tab K)
  | [] => .ret []
  | c :: l => .ask (.ro c) fun a => match a with | .big b => (readRo l).map ((c, b) :: ·) | _ => Prog.fail
noncomputable def unf (g : Call K → Big) : QP2 R (RCmd K) (RAns K) α → QP R.toReg (RCmd K) (RAns K) α
  | .ret x => .ret x
  | .ask q k => .ask q fun a => unf g (k a)
  | .coin d k => .coin d fun b => unf g (k b)
  | .meas I k => .meas I fun o => unf g (k o)
  | .qry u k => .qry u (unf g k)
  | .qry' u k => (QP.ofProg (readRo (R.snd.pts.filter fun c => ¬ isApart c))).bind fun t =>
      .meas (R.snd.perm (Skel.Q.over (u ++ t) g)).toFst fun _ => unf g k
noncomputable def Adv2.on (A : Adv2 R α) (g : Call K → Big) : QT.QRAdv R.toReg K α := fun E => unf g (A E)

def StmtRealQ (K : Kem1) : Prop := ∀ (R : Reg' K) (pr : RWorld K → Prop) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool)
  (α : Type) (A : Adv2 R α) (fin : Env → α → RWorld K → BP K Bool), OnlyH fin → ∀ E h (τ : Table Bytes Y), Ev fun zs =>
    val (univ Big) [] (realU cd c.nk c.cm (gameT pr U cap c named A fin E h) { τ := τ }) ≤
      mean R.snd zs (realT cd c.nk c.cm (gameT pr U cap c named A fin E h) (· ∈ zs) [] ({ τ := τ }, {}))
def StmtCountQ (K : Kem1) : Prop := ∀ (R : Reg' K) (pr : RWorld K → Prop) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool)
  (α : Type) (A : Adv2 R α) (fin : Env → α → RWorld K → BP K Bool), OnlyH fin → ∀ qH q qR qM qA, Within2 A qH q qR qM qA → ∀ E h,
    let T := gameT pr U cap c named A fin E h
    T.Budget (fun _ => 0) 1 q ∧ T.Budget isPair 0 (255 * qA) ∧ T.Budget BQ.isCall 0 (qR + 2 ^ 15 * qM) ∧
      T.Budget BQ.isOwn 0 (2 ^ 15 * qM) ∧ T.Budget BQ.isCheck 0 (256 * qM) ∧ T.Budget BQ.isDec 0 (255 * qA)
def StmtKemQ (K : Kem1) : Prop := ∀ (R : Reg' K) (pr : RWorld K → Prop) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named gap : Bool)
  (α : Type) (A : Adv2 R α) (fin : Env → α → RWorld K → BP K Bool) (δ γ : Rat), K.toKem.Good δ γ → ∀ qA,
  (∀ E h, (gameT pr U cap c named A fin E h).Budget BQ.isDec 0 (255 * qA)) → Ev fun zs =>
    (around R fun E h τ => mean R.snd zs (plainT cd c.nk c.cm (gameT pr U cap c named A fin E h) true (· ∈ zs) [] ({ τ := τ }, {}))) ≤
    (around R fun E h τ => mean R.snd zs (plainT cd c.nk c.cm (gameT pr U cap c named A fin E h) false (· ∈ zs) [] ({ τ := τ }, {}))) +
      kemQ pr cd U cap c named A fin gap δ γ qA
def StmtLinkQ (K : Kem1) : Prop := ∀ (R : Reg' K) (pr : RWorld K → Prop) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool)
  (α : Type) (A : Adv2 R α) (fin : Env → α → RWorld K → BP K Bool) (g : Call K → Big),
    idealVal pr cd U cap c named A fin g ≤ rplay U cap c.np named pr (A.on g).den fin (@boxGSys K ⟨g⟩ cd c.nk c.cm true false)

end E2E.S2
