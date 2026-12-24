import Model.S2.Defs
import Model.S2.Cells
import Model.SB.Main
import Model.QM.FS
namespace E2E.S2
open MM Fields Classical Skel Skel.Q E2E E2E.RO E2E.SB
variable {K : Kem1}

abbrev OReg (K : Kem1) := Reg (Call K) Big
abbrev OP (K : Kem1) := Prog (Call K) Big
abbrev Tab (K : Kem1) := Table (Call K) Big
abbrev KS (K : Kem1) := RO.KSt K.toKem
abbrev KStep (K : Kem1) := Step (KS K) (KemQ K.toKem) (KemA K.toKem)
/-- Programs that call the oracle and the KEM. -/
abbrev OK (K : Kem1) := Prog (Call K ⊕ KemQ K.toKem) (Big ⊕ KemA K.toKem)
def rd {α : Type} (c : Call K) (k : Big → OK K α) : OK K α := .ask (.inl c) fun a => match a with | .inl b => k b | .inr _ => Prog.fail
def upK {α : Type} : KP K α → OK K α
  | .ret x => .ret x
  | .ask q k => .ask (.inr q) fun a => match a with | .inr y => upK (k y) | .inl _ => Prog.fail
  | .coin d k => .coin d fun b => upK (k b)
/-- Read through the table t and note the answer. ok limits the points that may be asked. The KEM is passed on. -/
noncomputable def recT (ok : Call K → Prop) (t : Tab K) : Call K ⊕ KemQ K.toKem → OK K ((Big ⊕ KemA K.toKem) × Tab K)
  | .inl c => if ¬ ok c then Prog.fail else match look t c with
    | some b => .ret (.inl b, t)
    | none => rd c fun b => .ret (.inl b, (c, b) :: t)
  | .inr q => .ask (.inr q) fun a => .ret (a, t)
/-- The KEM on coins. -/
noncomputable def kemIn (st : KStep K) (k : KS K) : Call K ⊕ KemQ K.toKem → OP K ((Big ⊕ KemA K.toKem) × KS K)
  | .inl c => .ask c fun b => .ret (.inl b, k)
  | .inr q => .coin (st k q) fun r => .ret (.inr r.1, r.2)
noncomputable def guard (cd : Codec) {τ Q A : Type} (impl : τ → BQ K → Prog Q A (BA K × τ)) (x : BH K × τ) (q : BQ K) :
    Prog Q A (BA K × (BH K × τ)) := if Fair cd x.1 q then (impl x.2 q).map fun r => (r.1, ((q, r.1) :: x.1, r.2)) else Prog.fail

def tagsP {α : Type} (v : Nat → Bytes) (th : Y) (i : Id) (w : Wt) : List (Id × Nat) → (List Bytes → OK K α) → OK K α
  | [], f => f []
  | x :: l, f => rd (.key (v x.2) (.vtag x.1 i th w)) fun a => tagsP v th i w l fun r => f (a.take 48 :: r)
noncomputable def encP (s : BSt K) (sv : Nat) (tk : Tk) (i j : Id) (e : K.EK) : OK K (BA K × BSt K) :=
  rd (.key (s.val sv) (.coins tk i j e)) fun x =>
    .ret (.ct (K.encI e (coinsOf x)).1 s.vals.length, { s with vals := s.vals ++ [bytesOf (K.encI e (coinsOf x)).2] })
noncomputable def boxP (cd : Codec) (cm : Nat) (s : BSt K) : BQ K → OK K (BA K × BSt K)
  | .ro c => rd c fun b => .ret (.big b, s)
  | .derive h c => rd (.key (s.val h) c) fun x => upK (s.give (x.take c.len))
  | .enc sv tk i j p => .ask (.inr (.ek p)) fun a => match a with
      | .inr (.ek e) => if (look s.ro (.key (s.val sv) (.coins tk i j e))).isSome then encP s sv tk i j e
          else if cm ≤ s.cnt p then Prog.fail else encP { s with cnt := upd s.cnt p (s.cnt p + 1) } sv tk i j e
      | _ => Prog.fail
  | .encTo sv tk i j e => encP s sv tk i j e
  | .pair a b i j cx lo hi => rd (.key (s.val a) (.pair i j cx lo hi)) fun x =>
      rd (.key (s.val b) (.pair j i cx lo hi)) fun y => upK (s.give (xorB (x.take 64) (y.take 64)))
  | .eval h c => rd (.key (s.val h) c) fun x => .ret (.big x, s)
  | .check h c n tag => rd (.key (s.val h) c) fun x => .ret (.bit (decide (tag = x.take n)), s)
  | .vkey th i w l => tagsP s.val th i w l fun tags => upK (s.give (sumOf tags))
  | .seal sk th i w m hs => rd (.key (s.val sk) (.stream th i w)) fun z =>
      .ret (.bytes (xorB (cd.plain m (hs.map s.val)) (z.take (cd.plain m (hs.map s.val)).length)), s)
  | q => upK (box cd cm s q)
noncomputable def boxJP (cd : Codec) (s : ISt K) : BQ K → OK K (BA K × ISt K)
  | .ro c => rd c fun b => .ret (.big b, s)
  | .derive h c => match s.name h with
      | .val v => rd (.key v c) fun x => upK (s.give (.val (x.take c.len)))
      | _ => upK (boxJ cd s (.derive h c))
  | .pair a b i j cx lo hi => rd (.key (jval s a) (.pair i j cx lo hi)) fun x =>
      rd (.key (jval s b) (.pair j i cx lo hi)) fun y => upK (s.give (.val (xorB (x.take 64) (y.take 64))))
  | .eval h c => match s.name h with
      | .val v => rd (.key v c) fun x => .ret (.big x, s)
      | _ => upK (boxJ cd s (.eval h c))
  | .check h c n tag => rd (.key (jval s h) c) fun x => .ret (.bit (decide (tag = x.take n)), s)
  | .vkey th i w l => tagsP (jval s) th i w l fun tg => upK (s.give (.val (sumOf tg)))
  | .seal sk th i w m hs => rd (.key (jval s sk) (.stream th i w)) fun z =>
      .ret (.bytes (xorB (cd.plain m (hs.map (jval s))) (z.take (cd.plain m (hs.map (jval s))).length)), s)
  | q => upK (boxJ cd s q)
/-- **The real store of the quantum game**: its table notes the classical calls only, since the cap on ciphertexts reads it. -/
noncomputable def realE (ok : Call K → Prop) (cd : Codec) (cm : Nat) (s : BSt K) (q : BQ K) : OK K (BA K × BSt K) :=
  ((boxP cd cm s q).via (recT ok) s.ro).map fun r => (r.1.1, { r.1.2 with ro := r.2 })
noncomputable def plainE (ok : Call K → Prop) (cd : Codec) (s : ISt K) (q : BQ K) : OK K (BA K × ISt K) :=
  ((boxJP cd s q).via (recT ok) s.ro).map fun r => (r.1.1, { r.1.2 with ro := r.2 })

/-- The place in priv of a call under the bytes of an opened seed, run key or tag. -/
noncomputable def own (s : ISt K) : Call K → Option (KN K × KCall K)
  | .key v c => (s.owner v c).map fun n => (n, c)
  | _ => none
def isApart : Call K → Prop | .pub _ => True | .key _ (.rcpt ..) => True | _ => False
def valPt (n : KN K) (c : KCall K) : List (Call K) := match n with | .val v => [.key v c] | _ => []
noncomputable def need (s : ISt K) : BQ K → List (Call K)
  | .ro c => [c]
  | .derive h c => valPt (s.name h) c
  | .pair a b i j cx lo hi => valPt (s.name a) (.pair i j cx lo hi) ++ valPt (s.name b) (.pair j i cx lo hi)
  | .eval h c => match s.name h with
      | .val v => [.key v c]
      | n => match s.bytes n with | some v => if own s (.key v c) = some (n, c) then [.key v c] else [] | none => []
  | .check h c _ _ => valPt (s.name h) c
  | .vkey th i w l => l.flatMap fun x => valPt (s.name x.2) (.vtag x.1 i th w)
  | .seal sk th i w _ _ => match s.bytes (s.name sk) with | some v => [.key v (.stream th i w)] | none => []
  | _ => []
noncomputable def record (s : ISt K) (c : Call K) (b : Big) : ISt K :=
  if isApart c then { s with ro := (c, b) :: s.ro, seen := b.y :: s.seen } else { s with ro := (c, b) :: s.ro }
/-- A new answer on public inputs, or a new hash of a private part, starts as an earlier one does. -/
def clash (s : ISt K) (c : Call K) (b : Big) : Prop := isApart c ∧ ∃ c' z, isApart c' ∧ look s.ro c' = some z ∧ z.y = b.y
noncomputable def fillL : List (Call K) → ISt K → Dist (ISt K)
  | [], s => .pure s
  | c :: l, s => match own s c with
    | some x => (lazy (univ Big) s.priv x).bind fun r => fillL l { s with priv := r.2 }
    | none => fillL l s
noncomputable def preO (ab : Bool) : List (Call K) → ISt K → OP K (ISt K)
  | [], s => .ret s
  | c :: l, s => if (own s c).isSome then .coin (fillL [c] s) fun s => preO ab l s else match look s.ro c with
    | some _ => preO ab l s
    | none => .ask c fun b => if ab = true ∧ clash s c b then Prog.fail else preO ab l (record s c b)
def Peek (s : ISt K) (q : BQ K) (c : Call K) : Prop := q = .ro c ∧ ¬ isApart c ∧ own s c = none
noncomputable def idealO (ab : Bool) (cd : Codec) (nk cm : Nat) (x : RS K) (q : BQ K) : OP K (BA K × RS K) :=
  if h : ∃ c, Peek x.1 q c then match look x.1.ro (choose h) with
    | some b => .ret (.big b, x)
    | none => .ask (choose h) fun b => .ret (.big b, x)
  else (preO ab (need x.1 q) x.1).bind fun s => .coin (istep cd nk cm (s, x.2) q) .ret
noncomputable def ovl (l : List (Call K)) (s : ISt K) : Tab K :=
  (l.filterMap fun c => ((own s c).bind (look s.priv)).map fun b => (c, b)) ++ s.ro

section
variable {R : OReg K} (cd : Codec) (nk cm : Nat) (T : QP R (BQ K) (BA K) Bool)
/-- Close a tree over oracle and KEM by the KEM st. -/
noncomputable def shut {α : Type} (st : KStep K) (G : QP R (Call K ⊕ KemQ K.toKem) (Big ⊕ KemA K.toKem) α) (k : KS K) : QP R (Call K) Big α :=
  (G.via (kemIn st) (fun _ => []) k).map Prod.fst
noncomputable def realU (s : BSt K) : QP R (Call K) Big Bool :=
  shut (kemSys K.toKem nk 0 true).step ((T.via (realE (fun _ => True) cd cm) (fun s => s.ro) s).map Prod.fst) {}
noncomputable def realT (ok : Call K → Prop) (h : BH K) (r : D.RS K) : QP R (Call K) Big Bool :=
  shut (kemSys K.toKem nk 0 true).step ((T.via (guard cd (realE ok cd cm)) (fun x => x.2.ro) (h, r.1)).map Prod.fst) r.2
/-- The game over the plain store, above the KEM. -/
noncomputable def plainK (ok : Call K → Prop) (h : BH K) (s : ISt K) : QP R (Call K ⊕ KemQ K.toKem) (Big ⊕ KemA K.toKem) Bool :=
  (T.via (guard cd (plainE ok cd)) (fun x => x.2.ro) (h, s)).map Prod.fst
noncomputable def plainT (real : Bool) (ok : Call K → Prop) (h : BH K) (r : RS K) : QP R (Call K) Big Bool :=
  shut (kemSys K.toKem nk cm real).step (plainK cd T ok h r.1) r.2
end
noncomputable def idealT {R : OReg K} (cd : Codec) (nk cm : Nat) (ab : Bool) : QP R (BQ K) (BA K) Bool → BH K → RS K → QP R (Call K) Big Bool
  | .ret b, _, _ => .ret b
  | .ask q k, h, x => (QP.ofProg (guard cd (idealO ab cd nk cm) (h, x) q)).bind fun r => idealT cd nk cm ab (k r.1) r.2.1 r.2.2
  | .coin d k, h, x => .coin d fun b => idealT cd nk cm ab (k b) h x
  | .meas I k, h, x => .meas I fun o => idealT cd nk cm ab (k o) h x
  | .qry u k, h, x => .coin (fillL R.pts x.1) fun s => .qry (u ++ ovl R.pts s) (idealT cd nk cm ab k h (s, x.2))
noncomputable def mean (R : OReg K) (zs : List (Call K)) (G : QP R (Call K) Big Bool) : Rat :=
  (tabs (univ Big) R.y0 zs).E fun g => ev g ind G R.v0

/-- Draw: q superposition calls, n calls of the store (by isCall). -/
def errD (γ e₁ e₃ : Rat) (q n ne nd : Nat) : Rat :=
  16 * (n * n * (1 / 2 ^ 512)) + ne * ((ne : Rat) + nd) * γ + (1 + e₁⁻¹) * (q * (4 * ((2 * n : Nat) * (1 / 2 ^ 512)))) +
  (1 + e₃⁻¹) * (n * (1 / 2 ^ 512)) * (4 * (q + n : Nat))
def StmtDrawQ (K : Kem1) : Prop := ∀ (cd : Codec) (δ γ : Rat), K.toKem.Good δ γ → ∀ (e₁ e₃ : Rat), 0 < e₁ → 0 < e₃ →
  ∀ (R : OReg K) (nk cm q n nd : Nat) (T : QP R (BQ K) (BA K) Bool), T.Budget (fun _ => 0) 1 q → T.Budget BQ.isCall 0 n →
  T.Budget BQ.isDec 0 nd → ∀ zs : List (Call K), zs.Nodup → ∀ τ : Table Bytes Y,
    mean R zs (realT cd nk cm T (· ∈ zs) [] ({ τ := τ }, {})) ≤
      (1 + e₁) ^ q * (1 + e₃) ^ n * (mean R zs (plainT cd nk cm T true (· ∈ zs) [] ({ τ := τ }, {})) + errD γ e₁ e₃ q n (nk * cm) nd)
def isPair : BQ K → Nat | .pair .. => 1 | _ => 0
def errB (γ e₁ e₂ e₃ : Rat) (q np n m nc : Nat) : Rat :=
  δBox γ nc m (2 * n) + (1 + e₁⁻¹) * (q * (4 * (1 / 2 ^ 256 + m * (1 / 2 ^ 384)))) +
  ((1 + e₂⁻¹) * ((2 * np : Nat) * (1 / 2 ^ 256)) + (1 + e₃⁻¹) * (n * (1 / 2 ^ 384)) + (1 + e₁⁻¹) * (m * (1 / 2 ^ 384))) * (4 * (q + n : Nat))
def facB (e₁ e₂ e₃ : Rat) (q np n : Nat) : Rat := (1 + e₁) ^ (2 * q + n) * (1 + e₂) ^ (2 * np) * (1 + e₃) ^ n
def StmtBoxQ (K : Kem1) : Prop := ∀ (cd : Codec) (δ γ : Rat), K.toKem.Good δ γ → ∀ (e₁ e₂ e₃ : Rat), 0 < e₁ → 0 < e₂ → 0 < e₃ →
  ∀ (R : OReg K) (nk cm q np n m nc : Nat) (T : QP R (BQ K) (BA K) Bool), T.Budget (fun _ => 0) 1 q → T.Budget isPair 0 np →
  T.Budget BQ.isCall 0 n → T.Budget BQ.isOwn 0 m → T.Budget BQ.isCheck 0 nc → ∀ zs : List (Call K), zs.Nodup → (∀ x ∈ R.pts, x ∈ zs) →
  ∀ τ : Table Bytes Y, mean R zs (plainT cd nk cm T false (· ∈ zs) [] ({ τ := τ }, {})) ≤
      facB e₁ e₂ e₃ q np n * (mean R zs (idealT cd nk cm false T [] ({ τ := τ }, {})) + errB γ e₁ e₂ e₃ q np n m nc)
/-- From some finite list on. -/
def Ev {C : Type} (P : List C → Prop) : Prop := ∃ z₀ : List C, ∀ zs : List C, zs.Nodup → (∀ x ∈ z₀, x ∈ zs) → P zs
/-- Collisions on the first 64 bytes among public hashes and hashes of private parts. -/
def collP (q n : Nat) : Rat := 4 * ((q + 2 * n + 4 : Nat) : Rat) ^ 3 * (1 / 2 ^ 512)
def StmtPubQ (K : Kem1) : Prop := ∀ (cd : Codec) (R : OReg K) (nk cm q n : Nat) (T : QP R (BQ K) (BA K) Bool),
  T.Budget (fun _ => 0) 1 q → T.Budget BQ.isCall 0 n → ∀ τ : Table Bytes Y, Ev fun zs =>
    mean R zs (idealT cd nk cm false T [] ({ τ := τ }, {})) ≤ mean R zs (idealT cd nk cm true T [] ({ τ := τ }, {})) + collP q n

end E2E.S2
