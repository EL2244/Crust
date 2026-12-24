import Model.AK.Slots
import Model.AK.KemA
import Model.SB.Defs
/-! The real store with adaptive corruption, and the store with names for draws, KEM keys and pairwise keys. -/
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable (K : Kem1)

inductive BQA | q (x : BQ K) | adv (c : Call K) | corruption (p : Party)
/-- halt: the game is given up as won. -/
inductive BAA | a (x : BA K) | adv (b : Big) (h : Nat) | opened (e : K.EK) (d : K.DK) (y : Bytes) | halt
abbrev AP (α : Type) := Prog (BQA K) (BAA K) α
noncomputable def boxRA (cd : Codec) (nk cm : Nat) : Sys (BQA K) (BAA K) where
  σ := BSt K × RO.KSt K.toKem
  init := .pure ({}, {})
  step s q := match q with
    | .q x => ((boxSys K cd nk cm).step s x).map fun r => (.a r.1, r.2)
    | .adv c => (lazy (univ Big) s.1.ro c).map fun r => (.adv r.1 s.1.vals.length, { s.1 with ro := r.2, vals := s.1.vals ++ [[]] }, s.2)
    | .corruption p => withKey K.toKem nk s.2 p fun t x => (lazy (univ Y) s.1.hedges p).map fun r =>
        (.opened x.1 x.2 (bytesOf r.1), { s.1 with hedges := r.2 }, t)
variable {K}
/-- The history as the static store sees it; the push of adv has no kind. -/
def base (h : List (BQA K × BAA K)) : BH K := h.filterMap fun x => match x with
  | (.q q, .a a) => some (q, a) | (.adv _, .adv _ n) => some (.mention fun _ => 0, .h n) | _ => none
def root (h : BH K) (n : Nat) : Option Party := (chain (makers h) 4 n).map (·.1)
def CxOf (h : BH K) (tk : Tk) (cx : Nat ⊕ Y) : Prop :=
  if tk.1.kind = .keygen then cx = .inl tk.1.desc else ∃ z : Big, (.ro (.pub (.task tk.1 tk.2)), .big z) ∈ h ∧ cx = .inr z.y
/-- Ciphertexts go to the party of their place, a party has a made key or a claimed one, and a pair names its task. -/
def Tied (h : BH K) : BQ K → Prop
  | .enc _ tk _ j p => p = partyAt tk.1 j
  | .encTo _ tk _ j _ => ∀ sv tk' i' j' p a, (.enc sv tk' i' j' p, a) ∈ h → p ≠ partyAt tk.1 j
  | .pair a b i j cx lo hi => let c := if i < j then lo else hi; let c' := if i < j then hi else lo; ∃ sv tk, CxOf h tk cx ∧
      (tk.1.kind = .keygen → i.val < 128 ∧ j.val < 128) ∧ ((∃ p, (.enc sv tk i j p, .ct c a) ∈ h) ∨ ∃ e, (.encTo sv tk i j e, .ct c a) ∈ h) ∧
      (.dec (partyAt tk.1 i) c', .h b) ∈ h ∧ root h sv = some (partyAt tk.1 i)
  | .ro (.key _ c) => rcptCall c
  | _ => True
def under : BQ K → Option Nat | .derive h _ => some h | .enc h .. => some h | .encTo h .. => some h | .eval h (.nonce ..) => some h | _ => none
def FairA (cd : Codec) (h : List (BQA K × BAA K)) : BQA K → Prop
  | .q x => Fair cd (base h) x ∧ Tied (base h) x ∧ ∀ p a, (.corruption p, a) ∈ h → x ≠ .hedge p ∧ (∀ c, x ≠ .dec p c) ∧
      ∀ n, under x = some n → root (base h) n ≠ some p
  | .adv _ => True
  | .corruption p => ∀ a, (.corruption p, a) ∉ h
noncomputable def fairA (cd : Codec) (s : List (BQA K × BAA K)) (q : BQA K) : AP K (BAA K × List (BQA K × BAA K)) :=
  if FairA cd s q then .ask q fun a => .ret (a, (q, a) :: s) else Prog.fail

inductive Slot (K : Kem1)
  | plain (c : Call K) | row (n : KN K) (c : KCall K) | junk (n : KN K) (c : KCall K) | hedge (p : Party)
  /-- the key and the halves of the store below -/
  | ik (m : Nat) | irow (n : KN K) (c : KCall K)
abbrev NP (K : Kem1) (α : Type) := SP (Slot K) (OQ K) (OA K) α
structure NSt (K : Kem1) where
  τ : Table Bytes Y := []
  names : List (KN K) := []
  encs : Table ((KN K × Tk) × Id × Id) (K.CT × KN K) := []
  made : List (Party × K.CT × Nat) := []
  decd : List K.CT := []
  /-- open ciphertexts; rows of coins of ciphertexts for made keys; halves drawn under a shut key; labels; keys of plain calls, by class -/
  opn : List (Nat × Made K) := []
  cn : Table (KN K × KCall K) Nat := []
  rows : List (KN K × KCall K) := []
  lab : List (KN K × Bytes) := []
  ks : List (HK × Bytes) := []
  /-- public calls and pair calls that were answered plainly -/
  apart : List (Call K) := []
  corrupted : List Party := []
  /-- what a pair call gave, by its keys and inputs -/
  memo : Table (KN K) (KN K) := []
def cls : KCall K → Option HK
  | .draw .. => some .hedge | .nonce .. => some .dr | .sv .. => some .dr | .seed .. => some .sv | .coins .. => some .sv
  | .run .. => some .pair | .late .. => some .pair | .echo .. => some .pair | .vtag .. => some .pair | _ => none
def ncls : KN K → Option HK
  | .hedge _ => some .hedge | .der _ (.draw ..) => some .dr | .der _ (.sv ..) => some .sv | .pair .. => some .pair | _ => none
def setCoins (r : Big) (m : Ky) : Big := (fun n => if h : n.val < 32 then m ⟨n.val, h⟩ else r.1 n, r.2)
def sask {α : Type} (q : SQ (Slot K)) (f : Big → NP K α) : NP K α := .ask (.inl q) fun a => match a with | .inl b => f b | _ => Prog.fail
def kask {α : Type} (q : OQ K) (f : OA K → NP K α) : NP K α := .ask (.inr q) fun a => match a with | .inr b => f b | _ => Prog.fail
namespace NSt
variable (s : NSt K)
def name (h : Nat) : KN K := s.names.getD h (.val [])
def push (n : KN K) : NSt K := { s with names := s.names ++ [n] }
def give (n : KN K) : NP K (BAA K × NSt K) := .ret (.a (.h s.names.length), s.push n)
noncomputable def keyOf : KN K → Bytes | .val v => v | .base m => ((look s.opn m).map fun e => bytesOf e.k).getD [] | _ => []
/-- The slot of a pair call under bytes, and under a half of a name. -/
noncomputable def pslot (v : Bytes) (c : KCall K) : Slot K :=
  match s.opn.find? fun e => bytesOf e.2.k = v ∧ (.base e.1, c) ∈ s.rows with | some e => .row (.base e.1) c | none => .plain (.key v c)
noncomputable def hslot (u : KN K) (c : KCall K) : Slot K := if (u, c) ∈ s.rows then .row u c else s.pslot (s.keyOf u) c
/-- The slots whose first 64 bytes add up to the true value of a name, and to its value below. -/
noncomputable def parts : KN K → List (Slot K)
  | .hedge p => [.hedge p] | .der n c => [.row n c]
  | .pair u v i j cx lo hi => [s.hslot u (.pair i j cx lo hi), s.hslot v (.pair j i cx lo hi)] | _ => []
def iparts : KN K → List (Slot K) | .pair u v i j cx lo hi => [.irow u (.pair i j cx lo hi), .irow v (.pair j i cx lo hi)] | _ => []
def Shut (u : KN K) : Prop := ∃ m, u = .base m ∧ look s.opn m = none
def Hot : KN K → Prop
  | .hedge p => p ∈ s.corrupted | .der n _ => Hot n | .pair u v .. => ¬ s.Shut u ∧ ¬ s.Shut v | _ => False
noncomputable def cold (k : HK) : List (KN K) := s.names.filter fun n => ncls n = some k ∧ look s.lab n = none
end NSt
def sumT (t : Tab (Slot K)) (l : List (Slot K)) (v : Bytes) : Bytes := l.foldr (fun j a => xorB (tk 64 (t j)) a) v
/-- The slots l add up to v: one test for each slot. -/
noncomputable def tries (l : List (Slot K)) (v : Bytes) : List (Try (Slot K)) := l.map fun j => ⟨j, true, fun t => sumT t (l.erase j) v⟩
/-- The slots a and the slots b add up to one value. -/
noncomputable def meet (a b : List (Slot K)) : List (Try (Slot K)) := a.map fun j => ⟨j, true, fun t => sumT t (a.erase j) (sumT t b zeros64)⟩
noncomputable def meets (a b : List (Slot K)) : List (Try (Slot K)) := meet a b ++ meet b a
def apartC : Call K → Prop | .pub _ => True | .key _ c => pairCall c
section
variable {α : Type} (halt : NP K α) (s : NSt K)
/-- The key v of class k is used plainly. -/
noncomputable def mark (k : HK) (v : Bytes) (f : NSt K → NP K α) : NP K α :=
  sask (.probe true ((s.cold k).flatMap fun n => tries (s.parts n) v)) fun _ =>
  sask (.probe false (s.names.flatMap fun n => tries (NSt.iparts n) v)) fun _ => f { s with ks := (k, v) :: s.ks }
/-- A new name: its value is no plain key and no value of another name. -/
noncomputable def born (n : KN K) (f : NSt K → NP K α) : NP K α :=
  sask (.probe true ((s.ks.flatMap fun e => tries (s.parts n) e.2) ++
    (s.names ++ s.lab.map (·.1)).flatMap fun m => meets (s.parts n) (s.parts m))) fun _ =>
  sask (.probe false ((s.ks.flatMap fun e => tries (NSt.iparts n) e.2) ++
    s.names.flatMap fun m => meets (NSt.iparts n) (NSt.iparts m))) fun _ => f s
noncomputable def plainN (c : Call K) (f : NSt K → Big → NP K α) : NP K α :=
  if apartC c then sask (.draw true (.plain c)) fun _ => sask (.probe true (s.apart.map fun d => ⟨.plain c, true, fun t => tk 64 (t (.plain d))⟩)) fun _ =>
    sask (.show (.plain c)) (f { s with apart := c :: s.apart })
  else sask (.show (.plain c)) (f s)
/-- The whole answer under a name. -/
noncomputable def wholeN (n : KN K) (c : KCall K) (f : Big → NP K α) : NP K α :=
  match look s.cn (n, c) with
  | some m => sask (.show (.junk n c)) fun z => f (setCoins z (((look s.opn m).map (·.m)).getD fun _ => 0))
  | none => sask (.show (.row n c)) fun x => if runCall c ∨ seedCall c then sask (.show (.junk n c)) fun z => f (set64 z (x.take 64)) else f x
/-- A call under bytes. -/
noncomputable def callN (c : Call K) (f : NSt K → Big → NP K α) : NP K α :=
  match c with
  | .pub _ => plainN s c f
  | .key v d => match cls d, ctOf d with
    | some k, _ => (match s.lab.find? fun e => e.2 = v ∧ ncls e.1 = some k with
      | some e => wholeN s e.1 d (f s)
      | none => mark s k v fun s => plainN s c f)
    | none, some ct => (match s.pslot v d with
      | .plain _ => kask (.test ct v) fun a => match a with | .ok => plainN s c f | _ => halt
      | j => sask (.show j) (f s))
    | none, none => plainN s c f
noncomputable def atN (h : Nat) (c : KCall K) (f : NSt K → Big → NP K α) : NP K α :=
  match s.name h with | .val v => callN halt s (.key v c) f | n => sask (.show (.row n c)) (f s)
/-- A run key or seed under a name; the rest of the answer stays hidden. -/
def headN (n : KN K) (c : KCall K) (f : Bytes → NP K α) : NP K α := sask (.show (.row n c)) fun x => sask (.draw true (.junk n c)) fun _ => f (x.take 64)
/-- A half: drawn under a shut key, else read. -/
noncomputable def halfN (u : KN K) (c : KCall K) (f : NSt K → Bytes → NP K α) : NP K α :=
  if s.Shut u then sask (.draw true (.row u c)) fun _ => f { s with rows := (u, c) :: s.rows } []
  else callN halt s (.key (s.keyOf u) c) fun s x => f s (x.take 64)
end
noncomputable def tagsN {α : Type} (halt : NP K α) (th : Y) (i : Id) (w : Wt) : List (Id × Nat) → NSt K → (NSt K → List Bytes → NP K α) → NP K α
  | [], s, f => f s []
  | x :: l, s, f => atN halt s x.2 (.vtag x.1 i th w) fun s a => tagsN halt th i w l s fun s r => f s (a.take 64 :: r)
def showAll {α : Type} : List (Slot K) → (Bytes → NP K α) → NP K α
  | [], f => f zeros64
  | j :: l, f => sask (.show j) fun x => showAll l fun v => f (xorB (x.take 64) v)
noncomputable def labelAll {α : Type} : List (KN K) → NSt K → (NSt K → NP K α) → NP K α
  | [], s, f => f s
  | n :: l, s, f => if s.Hot n ∧ look s.lab n = none then showAll (s.parts n) fun v =>
      if ∃ e ∈ s.ks, ncls n = some e.1 ∧ v = e.2 then Prog.fail else labelAll l { s with lab := (n, v) :: s.lab } f else labelAll l s f
def Under (p : Party) : KN K → Prop | .hedge q => q = p | .der n _ => Under p n | _ => False
noncomputable def boxN (cd : Codec) (s : NSt K) (q : BQA K) : NP K (BAA K × NSt K) :=
  let halt : NP K (BAA K × NSt K) := .ret (.halt, s)
  let new := fun (s : NSt K) (n : KN K) => if n ∈ s.names then s.give n else born s n fun s => s.give n
  match q with
  | .adv c => callN halt s c fun s b => .ret (.adv b s.names.length, s.push (.val []))
  | .corruption p => kask (.corruption p (s.encs.filterMap fun e => if Under p e.1.1.1 then some e.2.1 else none)) fun a => match a with
    | .opened e d l => sask (.draw true (.hedge p)) fun _ => born s (.hedge p) fun s =>
        let s := { s with corrupted := p :: s.corrupted, opn := (s.made.filterMap fun x => (l.find? (·.ct = x.2.1)).map (x.2.2, ·)) ++ s.opn }
        labelAll (.hedge p :: s.names) s fun s => .ret (.opened e d ((look s.lab (.hedge p)).getD []), s)
    | _ => Prog.fail
  | .q (.hash x) => .coin (lazy (univ Y) s.τ x) fun r => .ret (.a (.y r.1), { s with τ := r.2 })
  | .q (.ro c) => callN halt s c fun s b => .ret (.a (.big b), s)
  | .q (.ek p) => kask (.ek p) fun a => match a with | .ek e => .ret (.a (.ek e), s) | _ => Prog.fail
  | .q (.mention _) => .ret (.a (.bit true), s)
  | .q (.tell h) => .ret (.a (match s.name h with | .val v => .bytes v | n => match look s.lab n with | some v => .bytes v | none => .bit false), s)
  | .q (.hedge p) => sask (.draw true (.hedge p)) fun _ => new s (.hedge p)
  | .q (.derive h c) => if treeCall c then sask (.draw true (.row (s.name h) c)) fun _ => new s (.der (s.name h) c)
      else if ncls (s.name h) ≠ none ∧ (runCall c ∨ seedCall c) then headN (s.name h) c fun v => s.give (.val v)
      else atN halt s h c fun s x => s.give (.val (x.take c.len))
  | .q (.enc sv tk i j p) => match look s.encs ((s.name sv, tk), i, j) with
    | some c => .ret (.a (.ct c.1 s.names.length), s.push c.2)
    | none => kask (.enc p) fun a => match a with
      | .ct e ct o => if ct ∈ s.made.map (·.2.1) ∨ ct ∈ s.decd then halt else
          let m := s.names.length
          sask (.draw true (.junk (s.name sv) (.coins tk i j e))) fun _ => sask (.draw false (.ik m)) fun _ =>
          .ret (.a (.ct ct m), NSt.push { s with
            encs := (((s.name sv, tk), i, j), (ct, .base m)) :: s.encs, made := (p, ct, m) :: s.made
            cn := ((s.name sv, .coins tk i j e), m) :: s.cn, opn := (o.map (m, ·)).toList ++ s.opn } (.base m))
      | _ => halt
  | .q (.encTo sv tk i j e) => sask (.show (.row (s.name sv) (.coins tk i j e))) fun z => let r := K.encI e (coinsOf z)
      .ret (.a (.ct r.1 s.names.length), NSt.push { s with decd := r.1 :: s.decd } (.val (bytesOf r.2)))
  | .q (.dec p ct) => kask (.dec p ct) fun a => match s.made.find? fun e => e.1 = p ∧ e.2.1 = ct, a with
    | some e, _ => NSt.give { s with decd := ct :: s.decd } (.base e.2.2)
    | none, .key k => NSt.give { s with decd := ct :: s.decd } (.val (bytesOf k))
    | _, _ => Prog.fail
  | .q (.pair a b i j cx lo hi) =>
    let u := s.name a; let v := s.name b; let c := KCall.pair i j cx lo hi; let d := KCall.pair j i cx lo hi
    let n : KN K := if i < j then .pair u v i j cx lo hi else .pair v u j i cx lo hi
    let fin := fun (s : NSt K) (m : KN K) => NSt.give { s with memo := (n, m) :: s.memo } m
    match look s.memo n with
    | some m => s.give m
    | none => halfN halt s u c fun s x => halfN halt s v d fun s y =>
      if s.Shut u ∨ s.Shut v then
        sask (.probe false ([lo, hi].flatMap fun ct => (s.made.find? (·.2.1 = ct)).toList.flatMap fun e =>
          [⟨.ik e.2.2, false, fun _ => jv u⟩, ⟨.ik e.2.2, false, fun _ => jv v⟩])) fun _ =>
        sask (.draw false (.irow u c)) fun _ => sask (.draw false (.irow v d)) fun _ => born s n fun s => fin s n
      else match s.lab.find? fun e => e.2 = xorB x y ∧ ncls e.1 = some .pair with
        | some e => fin s e.1
        | none => mark s .pair (xorB x y) fun s => fin s (.val (xorB x y))
  | .q (.eval h c) => atN halt s h c fun s x => .ret (.a (.big x), s)
  | .q (.check h c n tag) => atN halt s h c fun s x => .ret (.a (.bit (decide (tag = x.take n))), s)
  | .q (.vkey th i w l) => tagsN halt th i w l s fun s tg => s.give (.val (sumOf tg))
  | .q (.seal sk th i w m hs) => atN halt s sk (.stream th i w) fun s z => let p := cd.plain m (hs.map fun a => jv (s.name a))
      .ret (.a (.bytes (xorB p (z.take p.length))), s)
  | .q (.sum sk b) => .ret (.a (.bit (decide (b = jv (s.name sk)))), s)
where jv : KN K → Bytes | .val v => v | _ => []

/-- T' is T, but it may win at any point, and it wins when tell finds no bytes. -/
inductive CutsA : AP K Bool → AP K Bool → Prop
  | win (T) : CutsA T (.ret true)
  | lose {T} (T') : Never T → CutsA T T'
  | ask {q k k'} : (∀ a, CutsA (k a) (k' a)) → ((∃ h, q = .q (.tell h)) → k' (.a (.bit false)) = .ret true) → CutsA (.ask q k) (.ask q k')
  | coin {β : Type} {d : Dist β} {k k'} : (∀ b, d.Supp b → CutsA (k b) (k' b)) → CutsA (.coin d k) (.coin d k')
noncomputable def fairT (cd : Codec) (T : AP K Bool) : AP K Bool := (T.via (fairA cd) []).map (·.1)
/-- T on the store with names; it ends with b when the store gives up. -/
noncomputable def runN (cd : Codec) (b : Bool) : AP K Bool → NSt K → NP K Bool
  | .ret x, _ => .ret x
  | .coin d k, s => .coin d fun y => runN cd b (k y) s
  | .ask q k, s => (boxN cd s q).bind fun r => match r.1 with | .halt => .ret b | a => runN cd b (k a) r.2

end E2E.AK
