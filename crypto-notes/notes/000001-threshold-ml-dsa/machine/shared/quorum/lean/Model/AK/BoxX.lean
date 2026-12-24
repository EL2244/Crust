import Model.AK.BoxN
/-! The static stores with a few more calls, and the layer of labels above them. -/
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable (K : Kem1)

inductive BQX
  | q (x : BQ K) | pad | give (v : Bytes) | dup (h : Nat) | «open» (h : Nat)
  /-- encTo on given coins -/
  | plant (sv : Nat) (tk : Tk) (i j : Id) (e : K.EK) (m : Ky)
  | trees | key (p : Party) | log
inductive BAX | a (x : BA K) | names (l : List (KN K)) | key (e : K.EK) (d : K.DK) | log (l : List (Made K))
abbrev XP (α : Type) := Prog (BQX K) (BAX K) α
abbrev KX := RO.KSt K.toKem × List (Made K)
/-- kemSys with fresh keys, and a log of coins and true keys. -/
noncomputable def kemX (nk cm : Nat) : Step (KX K) (KemQ K.toKem) (KemA K.toKem) := fun s q => match q with
  | .enc p => withKey K.toKem nk s.1 p fun t x => if cm ≤ t.cnt p then .zero else (unifT Ky).bind fun m => (unifT Ky).map fun k =>
      let r := K.encI x.1 m
      (.ct r.1 k, { t with cnt := upd t.cnt p (t.cnt p + 1), made := (p, r.1, k) :: t.made }, ⟨p, r.1, m, r.2⟩ :: s.2)
  | q => ((kemSys K.toKem nk cm false).step s.1 q).map fun r => (r.1, r.2, s.2)
variable {K}
noncomputable def boxX (bx : ISt K → BQ K → KP K (BA K × ISt K)) (nk cm : Nat) : Sys (BQX K) (BAX K) where
  σ := ISt K × KX K
  init := .pure ({}, {}, [])
  step s q := let go := fun (T : KP K (BA K × ISt K)) => (T.run (kemX K nk cm) s.2).map fun r => (BAX.a r.1.1, r.1.2, r.2)
    match q with
    | .q (.enc sv tk i j p) => if ∃ e, look s.1.encs ((s.1.name sv, tk), i, j, .inr e) ≠ none then .zero else go (bx s.1 (.enc sv tk i j p))
    | .q x => ((bx s.1 x).run (kemSys K.toKem nk cm false).step s.2.1).map fun r => (.a r.1.1, r.1.2, r.2, s.2.2)
    | .pad => go (s.1.give (.val []))
    | .give v => go (s.1.give (.val v))
    | .dup h => go (s.1.give (s.1.name h))
    | .open h => go (s.1.expose (s.1.name h) fun t => .ret (.bytes ((t.bytes (t.name h)).getD []), t))
    | .plant sv tk i j e m => let r := K.encI e m; let c := (r.1, KN.val (bytesOf r.2))
        if ∃ p, look s.1.encs ((s.1.name sv, tk), i, j, .inl p) ≠ none then .zero else match look s.1.encs ((s.1.name sv, tk), i, j, .inr e) with
          | some c => go (s.1.again c)
          | none => go (ISt.again { s.1 with encs := (((s.1.name sv, tk), i, j, .inr e), c) :: s.1.encs } c)
    | .trees => .pure (.names (s.1.names.map fun n => if isTree n then n else .val []), s)
    | .key p => withKey K.toKem nk s.2.1 p fun t x => .pure (.key x.1 x.2, s.1, t, s.2.2)
    | .log => .pure (.log s.2.2, s)
/-- The call that stands for it in the history. -/
noncomputable def baseX : List (BQX K × BAX K) → BH K
  | [] => []
  | (.q q, .a a) :: h => (q, a) :: baseX h
  | (.pad, .a a) :: h => (.mention fun _ => 0, a) :: baseX h
  | (.plant sv tk i j e _, .a a) :: h => (.encTo sv tk i j e, a) :: baseX h
  | (.give _, .a a) :: h | (.dup _, .a a) :: h => match (makers (baseX h)).findSome? fun q => match q with | .dec _ c => some c | _ => none with
    | some c => (.pair 0 0 0 0 (.inl 0) c c, a) :: baseX h
    | none => (.mention fun _ => 0, a) :: baseX h
  | _ :: h => baseX h
def FairX (cd : Codec) (h : List (BQX K × BAX K)) : BQX K → Prop
  | .q x => Fair cd (baseX h) x ∧ (∀ a, x ≠ .tell a) ∧ ∀ sv tk i j e, x ≠ .encTo sv tk i j e
  | .dup a => kindAt (baseX h) a = some .pair
  | .open a => kindAt (baseX h) a = some .seed ∨ kindAt (baseX h) a = some .run
  | .plant sv tk i j e _ => Fair cd (baseX h) (.encTo sv tk i j e)
  | _ => True
noncomputable def fairX (cd : Codec) (T : XP K Bool) : XP K Bool :=
  (T.via (fun s q => if FairX cd s q then .ask q fun a => .ret (a, (q, a) :: s) else Prog.fail) []).map (·.1)

/-- The sum of i on th over the keys l awaits the tag of x.1 under the key x.2. -/
structure Await where
  th : Y
  i : Id
  w : Wt
  l : List (Id × Nat)
  x : Id × Nat
def Await.call (e : Await) : BQ K := .eval e.x.2 (.vtag e.x.1 e.i e.th e.w)
/-- n: the lists of the store with names, but for names, τ and ks; mk: names of KEM keys and pairwise keys by handle; t: own answers. -/
structure LSt (K : Kem1) where
  n : NSt K := {}
  mk' : Table Nat (KN K) := []
  t : Table (Slot K) Big := []
  memo : Table (KN K) (Nat × KN K) := []
  /-- tags that sums await under keys without a label, the oldest first -/
  cold : List Await := []
section
variable {α : Type} (s : LSt K)
noncomputable def own (j : Slot K) (f : LSt K → Big → XP K α) : XP K α := .coin (lazy (univ Big) s.t j) fun r => f { s with t := r.2 } r.1
def low (q : BQX K) (f : BA K → XP K α) : XP K α := .ask q fun a => match a with | .a x => f x | _ => Prog.fail
def lowH (q : BQX K) (f : Nat → XP K α) : XP K α := low q fun a => match a with | .h n => f n | _ => Prog.fail
def lowB (q : BQ K) (f : Big → XP K α) : XP K α := low (.q q) fun a => match a with | .big n => f n | _ => Prog.fail
/-- The names by handle. -/
noncomputable def named (f : List (KN K) → XP K α) : XP K α := .ask .trees fun a => match a with
  | .names l => f (l.zipIdx.map fun x => (look s.mk' x.2).getD x.1) | _ => Prog.fail
noncomputable def halfL (u : KN K) (c : KCall K) (f : LSt K → Bytes → XP K α) : XP K α :=
  if s.n.Shut u then f { s with n := { s.n with rows := (u, c) :: s.n.rows } } [] else own s (s.n.pslot (s.n.keyOf u) c) fun s x => f s (x.take 64)
end
noncomputable def ownAll {α : Type} : List (Slot K) → LSt K → (LSt K → Bytes → XP K α) → XP K α
  | [], s, f => f s zeros64
  | j :: l, s, f => own s j fun s x => ownAll l s fun s v => f s (xorB (x.take 64) v)
noncomputable def labelL {α : Type} : List (KN K) → LSt K → (LSt K → XP K α) → XP K α
  | [], s, f => f s
  | n :: l, s, f => if s.n.Hot n ∧ look s.n.lab n = none then
      ownAll (s.n.parts n) s fun s v => labelL l { s with n := { s.n with lab := (n, v) :: s.n.lab } } f else labelL l s f
/-- The handle holds a name with a label; a name without one. -/
noncomputable def LSt.hot (s : LSt K) (h : Nat) : Bool := ((look s.mk' h).bind (look s.n.lab)).isSome
noncomputable def LSt.shut (s : LSt K) (h : Nat) : Bool := !s.hot h && (match look s.mk' h with | some (.pair ..) => true | _ => false)
def sendL {α : Type} : List Await → XP K α → XP K α
  | [], f => f
  | e :: l, f => lowB e.call fun _ => sendL l f
/-- The tags that have turned hot: for sums with no shut key, then for rounds, disclosures and phases. -/
noncomputable def LSt.due (s : LSt K) : List Await :=
  let z := (s.cold.filter fun e => s.hot e.x.2).partition fun e => e.l.all fun y => !s.shut y.2
  z.1 ++ z.2.filter (·.w = some false) ++ z.2.filter (·.w = some true) ++ z.2.filter (·.w = none)
noncomputable def LSt.sent (s : LSt K) : LSt K := { s with cold := s.cold.filter fun e => !s.hot e.x.2 }
/-- Keys open and labels are given. -/
noncomputable def corruption0 (s : LSt K) (p : Party) : XP K (BAA K × LSt K) :=
  .ask (.key p) fun a => .ask .log fun b => named s fun l => match a, b with
    | .key e d, .log g =>
      let o := s.n.made.filter fun x => look s.n.opn x.2.2 = none ∧ (x.1 = p ∨ ∃ y ∈ s.n.encs, Under p y.1.1.1 ∧ y.2.1 = x.2.1)
      labelL (.hedge p :: l) { s with n := { s.n with
        corrupted := p :: s.n.corrupted, opn := (o.filterMap fun x => (g.find? (·.ct = x.2.1)).map (x.2.2, ·)) ++ s.n.opn } } fun s =>
      .ret (.opened e d ((look s.n.lab (.hedge p)).getD []), s)
    | _, _ => Prog.fail
noncomputable def boxL (s : LSt K) (q : BQA K) : XP K (BAA K × LSt K) :=
  let pad := fun (s : LSt K) (b : Big) => lowH .pad fun h => .ret (BAA.adv b h, s)
  let set := fun (s : LSt K) (n : KN K) (h : Nat) => (Prog.ret (.a (.h h), { s with mk' := (h, n) :: s.mk' }) : XP K (BAA K × LSt K))
  match q with
  | .adv (.key v d) => match s.n.lab.find? fun e => e.2 = v ∧ ncls e.1 = cls d ∧ cls d ≠ none with
    | some e => named s fun l => let h := l.idxOf e.1
      if runCall d ∨ seedCall d then lowH (.q (.derive h d)) fun a => low (.open a) fun y => match y with
        | .bytes y => own s (.junk e.1 d) fun s z => .ret (.adv (set64 z y) a, s) | _ => Prog.fail
      else if d.kind ≠ none then lowB (.eval h d) (pad s) else match look s.n.cn (e.1, d) with
        | some m => own s (.junk e.1 d) fun s z => pad s (setCoins z (((look s.n.opn m).map (·.m)).getD fun _ => 0))
        | none => own s (.row e.1 d) pad
    | none => if pairCall d then own s (s.n.pslot v d) pad else lowB (.ro (.key v d)) (pad s)
  | .adv c => lowB (.ro c) (pad s)
  | .corruption p => (corruption0 s p).bind fun r => sendL r.2.due (.ret (r.1, r.2.sent))
  | .q (.tell h) => .ret (.a (match (look s.mk' h).getD (.val []) with
      | .val v => .bytes v | n => match look s.n.lab n with | some v => .bytes v | none => .bit false), s)
  | .q (.enc sv tk i j p) => named s fun l => low (.q (.enc sv tk i j p)) fun a => .ask (.key p) fun b => .ask .log fun g => match a, b, g with
    | .ct ct m, .key e _, .log g => let n := l.getD sv (.val [])
      .ret (.a a, match look s.n.encs ((n, tk), i, j) with
        | some c => { s with mk' := (m, c.2) :: s.mk' }
        | none => { s with mk' := (m, .base m) :: s.mk', n := { s.n with
            encs := (((n, tk), i, j), (ct, .base m)) :: s.n.encs, made := (p, ct, m) :: s.n.made, cn := ((n, .coins tk i j e), m) :: s.n.cn
            opn := (if p ∈ s.n.corrupted then (g.take 1).map (m, ·) else []) ++ s.n.opn } })
    | _, _, _ => Prog.fail
  | .q (.encTo sv tk i j e) => named s fun l => own s (.row (l.getD sv (.val [])) (.coins tk i j e)) fun s z =>
      low (.plant sv tk i j e (coinsOf z)) fun a => match a with
        | .ct _ m => .ret (.a a, { s with mk' := (m, .val (bytesOf (K.encI e (coinsOf z)).2)) :: s.mk' }) | _ => Prog.fail
  | .q (.dec p ct) => lowH (.q (.dec p ct)) fun h => .ask (.key p) fun b => match s.n.made.find? fun e => e.1 = p ∧ e.2.1 = ct, b with
    | some e, _ => set s (.base e.2.2) h
    | none, .key _ d => set s (.val (bytesOf (K.dec d ct))) h
    | _, _ => Prog.fail
  | .q (.pair a b i j cx lo hi) =>
    let u := (look s.mk' a).getD (.val []); let v := (look s.mk' b).getD (.val [])
    let n : KN K := if i < j then .pair u v i j cx lo hi else .pair v u j i cx lo hi
    let fin := fun (s : LSt K) (m : KN K) (h : Nat) => set { s with memo := (n, h, m) :: s.memo } m h
    match look s.memo n with
    | some m => lowH (if m.2 = n then .q (.pair a b i j cx lo hi) else .dup m.1) (set s m.2)
    | none => halfL s u (.pair i j cx lo hi) fun s x => halfL s v (.pair j i cx lo hi) fun s y =>
      if s.n.Shut u ∨ s.n.Shut v then lowH (.q (.pair a b i j cx lo hi)) (fin s n)
      else match s.n.lab.find? fun e => e.2 = xorB x y ∧ ncls e.1 = some .pair with
        | some e => named s fun l => lowH (.dup (l.idxOf e.1)) (fin s e.1)
        | none => lowH (.give (xorB x y)) (fin s (.val (xorB x y)))
  | .q (.vkey th i w l) => low (.q (.vkey th i w l)) fun a => sendL ((l.filter fun x => s.hot x.2).map (⟨th, i, w, l, ·⟩))
      (.ret (.a a, { s with cold := s.cold ++ (l.filter fun x => s.shut x.2).map (⟨th, i, w, l, ·⟩) }))
  | .q x => low (.q x) fun a => .ret (.a a, s)
noncomputable def onL (T : AP K Bool) : XP K Bool := (T.via boxL {}).map (·.1)

def BQA.cost (c : BQ K → Nat) (a : Nat) : BQA K → Nat | .q x => c x | _ => a
def BQX.cost (c : BQ K → Nat) (a : Nat) : BQX K → Nat | .q x => c x | .trees | .key _ | .log => 0 | _ => a
def isKem : BQ K → Nat | .encTo .. => 1 | .pair .. => 1 | .dec .. => 1 | _ => 0

end E2E.AK
