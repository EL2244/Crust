import Model.SB.J
import Model.SB.Prob
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
variable {K : Kem1}

abbrev Ent (K : Kem1) := KN K × KCall K
abbrev Sl (K : Kem1) := KN K × Option (KCall K)
abbrev Gv (K : Kem1) := Sl K → Big
abbrev KS (K : Kem1) := RO.KSt K.toKem
abbrev RS (K : Kem1) := ISt K × KS K
structure Gh (K : Kem1) where
  cd : Codec
  hid : List (Ent K) := []
  sl : List (Sl K) := []

def isVal : KN K → Prop | .val _ => True | _ => False
def isBase : KN K → Prop | .base _ => True | _ => False
def isPair : KN K → Prop | .pair .. => True | _ => False
def isVk : KN K → Prop | .vk .. => True | _ => False
def pairCall : KCall K → Prop | .pair .. => True | _ => False
def vtagCall : KCall K → Prop | .vtag .. => True | _ => False
def runCall : KCall K → Prop | .run .. => True | _ => False
def seedCall : KCall K → Prop | .seed .. => True | _ => False
def rcptCall : KCall K → Prop | .rcpt .. => True | _ => False
def isRun : KN K → Prop | .der n c => isPair n ∧ runCall c | _ => False
def isSeed : KN K → Prop | .der n c => isTree n ∧ seedCall c | _ => False
def isTag : KN K → Prop | .der n c => isPair n ∧ vtagCall c | _ => False
def isKey : KN K → Prop | .der _ c => runCall c ∨ seedCall c | _ => False
def IsB (m : Nat) (v : Bytes) : Prop := v.length = m ∧ ∀ b ∈ v, b < 256
def tk (m : Nat) : Option Big → Bytes | some b => b.take m | none => []
def ctOf : KCall K → Option K.CT | .pair i j _ lo hi => some (if i < j then lo else hi) | _ => none
def set64 (z : Big) (v : Bytes) : Big := (fun n => if n.val < 64 then Fin.ofNat 256 (v.getD n 0) else z.1 n, z.2)
def kls : KN K → Option HK | .pair .. => some .pair | n => n.opens
def ckls : KCall K → Option HK | .run .. => some .pair | c => c.kind

section
variable (s : ISt K) (g : Gh K) (k : KS K) (G : Gv K)
def raw : KN K → Bytes | .der n c => (G (n, some c)).take 64 | _ => []
noncomputable def sval : KN K → Bytes
  | .val v => v
  | n => (look s.opened n).getD (match look s.link n with | some x => xorB (raw G x.1) x.2 | none => raw G n)
noncomputable def strm : KN K → KCall K → Option Big
  | .vk th i w ids l, c => if c = .stream th i w then
      (s.oldest (.vk th i w ids l)).map fun e => ISt.streamOf (g.cd.plain e.m (e.hs.map (sval s G))) e.z else none
  | _, _ => none
noncomputable def hidB (x : Ent K) : Big :=
  if runCall x.2 ∨ seedCall x.2 then set64 (G (x.1, some x.2)) (sval s G (.der x.1 x.2)) else G (x.1, some x.2)
noncomputable def ent (x : Ent K) : Option Big :=
  (look s.priv x).or ((strm s g G x.1 x.2).or (if x ∈ g.hid then some (hidB s G x) else none))
noncomputable def hv : KN K → KCall K → Bytes
  | .val x, _ => x
  | n, c => tk 64 (ent s g G (n, c))
noncomputable def ctag (th : Y) (i : Id) (w : Wt) : Id × KN K → Bytes
  | (_, .val t) => t
  | (j, n) => tk 48 (ent s g G (n, .vtag j i th w))
noncomputable def val : KN K → Bytes
  | .val v => v
  | .base m => (G (.base m, none)).take 32
  | .hedge _ => []
  | .der n c => if vtagCall c then tk 48 (ent s g G (n, c)) else sval s G (.der n c)
  | .pair u v i j cx lo hi => xorB (hv s g G u (.pair i j cx lo hi)) (hv s g G v (.pair j i cx lo hi))
  | .vk th i w ids l => sumOf ((ids.zip l).map (ctag s g G th i w))
noncomputable def rn (n : KN K) : KN K := if isTree n then n else .val (val s g G n)
def Sec (n : KN K) : Prop := ¬ isVal n ∧ ¬ isTree n ∧ ¬ (isVk n ∧ look s.opened n ≠ none)
def Hid (n : KN K) : Prop := Sec s n ∧ look s.opened n = none
def Wait (n : KN K) : Prop := n ∈ s.names ∧ isVk n ∧ s.bytes n = none
def Owns (n : KN K) (c : KCall K) : Prop :=
  match n with
  | .base _ => ∃ e ∈ s.made, e.2.2 = n ∧ ctOf c = some e.2.1
  | .vk th i w .. => c = .stream th i w
  | n => kls n ≠ none ∧ kls n = ckls c
noncomputable def cipher (e₀ : Pend K) (m : Inner) (hs : List (KN K)) : Bytes :=
  xorB (g.cd.plain m (hs.map (sval s G)))
    ((ISt.streamOf (g.cd.plain e₀.m (e₀.hs.map (sval s G))) e₀.z).take (g.cd.plain m (hs.map (sval s G))).length)
structure Good : Prop where
  inj : ∀ n ∈ s.names, ∀ n' ∈ s.names, ¬ isTree n → ¬ isTree n' → kls n ≠ none → kls n = kls n' → val s g G n = val s g G n' → n = n'
  ks : ∀ n ∈ s.names, Hid s n → ∀ c, Owns s n c → look s.ro (.key (val s g G n) c) = none
  pend : ∀ e ∈ s.pend, ∀ e₀, s.oldest e.sk = some e₀ → e.c = cipher s g G e₀ e.m e.hs
def kemOf : KS K := { k with made := s.made.map fun e => (e.1, e.2.1, pre 32 (by decide) (G (e.2.2, none))) }
structure Rel (r : RS K) : Prop where
  τ : r.1.τ = s.τ
  pub : ∀ c, look r.1.ro (.pub c) = look s.ro (.pub c)
  sec : ∀ n ∈ s.names, Sec s n → ∀ c, Owns s n c → look r.1.ro (.key (val s g G n) c) = ent s g G (n, c)
  out : ∀ v c, (∀ n ∈ s.names, Sec s n → Owns s n c → val s g G n ≠ v) → look r.1.ro (.key v c) = look s.ro (.key v c)
  names : r.1.names = s.names.map (rn s g G)
  priv : ∀ x, look r.1.priv x = if isTree x.1 then ent s g G x else none
  encs : ∀ y, look r.1.encs y = (look s.encs y).map fun c => (c.1, rn s g G c.2)
  made : r.1.made.map (·.2.1) = s.made.map (·.2.1)
  decd : r.1.decd = s.decd
  kem : r.2 = kemOf s k G
noncomputable def Vg (F : RS K → Rat) : Rat := if h : Good s g G ∧ ∃ r, Rel s g k G r then F (choose h.2) else 0
end
noncomputable def U (s : ISt K) (g : Gh K) (k : KS K) (F : RS K → Rat) : Rat := (slots g.sl).E fun G => Vg s g k G F

structure Same (r r' : RS K) : Prop where
  τ : r.1.τ = r'.1.τ
  ro : ∀ c, look r.1.ro c = look r'.1.ro c
  names : r.1.names = r'.1.names
  priv : ∀ x, look r.1.priv x = look r'.1.priv x
  encs : ∀ y, look r.1.encs y = look r'.1.encs y
  made : r.1.made.map (·.2.1) = r'.1.made.map (·.2.1)
  decd : r.1.decd = r'.1.decd
  kem : r.2 = r'.2
structure Fn (F : RS K → Rat) : Prop where
  resp : ∀ r r', Same r r' → F r = F r'
  nn : ∀ r, 0 ≤ F r
  le : ∀ r, F r ≤ 1

section
variable (s : ISt K) (g : Gh K)
def Read (x : Ent K) : Prop := x ∈ g.hid ∨ look s.priv x ≠ none
def Half : KN K → KCall K → Prop
  | .val x, _ => x.length = 64
  | .base m, c => (.base m, c) ∈ g.hid
  | _, _ => False
def Comp (th : Y) (i : Id) (w : Wt) (x : Id × KN K) : Prop :=
  (∃ t, x = (0, .val t) ∧ t.length = 48) ∨ (isPair x.2 ∧ Read s g (x.2, .vtag x.1 i th w))
def WF : KN K → Prop
  | .val _ => True
  | .base m => (.base m, none) ∈ g.sl
  | .hedge _ => True
  | .der n c => (isTree n ∧ treeCall c) ∨ (isTree n ∧ seedCall c ∧ (n, c) ∈ g.hid) ∨ (isPair n ∧ runCall c ∧ (n, c) ∈ g.hid) ∨
      (isPair n ∧ vtagCall c ∧ Read s g (n, c))
  | .pair u v i j cx lo hi => i < j ∧ Half g u (.pair i j cx lo hi) ∧ Half g v (.pair j i cx lo hi) ∧ ¬ (isVal u ∧ isVal v)
  | .vk th i w ids l => ids.length = l.length ∧ (∀ x ∈ ids.zip l, Comp s g th i w x) ∧
      (ids.zip l).Pairwise fun x y => isPair x.2 → isPair y.2 → x.1 ≠ y.1
def Carried (n : KN K) : Prop := (∃ v, n = .val v ∧ IsB 64 v) ∨ (n ∈ s.names ∧ isKey n)
def Opened (v : Bytes) : KN K → Prop
  | .vk th i w ids l => (∀ x ∈ ids.zip l, s.Known th i w x) ∧ v = sumOf ((ids.zip l).map (s.tagOf th i w))
  | .der n c => if vtagCall c then ∃ b, look s.priv (n, c) = some b ∧ v = b.take 48 else isKey (.der n c) ∧ IsB 64 v
  | _ => False
structure Inv : Prop where
  wf : ∀ n ∈ s.names, WF s g n
  base : ∀ m, .base m ∈ s.names → m < s.names.length ∧ ∃ e ∈ s.made, e.2.2 = .base m
  made : ∀ e ∈ s.made, e.2.2 ∈ s.names ∧ isBase e.2.2
  uniq : ∀ e ∈ s.made, ∀ e' ∈ s.made, e.2.1 = e'.2.1 → e.2.2 = e'.2.2
  encs : ∀ y c, look s.encs y = some c → isVal c.2 ∨ ∃ e ∈ s.made, e.2 = c
  hid : ∀ x ∈ g.hid, x.1 ∈ s.names ∧ (x.1, some x.2) ∈ g.sl ∧
    ((isBase x.1 ∧ pairCall x.2) ∨ (isPair x.1 ∧ ckls x.2 = some .pair) ∨ (isTree x.1 ∧ seedCall x.2))
  priv : ∀ x, look s.priv x ≠ none → x.1 ∈ s.names ∧ x.2.kind ≠ none ∧ ¬ isVk x.1
  opened : ∀ n v, look s.opened n = some v → n ∈ s.names ∧ Opened s v n
  onodup : (s.opened.map (·.1)).Nodup
  sent : ∀ n c, .der n c ∈ s.names → vtagCall c → look s.priv (n, c) ≠ none → look s.opened (.der n c) ≠ none
  link : ∀ e ∈ s.link, e.1 ∈ s.names ∧ e.2.1 ∈ s.names ∧ isKey e.1 ∧ isKey e.2.1 ∧ IsB 64 e.2.2 ∧ look s.link e.2.1 = none ∧
    (look s.opened e.1 = none ↔ look s.opened e.2.1 = none)
  lnodup : (s.link.map (·.1)).Nodup
  pend : ∀ e ∈ s.pend, e.sk ∈ s.names ∧ isVk e.sk ∧ (∀ a ∈ e.hs, Carried s a) ∧ 48 + 64 * e.hs.length + (g.cd.enc e.m).length ≤ 2 ^ 25
  one : ∀ th i w ids l ids' l', Wait s (.vk th i w ids l) → Wait s (.vk th i w ids' l') → KN.vk th i w ids l = .vk th i w ids' l'
def Calm : Prop := ∀ th i w ids l, Wait s (.vk th i w ids l) → ∃ x ∈ ids.zip l, ¬ s.Known th i w x
end

def setRo (r : RS K) (t : Table (Call K) Big) : RS K := ({ r.1 with ro := t }, r.2)
def pushN (r : RS K) (n : KN K) : RS K := (r.1.push n, r.2)
noncomputable def rd (r : RS K) (a : Nat) (c : KCall K) : Big := (look r.1.ro (.key (jval r.1 a) c)).getD Classical.ofNonempty
noncomputable def acc (c : RS K → Call K) (F : Big → RS K → Rat) (r : RS K) : Rat :=
  (lazy (univ Big) r.1.ro (c r)).E fun x => F x.1 (setRo r x.2)
noncomputable def kst (K : Kem1) (nk cm : Nat) : Step (KS K) (KemQ K.toKem) (KemA K.toKem) := (kemSys K.toKem nk cm false).step
noncomputable def IV (nk cm : Nat) {α : Type} (T : KP K α) (k : KS K) (Ψ : α × KS K → Rat) : Rat := (T.run (kst K nk cm) k).E Ψ
def w256 : Rat := 1 / 2 ^ 256
def w384 : Rat := 1 / 2 ^ 384
def w512 : Rat := 1 / 2 ^ 512
def K64 (n : KN K) : Prop := isVal n ∨ isKey n
structure Ext (s : ISt K) (g : Gh K) (s' : ISt K) (g' : Gh K) (d : Nat) : Prop where
  inv : Inv s' g'
  cd : g'.cd = g.cd
  τ : s'.τ = s.τ
  names : s'.names = s.names
  encs : s'.encs = s.encs
  made : s'.made = s.made
  decd : s'.decd = s.decd
  hid : ∀ x ∈ g.hid, x ∈ g'.hid
  priv : ∀ x b, look s.priv x = some b → look s'.priv x = some b
  ro : ∀ c b, look s.ro c = some b → look s'.ro c = some b
  opened : ∀ n v, look s.opened n = some v → look s'.opened n = some v
  pull : ∀ G, ∃ G', ∀ n, K64 n → sval s' G n = sval s G' n
  rol : s'.ro.length + s.opened.length ≤ s.ro.length + s'.opened.length + d
  seen : s'.seen.length ≤ s.seen.length + d
structure Still (s s' : ISt K) : Prop where
  tags : ∀ n c, vtagCall c → look s'.priv (n, c) = look s.priv (n, c)
  sums : ∀ n, isVk n → look s'.opened n = look s.opened n
  pend : s'.pend = s.pend
def Tied (s : ISt K) (a b : KN K) (d : Bytes) : Prop := IsB 64 d ∧ ∀ G, sval s G b = xorB (sval s G a) d

end E2E.SB
