import Model.AR.Cpl
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}

def hidC : Call K → Bool | .key _ c => hid c | _ => false
noncomputable def valAt (b : ISt K) (n : KN K) (c : KCall K) : Option Big :=
  match n with | .val v => look b.ro (.key v c) | n => look b.priv (n, c)
noncomputable def ans (b : ISt K) (n : KN K) (c : KCall K) : Option Big := valAt b (gkey b n c).1 c
noncomputable def seenAt (b : ISt K) (n : KN K) (c : KCall K) : Option Big := (valAt b n c).or (look b.early (n, c))
def blankP (e : Pend K) : Pend K × List Nat := ({ e with m := ({}, []) }, e.m.shape)
def isFail : KN K → Bool | .vk _ _ (some w) .. => w | _ => false
def isPh : KN K → Bool | .vk _ _ none .. => true | _ => false
structure Same (x : SB K) (z : RW K) : Prop where
  tau : x.1.τ = z.w.2.2.1
  rest : z.x = ({ x.1 with τ := z.x.1.τ, ro := x.1.ro.filter fun e => !hidC e.1
                           priv := x.1.priv.filter fun e => !hid e.1.2, pend := z.x.1.pend, early := [] }, x.2)
  pend : x.1.pend.map blankP = z.x.1.pend.map blankP
  fail : x.1.pend.filter (isFail ·.sk) = z.x.1.pend.filter (isFail ·.sk)
  gamE : ∀ n c, hid c = true → look z.Γ (n, c) = seenAt x.1 n c
  early : ∀ n c, (look x.1.early (n, c)).isSome → c.isEcho = true ∧ isVal n = false ∧ look x.1.priv (n, c) = none
theorem Same.gam {x : SB K} {z : RW K} (h : Same x z) (n : KN K) (c : KCall K) (hc : hid c = true)
    (e : c.isEcho = false ∨ isVal n = true ∨ (valAt x.1 n c).isSome := by first | exact .inl rfl | exact .inr (.inl rfl) | simp_all) :
    look z.Γ (n, c) = valAt x.1 n c := by
  rw [h.gamE n c hc, seenAt]
  cases v : valAt x.1 n c with
  | some u => rfl
  | none => cases w : look x.1.early (n, c) with
    | none => rfl
    | some u => have := h.early n c (by rw [w]; rfl); rw [v] at e; rcases e with e | e | e <;> simp_all

def apart : Call K → Bool | .pub _ => true | .key _ (.rcpt ..) => true | _ => false
noncomputable def decN (x : SB K) (p : Party) (ct : K.CT) : Option (KN K) :=
  match x.1.made.find? fun e => e.1 = p ∧ e.2.1 = ct with
  | some e => some e.2.2
  | none => (x.2.keys p).map fun k => .val (bytesOf (K.dec k.2 ct))
def DecAt (x : SB K) (p : Party) (ct : K.CT) (n : KN K) : Prop := ct ∈ x.1.decd ∧ decN x p ct = some n
/-- Labels outside a corruption; n is the number of handles before. -/
structure LGrow (n : Nat) (L L' : AK.LSt K) : Prop where
  opn : ∀ m, ((look L.n.opn m).isSome → (look L'.n.opn m).isSome) ∧ (m < n → look L.n.opn m = none → look L'.n.opn m = none)
  corrupted : L'.n.corrupted = L.n.corrupted
  lab : L'.n.lab = L.n.lab
  mk' : ∀ h, h < n → look L'.mk' h = look L.mk' h
  memo : ∀ a v, look L.memo a = some v → look L'.memo a = some v
  cool : ∀ e ∈ L'.cold, e ∈ L.cold ∨ ∃ u, look L'.mk' e.x.2 = some u ∧ look L.n.lab u = none
  keep : ∀ h u, look L.mk' h = some u → look L'.mk' h = some u
structure Grow (x y : SB K) : Prop where
  tau : ∀ a v, look x.1.τ a = some v → look y.1.τ a = some v
  ro : ∀ c z, look x.1.ro c = some z → look y.1.ro c = some z
  names : ∃ l, y.1.names = x.1.names ++ l
  encs : ∀ k v, look x.1.encs k = some v → look y.1.encs k = some v
  made : ∀ e ∈ x.1.made, e ∈ y.1.made
  priv : ∀ k z, look x.1.priv k = some z → look y.1.priv k = some z
  pend : ∀ e ∈ x.1.pend, e ∈ y.1.pend
  opened : ∀ n v, look x.1.opened n = some v → look y.1.opened n = some v
  seen : ∀ a ∈ x.1.seen, a ∈ y.1.seen
  dec : ∀ p ct n, DecAt x p ct n → DecAt y p ct n
  keys : ∀ p k, x.2.keys p = some k → y.2.keys p = some k
  ans : ∀ n c z, ans x.1 n c = some z → ans y.1 n c = some z ∧ gkey y.1 n c = gkey x.1 n c
  old_ct : ∀ k v, look y.1.encs k = some v → v.1 ∈ x.1.decd → k.2.2.2.isLeft → look x.1.encs k = some v
  old_nonce : ∀ n e per z, look y.1.priv (n, .nonce e per) = some z → z.y ∈ x.1.seen → look x.1.priv (n, .nonce e per) = some z
  decd : ∀ ct ∈ x.1.decd, ct ∈ y.1.decd
  early : ∀ n c z, c.isEcho = true → isVal n = false → seenAt x.1 n c = some z → seenAt y.1 n c = some z
  lg : LGrow x.1.names.length x.2.L y.2.L
structure Sound0 (x : SB K) : Prop where
  inj : ∀ c c' z z', apart c = true → apart c' = true → look x.1.ro c = some z → look x.1.ro c' = some z' → z.y = z'.y → c = c'
  seen : ∀ c z, apart c = true → look x.1.ro c = some z → z.y ∈ x.1.seen
  nonce : ∀ n e l z, look x.1.priv (n, .nonce e l) = some z → z.y ∈ x.1.seen ∧
    ∀ n' e' l' z', look x.1.priv (n', .nonce e' l') = some z' → z.y = z'.y → n = n' ∧ e = e' ∧ l = l'
  made : ∀ e ∈ x.1.made, ∃ a, a < x.1.names.length ∧ e.2.2 = .base a
  made_inj : ∀ e ∈ x.1.made, ∀ e' ∈ x.1.made, (e.2.1 = e'.2.1 ∨ e.2.2 = e'.2.2) → e = e'
  kem : ∀ e ∈ x.2.made, ∃ n, (e.1, e.2.1, n) ∈ x.1.made
  enc : ∀ n i j p v, look x.1.encs (n, i, j, .inl p) = some v → (p, v.1, v.2) ∈ x.1.made ∧
    ∀ n' i' j' p' v', look x.1.encs (n', i', j', .inl p') = some v' → v.1 = v'.1 → (n, i, j, p) = (n', i', j', p')
  encTo : ∀ n i j e v, look x.1.encs (n, i, j, .inr e) = some v → isVal v.2 = true
  opened : ∀ n v, look x.1.opened n = some v → n.opens ≠ none ∨
    ∃ th i w ids l, n = .vk th i w ids l ∧ n ∈ x.1.names ∧ ∀ u ∈ ids.zip l, x.1.Known th i w u
  own : ∀ e ∈ x.1.opened, look x.1.opened e.1 = some e.2 ∧ (e.1.opens ≠ none → (∀ c b, c.kind = e.1.opens → (.key e.2 c, b) ∉ x.1.ro) ∧
    ∀ e' ∈ x.1.opened, e'.2 = e.2 → e'.1.opens = e.1.opens → e' = e)
  due : x.1.due = []
  cls : (x.1.link.map (·.1)).Nodup ∧ ∀ e ∈ x.1.link, e.1.opens = some .seed ∧ e.2.1.opens = some .seed ∧ look x.1.link e.2.1 = none ∧
    ((look x.1.opened e.1).isSome ↔ (look x.1.opened e.2.1).isSome)
  tagop : ∀ k i j th w, (look x.1.opened (.der k (.vtag i j th w))).isSome → (look x.1.priv (k, .vtag i j th w)).isSome
  sent : ∀ k i j th w z, .der k (.vtag i j th w) ∈ x.1.names → look x.1.priv (k, .vtag i j th w) = some z →
    look x.1.opened (.der k (.vtag i j th w)) = some (z.take 64)
  hsec : ∀ e ∈ x.1.pend, ∀ a ∈ e.hs, isVal a = true ∨ a.opens = some .seed ∨ a.opens = some .run

abbrev Corrupted (U : Setup) (q : Party) : Prop := AX.Cor U q
def Under (x : SB K) : KN K → Prop | .hedge q => q ∈ x.2.L.n.corrupted | .der k _ => Under x k | _ => False
def HotB (x : SB K) (a : KN K) : Prop := isVal a = true ∨ ∃ m, a = .base m ∧ (look x.2.L.n.opn m).isSome
def ColdB (x : SB K) (a : KN K) : Prop := ∃ m, a = .base m ∧ m < x.1.names.length ∧ look x.2.L.n.opn m = none
/-- The adversary can know the key. -/
def Hot (x : SB K) : KN K → Prop
  | .val _ => True | .pair a b .. => HotB x a ∧ HotB x b | .der k _ => Hot x k | .hedge q => q ∈ x.2.L.n.corrupted | _ => False
/-- The adversary cannot know the key. -/
def Cold (x : SB K) : KN K → Prop | .pair a b .. => ColdB x a ∨ ColdB x b | _ => False
/-- A sum under keys that the adversary can all know. -/
def Gone (x : SB K) (n : KN K) : Prop := ∃ th i w ids l, n = .vk th i w ids l ∧ ∀ k ∈ l, Hot x k
def Hs (x : SB K) (c : PCall) (y : Y) : Prop := ∃ z, look x.1.ro (.pub c) = some z ∧ z.y = y
def HalfN (x : SB K) (n : KN K) (c : KCall K) (u : KN K) : Prop :=
  match n with | .val v => ∃ z, look x.1.ro (.key v c) = some z ∧ u = .val (z.take 64) | n => u = n
def PairN (x : SB K) (a b : KN K) (i j : Id) (cx : Nat ⊕ Y) (lo hi : K.CT) (n : KN K) : Prop :=
  ∃ u v, HalfN x a (.pair i j cx lo hi) u ∧ HalfN x b (.pair j i cx lo hi) v ∧
    n = match u, v with
      | .val s, .val t => .val (xorB s t)
      | u, v => if i < j then .pair u v i j cx lo hi else .pair v u j i cx lo hi
def DerN (x : SB K) (n : KN K) (c : KCall K) (u : KN K) : Prop :=
  match n with | .val v => ∃ z, look x.1.ro (.key v c) = some z ∧ u = .val (z.take 64) | n => u = .der n c
def CompN (x : SB K) (th : Y) (i : Id) (w : Wt) (a r : Id × KN K) : Prop :=
  match a.2 with | .val v => ∃ z, look x.1.ro (.key v (.vtag a.1 i th w)) = some z ∧ r = (0, .val (z.take 64)) | _ => r = a
def isPair : KN K → Bool | .pair .. => true | _ => false
def Leaf (x : SB K) (a : KN K) : Prop := isVal a = true ∨ ∃ m, a = .base m ∧ m < x.1.names.length
/-- The name n of the labels stands for the name u of the store. -/
def Fits (x : SB K) (n u : KN K) : Prop := match n with
  | .pair a b i j cx lo hi => i < j ∧ Leaf x a ∧ Leaf x b ∧ isPair u = true ∧ PairN x a b i j cx lo hi u
  | n => Leaf x n ∧ u = n
/-- The key n came from a call pair on these arguments. -/
def PairM (x : SB K) (a b : KN K) (i j : Id) (cx : Nat ⊕ Y) (lo hi : K.CT) (n : KN K) : Prop :=
  ∃ h m, look x.2.L.memo (if i < j then .pair a b i j cx lo hi else .pair b a j i cx lo hi) = some (h, m) ∧ h < x.1.names.length ∧
    x.1.name h = n ∧ (PairN x a b i j cx lo hi n ∨ (HotB x a ∧ HotB x b ∧ Hot x n ∧ (isVal n = true ∨ isPair n = true)))
def For (x : SB K) (e : AK.Await) (n : KN K) : Prop :=
  (∀ y ∈ e.l, y.2 < x.1.names.length ∧ (isVal (x.1.name y.2) = true ∨ isPair (x.1.name y.2) = true)) ∧
  ∃ r : List (Id × KN K), r.length = e.l.length ∧ (∀ u ∈ (e.l.map fun y => (y.1, x.1.name y.2)).zip r, CompN x e.th e.i e.w u.1 u.2) ∧
    n = .vk e.th e.i e.w (r.map (·.1)) (r.map (·.2))
structure Lbl (x : SB K) : Prop where
  fits : ∀ h n, look x.2.L.mk' h = some n → h < x.1.names.length ∧ Fits x n (x.1.name h)
  pairs : ∀ h, isPair (x.1.name h) = true → (look x.2.L.mk' h).isSome
  memo : ∀ n h m, look x.2.L.memo n = some (h, m) → look x.2.L.mk' h = some m ∧
    (m = n ∨ (Hot x n ∧ (isVal m = true ∨ (isPair m = true ∧ (look x.2.L.n.lab m).isSome))))
  lab : ∀ e ∈ x.2.L.n.lab, Hot x e.1 ∧ ((∃ q, e.1 = .hedge q) ∨ ∃ h, h < x.1.names.length ∧
    if isPair e.1 then look x.2.L.mk' h = some e.1 else x.1.name h = e.1 ∧ SB.isTree e.1)
  hot : ∀ h n, look x.2.L.mk' h = some n → isPair n = true → Hot x n → (look x.2.L.n.lab n).isSome
  made : x.1.made = x.2.L.n.made.map fun e => (e.1, e.2.1, .base e.2.2)
  encs : ∀ k i j q v, look x.1.encs (k, i, j, .inl q) = some v → q = partyAt k.2.1 j ∧ look x.2.L.n.encs (k, i, j) = some v
  back : ∀ e ∈ x.2.L.n.encs, look x.1.encs (e.1.1, e.1.2.1, e.1.2.2, .inl (partyAt e.1.1.2.1 e.1.2.2)) = some e.2
  log : ∀ e ∈ x.1.made, ∃ u ∈ x.2.log, u.ct = e.2.1
  opn : ∀ m, (look x.2.L.n.opn m).isSome → m < x.1.names.length ∧
    ∀ k i j q ct, look x.1.encs (k, i, j, .inl q) = some (ct, .base m) → q ∈ x.2.L.n.corrupted ∨ Under x k.1
  aim : ∀ k i j q e, look x.1.encs (k, i, j, .inl q) = none ∨ look x.1.encs (k, i, j, .inr e) = none
  tos : ∀ k i j e v, look x.1.encs (k, i, j, .inr e) = some v →
    ∃ z, look x.2.L.t (.row k.1 (.coins k.2 i j e)) = some z ∧ v.2 = .val (bytesOf (K.encI e (coinsOf z)).2)
  cover : ∀ th i w ids l, .vk th i w ids l ∈ x.1.names → ∀ u ∈ ids.zip l, x.1.Known th i w u ∨
    ∃ e ∈ x.2.L.cold, For x e (.vk th i w ids l) ∧ e.x.1 = u.1 ∧ x.1.name e.x.2 = u.2
  pend : ∀ e ∈ x.1.pend, e.sk ∈ x.1.names
  cold : ∀ e ∈ x.2.L.cold, e.x ∈ e.l ∧ isPair (x.1.name e.x.2) = true ∧ ∃ n ∈ x.1.names, For x e n
structure Sound (x : SB K) : Prop extends Sound0 x where
  lab : Lbl x
def keyAt (x : SB K) (e : AK.Await) : GK K := (x.1.name e.x.2, .vtag e.x.1 e.i e.th e.w)
/-- No tag under a label is awaited; none for a round or for a sum of the corrupted parties; none on th. -/
def Cool (x : SB K) : Prop := ∀ e ∈ x.2.L.cold, x.2.L.hot e.x.2 = false
def Warm (x : SB K) : Prop := ∀ e ∈ x.2.L.cold, x.2.L.hot e.x.2 = true → e.w = some false ∨ (∀ y ∈ e.l, x.2.L.shut y.2 = false) →
  (look x.1.priv (keyAt x e)).isSome
def WarmAt (x : SB K) (th : Y) (w : Wt) : Prop :=
  ∀ i ids l, .vk th i w ids l ∈ x.1.names → ∀ u ∈ ids.zip l, x.1.Known th i w u ∨ Cold x u.2
def others (U : Setup) (P : RProc K) : List Id := (U.par P.hd).places.filter (· ≠ P.i)
structure SealedAt (x : SB K) (P : RProc K) (y : Y) (w : Wt) (G : List Id) (sk : Nat) : Prop where
  lt : sk < x.1.names.length
  name : ∃ r : List (Id × KN K), r.length = G.length ∧ (∀ e ∈ G.zip r, CompN x y P.i w (e.1, x.1.name (P.pk e.1)) e.2) ∧
    x.1.name sk = .vk y P.i w (r.map (·.1)) (r.map (·.2))
  sent : ∀ j ∈ G, (valAt x.1 (x.1.name (P.pk j)) (.vtag P.i j y w)).isSome
def Sealed (U : Setup) (x : SB K) (P : RProc K) : Prop := SealedAt x P P.th false (peers U P.hd P.i P.round) P.sk

def outer (c : Common) : Common := { c with word := match c.word with | .draw b .. => .salt b | .tie _ => .none | w => w }
def outerAt (n : Nat) (c : Common) : Common := if n = 0 then { outer c with aux := c.aux.tail } else outer c
def WordAt (x : SB K) (U : Setup) (rid : Y) (hd : Head) (n : Nat) (c : Common) : Prop :=
  if hd.kind = .batch ∧ n = 1 then
    ∃ s a r z, c.word = .draw s a r ∧ look x.1.ro (.pub (.audit rid s)) = some z ∧ auditOf (nAud (U.par hd)) (nPairs (U.par hd)) s z.byte = c.word
  else if hd.kind = .keygen ∧ n = 23 then ∃ bs : List Big, bs.length = 86 ∧
    (∀ (l : Nat) z, bs[l]? = some z → look x.1.ro (.pub (.tie rid (valV (U.par hd).S c.ents (12, 0)).p l)) = some z) ∧
    c.word = .tie (bs.map fun z => tab 2816 fun n => ((z.byte n % 16 : Nat) : Int) - 8)
  else Word.outer c.word = true
inductive Chain (x : SB K) (U : Setup) (rid : Y) (hd : Head) : List Common → Y → Prop
  | first {name nl l th c th'} : Hs x (.rid hd name nl) rid → Hs x (.first rid nl l) th → c.aux.head? = some l →
      WordAt x U rid hd 0 c → Hs x (.view th (outerAt 0 c)) th' → Chain x U rid hd [c] th'
  | view {cs th c th'} : Chain x U rid hd cs th → WordAt x U rid hd cs.length c → Hs x (.view th (outer c)) th' →
      Chain x U rid hd (cs ++ [c]) th'
def ChainB (x : SB K) (U : Setup) (rid : Y) (hd : Head) (cs : List Common) (th : Y) : Prop :=
  ∃ cs₀ c rc, cs = cs₀ ++ [bare c] ∧ Chain x U rid hd (cs₀ ++ [{ c with aux := [rc] }]) th
inductive PChain (x : SB K) (th₀ : Y) (I : List Nat) (m : Bytes) : List Common → Y → Prop
  | sign {th} : Hs x (.sign th₀ I m) th → PChain x th₀ I m [] th
  | view {cs th c th'} : PChain x th₀ I m cs th → c.aux = [] → Hs x (.view th c) th' → PChain x th₀ I m (cs ++ [c]) th'

def Used (R : Par) (i : Id) (l : Lab) (a b : Id) : Prop :=
  (∃ j ∈ partners R i, (l ∈ laneLabels ∧ ((a = i ∧ b = j) ∨ (a = j ∧ b = i))) ∨ (l ∈ padLabels ∧ a = lo i j ∧ b = hi i j)) ∨
  (l = .late ∧ i ∈ R.S ∧ ∃ j ∈ R.S, j ≠ i ∧ a = lo i j ∧ b = hi i j)
def SEq (R : Par) (i : Id) (u v : Strm) : Prop := ∀ l a b, Used R i l a b → u.p l a b = v.p l a b ∧ u.q l a b = v.q l a b
def BEq (R : Par) (i : Id) (u v : View) : Prop :=
  (R.kind = .keygen → u.blk 0 = v.blk 0) ∧ (R.kind = .batch → i ∈ R.D → ∀ c, c < nPairs R → u.blk c = v.blk c)
def Fetched (b : ISt K) (rid : Y) (calls : List (Nat × Lab × Id × Id)) (known : Strm) : Prop :=
  ∃ bp bq : List Big, known = mkS calls bp bq ∧ bp.length = calls.length ∧ bq.length = calls.length ∧
    (∀ e ∈ calls.zip bp, ans b (b.name e.1.1) (fcall rid false e.1.2.1 e.1.2.2.1 e.1.2.2.2) = some e.2) ∧
    ∀ e ∈ calls.zip bq, ans b (b.name e.1.1) (fcall rid true e.1.2.1 e.1.2.2.1 e.1.2.2.2) = some e.2
def Dithers (b : ISt K) (P : RProc K) (rid : Y) (salt : Bytes) (ω : Om) : Prop :=
  ∃ bs, ω = omOf bs ∧ bs.length = P.seeds.length ∧
    ∀ (a : Nat) d z, P.seeds[a]? = some d → bs[a]? = some z → look b.priv (b.name d, .dither rid salt P.i a) = some z
def Drawn (b : ISt K) (P : RProc K) (rid th : Y) (r : Nat) (wd : Word) (sd : Option Nat) (ω : Om) : Prop :=
  if P.hd.kind = .keygen ∧ r = 21 then ∃ d z, sd = some d ∧ d < b.names.length ∧ b.name d = .der (b.name P.sv) (.seed th P.i 0) ∧
    look b.priv (b.name d, .wide) = some z ∧ ω = omOf [z]
  else sd = none ∧ match wd with
    | .salt s => if P.hd.kind = .batch ∧ r = 0 then Dithers b P rid s ω else ω = P.ω
    | _ => ω = P.ω
def TagsOf (U : Setup) (b : ISt K) (P : RProc K) (th : Y) (tl : List (Tn × Id)) (v : Vec) (tg : List (Id × Bytes)) : Prop :=
  tg.length = tl.length ∧ ∀ e ∈ tl.zip tg, ∃ z,
    valAt b (b.name (P.pk e.1.2)) (.echo e.1.1 P.i e.1.2 th (tval (P.at U).f e.1.1 v e.1.2)) = some z ∧ e.2 = (e.1.2, z.take 32)
def Checked (b : ISt K) (P : RProc K) (th : Y) (nm : Tn) (snd : List Id) (e : Id → Vec) (ok : Id → Bool) : Prop :=
  (∀ j, ok j = decide (j ∈ snd ∧ j ≠ P.i)) ∧ ∀ j ∈ snd, j ≠ P.i → isVal (b.name (P.pk j)) = false →
    (look b.priv (b.name (P.pk j), .echo nm j P.i th (e j))).isSome
def TrueKey (U : Setup) (x : SB K) (Q : RProc K) (rid : Y) (j : Id) : Prop :=
  ∃ (ns : Id → Y) (a b : KN K) (cx : Nat ⊕ Y) (l h : K.CT), Hs x (.rid Q.hd Q.name ((U.par Q.hd).places.map ns)) rid ∧
    x.1.name (Q.pk j) = .pair a b (lo Q.i j) (hi Q.i j) cx l h ∧ TrueCt x.1 (Q.hd, Q.name) (ns j) j Q.i Q.p (if Q.i < j then h else l)

end E2E.AR
