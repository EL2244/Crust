import Model.TR.Cpl
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K]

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
structure Sound (x : SB K) : Prop where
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

end E2E.TR
