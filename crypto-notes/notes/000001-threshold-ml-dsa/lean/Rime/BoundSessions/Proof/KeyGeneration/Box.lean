import Rime.BoundSessions.Model.Protocol
import Rime.Proof.KeyGeneration.Box
open Common
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Late Listing images named slot unmask)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Wide
export Rime.Wide (of read xor)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α : Type}
inductive SeedUse | host | run (V : Dig) (r : Key) | mac (gid : Dig) (i : ℕ) (secret : Bytes) | box (mac : Dig)
def SeedUse.pt (G : Setting) (seed : Key) : SeedUse → Point G
  | host => .identity seed | run V r => .run seed V r | mac gid i x => .mac seed gid i x | box m => .box seed m
abbrev SeedUse.Ans (G : Setting) : SeedUse → Type | host => Key | run .. | mac .. => Dig | box _ => B (32 * G.width)
inductive Cell (G : Setting)
  | seed (i : Party G) (x : SeedUse) | draw (m : ℕ) (V : Dig) (x : DrawName G) | deal (m : ℕ) (x : Deal G) | kem (m : ℕ)
  | enc (a j : Party G) | root (a : Party G) | si | coin | rootKey (a : Party G)
  | pair (a j : Party G) (V : Dig) (i : ℕ) (ct : G.W.kem.CT) | coinDig (pid : Dig) | rho (V : Dig) (coins : Party G → Key)
  | give (a j : Party G) | pairKey (a j : Party G) | dealt (m : ℕ) (pid : Dig) (j : Party G) (rest : List Key)
  | pieceKey (m : ℕ) (sid : Dig) | own (a : Party G) (u : Use) | both (a j : Party G) (u : Use)
  | toss (coins : Party G → Key) (ds : Party G → Dig) | pad (V : Dig) (j : Party G) (di : Dig)
  | image (V : Dig) (j : Party G) | sigma (m : ℕ) | key (a j : Party G) | lock (a j : Party G) (V : Dig)
abbrev Cell.Ans : Cell G → Type
  | seed _ x => x.Ans G | draw _ _ x => x.Ans | deal _ x => x.Ans | own _ u => u.Ans | both _ _ u => u.Ans
  | kem _ | pair .. | coinDig _ | give .. | dealt .. | sigma _ => Dig
  | enc .. | root _ | coin | pairKey .. | pieceKey .. | key .. => Key
  | si | lock .. => Seed | rootKey _ => Key × Key | rho .. | toss .. => Key × Dig | pad _ j _ => Fin (dealtBy j).length → Wide
  | image _ j => Dig × (Fin (dealtBy j).length → Wide)
def SeedUse.law (G : Setting) : (x : SeedUse) → PMF (x.Ans G) | host | run .. | mac .. | box _ => unif _
def Cell.law : (c : Cell G) → PMF c.Ans
  | seed _ x => x.law G | draw _ _ x => x.law | deal _ x => x.law | own _ u => u.law | both _ _ u => u.law
  | kem _ | pair .. | coinDig _ | give .. | dealt .. | enc .. | root _ | coin | pairKey .. | pieceKey .. | si | rootKey _
  | rho .. | toss .. | pad .. | image .. | sigma _ | key .. | lock .. => unif _
inductive Op (T : Signer G)
  | pub (z : Ora T) | own (i : Party G) (x : SeedUse) | make (m : ℕ) (i : Party G) (pid : Dig) (mine : Bool) | watch (k : Key)
  | draw (m : ℕ) (V : Dig) (x : DrawName G) | deal (m : ℕ) (x : Deal G) | dealt (m : ℕ) (j : Party G) (rest : List Key)
  | ek (m : ℕ) (V : Dig) | dec (m : ℕ) (ct : G.W.kem.CT) | coinDig | star (ms : Party G → ℕ)
  | toss (V : Dig) (coins : Party G → Key) (ds : Party G → Dig) | seen (coins : Party G → Key)
  | send (a j : Party G) (V : Dig) (rest : List Key) | take (j i : Party G) (V : Dig) (ct : G.W.kem.CT)
  | kid (a : Party G) | ids (a j : Party G) | vs (a : Party G) | guessKid (a : Party G) (d : Dig) | tries
  | image (V : Dig) (ims : List (Vec 6 Fq)) | guessSi (x : Seed) | showSi (l : Listing G) | opened (si : Party G → Seed)
  | load (i : Party G) (E : PieceSet G → Pair) (k : Party G → Key) | close (i : Party G) (gid : Dig) (k : Party G → Key) (seed : PieceSet G → Key)
  | name (gid : Dig) (vs : Party G → Option G.W.identity.VK) | request (i : Party G) (link : ℕ × ℕ) (free : Bool) (x : T.Req)
  | quit | lock (a j : Party G) (V : Dig)
abbrev Op.Value : Op T → Type
  | pub z => z.Ans | own _ x => x.Ans G | make .. => Key | draw _ _ x => x.Ans | deal _ x => x.Ans
  | dealt .. | coinDig | take .. | kid _ | ids .. => Dig | ek .. => G.W.kem.EK | dec .. | toss .. => Key
  | seen _ => Key × Dig × Mat | send .. => Parcel G × Dig | vs _ => G.W.identity.VK | tries => Option (Fin 64)
  | image .. => Dig × List Wide | showSi _ | lock .. => Seed | opened _ => PieceSet G → Vec 6 Fq | load .. => Bool | close .. => Box
  | request _ _ _ x => Option (T.Rep x) × List (Note G) | watch _ | star _ | guessKid .. | guessSi _ | name .. | quit => Unit
abbrev Op.Reply : Op T → Type | .pub z => z.Ans | x => Option x.Value
def Op.isOra : Op T → Bool | pub _ => true | _ => false
abbrev Below (T : Signer G) : Ora T ⊕ Cell G → Type := Two Ora.Ans Cell.Ans
abbrev Low (T : Signer G) := Prog (Ora T ⊕ Cell G) (Below T)
def base (z : Ora T) : Low T z.Ans := call (Sum.inl z)
def cell (c : Cell G) : Low T c.Ans := call (Sum.inr c)
variable (C' : PieceSet G) (ld : Party G) (lv : ℕ) (s : Box' T)

def readImage (V : Dig) (j : Party G) (x : Seed) : Low T (Point.image V j x).Ans :=
  if 12 ≤ lv then do let d := (← base (.h (.image V j x))).1; pure (d, ← cell (.pad V j d)) else base (.h (.image V j x))
def read : (x : Point G) → Low T x.Ans
  | .coin pid i c => if 5 ≤ lv ∧ i = G.W.h ∧ s.toss.map (·.1) = some c then cell (.coinDig pid) else base (.h (.coin pid i c))
  | .rho V c => match s.toss with
    | some (k, V', cs, ds) => if 5 ≤ lv ∧ c G.W.h = k then
        if 11 ≤ lv ∧ V = V' then do
          let pid := s.pid.getD 0
          let d ← each G.n fun j => if Honest j then pure 0 else base (.h (.coin pid j (c j)))
          if ∀ j, if Honest j then j ≠ G.W.h → c j = cs j else d j = ds j then pure (s.rho₀, s.sid₀)
          else cell (.toss (fun j => if Honest j ∧ j ≠ G.W.h then c j else 0) d)
        else cell (.rho V (update c G.W.h 0))
      else base (.h (.rho V c))
    | none => base (.h (.rho V c))
  | .dealDigest pid i j x => match (x[slot C' ld j]?).bind (named s) with
    | some m => if 8 ≤ lv ∧ i = ld ∧ C' ∈ sent ld j ∧ x.length = (sent ld j).length then
        cell (.dealt m pid j (x.set (slot C' ld j) 0)) else base (.h (.dealDigest pid i j x))
    | none => base (.h (.dealDigest pid i j x))
  | .pieceKey k sid C => match named s k with
    | some m => if 8 ≤ lv ∧ C = C' then cell (.pieceKey m sid) else base (.h (.pieceKey k sid C))
    | none => base (.h (.pieceKey k sid C))
  | .image V j x => match s.image with
    | some (V', ims, di, y) => if 9 ≤ lv ∧ j = ld ∧ s.si = some x then
        if V = V' then pure (di, fun n => Wide.xor (y.getD n 0) ((ims.map Wide.of).getD n 0)) else cell (.image V j)
      else readImage lv V j x
    | none => readImage lv V j x
  | x => base (.h x)
def ask : (z : Ora T) → Low T z.Ans
  | .h x => read C' ld lv s x
  | .a rho => if 11 ≤ lv ∧ rho = s.rho₀ then pure s.A₀ else base (.a rho)
  | z => base z

abbrev Act (T : Signer G) := OptionT (Low T)
def up (p : Low T α) : Act T α := OptionT.lift p
def must (p : Prop) : Act T Unit := if p then pure () else failure
def got (o : Option α) : Act T α := OptionT.mk (pure o)
def hash (x : Point G) : Act T x.Ans := up (read C' ld lv s x)
def drawOf (m : ℕ) (V : Dig) (x : DrawName G) : Act T x.Ans := do
  let i ← got (s.made m); if 2 ≤ lv then up (cell (.draw m V x)) else do
    let sigma ← if 1 ≤ lv then up (cell (.sigma m)) else do up (cell (.seed i.1 (.run (← got s.pid) i.2)))
    up (base (.h (.draw sigma V x)))
def dealOf (m : ℕ) (x : Deal G) : Act T x.Ans := do
  if 3 ≤ lv then (do discard (got (s.made m)); up (cell (.deal m x))) else up (base (.h (.dealDraw (← drawOf lv s m (← got s.pid) .role) x)))
def starOf (a : Party G) : Act T ℕ := do must (Honest a); let m := (← got s.star) a; discard (got (s.made m)); pure m
def kemOf (m : ℕ) : Act T (G.W.kem.EK × G.W.kem.DK) := do
  let V ← got (s.kem m); G.W.kem.gen <$> if 3 ≤ lv then up (cell (.kem m)) else drawOf lv s m V .kem
def coinOf : Act T Key := do let m ← got s.mine; if 3 ≤ lv then up (cell .coin) else dealOf lv s m .coin
def rootOf (a : Party G) : Act T Key := do let m ← starOf s a; if 3 ≤ lv then up (cell (.root a)) else dealOf lv s m .root
def keyOf (a : Party G) : Act T (Key × Key) := do
  if 5 ≤ lv then (do discard (starOf s a); up (cell (.rootKey a))) else up (base (.h (.rootKey (← rootOf lv s a))))
def siOf (V : Dig) : Act T Seed := do let m ← starOf s ld; if 3 ≤ lv then up (cell .si) else dealOf lv s m (.opening V)
def pairOf (a j : Party G) (V : Dig) (i : ℕ) : Act T Dig := do
  let (ct, key, _) ← got (s.sent a j)
  if 5 ≤ lv then up (cell (.pair a j V i ct)) else do
    let key ← if 4 ≤ lv then up (cell (.key a j)) else pure key
    up (base (.h (.pair key V i (number j) ct)))
def pairKeyOf (a j : Party G) : Act T Key := do
  let x ← got (s.sent a j)
  if 7 ≤ lv then up (cell (.pairKey a j)) else do
    up (base (.h (.pairKey (← if 6 ≤ lv then up (cell (.give a j)) else do up (base (.h (.give (← pairOf lv s a j x.2.2 (number a)))))))))
def ownF (a : Party G) (u : Use) : Act T u.Ans :=
  if 10 ≤ lv then (do discard (starOf s a); up (cell (.own a u))) else (fun k => G.W.prf.use k.1 u) <$> keyOf lv s a
def bothF (a j : Party G) (u : Use) : Act T u.Ans := do
  must G.pairs
  if 10 ≤ lv then (do discard (got (s.sent a j)); up (cell (.both a j u))) else (fun k => G.W.prf.use k u) <$> pairKeyOf lv s a j
def kidOf (a : Party G) : Act T Dig := do
  ownF lv s a (.id (256 * pairNumber a a) (← up (base (.h (.id (← got s.seen).2.2.1)))))
def triesOf (key : Key) (sid : Dig) : List (Fin 64) → List Dig → Act T (Option (Fin 64 × Pair))
  | [], _ => pure none
  | r :: l, used => do
    let lab ← up (base (.h (.piece sid C' r))); must (lab ∉ used)
    match G.dist.draw (G.W.prf.use key (.piece lab)) with
    | none => pure none
    | some E => if G.t < G.n ∨ G.redraw (scaled E) then pure (some (r, E)) else triesOf key sid l (lab :: used)
def serves (i : Party G) (k : Party G → Key) : (x : Ask G T.P) → Low T (x.Reply T.A)
  | .h x => base (.s x) | .f y => base (.f y)
  | .own u => (fun r => r.getD (G.W.prf.use 0 u)) <$> (ownF lv s i u).run
  | .pair j u => if Honest j then (fun r => r.getD (G.W.prf.use 0 u)) <$> (bothF lv s (min i j) (max i j) u).run
    else pure (G.W.prf.use (k j) u)

def act : (x : Op T) → Act T (x.Value × Box' T)
  | .pub z => (·, s) <$> up (ask C' ld lv s z)
  | .own i x => do
    let s ← match x with
      | .host => pure s
      | .run V _ => do must (s.pid ≠ some V); pure { s with roots := V :: s.roots }
      | .mac gid .. => do must (∀ c ∈ s.closed, (c.1, c.2.1) ≠ (i, gid)); pure { s with macs := (i, gid) :: s.macs }
      | .box m => do must (∀ c ∈ s.closed, (c.1, c.2.2) ≠ (i, m)); pure { s with pads := (i, m) :: s.pads }
    (·, s) <$> up (cell (.seed i x))
  | .make m i pid mine => do
    must (s.made m = none ∧ m < G.W.qRun ∧ pid ∉ s.roots ∧ (∀ p ∈ s.pid, p = pid) ∧ (mine → s.mine = none ∧ i = G.W.h))
    let r ← up (sample (unif Key))
    let s := { s with pid := pid, made := update s.made m (some (i, r)), mine := if mine then m else s.mine }
    let k ← drawOf lv s m pid .nonce
    pure (k, { s with watched := k :: s.watched, won := s.won || (lv < 13 ∧ k ∈ s.watched) })
  | .watch k => pure ((), { s with watched := k :: s.watched })
  | .draw m V x => do
    let s ← match x with
      | .sig => pure s
      | .m j _ => do must (∀ ms ∈ s.star, ∀ a b : Party G, Honest a → Honest b → ms a = m → number b ≠ j); pure { s with past := m :: s.past }
      | _ => failure
    (·, s) <$> drawOf lv s m V x
  | .deal m x => do
    must ((x = .coin → s.mine ≠ some m) ∧ ∀ ms ∈ s.star, ∀ a, Honest a → ms a = m → Late C' x → a ≠ ld ∧ x ≠ .root)
    let s := if Late C' x then { s with past := m :: s.past } else s
    let s ← if x = .seed C' ∧ m ∉ s.shown.map (·.1) then
        (fun k => { s with shown := s.shown ++ [(m, k)] }) <$> dealOf lv s m (.seed C') else pure s
    (·, s) <$> dealOf lv s m x
  | .dealt m j rest => do
    let pid ← got s.pid; must (C' ∈ sent ld j ∧ rest.length = (sent ld j).length)
    (·, s) <$> if 8 ≤ lv then (do discard (got (s.made m)); up (cell (.dealt m pid j (rest.set (slot C' ld j) 0)))) else do
      up (base (.h (.dealDigest pid ld j (rest.set (slot C' ld j) (← dealOf lv s m (.seed C'))))))
  | .ek m V => do
    must (s.kem m = none ∧ (s.made m).isSome); let s := { s with kem := update s.kem m (some V) }; pure ((← kemOf lv s m).1, s)
  | .dec m ct => do
    must (∀ ms ∈ s.star, ∀ a, Honest a → ms a ≠ m); pure (G.W.kem.dec (← kemOf lv s m).2 ct, { s with past := m :: s.past })
  | .coinDig => do
    let pid ← got s.pid; discard (got s.mine)
    (·, s) <$> if 5 ≤ lv then up (cell (.coinDig pid)) else do up (base (.h (.coin pid G.W.h (← coinOf lv s))))
  | .star ms => do
    must (s.star = none ∧ s.mine = some (ms G.W.h) ∧ ∀ a, Honest a → ms a ∉ s.past ∧ (s.made (ms a)).map (·.1) = some a)
    pure ((), { s with star := ms })
  | .toss V cs ds => do
    must (s.toss = none); let c ← if 5 ≤ lv then (do discard (got s.mine); up (sample (unif Key))) else coinOf lv s
    pure (c, { s with toss := some (c, V, cs, ds) })
  | .seen c => do
    let (k, V, cs, ds) ← got s.toss; let pid ← got s.pid; discard (got s.star)
    let d ← up (each G.n fun j => if Honest j then pure 0 else base (.h (.coin pid j (c j))))
    must (c G.W.h = k ∧ (∀ j, if Honest j then j ≠ G.W.h → c j = cs j else d j = ds j) ∧ ∀ x ∈ s.seen, x.1 = c)
    let (rho, sid) ← hash C' ld lv s (.rho V c); let A ← up (ask C' ld lv s (.a rho))
    pure ((rho, sid, A), { s with seen := some (c, rho, sid, A) })
  | .send a j V rest => do
    let m ← starOf s a; let k ← kemOf lv s (← starOf s j)
    must (a < j ∧ s.sent a j = none ∧ j ∉ s.taken ∧ rest.length = (sent a j).length)
    let (ct, key) := G.W.kem.enc k.1 (← if 3 ≤ lv then up (cell (.enc a j)) else drawOf lv s m V (.m (number j) k.1))
    let key := if 4 ≤ lv then 0 else key
    let s := { s with sent := update s.sent a (update (s.sent a) j (some (ct, key, V))) }
    if 6 ≤ lv then do
      let x ← up (sample (unif (Fin G.width → Key))); pure (((ct, (List.ofFn x).take rest.length), ← up (sample (unif Dig))), s)
    else do
      let p ← pairOf lv s a j V (number a)
      let y ← if a = ld ∧ C' ∈ sent ld j then rest.set (slot C' ld j) <$> dealOf lv s m (.seed C') else pure rest
      let x := hide y (← up (base (.h (.pad p)))); pure (((ct, x), ← up (base (.h (.tag p x)))), s)
  | .take j i V ct => do
    let k ← kemOf lv s (← starOf s j); must (¬ Honest i); let s := { s with taken := j :: s.taken }
    (·, s) <$> match (parties G).find? fun a => Honest a ∧ (s.sent a j).map (·.1) = some ct with
      | some a => pairOf lv s a j V (number i)
      | none => up (base (.h (.pair (G.W.kem.dec k.2 ct) V (number i) (number j) ct)))
  | .kid a => do pure (← kidOf lv s a, { s with kidded := a :: s.kidded })
  | .ids a j => do
    must (Honest a ∧ Honest j ∧ a < j); (·, s) <$> bothF lv s a j (.id (256 * pairNumber a j) (← up (base (.h (.id (← got s.seen).2.2.1)))))
  | .vs a => do pure ((G.W.identity.gen (← keyOf lv s a).2).1, s)
  | .guessKid a d => do
    must (a ∉ s.kidded ∧ lv < 13); must ((← kidOf lv s a) = d); pure ((), { s with won := true })
  | .tries => do
    must (s.piece = none); let m ← starOf s ld; let sid := (← got s.seen).2.2.1
    let r ← if 10 ≤ lv then up (sample (pieceLaw G (List.finRange 64))) else do
      let key ← if 8 ≤ lv then up (cell (.pieceKey m sid)) else do up (base (.h (.pieceKey (← dealOf lv s m (.seed C')) sid C')))
      triesOf C' key sid (List.finRange 64) []
    pure (r.map (·.1), { s with piece := some r })
  | .image V ims => do
    must (s.image = none ∧ ims.length = (dealtBy ld).length); let E ← got (← got s.piece); let A := (← got s.seen).2.2.2
    let r : Dig × List Wide ← if 9 ≤ lv then (fun r => (r.1, List.ofFn r.2)) <$> up (sample (unif (Dig × (Fin (dealtBy ld).length → Wide)))) else do
      let (di, pad) ← up (base (.h (.image V ld (← siOf ld lv s V))))
      pure (di, List.zipWith Wide.xor (images C' ld ims (Common.image A E.2)) (List.ofFn pad))
    pure (r, { s with image := some (V, ims.set ((dealtBy ld).idxOf C') (Common.image A E.2), r) })
  | .guessSi x => do
    let V := (← got s.image).1; must (s.si = none ∧ lv < 13); must ((← siOf ld lv s V) = x); pure ((), { s with won := true })
  | .showSi l => do
    let (V, _, r) ← got s.image; must (s.si = none ∧ l ld = some r); let x ← siOf ld lv s V
    pure (x, { s with si := x, listed := l })
  | .opened x => do
    let V := (← got s.image).1; let l ← got s.listed; must (s.si = some (x ld))
    let o ← up (each G.n fun j => (fun r => (r.1, List.ofFn r.2)) <$> if dealtBy j = [] then pure 0 else read C' ld lv s (.image V j (x j)))
    must (∀ j, dealtBy j ≠ [] → (l j).map (·.1) = some (o j).1)
    let img ← got (unmask l fun j => (o j).2); must (∀ y ∈ s.img, y = img); pure (img, { s with img := img })
  | .load i E k => do
    let x ← got (← got s.piece); let img ← got s.img; let A := (← got s.seen).2.2.2; must (Honest i ∧ s.shares i = none)
    let E := if i ∈ C'.1 then E else update E C' x.2
    must ((∀ C ∈ held i, Common.image A (E C) = img C) ∧ ∀ S : SignerSet G, i ∈ S.1 → G.check i S.1 (shareOf E i S))
    pure (true, { s with shares := update s.shares i (some (E, k)) })
  | .close i gid k seed => do
    let m ← starOf s ld; must (Honest i ∧ (i, gid) ∉ s.macs ∧ ∀ c ∈ s.closed, c.1 ≠ i)
    let b : Box ← if 1 ≤ lv then do
        let mac ← up (sample (unif Dig)); let y ← up (sample (unif (B (32 * G.width)))); pure (y.bytes.take (32 * secretLength i), mac)
      else do
        let ks ← if G.pairs then (others i).mapM fun j => if Honest j then pairKeyOf lv s (min i j) (max i j) else pure (k j) else pure []
        let xs ← (held i).mapM fun C => if C = C' then dealOf lv s m (.seed C') else pure (seed C)
        let secret := flat ((← rootOf lv s i) :: ks ++ xs); let mac ← up (cell (.seed i (.mac gid (number i) secret)))
        must ((i, mac) ∉ s.pads); pure (xorBytes secret (← up (cell (.seed i (.box mac)))).bytes, mac)
    pure (b, { s with closed := (i, gid, b.2) :: s.closed })
  | .name gid vs => do
    let img ← got s.img; let (_, rho, _, A) ← got s.seen; must (s.group = none ∧ (∀ i, Honest i → (s.shares i).isSome) ∧
      ∀ a j, Honest a → Honest j → a < j → (s.sent a j).isSome)
    let v ← (parties G).mapM fun j => if Honest j ∧ ¬ G.pairs then (fun k => some (G.W.identity.gen k.2).1) <$> keyOf lv s j else pure (vs j)
    pure ((), { s with group := some ⟨gid, rho, A, img, fun j => v.getD j none⟩ })
  | .request i l free x => do
    let g ← got s.group; let (E, k) ← got (s.shares i); let ks := (← keyOf lv s i).2
    let r := room (s.log.map (g.gid, ·)) g.gid
    let o ← up ((T.step g ⟨i, ks, E⟩ { r with offer := free && r.offer } x (s.links (i, l))).via (serves lv s i k))
    pure ((o.1, o.2.2), { s with links := update s.links (i, l) o.2.1, log := o.2.2.map (i, ·) ++ s.log })
  | .quit => failure
  | .lock a j V => do
    must (Honest a ∧ Honest j ∧ a < j); let x ← got (s.sent a j)
    (·, s) <$> if 6 ≤ lv then up (cell (.lock a j V)) else do up (base (.h (.lock (← pairOf lv s a j x.2.2 (number a)) V)))
def refuse (x : Op T) : Low T (Option x.Value × Box' T) := if s.lost ∨ s.won then pure (none, s) else
  (fun r => (r.map (·.1), (r.map (·.2)).getD { s with lost := true })) <$> (act C' ld lv s x).run
def answer : (x : Op T) → Box' T → Low T (x.Reply × Box' T)
  | .pub z, s => (·, s) <$> ask C' ld lv s z
  | x@(.own ..), s | x@(.make ..), s | x@(.watch _), s | x@(.draw ..), s | x@(.deal ..), s | x@(.dealt ..), s | x@(.ek ..), s
  | x@(.dec ..), s | x@.coinDig, s | x@(.star _), s | x@(.toss ..), s | x@(.seen _), s | x@(.send ..), s | x@(.take ..), s
  | x@(.kid _), s | x@(.ids ..), s | x@(.vs _), s | x@(.guessKid ..), s | x@.tries, s | x@(.image ..), s | x@(.guessSi _), s
  | x@(.showSi _), s | x@(.opened _), s | x@(.load ..), s | x@(.close ..), s | x@(.name ..), s | x@(.request ..), s
  | x@.quit, s | x@(.lock ..), s =>
    by subst_vars; exact refuse C' ld lv s _
def boxed (T : Signer G) (c : Win) : Game Unit (Op.Reply (T := T)) (Option Dealt.Output) :=
  Game.on (laws Ora.law Cell.law) (V := Below T)
    (do let x ← sample (unif (Key × Dig × Mat))
        pure ((), (⟨x.1, x.2.1, x.2.2, none, [], fun _ => none, [], none, [], none, fun _ => none, none, none, fun _ _ => none, [], [], [],
          none, none, none, none, none, fun _ => none, [], [], [], none, fun _ => T.empty, [], false, false⟩ : Box' T)))
    (answer C' ld lv) fun o s => if s.won then pure true else if s.lost then pure false else
      match o, s.group with
      | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
      | _, _ => pure false
end Rime.BoundSessions.Keygen
