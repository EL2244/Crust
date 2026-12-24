import Shared.Gauss.Text
noncomputable section
namespace Shared.Gauss
open Classical Finset Function Common

structure Scheme where
  (VK SK Sig : Type) (gen : Key → VK × SK) (sign : SK → (ctx msg : Bytes) → Key → Option Sig)
  (verify : VK → (ctx msg : Bytes) → Sig → Bool)
structure Kem where
  (EK DK CT : Type) (gen : Dig → EK × DK) (valid : EK → Bool) (enc : EK → Key → CT × Key) (dec : DK → CT → Key)
abbrev Prf := Key → (purpose ctr : ℕ) → Dig → Block
inductive Use
  | id (ctr : ℕ) (lab : Dig) | nonce (lab : Dig) | mask (m : ℕ) (lab : Dig) | sd (lab : Dig) | rnd (lab : Dig)
  | coins (lab : Dig) | piece (lab : Dig) | seeds (lab : Dig) | dither (lab : Dig)
abbrev Use.Ans : Use → Type
  | id .. => Dig | mask .. => Fin 99 → Block | sd _ => Seed | rnd _ => Key | coins _ => Fin 160 → B 8
  | seeds _ => Fin 160 → Seed × Seed | nonce _ | piece _ | dither _ => Strings
def Block.cut (b : Block) (a m : ℕ) : B m := fun i => b (.ofNat _ (a + i))
def Prf.use (F : Prf) (K : Key) : (u : Use) → u.Ans
  | .id c lab => (F K 1 c lab).cut 0 64
  | .nonce lab => fun i => F K 2 i lab
  | .mask m lab => fun i => F K 3 (256 * m + i) lab
  | .sd lab => (F K 4 2 lab).cut 0 48
  | .rnd lab => (F K 4 3 lab).cut 0 32
  | .coins lab => fun i => (F K 5 i lab).cut 0 8
  | .piece lab => fun i => F K 7 i lab
  | .seeds lab => fun i => ((F K 8 i lab).cut 0 48, (F K 8 i lab).cut 48 48)
  | .dither lab => fun i => F K 9 i lab
def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 256 c.toNat
def B.bytes {n : ℕ} (x : B n) : Bytes := List.ofFn x
def xorBytes (x y : Bytes) : Bytes := List.zipWith (fun a b => .ofNat 256 (a.val ^^^ b.val)) x y

structure World (n : ℕ) where (C : Finset (Fin n)) (h : Fin n) (L : Scheme) (K : Kem) (F : Prf) (R Ni No Qt Qs : ℕ)
structure Setting where
  (n t vp1 vp2 : ℕ) (pairs : Bool) (weight : Fin n → Finset (Fin n) → Finset (Fin n) → ℕ)
  (check : Fin n → Finset (Fin n) → Pair → Bool) (redraw : Pair → Bool) (W : World n)
variable {G : Setting} {α : Type}
abbrev Seat (G : Setting) := Fin G.n
def num (i : Seat G) : ℕ := i + 1
abbrev Quorum (G : Setting) := {S : Finset (Seat G) // #S = G.t}
abbrev Part (G : Setting) := {C : Finset (Seat G) // #C = G.t - 1}
def Honest (i : Seat G) : Prop := i ∉ G.W.C
def parts (G : Setting) : List (Part G) := (List.range (2 ^ G.n)).filterMap fun m =>
  let C := univ.filter fun i : Seat G => m.testBit i; if h : #C = G.t - 1 then some ⟨C, h⟩ else none
def lead (C : Part G) : Option (Seat G) := (List.finRange G.n).find? (· ∉ C.1)
def led (i : Seat G) : List (Part G) := (parts G).filter (lead · = some i)
def held (i : Seat G) : List (Part G) := (parts G).filter (i ∉ ·.1)
def sent (i j : Seat G) : List (Part G) := (led i).filter (j ∉ ·.1)
def above (i : Seat G) : List (Seat G) := (List.finRange G.n).filter (i < ·)
def below (i : Seat G) : List (Seat G) := (List.finRange G.n).filter (· < i)
def others (i : Seat G) : List (Seat G) := (List.finRange G.n).filter (· ≠ i)
def pairNo (i j : Seat G) : ℕ := min (num i) (num j) + 2 ^ 12 * max (num i) (num j)
def shareOf (E : Part G → Pair) (i : Seat G) (S : Quorum G) : Pair := ∑ C, G.weight i S.1 C.1 • scaled (E C)

structure Params (G : Setting) where (label : Bytes) (vk : Seat G → G.W.L.VK)
structure One where (nonce : Key) (coin : Dig) (deals : List Dig)
structure Second (G : Setting) where (ek : G.W.K.EK) (coin : Key)
structure Third (G : Setting) where
  (tags : List Dig) (kid : Dig) (ids : List Dig) (vs : Option G.W.L.VK) (img : Option (Dig × List Wide))
inductive Entry (G : Setting) | one (e : One) | two (e : Second G) | three (e : Third G) | four (si : Option Seed)
abbrev Parcel (G : Setting) := G.W.K.CT × List Key
structure Public (G : Setting) where
  (rho : Key) (sid : Dig) (ids : Seat G → Dig × List Dig × Option G.W.L.VK) (img : Part G → Vec 6 Fq)
abbrev Box := Bytes × Dig
structure Rec (G : Setting) where (V : Dig) (pub : Public G) (seals : Seat G → Box × G.W.L.Sig)
inductive Name (G : Setting) | nonce | role | kem | sig | m (j : ℕ) (ek : G.W.K.EK)
abbrev Name.Ans : Name G → Type | role | kem => Dig | nonce | sig | m .. => Key
inductive Deal (G : Setting) | coin | root | seed (C : Part G) | si (V : Dig)
abbrev Deal.Ans : Deal G → Type | si _ => Seed | coin | root | seed _ => Key
def Name.law : (x : Name G) → PMF x.Ans | role | kem | nonce | sig | m .. => unif _
def Deal.law : (x : Deal G) → PMF x.Ans | si _ | coin | root | seed _ => unif _
def Setting.width (G : Setting) : ℕ := G.n + (parts G).length
inductive Pt (G : Setting)
  | host (seed : Key) | params (p : Params G) | other (x : Bytes) | run (seed : Key) (V : Dig) (r : Key)
  | draw (sigma V : Dig) (x : Name G) | entry (e : Entry G) | flight (V : Dig) (k j : ℕ) (e : Dig)
  | view (V : Dig) (k : ℕ) (es : List Dig) (common : Bytes) | pair (key : Key) (V : Dig) (i j : ℕ) (ct : G.W.K.CT)
  | pad (p : Dig) | tag (p : Dig) (x : List Key) | give (p : Dig) | group (pid V pub : Dig) | pub (P : Public G)
  | mac (seed : Key) (gid : Dig) (i : ℕ) (secret : Bytes) | box (seed : Key) (mac : Dig) | sealed (gid : Dig) (j : ℕ) (b : Box)
  | id (sid : Dig) | piece (sid : Dig) (C : Part G) (r : Fin 64) | pieceKey (seed : Key) (sid : Dig) (C : Part G)
  | deal (rs : Dig) (x : Deal G) | rootKey (root : Key) | coin (pid : Dig) (i : Seat G) (c : Key)
  | dealt (pid : Dig) (i j : Seat G) (payload : List Key) | rho (V : Dig) (coins : Seat G → Key) | pairKey (p : Dig)
  | image (V : Dig) (i : Seat G) (si : Seed)
abbrev Pt.Ans : Pt G → Type
  | host _ | pieceKey .. | pairKey _ => Key
  | draw _ _ x => x.Ans
  | deal _ x => x.Ans
  | pad _ => Fin G.width → Key
  | box .. => B (32 * G.width)
  | rootKey _ => Key × Key
  | rho .. => Key × Dig
  | image _ i _ => Dig × (Fin (led i).length → Wide)
  | params _ | other _ | run .. | entry _ | flight .. | view .. | pair .. | tag .. | give _ | group .. | pub _ | mac ..
  | sealed .. | id _ | piece .. | coin .. | dealt .. => Dig
def Pt.law : (x : Pt G) → PMF x.Ans
  | draw _ _ x => x.law
  | deal _ x => x.law
  | host _ | pieceKey .. | pairKey _ | pad _ | box .. | rootKey _ | rho .. | image .. | params _ | other _ | run ..
  | entry _ | flight .. | view .. | pair .. | tag .. | give _ | group .. | pub _ | mac .. | sealed .. | id _ | piece ..
  | coin .. | dealt .. => unif _

structure Group (G : Setting) where (gid : Dig) (rho : Key) (A : Mat) (img : Part G → Vec 6 Fq) (vs : Seat G → Option G.W.L.VK)
structure Share (G : Setting) where (i : Seat G) (ks : Key) (E : Part G → Pair)
inductive Note (G : Setting) | offer | commit | bind (S : Quorum G) (ct : Dig) (msg : Bytes) | give (ct : Dig) (pts : List (ℕ × Bytes))
structure Room where (offer commit : Bool) (bind : Dig → Bool)
inductive Ask (G : Setting) (P : Type) | h (x : P) | f (y : Bytes) | own (u : Use) | pair (j : Seat G) (u : Use)
abbrev Ask.Reply {P : Type} (A : P → Type) : Ask G P → Type | h x => A x | f _ => Out | own u => u.Ans | pair _ u => u.Ans
structure Signer (G : Setting) where
  (P : Type) (A : P → Type) (law : (x : P) → PMF (A x)) (Req : Type) (Rep : Req → Type) (Link : Type) (empty : Link)
  (step : Group G → Share G → Room → (x : Req) → Link → Prog (Ask G P) (Ask.Reply A) (Option (Rep x) × Link × List (Note G)))
  (Given : List (Seat G × Note G) → (msg point : Bytes) → Prop)
variable {T : Signer G}

inductive Ora (T : Signer G) | h (x : Pt G) | a (rho : Key) | s (x : T.P) | f (y : Bytes)
abbrev Ora.Ans : Ora T → Type | h x => x.Ans | a _ => Mat | s x => T.A x | f _ => Out
def Ora.law : (z : Ora T) → PMF z.Ans | h x => x.law | a _ => unif _ | s x => T.law x | f _ => unif _
abbrev X (T : Signer G) := Prog (Ora T) Ora.Ans
abbrev Y (T : Signer G) := OptionT (X T)
def H (x : Pt G) : Y T x.Ans := OptionT.lift (call (Ora.h x))
def expand (rho : Key) : Y T Mat := OptionT.lift (call (Ora.a rho))
def test (p : Prop) : Y T Unit := if p then pure () else failure
def need (o : Option α) : Y T α := OptionT.mk (pure o)
def all {ι : Type} (l : List ι) (f : ι → Y T Unit) : Y T Unit := l.forM f
def seats (G : Setting) : List (Seat G) := List.finRange G.n

def tries (key : Key) (sid : Dig) (C : Part G) : List (Fin 64) → Y T (Fin 64 × Pair)
  | [] => failure
  | r :: l => do
    let E ← need (samp (G.vp1, 256) (G.vp2, 256) (G.W.F.use key (.piece (← H (.piece sid C r)))))
    if G.t < G.n ∨ G.redraw (scaled E) then pure (r, E) else tries key sid C l
def piece (seed : Key) (sid : Dig) (C : Part G) : Y T (Fin 64 × Pair) := do
  tries (← H (.pieceKey seed sid C)) sid C (List.finRange 64)
def keyId (K : Key) (sid : Dig) (i j : Seat G) : Y T Dig := do pure (G.W.F.use K (.id (256 * pairNo i j) (← H (.id sid))))
structure Held (G : Setting) extends Share G where (K : Key) (k : Seat G → Key)
def load (P : Public G) (i : Seat G) (secret : List Key) : Y T (Held G) := do
  let (K, ks) ← H (.rootKey (secret.getD 0 0)); let A ← expand P.rho
  let k (j : Seat G) := if G.pairs ∧ j ≠ i then secret.getD (1 + (others i).idxOf j) 0 else 0
  let seed (C : Part G) := secret.getD (1 + (if G.pairs then G.n - 1 else 0) + (held i).idxOf C) 0
  test ((← keyId K P.sid i i) = (P.ids i).1 ∧ (¬ G.pairs → (P.ids i).2.2 = some (G.W.L.gen ks).1))
  if G.pairs then all (others i) fun j => do
    test ((P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? = some (← keyId (k j) P.sid i j))
  let E ← (held i).mapM fun C => piece (seed C) P.sid C
  let E (C : Part G) : Pair := (E[(held i).idxOf C]?.map (·.2)).getD 0
  test (∀ C ∈ held i, Common.image A (E C) = P.img C)
  test (∀ S : Quorum G, i ∈ S.1 → G.check i S.1 (shareOf E i S))
  pure ⟨⟨i, ks, E⟩, K, k⟩
def context (s : String) : Bytes := ascii ("keysetup/1/" ++ s)
def Listed (i : Seat G) (ids : List Dig) (vs : Option G.W.L.VK) : Prop :=
  ids.length = (if G.pairs then (above i).length else 0) ∧ (vs.isSome ↔ ¬ G.pairs)
def secretLength (i : Seat G) : ℕ := 1 + (if G.pairs then G.n - 1 else 0) + (held i).length
def check (p : Params G) (r : Rec G) : Y T (Group G) := do
  test (∀ j, Listed j (r.pub.ids j).2.1 (r.pub.ids j).2.2 ∧ (r.seals j).1.1.length = 32 * secretLength j)
  let gid ← H (.group (← H (.params p)) r.V (← H (.pub r.pub)))
  all (seats G) fun j => do
    test (G.W.L.verify (p.vk j) (context "seal") (← H (.sealed gid (num j) (r.seals j).1)).bytes (r.seals j).2)
  pure ⟨gid, r.pub.rho, ← expand r.pub.rho, r.pub.img, fun j => (r.pub.ids j).2.2⟩
def flat (l : List Key) : Bytes := l.flatMap B.bytes
def keys (b : Bytes) : List Key := (List.range (b.length / 32)).map fun k i => b.getD (32 * k + i) 0
def unbox (seed : Key) (gid : Dig) (i : ℕ) (b : Box) : Y T Bytes := do
  let secret := xorBytes b.1 (← H (.box seed b.2)).bytes
  test ((← H (.mac seed gid i secret)) = b.2); pure secret
def recover (p : Params G) (seed : Key) (i : Seat G) (r : Rec G) : Y T (Group G × Held G) := do
  let g ← check p r; pure (g, ← load r.pub i (keys (← unbox seed g.gid (num i) (r.seals i).1)))
def unboxed (p : Params G) (seed : Key) (i : Seat G) (r : Rec G) : Y T Bytes := do
  unbox seed (← check p r).gid (num i) (r.seals i).1

def hostSign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Y T G.W.L.Sig := do
  let k := G.W.L.gen (← H (.host seed)); let s ← need (G.W.L.sign k.2 (context c) m.bytes rnd)
  test (G.W.L.verify k.1 (context c) m.bytes s); pure s
def payload (rs : Dig) (i j : Seat G) : Y T (List Key) := (sent i j).mapM fun C => H (.deal rs (.seed C))
def view (V : Dig) (k : ℕ) (es : Seat G → Entry G) : Y T Dig := do
  H (.view V k (← (seats G).mapM fun j => H (.entry (es j))) [])
def hide (x : List Key) (pad : Fin G.width → Key) : List Key := List.zipWith xor x (List.ofFn pad)
inductive Inst (G : Setting)
  | one (sigma rs : Dig) (mine : One)
  | two (sigma rs V₁ : Dig) (e₁ : Seat G → One) (mine : Second G × G.W.L.Sig)
  | three (sigma rs V₁ V₂ : Dig) (e₁ : Seat G → One) (rho : Key) (sid : Dig) (p : Seat G → Dig) (mine : Third G)
  | four (sigma rs V₂ V₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Seat G → Third G) (p : Seat G → Dig)
      (got : Seat G → List Key) (mine : Option Seed)
inductive Reply (G : Setting)
  | one (e : Seat G → One) | two (e : Seat G → Second G × G.W.L.Sig)
  | three (e : Seat G → Third G) (parcel : Seat G → Parcel G) | four (e : Seat G → Option Seed)
inductive Message (G : Setting)
  | one (e : One) | two (e : Second G × G.W.L.Sig) | three (e : Third G) (parcels : List (Parcel G)) (tries : List (Fin 64))
  | four (si : Option Seed) | sealed (V : Dig) (pub : Public G) (s : Box × G.W.L.Sig)
  | ended (keys : List Key) (si : Seed) (p : List Dig)
variable (p : Params G) (seed : Key) (i : Seat G)
def One.deal (e : One) (j k : Seat G) : Option Dig := e.deals[(above j).idxOf k]?
def Inst.step : Inst G → Reply G → Y T (Message G × Option (Inst G))
  | .one sigma rs mine, .one e => do
    let pid ← H (.params p)
    test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)
    all (seats G) fun j => all ((above j).filter (sent j · = [])) fun k => do
      test ((e j).deal j k = some (← H (.dealt pid j k [])))
    let V₁ ← view pid 1 fun j => .one (e j)
    let m : Second G := ⟨(G.W.K.gen (← H (.draw sigma V₁ .kem))).1, ← H (.deal rs .coin)⟩
    let s ← hostSign seed "flight" (← H (.flight V₁ 2 (num i) (← H (.entry (.two m))))) (← H (.draw sigma V₁ .sig))
    pure (.two (m, s), some (.two sigma rs V₁ e (m, s)))
  | .two sigma rs V₁ e₁ mine, .two e => do
    let pid ← H (.params p); test (e i = mine)
    all (others i) fun j => do test (G.W.L.verify (p.vk j) (context "flight")
      (← H (.flight V₁ 2 (num j) (← H (.entry (.two (e j).1))))).bytes (e j).2)
    test (∀ j, G.W.K.valid (e j).1.ek)
    all (seats G) fun j => do test ((← H (.coin pid j (e j).1.coin)) = (e₁ j).coin)
    let V₂ ← view V₁ 2 fun j => .two (e j).1
    let (rho, sid) ← H (.rho V₁ fun j => (e j).1.coin); let A ← expand rho
    let out ← (above i).mapM fun j => do
      let (ct, key) := G.W.K.enc (e j).1.ek (← H (.draw sigma V₂ (.m (num j) (e j).1.ek)))
      let s ← H (.pair key V₂ (num i) (num j) ct); let y ← payload rs i j; let x := hide y (← H (.pad s))
      test (y = [] ∨ x ≠ y); pure ((ct, x), ← H (.tag s x), ← H (.give s))
    let (K, ks) ← H (.rootKey (← H (.deal rs .root)))
    let ids ← if G.pairs then ((above i).zip out).mapM fun (j, o) => do keyId (← H (.pairKey o.2.2)) sid i j else pure []
    let E ← (led i).mapM fun C => do piece (← H (.deal rs (.seed C))) sid C
    let img ← if led i = [] then pure none else do
      let si ← H (.deal rs (.si V₂)); let (di, pad) ← H (.image V₂ i si)
      test (si ≠ 0 ∧ ∀ k, pad k ≠ 0); pure (some (di, List.zipWith Wide.xor (E.map fun x => Wide.of (Common.image A x.2)) (List.ofFn pad)))
    let m : Third G := ⟨out.map (·.2.1), ← keyId K sid i i, ids, if G.pairs then none else some (G.W.L.gen ks).1, img⟩
    pure (.three m (out.map (·.1)) (E.map (·.1)),
      some (.three sigma rs V₁ V₂ e₁ rho sid (fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0) m))
  | .three sigma rs V₁ V₂ e₁ rho sid mine₀ mine, .three e parcel => do
    let pid ← H (.params p)
    test ((∀ j, (e j).tags.length = (above j).length) ∧ (∀ j ∈ below i, (parcel j).2.length = (sent j i).length) ∧ e i = mine)
    let dk := (G.W.K.gen (← H (.draw sigma V₁ .kem))).2
    let got ← (below i).mapM fun j => do
      let s ← H (.pair (G.W.K.dec dk (parcel j).1) V₂ (num j) (num i) (parcel j).1)
      test ((e j).tags[(above j).idxOf i]? = some (← H (.tag s (parcel j).2)))
      pure (hide (parcel j).2 (← H (.pad s)), ← H (.give s))
    test (∀ j, Listed j (e j).ids (e j).vs ∧ (e j).img.map (·.2.length) = if led j = [] then none else some (led j).length)
    all ((below i).zip got) fun (j, x) => do test ((e₁ j).deal j i = some (← H (.dealt pid j i x.1)))
    let V₃ ← view V₂ 3 fun j => .three (e j)
    let si ← if led i = [] then pure none else some <$> H (.deal rs (.si V₂))
    pure (.four si, some (.four sigma rs V₂ V₃ rho sid e (fun j => (got[j.val]?.map (·.2)).getD (mine₀ j))
      (fun j => (got[j.val]?.map (·.1)).getD []) si))
  | .four sigma rs V₂ V₃ rho sid e₃ s got mine, .four e => do
    test (e i = mine ∧ ∀ j, (e j).isSome ↔ led j ≠ [])
    let pads ← (seats G).mapM fun j => (e j).elim (pure []) fun si => do
      let (di, pad) ← H (.image V₂ j si); test ((e₃ j).img.map (·.1) = some di); pure (List.ofFn pad)
    let im (C : Part G) : Option (Vec 6 Fq) := do
      let j ← lead C; let k := (led j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).img).2[k]?) (← (← pads[j.val]?)[k]?))
    test (∀ C, (im C).isSome)
    let P : Public G := ⟨rho, sid, fun j => ((e₃ j).kid, (e₃ j).ids, (e₃ j).vs), fun C => (im C).getD 0⟩
    let V₄ ← view V₃ 4 fun j => .four (e j)
    let gid ← H (.group (← H (.params p)) V₄ (← H (.pub P)))
    let k ← if G.pairs then (others i).mapM fun j => H (.pairKey (s j)) else pure []
    let held ← (held i).mapM fun C => match lead C with
      | some j => if j = i then H (.deal rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
      | none => failure
    let secret := flat ((← H (.deal rs .root)) :: k ++ held)
    let mac ← H (.mac seed gid (num i) secret); let b : Box := (xorBytes secret (← H (.box seed mac)).bytes, mac)
    discard (load P i (keys (← unbox seed gid (num i) b))); test (b.1 ≠ secret)
    pure (.sealed V₄ P (b, ← hostSign seed "seal" (← H (.sealed gid (num i) b)) (← H (.draw sigma V₄ .sig))), none)
  | _, _ => failure
def Inst.spill : Inst G → Reply G → Y T (Message G)
  | .two sigma rs V₁ .., .two e => do
    let V₂ ← view V₁ 2 fun j => .two (e j).1
    let m ← (above i).mapM fun j => H (.draw sigma V₂ (.m (num j) (e j).1.ek))
    let x ← (led i).mapM fun C => H (.deal rs (.seed C))
    pure (.ended ((← H (.deal rs .root)) :: m ++ x) (← H (.deal rs (.si V₂))) [])
  | .three sigma _ V₁ .., .three _ parcel => do
    let dk := (G.W.K.gen (← H (.draw sigma V₁ .kem))).2
    pure (.ended ((below i).map fun j => G.W.K.dec dk (parcel j).1) 0 [])
  | .four _ rs _ _ _ _ _ s got _, .four _ => do
    let x ← (led i).mapM fun C => H (.deal rs (.seed C))
    pure (.ended ((← H (.deal rs .root)) :: x ++ (below i).flatMap got) 0 ((seats G).map s))
  | _, _ => pure (.ended [] 0 [])

abbrev Root (G : Setting) := Params G ⊕ Bytes
def Root.value : Root G → Y T Dig | .inl p => H (.params p) | .inr x => H (.other x)
abbrev Step := ℕ × List Dig × Bytes
inductive Trail (G : Setting) | root (z : Root G) | near (z : Root G) (s : Step) | far (V : Dig) (s s' : Step)
def Trail.value : Trail G → Y T Dig
  | root z => z.value
  | near z s => do H (.view (← z.value) s.1 s.2.1 s.2.2)
  | far V s s' => do H (.view (← H (.view V s.1 s.2.1 s.2.2)) s'.1 s'.2.1 s'.2.2)
inductive Away (G : Setting)
  | run (z : Root G) (r : Key) | flight (V : Trail G) (k j : ℕ) (e : Dig) (rnd : Key)
  | close (z : Root G) (V pub : Dig) (j : ℕ) (secret tail : Bytes) (rnd : Key)
  | reopen (z : Root G) (V pub : Dig) (j : ℕ) (b : Box) (s : G.W.L.Sig) | ack (gid : Dig) (rnd : Key)
abbrev Away.Reply : Away G → Type
  | run .. => Dig | flight .. | ack .. => G.W.L.Sig | close .. => Dig × B (32 * G.width) × G.W.L.Sig
  | reopen .. => B (32 * G.width)
def Away.root : Away G → Option (Root G)
  | run z _ | close z .. | reopen z .. | flight (.root z) .. | flight (.near z _) .. => some z
  | flight (.far ..) .. | ack .. => none
def Away.answer (seed : Key) : (x : Away G) → Y T x.Reply
  | run z r => do H (.run seed (← z.value) r)
  | flight V k j e rnd => do hostSign seed "flight" (← H (.flight (← V.value) k j e)) rnd
  | close z V pub j secret tail rnd => do
    let gid ← H (.group (← z.value) V pub); let mac ← H (.mac seed gid j secret); let pad ← H (.box seed mac)
    pure (mac, pad, ← hostSign seed "seal" (← H (.sealed gid j (xorBytes secret pad.bytes ++ tail, mac))) rnd)
  | reopen z V pub j b s => do
    let gid ← H (.group (← z.value) V pub)
    test (G.W.L.verify (G.W.L.gen (← H (.host seed))).1 (context "seal") (← H (.sealed gid j b)).bytes s)
    H (.box seed b.2)
  | ack gid rnd => hostSign seed "ack" gid rnd

inductive Call (T : Signer G)
  | ora (z : Ora T) | name (p : Params G) | start (i : Seat G) | step (m : ℕ) (r : Reply G) | recover (i : Seat G) (r : Rec G)
  | request (s link : ℕ) (x : T.Req) | away (i : Seat G) (x : Away G)
abbrev Call.Reply : Call T → Type
  | ora z => z.Ans | name _ => Unit | start _ | step .. => Option (Message G) | recover .. => Bool × Bytes
  | request _ _ x => Option (T.Rep x) | away _ x => Option x.Reply
def Call.isOra : Call T → Bool | ora _ => true | _ => false
def under (log : List (Dig × Seat G × Note G)) (gid : Dig) : List (Seat G × Note G) := (log.filter (·.1 = gid)).map (·.2)
def contents (l : List (Seat G × Note G)) : Finset Dig := (l.filterMap fun | (_, .bind _ ct _) => some ct | _ => none).toFinset
def room (log : List (Dig × Seat G × Note G)) (gid : Dig) : Room where
  offer := log.countP (·.2.2 matches .offer) < G.W.No
  commit := (under log gid).countP (·.2 matches .commit) < G.W.Qt
  bind ct := ct ∈ contents (under log gid) ∨ #(contents (under log gid)) < G.W.Qs
def Held.answer (a : Held G) : (x : Ask G T.P) → X T (x.Reply T.A)
  | .h x => call (Ora.s x) | .f y => call (Ora.f y) | .own u => pure (G.W.F.use a.K u) | .pair j u => pure (G.W.F.use (a.k j) u)
structure Forgery (G : Setting) where (data : Rec G) (ctx M first second : Bytes)
end Shared.Gauss
