import Ogive.Statement.Three.Model
import Ogive.Statement.Three.Books
/-! # Three signers: the vault and the front

The vault answers the clerk from the core and from random oracles of its own. Streams of hidden groups read cells that no public call reaches. A Commit sends uniform strings.
When a content is complete, the vault asks the core for the values of the hidden nonces and writes the pads that fit. When a list opens, it places the live attempts in order
and writes all shifts. Following Lemma 3, a Score sends uniform rows and pads, but at a closing, where the pads give the word. A Release sends a uniform half and uniform keys, but at a
release, where the vault forms the seals from the keys and writes the masks that fit. -/
noncomputable section
namespace Ogive.Three
open Classical Finset Function Common
open Rime (Challenge)
variable {Γ : Setting} {α : Type}

namespace Front
/-- The oracles but for the hash of FIPS 204, the streams of hidden groups, the second toss of a pool, and whether the draws of a hidden group fail. -/
inductive Cell (Γ : Setting)
  | side (z : Side .three Γ) | str (pid : Hash) (G : Finset Γ.Party) (x : Use Γ) | toss (pid : Hash)
  | fail (A : Mat) (pid : Hash) (G : Finset Γ.Party) (toss : Hash) (j : ℕ)
abbrev Cell.Ans : Cell Γ → Type | side z => z.Ans | str _ _ x => x.Ans | toss _ => Hash | fail .. => Bool
def Cell.law : (z : Cell Γ) → PMF z.Ans | side z => z.law | str _ _ x => x.law | toss _ => unif _ | fail A .. => Ogive.Front.failLaw .three Γ A
abbrev Code (Γ : Setting) := Prog (Core.Call (model Γ) ⊕ Cell Γ) (Two Core.Call.Reply Cell.Ans)
def core (c : Core.Call (model Γ)) : Code Γ c.Reply := call (R := Two Core.Call.Reply Cell.Ans) (.inl c)
def cell (z : Cell Γ) : Code Γ z.Ans := call (R := Two Core.Call.Reply Cell.Ans) (.inr z)
variable (w : Written Γ)
/-- A public call. A written value comes first. -/
def pub : (z : Ora .three Γ) → Code Γ z.Ans
  | .inl y => core (.hash y) | .inr (.inl x) => (w x).elim (cell (.side (.inl x))) pure | .inr (.inr x) => cell (.side (.inr x))
/-- A call of honest code. The stream of a hidden group needs no key. -/
def look : (z : Ora .three Γ) → Code Γ z.Ans
  | .inr (.inl (.stream key pid G x)) => if Γ.u ∈ G then pub w (.inr (.inl (.stream key pid G x))) else cell (.str pid G x)
  | .inr (.inr (.pool G pid)) => if Γ.u ∈ G then cell (.side (.inr (.pool G pid))) else pure 0
  | z => pub w z
def run (p : Three.Code Γ α) : Code Γ α := p.via (look w)
variable (A : Mat) (β : Books Γ) (i : Γ.Party)
/-- A reply with the books and the written values. -/
abbrev With (Γ : Setting) (α : Type) := α × Books Γ × Written Γ

/-! ## Pools and blocks -/
/-- The second toss. Each attempt is tossed in the core, and the coins of the known groups are written into their streams. -/
def toss (pid : Hash) (S : Seats Γ) (J : ℕ) (named : Named Γ) : Code Γ (With Γ Hash) := do
  let toss ← cell (.toss pid)
  let x ← each J fun _ => if h : Seated .three S then core (.toss ⟨S, h⟩) else pure none
  let key ← each 3 fun g => if Hidden S g then pure 0 else run w (F (.pool (S.group g) pid))
  pure (toss, { β with pools := update β.pools pid (some ⟨S, 0, toss, J, 0, 0, 0, named⟩), base := update β.base pid β.tosses, tosses := β.tosses + J },
    put w ((List.finRange J).flatMap fun j => (x j).elim [] fun x => ((List.finRange 3).filter (¬ Hidden S ·)).flatMap fun g =>
      [⟨.stream (key g) pid (S.group g) (.nonce toss j), (x g).1⟩, ⟨.stream (key g) pid (S.group g) (.noise toss j), (x g).2⟩]))
variable (P : Pool Γ) (pid : Hash) (a K : ℕ)
def commit : Code Γ (With Γ (Option (Option (Hash × (Fin 64 → Γ.ρ.Half))))) := do
  let x ← sample (commitLaw Γ)
  (padsOf K x.2).elim (pure (none, β, w)) fun strings => do
    let bad ← each 64 fun t => each 3 fun g => if t.val < K ∧ g ≠ P.p + 1 then (if Hidden P.S g then cell (.fail A pid (P.S.group g) P.toss (a + t))
      else Option.isNone <$> run w (drawn A pid P.S P.toss (a + t) g).run) else pure false
    pure (if ∃ t g, bad t g then (some none, β, w) else (some (some (x.1, strings)), { β with sent := update β.sent (i, pid, a) (some (K, x)) }, w))
variable (cm : Fin 3 → Hash) (sum : Fin 64 → Γ.ρ.Wrap)
/-- The values at the points of the honest Commits, from their seeds sd and the values v of the nonces. -/
def fitted (sd : Fin 3 → Salt) (v : Fin 64 → Fin 3 → Γ.ρ.Value) : List ((x : Point .three Γ) × x.Ans) := (honest P.S).map fun l =>
  ⟨.commit pid a K (P.S l) (sd l), cm l, fun t => if t.val < K then some (β.strings P.S pid a K cm l t - Γ.ρ.part .three (v t) l)
    else (β.sent (P.S l, pid, a)).elim none (·.2.2 t)⟩
def complete : Code Γ (Written Γ) := do
  let v ← each 64 fun t => if t.val < K then do
      let v ← core (.complete (β.base pid + (a + t)) (sum t - Form.three.add fun l => β.strings P.S pid a K cm l t))
      each 3 fun g => if Hidden P.S g then pure (v.getD 0 g) else (·.getD 0) <$> run w (drawn A pid P.S P.toss (a + t) g).run
    else pure 0
  let sd ← each 3 fun l => if P.S l = Γ.u then pure 0 else run w (sdOf (P.S l) pid a K)
  pure (put w (fitted β P pid a K cm sd v))
/-- sd under the gates of both partners, and the own gates. -/
def gated (ct : Hash) : Three.Code Γ (Salt × (Fin 3 → Salt)) := do
  let theirs ← each 3 fun l => if l = P.p then pure 0 else F (.gate (P.S l) i ct)
  pure ((← sdOf i pid a K) + ∑ l, theirs l, ← each 3 fun l => if l = P.p then pure 0 else F (.gate i (P.S l) ct))
def «open» : Code Γ (With Γ (Option (Hash × Salt × (Fin 3 → Salt)))) := if (β.sent (i, pid, a)).map (·.2.1) = some (cm P.p) then do
    let ct ← run w (H (.content pid P.S a K cm sum))
    let β := { β with opens := update β.opens (i, pid, a) (some ⟨K, cm, sum, ct⟩) }
    pure (some (ct, ← run w (gated i P pid a K ct)), β, ← if β.Complete P.S pid a K cm sum then complete w A β P pid a K cm sum else pure w)
  else pure (none, β, w)
def take (o : Opened Γ) (sd : Fin 3 → Salt) : Code Γ (With Γ (Option (Fin 64 → Vec 6 Fq))) := do
  let x ← each 3 fun l => run w (H (.commit pid a K (P.S l) (sd l)))
  pure (sums K o.cm o.sum x, { β with asked := (List.finRange 3).map (fun l => ⟨pid, a, K, P.S l, sd l, x l⟩) ++ β.asked }, w)

/-! ## Lists -/
/-- The opening of a list: shift and verdict for each place. Places up to the first pass go to the core. -/
def place (mu : Bytes) : List Attempt → Bool → Code Γ (List (Option (Vec 5 ℤ) × Bool))
  | [], _ => pure []
  | x :: l, live => do
    let y ← if live then (·.elim (none, false) fun y => (y.1, y.2.2)) <$> core (.place (β.base x.pid + x.j) mu) else (·, false) <$> sample Γ.D.shift
    (y :: ·) <$> place mu l (live && !y.2)
def list (pk : PK) (r : Ask .three Γ) (places : List Attempt) : Code Γ (With Γ (Fin 3 → Key)) := do
  let (mu, d₁) ← run w (naming pk r places)
  let β := { β with lists := update β.lists (i, d₁) (some ⟨r.pid, mu, places, r⟩) }
  let mine ← run w (own P.p fun g => halfOf r.pid P.S d₁ g P.p)
  if β.Opens P.S d₁ then do
    let coin ← run w (each 3 (halves r.pid P.S d₁)); let y ← place β mu places true
    pure (mine, { β with live := update β.live d₁ (some (y.map (·.2))) }, put w (y.mapIdx fun k y => ⟨.shift coin d₁ k, y.1⟩))
  else pure (mine, β, w)
variable (r : Γ.Party → Pair) (t : Vec 6 Fq) (d₁ : Hash) (l : Listed (Ask .three Γ))
/-- The values o: the mask of the kit for a hidden group that the party leads, and mask and count for the known groups. -/
def counts (kit : ℕ) (places : List (ℕ × Attempt × Pick)) : Three.Code Γ (Fin 3 → Counts Γ) := each 3 fun g =>
  if Hidden P.S g then (if g = P.p then staged places fun m _ => F (.mask pid (kit + m) g) else pure 0)
  else staged places fun m x => do pure (P.more.named.mask (kit + m) g + (← count A (update r Γ.u 0) P.S x.2.1 x.2.2.c g))
/-- A closing: the digest, and the tables T with the pads that give the word. The stage st holds the true values o. -/
def close (n : ℕ) (d₂ : Hash) (st : Stage Γ) (first : Option ℕ) (T : Tables Γ) : Three.Code Γ (Hash × Tables Γ) := do
  let s := st.places.length
  let d ← H (.stage (← (β.closed d₁).getLast?.elim (pure d₂) fun c => H (claimAt P c 0 c.st.places.length)) n st.kit (st.places.map (·.2.2.ctilde)))
  let all ← each 3 fun q => if P.S q = Γ.u then do pure (tables s q st.o (← pieces pid { P with p := q } st) (← own q fun g => stream pid P.S g (.stage d)))
    else pure ((β.stages (P.S q, d₁))[(β.closed d₁).length]?.elim T (·.T))
  pure (d, mend s first (∑ q, share q st.o (all q)) T)
def score (rq : Request Γ) : Code Γ (With Γ (List ℕ × Counts Γ × Counts Γ × Tables Γ)) := do
  let (n, kit) := rq.sizes; let before := β.stages (i, d₁)
  let (coin, d₂, done, pb) ← run w (begin d₁ before.getLast? rq)
  let pb ← run w (H (.asked pb rq)); let places ← run w (picks A t d₁ l coin done n)
  let o ← run w (counts A P l.pid r kit places)
  let T := cut places.length (← sample (unif (Tables Γ)))
  let noted (T : Tables Γ) : Books Γ := { β with stages := update β.stages (i, d₁) (before ++ [⟨rq, pb, d₂, coin, done + n, ⟨places, kit, o⟩, T⟩]) }
  let (T, β) ← if (noted T).Closes P.S d₁ before.length rq then do
      let st : Stage Γ := ⟨places, kit, (noted T).shown P.S d₁ before.length o⟩; let first := firstOf ((β.live d₁).getD []) places
      let (d, T) ← run w (close (noted T) P l.pid d₁ n d₂ st first T)
      pure (T, { noted T with closed := update β.closed d₁ (β.closed d₁ ++ [⟨d, st, first⟩]) })
    else pure (T, noted T)
  pure ((places.map (·.1), o P.p + (← run w (veils l.pid P d₂ places kit P.p)), ← run w (veils l.pid P d₂ places kit (P.p + 2)), T), β, w)
/-- The keys of the last honest party, where that for u follows from the other party's, and then the seals of all places. -/
def lastKeys (lb : Hash) (keys : Fin 3 → Key) : Three.Code Γ (Fin 3 → Key) := each 3 fun q =>
  if P.S q = Γ.u then (· + β.keysFor P.S d₁ q) <$> sealOf P.S q lb else pure (keys q)
def seals (lb : Hash) : Three.Code Γ (Fin 3 → Key) := each 3 fun q => (β.keysFor P.S d₁ q + ·) <$>
  if P.S q ≠ Γ.u ∧ Γ.u ∈ univ.image P.S then do pure ((← stream pid P.S (q + 1) (.cover lb)) + (← F (.seal (P.S q) Γ.u lb))) else pure 0
/-- The true halves at a release, from the value z that the core releases, the sum of the hidden nonces plus c times the hidden piece. The first hidden group carries z plus c times the known part of the hidden shares, and a hidden common mask is uniform. -/
def trueHalves {Q : Type} {R : Q → Type} (run : {α : Type} → Three.Code Γ α → Prog Q R α) (x : Attempt) (c : Challenge) (lb : Hash) (z : Vec 5 ℤ) :
    Prog Q R (Fin 3 → Resp) := do
  let z ← each 3 fun g => if Hidden P.S g then pure (if g = last P.S then response z c (spare r P.S) else 0)
    else run ((fun y => response (y.getD 0).1 c (triple (update r Γ.u 0) P.S g)) <$> nonce A x.pid P.S x.toss x.j g)
  let R ← if Γ.u ∈ univ.image P.S then run (do H (.blind (← F (.common (univ.image P.S) pid)) lb)) else sample (unif Resp)
  pure fun p => coded p z R
/-- The books and the written masks after a release, for the seals and the true halves m. -/
def unsealed (sealed : Fin 3 → Key) : Books Γ := { β with sealed := fun y => if h : (y.2 = d₁ ∧ y.1 ≠ Γ.u) ∧ ∃ q, P.S q = y.1 then some (sealed h.2.choose) else β.sealed y }
def unmasked (sealed : Fin 3 → Key) (m : Fin 3 → Resp) : List ((x : Point .three Γ) × x.Ans) :=
  ((honest P.S).filter (· ≠ P.p)).flatMap fun q => (β.gave (P.S q, d₁)).elim [] fun y => [⟨.mask y.pb (P.S q) (sealed q), y.z - m q⟩]
def release (n : ℕ) (told : Counts Γ) : Code Γ (With Γ (Resp × (Fin 3 → Key))) := do
  let pb ← run w (H (.asked ((β.stages (i, d₁)).getLast?.elim 0 (·.pb)) (.release n told)))
  let y ← sample (unif (Resp × (Fin 3 → Key))); let keys := update y.2 P.p 0
  let noted (z : Resp) (keys : Fin 3 → Key) : Books Γ := { β with gave := update β.gave (i, d₁) (some ⟨n, told, pb, z, keys⟩) }
  (((β.closed d₁).getLast?.bind fun c => c.st.places[n - 1]?.map (c, ·.2)).filter fun c => (noted y.1 keys).Releases P.S d₁ n c.1).elim
    (pure ((y.1, keys), noted y.1 keys, w)) fun (c, x, pk) => do
      let lb ← run w (do H (.call (← H (claimAt P c (fun e => if e.val + 1 = n then 1 else 0) n)) n))
      let keys ← run w (lastKeys β P d₁ lb keys); let sealed ← run w (seals (noted y.1 keys) P l.pid d₁ lb)
      let m ← trueHalves A P l.pid r (run w) x pk.c lb ((← core (.release (β.base x.pid + x.j))).getD 0)
      let z := m P.p + (← run w (H (.mask pb i (sealed P.p))))
      pure ((z, keys), unsealed (noted z keys) P d₁ sealed, put w (unmasked β P d₁ sealed m))

/-! ## The vault -/
def answer (a : Rho × Mat) : (x : Op Γ) → Books Γ × Written Γ → Code Γ (With Γ x.Reply)
  | .ora z, (β, w) => (fun y => (y, { β with asked := reads z y ++ β.asked }, w)) <$> z.answer.via (pub w)
  | .deal rest, (β, w) => (fun star => (star, { β with key := star.map fun star => (rest, star + image a.2 ((model Γ).rest rest)) }, w)) <$> core (.deal rest)
  | .toss pid S J named, (β, w) => toss w β pid S J named
  | .commit i pid b K, (β, w) => (β.seat i pid).elim (pure (none, β, w)) fun P => commit w a.2 β i P pid b K
  | .open i pid b K cm sum, (β, w) => (β.seat i pid).elim (pure (none, β, w)) fun P => «open» w a.2 β i P pid b K cm sum
  | .take i pid b K sd, (β, w) => match β.seat i pid, β.opens (i, pid, b) with
    | some P, some o => take w β P pid b K o sd | _, _ => pure (none, β, w)
  | .name r places, (β, w) => (·, β, w) <$> β.key.elim (pure ([], 0)) fun key => run w (naming (.of a key.2) r places)
  | .list i r places, (β, w) => match β.key, β.seat i r.pid with
    | some key, some P => list w β i P (.of a key.2) r places | _, _ => pure (0, β, w)
  | .coin i d₁ coin, (β, w) => (β.at i d₁).elim (pure (false, β, w)) fun (l, P) =>
      (fun real => (decide ((β.live d₁).isSome ∧ update coin (P.p + 1) 0 = real), β, w)) <$> run w (own P.p (halves l.pid P.S d₁))
  | .score i d₁ rq, (β, w) => match β.key, β.at i d₁ with
    | some key, some (l, P) => score w a.2 β i P key.1 key.2 d₁ l rq | _, _ => pure (([], 0), β, w)
  | .release i d₁ n told, (β, w) => match β.key, β.at i d₁ with
    | some key, some (l, P) => release w a.2 β i P key.1 d₁ l n told | _, _ => pure (0, β, w)
  | .shows i d₁ value, (β, w) => pure (β.sealed (i, d₁) = some value, β, w)
end Front
variable (Γ) in
/-- The vault, between a caller and the core. -/
def vault : Layer (Rho × Mat) (Op.Reply (Γ := Γ)) Forgery (Rho × Mat) (Core.Call.Reply (M := model Γ)) Forgery where
  σ := (Rho × Mat) × Front.Books Γ × Front.Written Γ
  Z := Front.Cell Γ
  V := Front.Cell.Ans
  ν := Front.Cell.law
  first a := pure (a, a, .start, fun _ => none)
  host x s := (fun y => (y.1, s.1, y.2)) <$> Front.answer s.1 x s.2
  last o _ := pure o
/-- **The front.** It passes the forgery on. -/
def front (𝒜 : Adversary Γ) : Core.Caller (model Γ) := (vault Γ).run (clerk 𝒜)
end Ogive.Three
