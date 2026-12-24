import MoulinMajority.Model.Bytes.Game
noncomputable section
namespace MoulinMajority.Linking
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common (Layer Game Nothing Gains Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

def Sec.isOra : SecretCall G → Bool | .ask _ => true | _ => false
abbrev Caller (G : Setup) := (Party G → Bytes) → Prog (SecretCall G) SecretCall.Reply Bool
abbrev SecGame (G : Setup) := Game (Party G → Bytes) (SecretCall.Reply (G := G)) Bool
variable (k : Kit G)
def apartRing : Game (Party G → Bytes) (KemCall.Reply (G := G)) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) (KemState.first k) (KemCall.answer k true fun _ => false)
    fun b s => pure (b && decide (s.2.map fun y => (y.1, y.2.1)).Nodup)

structure Log where (opened : List (ℕ × Bytes) := []) (hashes : List (Bytes × Bytes) := []) (bad : Bool := false)
def Log.open (g : Log) (s : HiddenStore G) (b : ℕ ⊕ Bytes) (y : List Bytes) : Log := b.elim
  (fun c => { g with opened := g.opened ++ [(c, encode y)], bad := g.bad || (decide s.cts.Nodup && decide ((c, encode y) ∈ s.edges.map (·.1))) }) fun _ => g
def Log.note (g : Log) (s : HiddenStore G) : (x : SecretCall G) → x.Reply → Log
  | .hash y, r => { g with hashes := g.hashes ++ [(y, r)] }
  | .outside h ct y, _ => g.open s (s.dec k h ct) y
  | .pair h ct n x y, _ => let b := s.dec k h ct
    match s.kems.getD n (.inr []) with
    | .inr _ => g.open s b y
    | .inl a => if ∃ c, b = .inl c ∧ ((c, encode y), .inl a, encode x) ∈ s.edges then g else
      { g with bad := g.bad || (decide s.cts.Nodup && decide (a ∈ s.edges.map (·.1.1) ∨ (a, encode x) ∈ g.opened ∨
          (.inl a, encode x) ∈ (b, encode y) :: s.edges.map (·.2))) }
  | _, _ => g
def Log.verdict (b : Bool) (s : HiddenStore G × Log) : Bool := s.2.bad || (b && decide s.1.cts.Nodup)

inductive Names | kem (n : ℕ) | pair (n : ℕ) | name (n : ℕ)
abbrev Names.Ans : Names → Type | kem _ => Coins | pair _ | name _ => Dig
def Names.law : (x : Names) → PMF x.Ans | kem _ | pair _ | name _ => unif _
abbrev Lv := Prog (Cell ⊕ Names) (Two Cell.Ans Names.Ans)
def cells (p : Sh β) : Lv β := p.via fun c => .ask (.inl c) .ret
def pub (f : Fun) : Lv f.Ans := .ask (.inl (.pub f)) .ret
def own (x : Place) : Lv Stream := .ask (.inl (.own x)) .ret
def bytesOf : Names → Lv Bytes
  | .kem n => .ask (.inr (.kem n)) fun v => .ret (List.ofFn v) | .pair n => .ask (.inr (.pair n)) fun v => .ret (List.ofFn v)
  | .name n => .ask (.inr (.name n)) fun v => .ret (List.ofFn v)
variable (L : ℕ) (s : HiddenStore G)
def kemAt (e : ℕ ⊕ Bytes) (y : Bytes) : Lv Stream := e.elim (fun c => if L < 2 then
  bytesOf (.kem c) >>= fun b => pub (.prf b (label "pair") y) else own (0, c, label "pair", y)) fun b => pub (.prf b (label "pair") y)
def pairKey (c : ℕ) : Lv Bytes := if L < 3 then (s.edges.find? (·.1.1 = c)).elim (pure []) fun e => do
    let u ← kemAt L (.inl c) e.1.2; let v ← kemAt L e.2.1 e.2.2; pure (xor64 u v)
  else bytesOf (.pair c)
def pairAt (e : ℕ ⊕ Bytes) (w : String) (y : Bytes) : Lv Stream := e.elim (fun c => if L < 4 then
  pairKey L s c >>= fun b => pub (.prf b (label w) y) else own (1, c, label w, y)) fun b => pub (.prf b (label w) y)
def nameOf (c : ℕ) : Lv Bytes :=
  (s.made.find? (·.2 = c)).elim (bytesOf (.name c)) fun x => (·.read 0 64) <$> pairAt L s (.inl x.1.1) "run" x.1.2
def gAt (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Lv Stream := if L < 6 then
  e.elim (nameOf L s) pure >>= fun b => pub (.g (label w) (encode (b :: y))) else cells (s.gAt e w y)
def drawn (h : Bool) (u : Lv Stream) : Lv (Drawn × HiddenStore G) := (fun u => (fun i => u.draw (modulus h) i, s)) <$> u
def level : (x : SecretCall G) → Lv (x.Reply × HiddenStore G)
  | .pair h ct n x y => match s.kems.getD n (.inr []) with
    | .inr a => do
      let u ← kemAt L (.inr a) (encode x); let v ← kemAt L (s.dec k h ct) (encode y)
      pure (s.pairs.length, { s with pairs := s.pairs ++ [.inr (xor64 u v)] })
    | .inl _ => cells (s.answer k (.pair h ct n x y))
  | .outside h ct y => (·.read 0 64, s) <$> kemAt L (s.dec k h ct) (encode y)
  | .tag n y => let e := s.pairs.getD n (.inr [])
    (·.read 0 32, { s with tagged := s.tagged ++ e.getLeft?.toList.map (·, encode y) }) <$> pairAt L s e "echo" (encode y)
  | .check n y τ => if L < 5 then (fun u => (decide (τ = u.read 0 32), s)) <$> pairAt L s (s.pairs.getD n (.inr [])) "echo" (encode y)
    else cells (s.answer k (.check n y τ))
  | .commitHash n key y => (·.read 0 192, s) <$> gAt L s (s.names.getD n (.inr [])) (if key then "key" else "seed") y
  | .onlinePad n y h => drawn s h (pairAt L s (s.pairs.getD n (.inr [])) "pad" (encode (y ++ [le 8 (modulus h)])))
  | .draws n x => x.input.elim (pure (0, s)) fun y => drawn s x.2.1 (gAt L s (s.names.getD n (.inr [])) y.1 y.2)
  | .dither n y r => (fun v => (ditherOf r (nth v), s)) <$> each 8 fun j => gAt L s (s.names.getD n (.inr [])) "dither" (y ++ [le 2 j])
  | .wideMask => if L < 6 then fresh 64 >>= fun key =>
      (wideOf ·, s) <$> each 4 fun j => pub (.g (label "draw") (encode [key, text "wide", le 2 j]))
    else cells (s.answer k .wideMask)
  | .disclose n _ => if L < 6 then (·, s) <$> (s.names.getD n (.inr [])).elim (nameOf L s) pure else cells (s.answer k (.disclose n []))
  | .refused n (.inl x) => x.input.elim (pure ([], s)) fun y =>
      (·.refused (modulus x.2.1), s) <$> gAt L s (s.names.getD n (.inr [])) y.1 y.2
  | .refused n (.inr (y, h)) =>
      (·.refused (modulus h), s) <$> pairAt L s (s.pairs.getD n (.inr [])) "pad" (encode (y ++ [le 8 (modulus h)]))
  | x => cells (s.answer k x)
def noted {Z : Type} {V : Z → Type} (h : HiddenStore G → (x : SecretCall G) → Prog Z V (x.Reply × HiddenStore G)) (x : SecretCall G) (s : HiddenStore G × Log) :
    Prog Z V (x.Reply × HiddenStore G × Log) := (fun r => (r.1, r.2, s.2.note k s.1 x r.1)) <$> h s.1 x
def begin {Z : Type} {V : Z → Type} : Prog Z V ((Party G → Bytes) × HiddenStore G × Log) := (fun r => (r.1, r.2, {})) <$> HiddenStore.first k
def lvl : SecGame G := .on (laws Cell.law Names.law) (begin k) (noted k (level k L)) fun b s => pure (Log.verdict b s)
def plain (s : HiddenStore G) : (x : SecretCall G) → Sh (x.Reply × HiddenStore G) | .disclose n _ => s.answer k (.disclose n []) | x => s.answer k x
def shut : SecGame G := .on Cell.law (begin k) (noted k (plain k)) fun b s => pure (Log.verdict b s)

def Hides64 (Γ Γ' : (G : Setup) → Kit G → SecGame G) : Prop := ∀ (G : Setup) (k : Kit G) (C : Caller G) (v : Gains) (N n b : ℕ),
  v.Bounds Sec.isOra C → Sends Sec.isOra C N → 2 ^ 7 * (N + 2) ≤ n → 2 ^ 7 * (N + 2) ≤ b →
  Near ((Γ G k).chance C) ((Γ' G k).chance C) (max 0 (v.hideX 1 n (b / 2 ^ 512))) (max 0 (v.hideE 1 n (b / 2 ^ 512)) + b ^ 2 / 2 ^ 513)
def Seeded : Prop := Hides64 (fun _ k => (safe k true).comp (kemGame k)) fun _ k => (safe k false).comp (kemGame k)
def Ringed : Prop := ∀ (G : Setup) (k : Kit G) (B : (Party G → Bytes) → Prog (KemCall G) KemCall.Reply Bool),
  (kemGame k).chance B ≤ (apartRing k).chance B + (k.m * #{h | k.host h = h} * (k.K.fail + k.m * k.K.clash) +
    ∑ n ∈ range k.m, ∑ h with k.host h = h, k.K.cca ((toKem k n h).run B))
def Named : Prop := ∀ (G : Setup) (k : Kit G) (C : Caller G), Game.chance ((safe k false).comp (apartRing k)) C ≤ (lvl k 1).chance C
def Paired : Prop := ∀ (G : Setup) (k : Kit G) (C : Caller G), (lvl k 2).chance C ≤ (lvl k 3).chance C
def HidePair : Prop := Hides64 (fun _ k => lvl k 3) fun _ k => lvl k 4
def Guessed : Prop := ∀ (G : Setup) (k : Kit G) (C : Caller G) (N : ℕ), Sends Sec.isOra C N →
  (lvl k 4).chance C ≤ (lvl k 5).chance C + N / 2 ^ 256
def HideName : Prop := Hides64 (fun _ k => lvl k 5) fun _ k => lvl k 6
def Deferred : Prop := ∀ (G : Setup) (k : Kit G) (C : Caller G) (N : ℕ), Sends Sec.isOra C N →
  (lvl k 6).chance C ≤ (shut k).chance C + N / 2 ^ 3000
end MoulinMajority.Linking
