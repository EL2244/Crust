import MoulinHelped.Adaptive.OnBytes.Proof.ByteFacts
/-! # The steps from the safe to hidden secrets -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common (Layer Game Nothing Gains Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

def Sec.isOra : SecretCall G → Bool | .ask _ => true | _ => false
abbrev Caller (G : Setup) := (Party G → Bytes) → Prog (SecretCall G) SecretCall.Reply Bool
abbrev SecGame (G : Setup) := Game (Party G → Bytes) (SecretCall.Reply (G := G)) Bool
abbrev RingCaller (G : Setup) := (Party G → Bytes) → Prog (RingCall G) RingCall.Reply Bool
variable (k : Kit G)

structure Log where (opened : List (ℕ × Bytes) := []) (hashes : List (Bytes × Bytes) := []) (bad : Bool := false) (tried : List (ℕ × Bytes) := [])
/-- No ciphertext was made twice for a host, or reached it before it was made. -/
def Log.Fine (g : Log) (s : HiddenStore G) : Prop := s.cts.Nodup ∧ ∀ x ∈ s.cts, (x.1.val, x.2) ∉ g.tried
/-- Notes a ciphertext that host h decapsulates by its key. -/
def Log.try (g : Log) (b : ℕ ⊕ Bytes) (h : Party G) (ct : Bytes) : Log := { g with tried := if b.isRight then g.tried ++ [(h.val, ct)] else g.tried }
def Log.open (g : Log) (s : HiddenStore G) (b : ℕ ⊕ Bytes) (y : List Bytes) : Log := (b.getLeft?.filter (· ∉ s.shownKems)).elim g
  fun c => { g with opened := g.opened ++ [(c, encode y)], bad := g.bad || (decide (g.Fine s) && decide ((c, encode y) ∈ s.edges.map (·.1))) }
def Log.note (g : Log) (s : HiddenStore G) : (x : SecretCall G) → x.Reply → Log
  | .hash y, r => { g with hashes := g.hashes ++ [(y, r)] }
  | .outside h ct y, _ => (g.open s (s.dec k h ct) y).try (s.dec k h ct) h ct
  | .pair h ct n x y, _ => let b := s.dec k h ct
    Log.try (b := b) (h := h) (ct := ct) <| match s.hiddenKem n with
    | none => g.open s b y
    | some a => if ∃ c, b = .inl c ∧ c ∉ s.shownKems ∧ ((c, encode y), .inl a, encode x) ∈ s.edges then g else let g' := g.open s b y
      { g' with bad := g'.bad || (decide (g.Fine s) && decide (a ∈ s.edges.map (·.1.1) ∨ (a, encode x) ∈ g.opened ∨
          (.inl a, encode x) ∈ (b, encode y) :: s.edges.map (·.2) ∨ ∀ z ∈ s.caps[a]?, z.1 ≠ h)) }
  | _, _ => g
def Log.verdict (b : Bool) (s : HiddenStore G × Log) : Bool := s.2.bad || (b && decide (s.2.Fine s.1))

inductive Names | pair (n : ℕ) | name (n : ℕ)
abbrev Names.Ans : Names → Type | pair _ | name _ => Dig
def Names.law : (x : Names) → PMF x.Ans | pair _ | name _ => unif _
abbrev Lv := Prog (Cell ⊕ Names) (Two Cell.Ans Names.Ans)
def cells (p : Sh β) : Lv β := p.via fun c => .ask (.inl c) .ret
def pub (f : Fun) : Lv f.Ans := .ask (.inl (.pub f)) .ret
def own (x : Place) : Lv Stream := .ask (.inl (.own x)) .ret
def bytesOf : Names → Lv Bytes
  | .pair n => .ask (.inr (.pair n)) fun v => .ret (List.ofFn v) | .name n => .ask (.inr (.name n)) fun v => .ret (List.ofFn v)
variable (L : ℕ) (s : HiddenStore G)
/-- A public call. Below level 4 pair keys are read at the public function. -/
def askAt : (f : Fun) → Lv f.Ans
  | .prf key w y => if L < 4 ∧ w ≠ label "pair" then pub (.prf key w y) else cells (s.ask (.prf key w y))
  | f => cells (s.ask f)
/-- The bytes of pair key c, below level 4. -/
def pairKey (c : ℕ) : Lv Bytes := (s.shownPairs.lookup c).elim (if L < 3 then (s.edges.find? (·.1.1 = c)).elim (pure []) fun e =>
    (fun u => xorBytes (u.read 0 64) ((s.halves.lookup c).getD [])) <$> own (0, c, label "pair", e.1.2) else bytesOf (.pair c)) pure
def pairAt (e : ℕ ⊕ Bytes) (w : String) (y : Bytes) : Lv Stream := e.elim (fun c => if L < 4 then
  pairKey L s c >>= fun b => pub (.prf b (label w) y) else cells (s.own (1, c, label w, y))) fun b => askAt L s (.prf b (label w) y)
def nameOf (c : ℕ) : Lv Bytes :=
  (s.made.find? (·.2 = c)).elim (bytesOf (.name c)) fun x => (·.read 0 64) <$> pairAt L s (.inl x.1.1) "run" x.1.2
def gAt (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Lv Stream := if L < 6 then
  e.elim (nameOf L s) pure >>= fun b => askAt L s (.g (label w) (encode (b :: y))) else cells (s.gAt e w y)
def drawn (h : Bool) (u : Lv Stream) : Lv (Drawn × HiddenStore G) := (fun u => (fun i => u.draw (modulus h) i, s)) <$> u
/-- A fall below level 6, where names have their bytes from the start. -/
def fallAt (h : Party G) : Lv (Leak × HiddenStore G) := do
  let new := s.falling h; let calls := s.unopened h
  let s := { s with down := s.down ++ [h], shownKems := s.shownKems ++ new, pos := 2 ^ 25 }
  let s ← (s.edges.filter (·.1.1 ∈ new)).foldlM (fun s e => if e.1.1 ∈ s.shownPairs.map (·.1) then pure s else
    (fun b => if L < 3 then { s with shownPairs := s.shownPairs ++ [(e.1.1, b)] } else s.showPair e b) <$>
      if L < 4 then pairKey L s e.1.1 else fresh 64) s
  let s ← calls.foldlM (fun s x => do
    let b ← x.1.items.mapM (·.elim (nameOf L s) pure); (s.showSource x.2 x.1 · b.flatten) <$> fresh 64) s
  (s.leak h ·, s) <$> (ownedBy s.names s.namesOf h).mapM (·.elim (nameOf L s) pure)
def level : (x : SecretCall G) → Lv (x.Reply × HiddenStore G)
  | .ask f => (·, s) <$> askAt L s f
  | .run n y => let e := s.pairs.getD n (.inr [])
    if ∃ c, e = .inl c ∧ c ∉ s.shownPairs.map (·.1) then cells (s.answer k (.run n y)) else
      (fun u => (s.names.length, { s with names := s.names ++ [.inr (u.read 0 64)], namesOf := s.namesOf ++ [s.pairsOf.getD n none] })) <$>
        pairAt L s e "run" (encode y)
  | .tag n y => let e := s.pairs.getD n (.inr [])
    (·.read 0 32, { s with tagged := s.tagged ++ e.getLeft?.toList.map (·, encode y) }) <$> pairAt L s e "echo" (encode y)
  | .check n y τ => if L < 5 then (fun u => (decide (τ = u.read 0 32), s)) <$> pairAt L s (s.pairs.getD n (.inr [])) "echo" (encode y)
    else cells (s.answer k (.check n y τ))
  | .commitHash n key y => (·.read 0 192, s) <$> gAt L s (s.names.getD n (.inr [])) (if key then "key" else "seed") y
  | .onlinePad n y h => drawn s h (pairAt L s (s.pairs.getD n (.inr [])) "pad" (encode (y ++ [le 8 (modulus h)])))
  | .draws n x => x.input.elim (pure (0, s)) fun y => drawn s x.2.1 (gAt L s (s.names.getD n (.inr [])) y.1 y.2)
  | .dither n y r => (fun v => (ditherOf r (nth v), s)) <$> each 8 fun j => gAt L s (s.names.getD n (.inr [])) "dither" (y ++ [le 2 j])
  | .wide n => (MoulinHelped.wideOf ·, s) <$> each 4 fun j => gAt L s (s.names.getD n (.inr [])) "draw" [text "wide", le 2 j]
  | .disclose n _ => if L < 6 then (·, s) <$> (s.names.getD n (.inr [])).elim (nameOf L s) pure else cells (s.answer k (.disclose n []))
  | .refused n (.inl x) => x.input.elim (pure ([], s)) fun y =>
      (·.refused (modulus x.2.1), s) <$> gAt L s (s.names.getD n (.inr [])) y.1 y.2
  | .refused n (.inr (y, h)) =>
      (·.refused (modulus h), s) <$> pairAt L s (s.pairs.getD n (.inr [])) "pad" (encode (y ++ [le 8 (modulus h)]))
  | .fall h .. => if L < 6 then fallAt L s h else cells (s.answer k (.fall h [] []))
  | x => cells (s.answer k x)
def noted {Z : Type} {V : Z → Type} (h : HiddenStore G → (x : SecretCall G) → Prog Z V (x.Reply × HiddenStore G)) (x : SecretCall G) (s : HiddenStore G × Log) :
    Prog Z V (x.Reply × HiddenStore G × Log) := (fun r => (r.1, r.2, s.2.note k s.1 x r.1)) <$> h s.1 x
def begin {Z : Type} {V : Z → Type} : Prog Z V ((Party G → Bytes) × HiddenStore G × Log) := (fun r => (r.1, r.2, {})) <$> HiddenStore.first k
def lvl : SecGame G := .on (laws Cell.law Names.law) (begin k) (noted k (level k L)) fun b s => pure (Log.verdict b s)
def plain (s : HiddenStore G) : (x : SecretCall G) → Sh (x.Reply × HiddenStore G)
  | .disclose n _ => s.answer k (.disclose n []) | .fall h .. => s.answer k (.fall h [] []) | x => s.answer k x
def shut : SecGame G := .on Cell.law (begin k) (noted k (plain k)) fun b s => pure (Log.verdict b s)

def Hides64 (Γ Γ' : (G : Setup) → Kit G → SecGame G) : Prop := ∀ (G : Setup) (k : Kit G) (C : Caller G) (v : Gains) (N n b : ℕ),
  v.Bounds Sec.isOra C → Sends Sec.isOra C N → 2 ^ 7 * (N + 2) ≤ n → 2 ^ 7 * (N + 2) ≤ b →
  Near ((Γ G k).chance C) ((Γ' G k).chance C) (max 0 (v.hideX 1 n (b / 2 ^ 512))) (max 0 (v.hideE 1 n (b / 2 ^ 512)) + b ^ 2 / 2 ^ 513)
def Seeded : Prop := Hides64 (fun _ k => (safe k true).comp (ring k false)) fun _ k => (safe k false).comp (ring k false)
def Named : Prop := ∀ (G : Setup) (k : Kit G) (C : Caller G), Game.chance ((safe k false).comp (ring k true)) C ≤ (lvl k 2).chance C
def Paired : Prop := ∀ (G : Setup) (k : Kit G) (C : Caller G), (lvl k 2).chance C ≤ (lvl k 3).chance C
def HidePair : Prop := Hides64 (fun _ k => lvl k 3) fun _ k => lvl k 4
def Guessed : Prop := ∀ (G : Setup) (k : Kit G) (C : Caller G) (N : ℕ), Sends Sec.isOra C N →
  (lvl k 4).chance C ≤ (lvl k 5).chance C + N / 2 ^ 256
def HideName : Prop := Hides64 (fun _ k => lvl k 5) fun _ k => lvl k 6
def Deferred : Prop := ∀ (G : Setup) (k : Kit G) (C : Caller G) (N : ℕ), Sends Sec.isOra C N →
  (lvl k 6).chance C ≤ (shut k).chance C + N / 2 ^ 3000
end MoulinHelped.Adaptive.OnBytes.Linking
