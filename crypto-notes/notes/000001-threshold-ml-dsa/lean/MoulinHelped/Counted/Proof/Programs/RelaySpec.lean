import MoulinHelped.Counted.Proof.Programs.Plan
open Cost
noncomputable section
namespace MoulinHelped.Counted.Programs
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Common (Layer)
variable {G : Setup} {Q : Type} {R : Q → Type}

abbrev Key := ℕ × Bytes × Bytes
structure Shelf (G : Setup) where
  (named : Bytes → Option ℕ := fun _ => none) (held : Key → Option Stream := fun _ => none) (count : ℕ := 0)
  (seeds : Party G → Dig) (ncts : ℕ := 0) (cts : Party G × Bytes → Option ℕ := fun _ => none) (nkems npairs nnames : ℕ := 0)
  (kems pairs names : ℕ → Option (ℕ ⊕ Bytes) := fun _ => none)
  (edges : (ℕ × Bytes) × (ℕ ⊕ Bytes) × Bytes → Bool := fun _ => false) (made : ℕ × Bytes → Option ℕ := fun _ => none)
  (tagged : ℕ × Bytes → Bool := fun _ => false) (shown : ℕ → Option Bytes := fun _ => none)
  (told : Place → Option Drawn := fun _ => none)
abbrev Even : Fun ⊕ Place → Type := Two Fun.Ans fun _ => Stream
abbrev Sp := Prog (Fun ⊕ Place) Even
namespace Shelf
variable (k : Kit G) (t : Shelf G)
def pub (f : Fun) : Sp f.Ans := call (R := Even) (Sum.inl f)
def cell (x : Place) : Sp Stream := call (R := Even) (Sum.inr x)
def own (x : Key) : Sp Stream := (t.held x).elim (cell (2, x)) pure
def nameOf (w y : Bytes) : Option ℕ := if w ≠ label "audit" ∧ y.take 3 = [2, 2, 0] then t.named ((y.drop 3).take 64) else none
def ask : (f : Fun) → Sp f.Ans
  | .g w y => (t.nameOf w y).elim (pub (.g w y)) fun c => t.own (c, w, y.drop 67)
  | f => pub f
def prfAt (kind : Fin 3) (e : ℕ ⊕ Bytes) (w : String) (y : Bytes) : Sp Stream :=
  e.elim (fun c => cell (kind, c, label w, y)) fun b => pub (.prf b (label w) y)
def gAt (e : ℕ ⊕ Bytes) (w : Bytes) (y : List Bytes) : Sp Stream :=
  e.elim (fun c => t.own (c, w, encode y)) fun b => t.ask (.g w (encode (b :: y)))
def dec (h : Party G) (ct : Bytes) : ℕ ⊕ Bytes :=
  (t.cts (h, ct)).elim (.inr (List.ofFn (k.K.dec (k.K.gen (t.seeds h)).2 ct))) .inl
def drawn (h : Bool) (u : Sp Stream) : Sp (Drawn × Shelf G) := (fun u => (fun i => u.draw (modulus h) i, t)) <$> u
def dither (c : ℕ) (y : List Bytes) (j : ℕ) : Key := (c, label "dither", encode (y ++ [le 2 j]))
def hold (x : Key) (u : Stream) : Shelf G := { t with held := update t.held x (some u), count := t.count + 1 }
def holdAll (c : ℕ) (y : List Bytes) (v : Fin 8 → Stream) : Shelf G :=
  (List.finRange 8).foldl (fun s (j : Fin 8) => s.hold (dither c y j) (v j)) t
def tell (x : Place) (v : Drawn) : Shelf G := { t with told := update t.told x (some v) }
def fix (c : ℕ) : Disclosure → Sp (Shelf G)
  | .draws x v => x.input.elim (pure t) fun y => let p : Key := (c, label y.1, encode y.2)
    if t.held p = none then (fun u => (t.tell (2, p) v).hold p (u.fill (modulus x.2.1) v)) <$> cell (2, p) else pure t
  | .dither y r d => if t.held (dither c y 0) = none then t.holdAll c y <$> sample (Cell.law (.dither (c, encode y) r d)) else pure t
def kem (e : ℕ ⊕ Bytes) : Shelf G := { t with kems := update t.kems t.nkems (some e), nkems := t.nkems + 1 }
def pair (e : ℕ ⊕ Bytes) : Shelf G := { t with pairs := update t.pairs t.npairs (some e), npairs := t.npairs + 1 }
def name (e : ℕ ⊕ Bytes) : Shelf G := { t with names := update t.names t.nnames (some e), nnames := t.nnames + 1 }
def «show» (c : ℕ) (x : Bytes) : Shelf G :=
  { t with shown := update t.shown c (some ((t.shown c).getD x)), named := update t.named x (some ((t.named x).getD c)) }
def answer : (x : SecretCall G) → Sp (x.Reply × Shelf G)
  | .ask f => (·, t) <$> t.ask f
  | .hash y => (List.ofFn ·, t) <$> pub (.hash y)
  | .hedge .. | .source => pure ((), t)
  | .nonce => (·, t) <$> fresh 64
  | .seed => pure (t.nnames, t.name (.inl t.nnames))
  | .enc (.inr key) => (fun m => let y := k.K.enc key m; (some (y.1, t.nkems), t.kem (.inr (List.ofFn y.2)))) <$> sample (unif Coins)
  | .enc (.inl h) => if t.ncts < k.m ∧ k.host h = h then (fun m => let y := (k.K.enc (k.K.gen (t.seeds h)).1 m).1
      (some (y, t.nkems), { t.kem (.inl t.ncts) with
        ncts := t.ncts + 1, cts := update t.cts (h, y) (some ((t.cts (h, y)).getD t.ncts)) })) <$> sample (unif Coins)
    else pure (none, t)
  | .pair h ct n x y => let b := t.dec k h ct; let x := encode x; let y := encode y
    ((t.kems n).getD (.inr [])).elim
      (fun a => pure (t.npairs, if b.elim (fun c => t.edges ((c, y), .inl a, x)) fun _ => false then t.pair b
        else { t.pair (.inl a) with edges := update t.edges ((a, x), b, y) true }))
      fun a => do let u ← pub (.prf a (label "pair") x); let v ← prfAt 0 b "pair" y; pure (t.npairs, t.pair (.inr (xor64 u v)))
  | .outside h ct y => (·.read 0 64, t) <$> prfAt 0 (t.dec k h ct) "pair" (encode y)
  | .run n y => let y := encode y
    ((t.pairs n).getD (.inr [])).elim
      (fun c => let e := (t.made (c, y)).getD t.nnames
        pure (t.nnames, { t.name (.inl e) with made := update t.made (c, y) (some e) }))
      fun b => (fun u => (t.nnames, t.name (.inr (u.read 0 64)))) <$> pub (.prf b (label "run") y)
  | .tag n y => let e := (t.pairs n).getD (.inr []); let y := encode y
    (·.read 0 32, { t with tagged := e.elim (fun c => update t.tagged (c, y) true) fun _ => t.tagged }) <$> prfAt 1 e "echo" y
  | .check n y τ => let e := (t.pairs n).getD (.inr []); let y := encode y
    if e.elim (fun c => t.tagged (c, y)) fun _ => true then (fun u => (decide (τ = u.read 0 32), t)) <$> prfAt 1 e "echo" y
    else pure (false, t)
  | .commitHash n key y => (·.read 0 192, t) <$> t.gAt ((t.names n).getD (.inr [])) (label (if key then "key" else "seed")) y
  | .onlinePad n y h => let y := encode (y ++ [le 8 (modulus h)])
    ((t.pairs n).getD (.inr [])).elim
      (fun c => let x : Place := (1, c, label "pad", y)
        (t.told x).elim ((fun v => (v, t.tell x v)) <$> sample (HiddenStore.flat h)) fun v => pure (v, t))
      fun b => t.drawn h (pub (.prf b (label "pad") y))
  | .draws n x => x.input.elim (pure (0, t)) fun y => ((t.names n).getD (.inr [])).elim
      (fun c => let p : Key := (c, label y.1, encode y.2)
        (t.told (2, p)).elim (if t.shown c = none then sample (HiddenStore.flat x.2.1) >>= fun v => (v, ·) <$> t.fix c (.draws x v)
          else t.drawn x.2.1 (t.own p)) fun v => pure (v, t))
      fun b => t.drawn x.2.1 (t.gAt (.inr b) (label y.1) y.2)
  | .dither n y r => let e := (t.names n).getD (.inr [])
    if e.elim (fun c => t.shown c = none ∧ t.held (dither c y 0) = none) fun _ => False then
      (fun v => (ditherOf r (nth v), t.holdAll (e.getLeft?.getD 0) y v)) <$> sample (unif (Fin 8 → Stream))
    else (fun v => (ditherOf r (nth v), t)) <$> each 8 fun j => t.gAt e (label "dither") (y ++ [le 2 j])
  | .wideMask => (fun v => (wideOf v, t)) <$> sample (unif (Fin 4 → Stream))
  | .disclose n l => ((t.names n).getD (.inr [])).elim
      (fun c => (t.shown c).elim (fresh 64) pure >>= fun x => (x, ·) <$> l.foldlM (fun s => s.fix c) (t.show c x))
      fun b => pure (b, t)
  | .refused n (.inl x) => let e := (t.names n).getD (.inr [])
    x.input.elim (pure ([], t)) fun y => (·.refused (modulus x.2.1), t) <$>
      e.elim (fun _ => prfAt 2 e y.1 (encode y.2)) fun _ => t.gAt e (label y.1) y.2
  | .refused n (.inr (y, h)) =>
    (·.refused (modulus h), t) <$> prfAt 1 ((t.pairs n).getD (.inr [])) "pad" (encode (y ++ [le 8 (modulus h)]))
def first : Prog Q R ((Party G → Bytes) × Shelf G) := (fun x => (fun h => (k.K.gen (x h)).1, { seeds := x })) <$> sample (unif _)
end Shelf
variable (k : Kit G)
@[reducible] def relay' (α : Type) : Layer (Party G → Bytes) (Beneath G) α Unit (Move.Reply (G := G)) α where
  σ := Shelf G
  Z := Fun ⊕ Place
  V := Even
  ν := laws Fun.law fun _ => unif _
  first _ := Shelf.first k
  host
    | .inl (.move x), s => .ask (.inl x) fun y => .ret (y, s)
    | .inl (.reply c r p ..), s => .ask (.inl (.reply c r p)) fun y => .ret (y, s)
    | .inl (.next c r p), s => .ask (.inl (.online (.next c r p))) fun y => .ret (y, s)
    | .inl (.fastSign c ts msg x), s => .ask (.inl (.online (.fastSign c ts msg x))) fun y => .ret (y, s)
    | .inl (.fastNext c r x), s => .ask (.inl (.online (.fastNext c r x))) fun y => .ret (y, s)
    | .inr x, s => (s.answer k x).via fun y => .ask (.inr y) .ret
  last a _ := pure a
def RelayLaw : Prop := ∀ (α : Type) (A : (Party G → Bytes) → Prog _ (Beneath G) α) (σ : Type)
  (h : (x : Move G) → σ → PMF (x.Reply × σ)) (s : σ), lawWith h ((relay' k α).run A ()) s = lawWith h ((relay k α).run A ()) s

def namedAt (j : ℕ) : _root_.Cost.Rep (Bytes → Option ℕ) := fun f w => w.size ≤ 2 ^ 12 * j + 1 ∧
  (∀ y, w.get (code y).path = (f y).elim (num 0) fun c => num (c + 1)) ∧ ∀ y : Val, ∃ n, w.get y.path = num n ∧ n.size ≤ 300
def blocky (w : Val) : Prop := ∀ y : Val, ∃ n, w.get y.path = num n ∧ n.size ≤ 513
def heldAt (n : ℕ) : _root_.Cost.Rep (Key → Option Stream) := fun f w => w.size ≤ 2 ^ 31 * n + 3 ∧ w.fst = num 0 ∧
  (∀ x, let u := w.snd.get (code x).path; (f x).elim (u = num 0) (stream · u)) ∧ ∀ y : Val, blocky (w.snd.get y.path)

def evenPort (β f f' : ℕ) : Port (Bool × (Fun ⊕ Place)) fun z => Even z.2 :=
  ⟨fun z u => u = .inl (code z) ∧ (code z.2).size ≤ if z.1 then 2 ^ 15 else big β + 2 ^ 13,
    fun | (true, .inl x) => funReply x | (true, .inr _) => stream | (false, .inl x) => headReply x | (false, .inr _) => heads,
    fun z => if z.1 then f else f'⟩
abbrev heavier : StepCall G ⊕ SecretCall G → Bool := Sum.elim (fun _ => true) fun x => heavy x || x matches .disclose ..
end MoulinHelped.Counted.Programs
