import Common.Hops.Statement.Layers
/-! # Boxes for hops

A box is a pair of small games with a proved bound between them. Each has a caller `B` with no input. Bounds that read the
caller's gains hold for classical and quantum callers alike. `once`, `Rename.game` and `birthday` log each call, so their
calls are classical ones. -/
noncomputable section
namespace Common.Hop
open Classical Function
open scoped ENNReal
variable {I Q α Z σ β : Type} {R : Q → Type} {V : Z → Type}
/-- A box from a host on oracles, whose last step tests its state. -/
def box (ν : (z : Z) → PMF (V z)) (s : σ) (host : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop) : Game Unit R Bool :=
  .on ν (pure ((), s)) host fun b s => pure (b && decide (ok s))

/-! ## Names that are hidden, and shown later or never -/
namespace Keyed
variable {N H X : Type} (Y : X → Type) (may : H → X → Prop)
/-- `ask` calls the oracle at a name and a rest. `eval` calls it at the hidden name of a handle, and `show` reveals that name. -/
inductive Call (N : Type) (may : H → X → Prop) | ask (n : N) (x : X) | eval (h : H) (x : X) (ok : may h x) | «show» (h : H)
abbrev Call.Reply : Call N may → Type | .ask _ x => Y x | .eval _ x _ => Y x | .show _ => N
/-- The oracle, the private cells of handles, and the names. -/
inductive Cell (N H X : Type) | base (n : N) (x : X) | own (h : H) (x : X) | name (h : H)
abbrev Cell.Ans : Cell N H X → Type | .base _ x => Y x | .own _ x => Y x | .name _ => N
variable {Y} [Fintype N] [Nonempty N] (ν : (x : X) → PMF (Y x))
def Cell.law : (c : Cell N H X) → PMF (c.Ans Y) | .base _ x => ν x | .own _ x => ν x | .name _ => unif N
def early : Game Unit (Call.Reply (N := N) Y may) Bool := box (V := Cell.Ans Y) (Cell.law ν) () (fun
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)) fun _ => True
/-- `eval` reads a private cell. A name is drawn when it is shown, and from then on calls at it read the private cells. -/
def late : Game Unit (Call.Reply (N := N) Y may) Bool := box (V := Cell.Ans Y) (Cell.law ν) ([] : List (H × N)) (fun
  | .ask n x, s => match s.find? fun p => p.2 = n ∧ may p.1 x with
    | some p => .ask (.own p.1 x) fun y => .ret (y, s)
    | none => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => match s.find? (·.1 = h) with
    | some p => .ret (p.2, s)
    | none => .draw (unif N) fun n => .ret (n, s ++ [(h, n)])) fun _ => True
end Keyed
/-- Hidden seeds: names drawn early or late. At most `b` handles may read one rest. The last term pays for two handles with one name.
It counts all handles of the type, used or not, so `H` must be far smaller than the square root of `N`. The bound goes one
way, from early to late. -/
def Keys : Prop := ∀ (N H X : Type) (Y : X → Type) (may : H → X → Prop) [Fintype N] [Nonempty N] [Fintype H]
  [∀ x, Countable (Y x)] (ν : (x : X) → PMF (Y x)) (b : ℕ) (B : Caller (Keyed.Call.Reply (N := N) Y may)) (v : Gains),
  (∀ x, (Finset.univ.filter (may · x)).card ≤ b) → v.Bounds (· matches .ask ..) B → let μ : ℝ := b / Fintype.card N
  Near ((Keyed.early may ν).chance B) ((Keyed.late may ν).chance B) (v.hideX 1 0 μ)
    (v.hideE 1 0 μ + Fintype.card H ^ 2 / (2 * Fintype.card N))

/-- Hidden seeds when no two handles may read one rest. Then two handles with one name are harmless, and the bound has no
term in the number of handles. -/
def KeysApart : Prop := ∀ (N H X : Type) (Y : X → Type) (may : H → X → Prop) [Fintype N] [Nonempty N] [Fintype H]
  [∀ x, Countable (Y x)] (ν : (x : X) → PMF (Y x)) (B : Caller (Keyed.Call.Reply (N := N) Y may)) (v : Gains),
  (∀ h h' x, may h x → may h' x → h = h') → v.Bounds (· matches .ask ..) B → let μ : ℝ := 1 / Fintype.card N
  Near ((Keyed.early may ν).chance B) ((Keyed.late may ν).chance B) (v.hideX 1 0 μ) (v.hideE 1 0 μ)

/-! ## Points drawn and set anew -/
namespace Redraw
inductive Call (X S : Type) | ask (x : X) | set (p : PMF (List X × S))
abbrev Call.Reply {X S : Type} (Y : Type) : Call X S → Type | .ask _ => Y | .set _ => Option (List X × S)
variable {X S : Type} (Y : Type) [Fintype Y] [Nonempty Y]
/-- Writes the values at the points, in order. -/
def write {Y : Type} (T : X → Option Y) : (l : List X) → (Fin l.length → Y) → X → Option Y
  | [], _ => T
  | x :: l, y => write (update T x (some (y 0))) l fun i => y i.succ
/-- `set` refuses after `m` uses, and on a distribution that draws some point with probability above `ε`. If `new` holds, it
writes new uniform values at the drawn points. -/
def game (new : Bool) (m : ℕ) (ε : ℝ) : Game Unit (Call.Reply (X := X) (S := S) Y) Bool :=
  box (V := fun _ : X => Y) (fun _ => unif Y) ((0, fun _ => none) : ℕ × (X → Option Y)) (fun
    | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
    | .set p, s => if s.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
        .draw p fun z => .draw (unif (Fin z.1.length → Y)) fun y => .ret (some z, s.1 + 1, if new then write s.2 z.1 y else s.2)
      else .ret (none, s)) fun _ => True
end Redraw
/-- Adaptive reprogramming, both ways, in root form. -/
def Redraws : Prop := ∀ (X S Y : Type) [Fintype Y] [Nonempty Y] (B : Caller (Redraw.Call.Reply (X := X) (S := S) Y)) (v : Gains)
  m ε new, 0 ≤ ε → v.Bounds (· matches .ask _) B →
  Near ((Redraw.game Y new m ε).chance B) ((Redraw.game Y (!new) m ε).chance B) (v.freshX 1 0 m ε) (v.freshE 1 0 m ε)

/-! ## A second part that is a function of the first -/
/-- In world true the answer at `x` is `(f x, G (s x, f x))`, and in world false a uniform pair. -/
def factoring {X P : Type} (Y : Type) (Z : P → Type) [Fintype Y] [Nonempty Y] [∀ p, Fintype (Z p)] [∀ p, Nonempty (Z p)]
    (s : X → P) : Bool → Game Unit (fun x : X => Y × Z (s x)) Bool
  | false => box (V := fun x => Y × Z (s x)) (fun _ => unif _) () (fun x u => (·, u) <$> call x) fun _ => True
  | true => box (V := SmallRange.Cell X Y Z) (fun | .inl _ => unif Y | .inr c => unif (Z c.1)) ()
      (fun x u => (·, u) <$> SmallRange.factored s x) fun _ => True
def Factors : Prop := ∀ (X P Y : Type) (Z : P → Type) [Fintype Y] [Nonempty Y] [∀ p, Fintype (Z p)] [∀ p, Nonempty (Z p)]
  (s : X → P) (B : Caller fun x : X => Y × Z (s x)) (v : Gains) M b, 0 < M → M ≤ Fintype.card Y →
  v.Bounds (fun _ => true) B → (factoring Y Z s b).chance B ≤ (factoring Y Z s (!b)).chance B + v.factor 1 0 M

/-! ## Equal marks and rare values among the game's own calls -/
abbrev Seen (V : Z → Type) := List ((z : Z) × V z)
def Apart {D : Type} (mark : (z : Z) → V z → D) (l : Seen V) : Prop :=
  ∀ a ∈ l, ∀ b ∈ l, mark a.1 a.2 = mark b.1 b.2 → a.1 = b.1
/-- Logs each call that `watch` marks, with its value. -/
def logger (watch : Z → Bool) (z : Z) (l : Seen V) : Prog Z V (V z × Seen V) :=
  .ask z fun y => .ret (y, if watch z then ⟨z, y⟩ :: l else l)
variable (Γ : Game I R α) (o : Q → Bool) (watch : Γ.Z → Bool)
/-- The game with a log of its own watched calls, which are all but those that answer an oracle call. `fin` reads
the verdict, the last state and the log. -/
def _root_.Common.Game.logged (fin : Bool → Γ.σ → Seen Γ.V → Prop) : Game I R α :=
  .on Γ.ν ((fun r => (r.1.1, r.1.2, r.2)) <$> (raise (Γ.first ())).serve (logger watch) [])
    (fun x s => if o x then (fun r => (r.1, r.2, s.2)) <$> raise (Γ.host x s.1)
      else (fun r => (r.1.1, r.1.2, r.2)) <$> (raise (Γ.host x s.1)).serve (logger watch) s.2)
    fun a s => (fun r => decide (fin r.1 s.1 r.2)) <$> (raise (Γ.last a s.1)).serve (logger watch) s.2
def reads : List Z → Prog Z V (Seen V)
  | [] => .ret []
  | z :: l => .ask z fun y => (⟨z, y⟩ :: ·) <$> reads l
/-- The game whose last step also reads the watched points that `pts` names. -/
def _root_.Common.Game.ending (pts : α → Γ.σ → List Γ.Z) (fin : Bool → Seen Γ.V → Prop) : Game I R α := { Γ with
  last := fun a s => Γ.last a s >>= fun b => (fun l => decide (fin b l)) <$> lower (reads ((pts a s).filter watch)) }
/-- The value at a watched point gives the mark of any fixed value at another watched point with probability at most `γ`. -/
def Spread {D : Type} (mark : (z : Γ.Z) → Γ.V z → D) (γ : ℝ) : Prop := ∀ z z' y', watch z → watch z' → z ≠ z' →
  (Γ.ν z).toOuterMeasure {y | mark z y = mark z' y'} ≤ .ofReal γ
/-- Collisions and rare values. `k` bounds the calls for a call, and `n` the watched calls of the game's own steps. A log
changes no probability. -/
def Collides : Prop := ∀ (I Q α : Type) (R : Q → Type) (Γ : Game I R α) o watch (A : I → Prog Q R α),
  (Γ.logged o watch fun b _ _ => b).chance A = Γ.chance A ∧
  ∀ (v : Gains) (k n : ℕ), Γ.Profile o (fun _ => false) (fun _ => k) → v.Bounds o A →
  (∀ (D : Type) (mark : (z : Γ.Z) → Γ.V z → D) γ, 0 ≤ γ → Spread Γ watch mark γ →
    (Γ.Own o (onSide watch) A n → (Γ.logged o watch fun _ _ l => ¬ Apart mark l).chance A ≤ v.collide k n γ) ∧
    ∀ pts, let Γ' := Γ.ending watch pts fun _ l => ¬ Apart mark l
      Γ'.Own o (onSide watch) A n → Γ'.chance A ≤ v.collide k n γ ∧
        Γ.chance A ≤ (Γ.ending watch pts fun b l => b ∧ Apart mark l).chance A + v.collide k n γ) ∧
  ∀ (rare : (z : Γ.Z) → Set (Γ.V z)) ε, 0 ≤ ε → (∀ z, watch z → (Γ.ν z).toOuterMeasure (rare z) ≤ .ofReal ε) →
    Γ.Own o (onSide watch) A n → (Γ.logged o watch fun _ _ l => ∃ a ∈ l, a.2 ∈ rare a.1).chance A ≤ max 0 (v.search k n ε)
/-- Two games whose verdicts together cover a third, on one run. -/
def Splits : Prop := ∀ (I Q α : Type) (R : Q → Type) (Γ : Game I R α) (A : I → Prog Q R α) (β : Type)
  (l : α → Γ.σ → Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) β) (E E₁ E₂ : β → Bool), (∀ b, E b → E₁ b ∨ E₂ b) →
  let by' (E : β → Bool) : Game I R α := { Γ with last := fun a s => E <$> l a s }
  (by' E).chance A ≤ (by' E₁).chance A + (by' E₂).chance A

/-! ## Private tables -/
namespace Rename
variable {T L X : Type} {Y : T → Type} (ν : (t : T) → PMF (Y t))
/-- No name has two places and no place two names, under one tag. -/
def Matched (l : List (T × L × X)) : Prop := ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → (a.2.1 = b.2.1 ↔ a.2.2 = b.2.2)
/-- A read names a tag, a name and a place. It reads the cell at the place, or at the name if `byName` holds. -/
def game (byName : Bool) : Game Unit (fun c : T × L × X => Y c.1) Bool :=
  box (Z := T × (L ⊕ X)) (V := fun z => Y z.1) (fun z => ν z.1) ([] : List (T × L × X))
    (fun c l => .ask (c.1, if byName then .inl c.2.1 else .inr c.2.2) fun y => .ret (y, c :: l)) Matched
end Rename
/-- A read of a cell, or a new draw if `fresh` holds. The game asks that no cell is read twice. -/
def once (ν : (z : Z) → PMF (V z)) (fresh : Bool) : Game Unit V Bool :=
  box ν ([] : List Z) (fun z l => (·, z :: l) <$> if fresh then sample (ν z) else call z) List.Nodup
def Renames : Prop :=
  (∀ (T L X : Type) (Y : T → Type) (ν : (t : T) → PMF (Y t)) (B : Caller fun c : T × L × X => Y c.1),
    (Rename.game ν false).chance B = (Rename.game ν true).chance B) ∧
  ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (B : Caller V), (once ν false).chance B = (once ν true).chance B
/-- `inl` draws from a distribution and `inr` notes a value. The game is won if, among the first `m` entries, a draw from a
distribution with no mass above `μ` equals an earlier entry. -/
def birthday (N : Type) (m : ℕ) (μ : ℝ) : Game Unit (Q := PMF N ⊕ N) (fun | .inl _ => N | .inr _ => Unit) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) (pure ((), (([], false) : List N × Bool))) (fun
    | .inl p, s => .draw p fun x => .ret (x, x :: s.1, s.2 || decide (s.1.length < m ∧ (∀ y, p y ≤ .ofReal μ) ∧ x ∈ s.1))
    | .inr x, s => .ret ((), x :: s.1, s.2)) fun _ s => pure s.2
def Birthdays : Prop := ∀ (N : Type) (m : ℕ) (μ : ℝ) B, 0 ≤ μ → (birthday N m μ).chance B ≤ m ^ 2 / 2 * μ

/-! ## Reductions as quantum programs -/
section Built
open Quantum
variable {I' Q' α' T : Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool)
/-- The layer answers a call from data of its state by `ans`, which weighs at most `c k`. -/
structure _root_.Common.Layer.Reads (data : L.σ → T) (ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)) (c : ℕ → ℕ) : Prop where
  host : ∀ s x, o x → L.host x s = (·, s) <$> ans (data s) x
  weigh : ∀ t x k, o x → Weigh o' k (ans t x) (c k)
def _root_.Common.Layer.keeps (fits : T → Prop) (ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)) : Keeps R R' :=
  ⟨L.Z, L.V, L.ν, T, fits, ans⟩
def _root_.Common.Layer.wrap (fits : T → Prop) (ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)) (data : L.σ → T) (i : I') :
    Quantum.Wrap (L.keeps fits ans) I α α' := ⟨L.σ, L.first i, L.host, L.last, data⟩
/-- The routine of a composed layer. -/
def readsBoth {Z₀ Z₁ Q'' T' : Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type} {R'' : Q'' → Type}
    (ans' : T' → (y : Q') → Prog (Q'' ⊕ Z₁) (Two R'' V₁) (R' y)) (t : T') :
    (y : Q' ⊕ Z₀) → Prog (Q'' ⊕ Z₀ ⊕ Z₁) (Two R'' (Two V₀ V₁)) (Two R' V₀ y)
  | .inl y => right (ans' t y)
  | .inr z => .ask (.inr (.inl z)) .ret
/-- `Reads` gives a profile and composes. Only calls are counted, and the layer's code and private oracles are free here
(`Reduction` asks more). A layer whose steps keep its data under `fits` is a built reduction, and around a
quantum adversary it has the distribution of a quantum program with that adversary's quantum calls and layers. -/
def Solves : Prop := ∀ (I Q α I' Q' α' T : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o'
  (data : L.σ → T) ans c, L.Reads o o' data ans c → L.Profile o o' c ∧
  (∀ (I'' Q'' α'' T' : Type) (R'' : Q'' → Type) (L' : Layer I' R' α' I'' R'' α'') o'' (data' : L'.σ → T') ans' c',
    L'.Reads o' o'' data' ans' c' → (L.comp L').Reads o o'' (fun s => (data s.1, data' s.2))
      (fun t x => (ans t.1 x).via (readsBoth ans' t.2)) fun k => c (c' k)) ∧
  ∀ (fits : T → Prop) (Inv : L.σ → Prop) w N i, (∀ s, Inv s → fits (data s)) →
    L.Steps o (Sum.elim o' fun _ => true) Inv w → let n := w * (N + 2)
    Built (L.keeps fits ans) o o' (c 1) n (Sends o · N) id (fun A => L.run A i) ∧
    ∀ (A : Quantum.Attacker I Q R α) q d h, A.Caps o 1 q d h → Sends o A.shadow N → let x := L.wrap fits ans data i
      Same (L.run A.shadow i) (aside L.ν ((A.wrap x).shadow ())) ∧
      (A.wrap x).Meets (fun _ => false) (Law.Plain (Sum.elim o' fun _ => true) · (c 1)) q d 0 ∧
      x.Counted o o' A.shadow n ∧ ((A.wrap x).tree ()).Live (Sum.elim o' fun _ => true) A.start (n + c 1 * h)
/-- Steps compose: a step of `L` makes at most `m` messages and `w` marked calls below, and `L'` pays `w'` a message and `c' 1` a call. -/
def StepsCompose : Prop := ∀ (I Q α I' Q' α' I'' Q'' α'' : Type) (R : Q → Type) (R' : Q' → Type) (R'' : Q'' → Type)
  (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') o o' o'' c' Inv Inv' (w m w' : ℕ), L'.Profile o' o'' c' →
  L.Steps o (Sum.elim o' fun _ => true) Inv w → L.Steps o (onBelow (!o' ·)) Inv m →
  L'.Steps o' (Sum.elim o'' fun _ => true) Inv' w' →
  (L.comp L').Steps o (Sum.elim o'' fun _ => true) (fun s => Inv s.1 ∧ Inv' s.2) (w * max 1 (c' 1) + (m + 1) * w')
end Built
end Common.Hop
