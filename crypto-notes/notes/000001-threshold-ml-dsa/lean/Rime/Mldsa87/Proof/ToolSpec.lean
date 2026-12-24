import Rime.Mldsa87.Proof.Gains
import Rime.Mldsa87.Proof.ToolTvSpec
open Common.Hop
noncomputable section
namespace Rime.Kit
open Classical Function Common
open scoped ENNReal
variable {I Q α Z σ β X O F : Type} {R : Q → Type} {V : Z → Type} {VO : O → Type}

def entries {Y : X → Type} (ν : (x : X) → PMF (Y x)) : Game Unit Y Bool :=
  Hop.box ν () (fun x u => (·, u) <$> call x) fun _ => True
def Blends : Prop := ∀ (X : Type) (Y : X → Type) (L R : (x : X) → PMF (Y x)) (B : Caller Y) (δ : ℝ), 0 ≤ δ →
  (∀ x y, .ofReal (1 - δ) * R x y ≤ L x y) →
  (∀ v : Gains, v.Bounds (fun _ => true) B →
    Near ((entries L).chance B) ((entries R).chance B) (v.hideX 1 0 δ) (v.hideE 1 0 δ)) ∧
  ∀ w : More, w.Bounds (fun _ => true) B → Near ((entries R).chance B) ((entries L).chance B) (w.backX 1 0 δ) (w.backE 1 0 δ)
def Entries : Prop := ∀ (X : Type) (Y : X → Type) (L : Bool → (x : X) → PMF (Y x)) (B : Caller Y) (v : Gains) (w : More)
  (δ : ℝ) b, 0 ≤ δ → (∀ x, tv (L true x) (L false x) ≤ .ofReal δ) → v.Bounds (fun _ => true) B → 0 ≤ v.hideE 1 0 δ →
  w.Bounds (fun _ => true) B → Near ((entries (L b)).chance B) ((entries (L !b)).chance B)
    (v.hideX 1 0 δ + w.backX 1 0 δ) (v.hideE 1 0 δ + w.backE 1 0 δ)

def Parts : Prop := ∀ (X P Y : Type) (Z : P → Type) [Fintype Y] [Nonempty Y] [∀ p, Fintype (Z p)] [∀ p, Nonempty (Z p)]
  (s : X → P) (B : Caller fun x : X => Y × Z (s x)) (w : More) M b, 0 < M → M ≤ Fintype.card Y → w.Bounds (fun _ => true) B →
  Near ((factoring Y Z s b).chance B) ((factoring Y Z s (!b)).chance B) (w.partX 1 0 M) (w.partE 1 0 M)

namespace Activate
inductive Call (T P N W : Type) | ask (p : P) (d : N) (w : W) | «open» (t : T) (ps : List P)
abbrev Call.Reply {T P N W : Type} (U : W → Type) : Call T P N W → Type | .ask _ _ w => U w | .open .. => Option N
def game (T P N : Type) {W : Type} (U : W → Type) [Fintype N] [Nonempty N] [∀ w, Fintype (U w)] [∀ w, Nonempty (U w)]
    (new : Bool) : Game Unit (Call.Reply (T := T) (P := P) (N := N) U) Bool :=
  Hop.box (V := fun z : (P × N ⊕ T × P) × W => U z.2) (fun z => unif (U z.2)) ([] : List (T × N × List P)) (fun
    | .ask p d w, l => .ask ((l.find? fun r => new ∧ r.2.1 = d ∧ p ∈ r.2.2).elim (.inl (p, d)) fun r => .inr (r.1, p), w)
        fun y => .ret (y, l)
    | .open t ps, l => if t ∈ l.map (·.1) then .ret (none, l) else .draw (unif N) fun d => .ret (some d, (t, d, ps) :: l))
    fun _ => True
end Activate
def Activates : Prop := ∀ (T P N W : Type) (U : W → Type) [Fintype N] [Nonempty N] [Fintype W] [∀ w, Fintype (U w)]
  [∀ w, Nonempty (U w)] (B : Caller (Activate.Call.Reply (T := T) (P := P) (N := N) U)) (v : Gains) (m : ℕ) new,
  v.Bounds (· matches .ask ..) B → Law.Calls (· matches .open ..) (B ()) m → let ε : ℝ := 1 / Fintype.card N
  Near ((Activate.game T P N U new).chance B) ((Activate.game T P N U (!new)).chance B) (v.freshX 1 0 m ε) (v.freshE 1 0 m ε)
namespace Plant
variable {T C E K : Type}
inductive Call (T X C E K : Type) | ask (x : X) | read (t : T) (c : C) | «open» (t : T) (claim : X → E → Option K)
abbrev Call.Reply (Y : Type) : Call T X C E K → Type | .ask _ => Y | .read .. => Option E | .open .. => Bool
abbrev Cells (T X C E K Y : Type) : (X ⊕ T × C × K) ⊕ T × C → Type := Two (fun _ => Y) fun _ => E
variable (loc : X → C) (Y : Type)
def look (x : X) : List (T × (X → E → Option K)) → Prog _ (Cells T X C E K Y) (X ⊕ T × C × K)
  | [] => pure (.inl x)
  | r :: l => if ∀ e, r.2 x e = none then look x l
      else .ask (.inr (r.1, loc x)) fun e => (r.2 x e).elim (look x l) fun k => pure (.inr (r.1, loc x, k))
variable [Fintype E] [Nonempty E] [Fintype Y] [Nonempty Y]
def Fair (ε : ℝ) (claim : X → E → Option K) : Prop := (∀ x, (unif E).toOuterMeasure {e | claim x e ≠ none} ≤ .ofReal ε) ∧
  ∀ x x' e k, loc x = loc x' → claim x e = some k → claim x' e = some k → x = x'
def game (T K : Type) (new : Bool) (ε : ℝ) : Game Unit (Call.Reply (T := T) (X := X) (C := C) (E := E) (K := K) Y) Bool :=
  Hop.box (V := Cells T X C E K Y) (laws (fun _ => unif Y) fun _ => unif E) ([] : List (T × (X → E → Option K))) (fun
    | .ask x, l => (if new then look loc Y x l else pure (.inl x)) >>= fun z => .ask (.inl z) fun y => .ret (y, l)
    | .read t c, l => if t ∈ l.map (·.1) then .ask (.inr (t, c)) fun e => .ret (some e, l) else .ret (none, l)
    | .open t claim, l => if t ∉ l.map (·.1) ∧ Fair loc ε claim then .ret (true, (t, claim) :: l) else .ret (false, l))
    fun _ => True
end Plant
def Plants : Prop := ∀ (T X C E K Y : Type) [Fintype X] [Fintype C] [Fintype E] [Nonempty E] [Fintype Y] [Nonempty Y]
  (loc : X → C) (B : Caller (Plant.Call.Reply (T := T) (X := X) (C := C) (E := E) (K := K) Y)) (v : Gains) (m : ℕ) (ε : ℝ) new,
  0 ≤ ε → v.Bounds (fun c => !c matches .open ..) B → Law.Calls (· matches .open ..) (B ()) m →
  Near ((Plant.game loc Y T K new ε).chance B) ((Plant.game loc Y T K (!new) ε).chance B) (v.freshX 1 0 m ε) (v.freshE 1 0 m ε)

def halvedBy {Y Y' : X → Type} : (c : O ⊕ X) →
    Prog (O ⊕ X ⊕ (x : X) × Y x) (Two VO (Two Y fun c => Y' c.1)) (Two VO (fun x => Y x × Y' x) c)
  | .inl z => .ask (.inl z) .ret
  | .inr x => .ask (.inr (.inl x)) fun y => .ask (.inr (.inr ⟨x, y⟩)) fun y' => .ret (y, y')
def Halves : Prop := ∀ (O X β : Type) (VO : O → Type) (νO : (z : O) → PMF (VO z)) (Y Y' : X → Type) (μ : (x : X) → PMF (Y x))
  (μ' : (x : X) → Y x → PMF (Y' x)) (p : Prog (O ⊕ X) (Two VO fun x => Y x × Y' x) β),
  lazy (laws νO (laws μ fun c : (x : X) × Y x => μ' c.1 c.2)) (p.via halvedBy) (fun _ => none) =
    lazy (laws νO fun x => (μ x).bind fun y => (μ' x y).map (y, ·)) p fun _ => none
def given {U : F → Type} (g : (f : F) → U f) : (c : O ⊕ F) → Prog O VO (Two VO U c)
  | .inl z => call z
  | .inr f => pure (g f)
def Wholes : Prop := ∀ (O F β : Type) (VO : O → Type) (νO : (z : O) → PMF (VO z)) (U : F → Type) [Fintype F]
  [∀ f, Fintype (U f)] [∀ f, Nonempty (U f)] (p : Prog (O ⊕ F) (Two VO U) β),
  lazy (laws νO fun f => unif (U f)) p (fun _ => none) =
    (unif ((f : F) → U f)).bind fun g => lazy νO (p.via (given g)) fun _ => none
inductive Turns (ν : (z : Z) → PMF (V z)) (own : Z → Prop) (P : α → Set Z → Prop) : Set Z → Prog Z V α → Prog Z V α → Prop
  | ret {S a} : P a S → Turns ν own P S (.ret a) (.ret a)
  | draw {S} {β : Type} {p : PMF β} {k k'} : (∀ b, Turns ν own P S (k b) (k' b)) → Turns ν own P S (.draw p k) (.draw p k')
  | ask {S z k k'} : ¬ own z → (∀ v, Turns ν own P S (k v) (k' v)) → Turns ν own P S (.ask z k) (.ask z k')
  | cell {S z k k'} : own z → z ∈ S → (∀ v, Turns ν own P (S \ {z}) (k v) (k' v)) → Turns ν own P S (.draw (ν z) k) (.ask z k')
def TurnsInLaw (ν : (z : Z) → PMF (V z)) (own : Z → Prop) (P : α → Set Z → Prop) (S : Set Z) (p p' : Prog Z V α) : Prop :=
  ∃ p₀, (∀ T, lazyT ν p T = lazyT ν p₀ T) ∧ Turns ν own P S p₀ p'
def Draws : Prop := ∀ (I Q α Z σ : Type) (R : Q → Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (f f' : Prog Z V (I × σ))
  (h h' : (x : Q) → σ → Prog Z V (R x × σ)) (l l' : α → σ → Prog Z V Bool) (own : Z → Prop) (free : σ → Set Z) (Inv : σ → Prop) A,
  TurnsInLaw ν own (fun r S => Inv r.2 ∧ free r.2 ⊆ S) Set.univ f f' →
  (∀ x s, Inv s → TurnsInLaw ν own (fun r S => Inv r.2 ∧ free r.2 ⊆ S) (free s) (h x s) (h' x s)) →
  (∀ a s, Inv s → TurnsInLaw ν own (fun _ _ => True) (free s) (l a s) (l' a s)) →
  (Game.on ν f h l).chance A = (Game.on ν f' h' l').chance A

def Hops : Prop := ∀ P P' x e : ℝ, Near P P' x e →
  (0 ≤ P' + e →
      (∀ y, 0 < y → P ≤ (1 + y) * (P' + e) + (1 + 1 / y) * x ^ 2) ∧
      (P ≤ 1 → 0 ≤ x → P ≤ P' + e + 2 * x + x ^ 2)) ∧
  (∀ P₀ c, 0 ≤ c → P₀ ≤ c * P → Near P₀ (c * P') (√c * x) (c * e))

structure All : Prop where
  (passes : More.Passes) (through : More.Through) (meets : More.Meets) (marked : More.Marked) (varies : Varies)
  (blends : Blends) (entries : Entries) (parts : Parts) (activates : Activates) (plants : Plants)
  (halves : Halves) (wholes : Wholes) (draws : Draws) (hops : Hops)
end Rime.Kit
