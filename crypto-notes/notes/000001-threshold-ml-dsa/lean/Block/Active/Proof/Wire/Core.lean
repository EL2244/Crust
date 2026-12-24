import Block.Active.Statement.EngineCompiled
import Common.Channels.Proof.Par
/-! # The plan of the proof

Two games stand between the real game and the compiled one. In `midGame` the parties run as in the real game over ideal tags,
ciphertexts and tosses. In `hybGame` they run in a form of the network that gives each party only what it reads, and the matrices
to plant are drawn as they are read. -/
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
open MoulinBlock.Engine (Rest)
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G}

/-! ## The order of echoes -/
def Echo.rank : Echo → ℕ | .one => 1 | .four => 2 | .two => 3 | .three => 4 | .final => 5
/-- The next message follows `n` replies, and `k` bounds the ranks of the echoes so far. -/
inductive Shape : ℕ → ℕ → PartyProg G β → Prop
  | ret (n k a) : Shape n k (.ret a)
  | coin {n k} (m f) : (∀ i, Shape n k (f i)) → Shape n k (.coin m f)
  | draw {n k} (l f) : (∀ z, Shape n k (f z)) → Shape n k (.ask (.draw l) f)
  | send {n k} (m : Sent G) (f) : (m.echo = some .one ↔ n = 1) → (∀ e ∈ m.echo, k < Echo.rank e ∧ e ≠ .final ∧ n ≠ 0) →
      (∀ r, Shape (n + 1) (m.echo.elim k Echo.rank) (f r)) → Shape n k (.ask (.send m) f)
def Shapes : Prop := ∀ (G : Setup) (ρ : Rules G) (s : Crs G) (t : Task G) j, ρ.Ok → t.Ok →
  (∀ x, Shape 0 0 ((scene ρ s t).party j x).run) ∧ ∀ c, Shape 0 0 (newcomer (G := G) j c).run

/-- The program never sends the echo of toss 4. -/
inductive Never : PartyProg G β → Prop
  | ret (a) : Never (.ret a)
  | coin (m f) : (∀ i, Never (f i)) → Never (.coin m f)
  | draw (l f) : (∀ z, Never (f z)) → Never (.ask (.draw l) f)
  | send (m : Sent G) (f) : m.echo ≠ some .four → (∀ r, Never (f r)) → Never (.ask (.send m) f)
def Nevers : Prop := ∀ (G : Setup) (ρ : Rules G) (s : Crs G) (t : Task G) j x, ρ.Ok → t.Ok → t.to = none →
  Never ((scene ρ s t).party j x).run

/-! ## The first game -/
structure Gadgets (Γ : Suite G) where
  (named : Named Γ) (tags : Input G (Digest G) (Name G) → Option Γ.Tag)
  (sealed : Name G × Party G × Party G → Option (Dealt × Dealt)) (toss : Tosses.State Γ.plan)
def gadgets : (x : Prim Γ) → Gadgets Γ → PMF (x.Ans × Gadgets Γ)
  | .tag e i j d x, z => let y := .inl (e, i, j, between i j d, x)
    if j ∈ G.C then .pure ((z.named.read i j y).1, z) else
      (Tags.host false (.make y) z.tags).map fun r => (r.1, { z with tags := r.2 })
  | .test e j i d x t, z => let y := .inl (e, j, i, between j i d, x)
    .pure (if j ∈ G.C then (z.named.read i j y).1 = t else z.tags y = some t, z)
  | .encrypt s i j m, z => if j ∈ G.C then .pure (m + (z.named.read i j (.inr (s, i, j))).2, z) else
      (Seals.ideal (.encrypt (s, i, j) m) z.sealed).map fun r => (r.1, { z with sealed := r.2 })
  | .receive s i sum, z => (Seals.ideal (.receive (((s.1.old.erase i \ G.C).sort (· ≤ ·)).map (s, ·, i))
      (sum - ∑ j ∈ s.1.old.erase i ∩ G.C, (z.named.read i j (.inr (s, j, i))).2)) z.sealed).map fun r => (r.1, { z with sealed := r.2 })
  | .toss x, z => (Tosses.host false x z.toss).map fun r => (r.1, { z with toss := r.2 })
  | .key n i j k, z => .pure ((), { z with named := z.named.set n i j k })
variable (ρ : Rules G) (s : Crs G) (L : Limits) (K : After F α)
def mid : (x : Op F ⊕ Prim Γ) → (Parties G × K.σ) × Gadgets Γ →
    Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × (Parties G × K.σ) × Gadgets Γ)
  | .inl x, z => (fun r => (r.1.1, (r.1.2, r.2), z.2)) <$> (ofCoins (parties ρ s x z.1.1)).serve K.around z.1.2
  | .inr x, z => (fun r => (r.1, z.1, r.2)) <$> sample (gadgets x z.2)
def midGame (A : Attacker F Γ α) : Prog K.Z K.V Prop := do
  let s ← constants
  let (i, k) ← K.init
  let (a, z) ← (wired L A (i, s)).serve (mid ρ s K) ((⟨[], [], 0⟩, k), ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
  (· = true) <$> K.last a z.1.2

/-! ## The second game -/
/-- A step on the runs alone. The tag of `i₀` for a toss gets a fresh value, and the message shows the points of corrupt
receivers alone. -/
def logged (w : World G) (lead : Prop) (p : World G → Mid F (Seen G × World G)) : Mid F (Option (Said G) × World G) := do
  let r ← p ⟨w.runs, [], [], []⟩
  let c : Coins G ← Coin.unif _
  let τ := r.2.tags.head?.map fun τ => { τ with coin := if lead ∧ τ.echo ∈ [Echo.one, .two, .three] then some c else none }
  pure (r.1.map fun m => ⟨m.1, τ.map (·.echo), m.2⟩, { w with runs := r.2.runs, tags := τ.toList ++ w.tags })
def plain : (x : Op F) → World G → Mid F (x.Ans × World G)
  | .base x, w => answer ρ s (real ρ s) (.base x) w
  | .look, w => answer ρ s (real ρ s) .look w
  | .pass c v, w => answer ρ s (real ρ s) (.pass c v) w
  | .start j t W, w => logged w False (answer ρ { s with W := W } (real ρ s) (.start j t))
  | .step c r held _ y, w => do
    let some a := w.runs[c]? | pure (none, w)
    let some (e, k) := a.wait | pure (none, w)
    if (a.dg.2 = [] → r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) ∧
        ∀ n ∈ e, w.Tests a.party n a.dg then
      let (g, w) ← if e = some .four then w.four (real ρ s) a.dg else pure (0, w)
      let given := if e = some .one then if a.party ∈ a.dg.1.new then
        y + ∑ i ∈ a.dg.1.old \ G.C, (w.nearTag .one a.dg i).elim 0 (·.dealing a.party) else 0 else a.given
      let coin := if a.party ∈ a.dg.1.old ∧ e ∈ [some .one, some .two, some .three] then w.coin (e.getD .final) a.dg else (0, 0, 1, 0)
      logged w a.Leads fun w => w.settle (real ρ s) c { a with dg := (a.dg.1, r :: a.dg.2), given := given }
        (k ⟨r.body, held, given, coin, g, none⟩)
    else pure (none, { w with runs := w.runs.set c { a with wait := none } })
/-- The matrices to plant, by name. -/
abbrev Rows (_G : Setup) := ℕ × ℕ × Prop → Option Matrix
def row (a : ℕ) (j : Party G) : ℕ × ℕ × Prop := (a, G.point j - 1, j ∈ G.C)
/-- Reads the rows of slot `a` for the parties of the list, and writes them into `u` at their points. -/
def plant (a : ℕ) : List (Party G) → Matrices → Rows G → PMF (Matrices × Rows G)
  | [], u, T => .pure (u, T)
  | j :: l, u, T => (value matrix T (row a j)).bind fun y => plant a l (fun k => if G.point j = k + 1 then y.1 else u k) y.2
/-- The state of the second game: the network, the later game, the tables and the rows. -/
abbrev HybSt (Γ : Suite G) := (World G × K.σ) × Tables Γ × Rows G
/-- The value of a toss, with the part that the network gives. -/
def mix (e : Echo) (y : Option (Coins G × Coin)) (v : Coins G × Coin) : Coins G × Coin :=
  y.elim v fun y => if e = .four then (v.1, y.2) else (y.1, v.2)
set_option maxRecDepth 4000 in
/-- A late opening. -/
def late (n : Name G) (e : Echo) (i : Party G) (d : Digest G) (c : Piece × Γ.W) (z : HybSt K Γ) : Prog K.Z K.V (Piece × HybSt K Γ) := do
  let ((y, w), k) ← (ofCoins (Engine.Shared.answer ρ (fun _ => s) (real ρ s) (.coin e d) z.1.1)).serve K.around z.1.2
  let v : Coins G × Coin ← sample Γ.plan.μ; let u : Matrices ← sample Γ.plan.ν
  let a := earlier ((w.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))).take ((n.2 i).elim id id)) + 1
  let (u, T) ← sample (if e = .two then plant (a % (L.tries + 1)) (n.1.new.sort (· ≤ ·)) u z.2.2 else .pure (u, z.2.2))
  (fun r => (r.1, (w, k), { z.2.1 with toss := r.2 }, T)) <$> sample (Tosses.opening (P := Γ.plan) (n, e) i d c
    (mix e y v) u z.2.1.toss)
/-- The simulated primitives that make no move in the network. -/
def tables : (x : Prim Γ) → Tables Γ → PMF (x.Ans × Tables Γ)
  | .tag e i j d x, z => let y := .inl (e, i, j, between i j d, x)
    if j ∈ G.C then .pure ((z.named.read i j y).1, z) else
      (Tags.host false (.make y) z.tags).map fun r => (r.1, { z with tags := r.2 })
  | .test e j i d x t, z => let y := .inl (e, j, i, between j i d, x)
    .pure (if j ∈ G.C then (z.named.read i j y).1 = t else z.tags y = some t, z)
  | .encrypt s i j m, z => if j ∈ G.C then .pure (m + (z.named.read i j (.inr (s, i, j))).2, z) else
      (value (unif _) z.sealed (s, i, j)).map fun r => (r.1, { z with sealed := r.2 })
  | .receive s i sum, z => .pure (sum - ∑ j ∈ s.1.old.erase i,
      if j ∈ G.C then (z.named.read i j (.inr (s, j, i))).2 else (z.sealed (s, j, i)).getD 0, z)
  | .key n i j k, z => .pure ((), { z with named := z.named.set n i j k })
  | .toss x, z => (Tosses.host false x z.toss).map fun r => (r.1, { z with toss := r.2 })
/-- The matrices of a task, read from the rows of the slot that it cites. -/
def cited (t : Task G) (T : Rows G) : PMF ((Party G → Matrix) × Rows G) := match t.kind with
  | .make c => if c = L.first then .pure (s.W, T) else (plant (0 % (L.tries + 1)) ((G.on c).sort (· ≤ ·)) 0 T).map fun y =>
    (fun j => if j ∈ G.on c then nth y.1 (G.point j - 1) else s.W j, y.2)
  | .batch _ home no _ | .hand _ home no _ => (plant (no % (L.tries + 1)) ((G.on home).sort (· ≤ ·)) 0 T).map fun y =>
    (fun j => if j ∈ G.on home then nth y.1 (G.point j - 1) else s.W j, y.2)
def hyb : (x : Op F ⊕ Prim Γ) → HybSt K Γ → Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × HybSt K Γ)
  | .inl (.start j t _), z => sample (cited s L t z.2.2) >>= fun y =>
    (fun r => (r.1.1, (r.1.2, r.2), z.2.1, y.2)) <$> (ofCoins (plain ρ s (.start j t y.1) z.1.1)).serve K.around z.1.2
  | .inl x, z => (fun r => (r.1.1, (r.1.2, r.2), z.2)) <$> (ofCoins (plain ρ s x z.1.1)).serve K.around z.1.2
  | .inr (.toss (.reveal (n, e) i d)), z => match z.2.1.toss.vowed ((n, e), i) with
    | some (c, none) => late ρ s L K n e i d c z
    | _ => (fun r => (r.1, z.1, r.2, z.2.2)) <$> sample (tables (.toss (.reveal (n, e) i d)) z.2.1)
  | .inr x, z => (fun r => (r.1, z.1, r.2, z.2.2)) <$> sample (tables x z.2.1)
def hybGame (A : Attacker F Γ α) : Prog K.Z K.V Prop := do
  let s₀ : Crs G ← draws crs; let c : Matrices ← sample (each 128 fun _ => matrix)
  let s : Crs G := { s₀ with W := fun j => nth c (G.point j - 1) }
  let (i, k) ← K.init
  let (a, z) ← (wired L A (i, s)).serve (hyb ρ s L K)
    ((⟨[], [], [], []⟩, k), ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩, fun y =>
      if y.1 = 0 ∧ (y.2.2 ↔ Marked L G y.2.1) then some (nth c y.2.1) else none)
  (· = true) <$> K.last a z.1.2

/-! ## The steps -/
/-- From the real game to ideal tags, ciphertexts and tosses. -/
def Reals : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (K : After F α) (ρ : Rules G) (Γ : Suite G) (L : Limits)
  (A : Attacker F Γ α) n q, Bounded A n q → chance ρ L K A ≤ (Env.random K.ν).Pr (midGame ρ L K A) + cost ρ L K A n q
/-- Fresh rows at distinct points leave the distribution of the matrices as it is. -/
def Plants : Prop := ∀ (G : Setup) (a : ℕ) (l : List (Party G)) (T : Rows G), (l.map (row a)).Nodup → (∀ j ∈ l, T (row a j) = none) →
  ∀ f : Matrices → ENNReal, mean (each 128 fun _ => matrix) (fun u => mean (plant a l u T) fun r => f r.1) =
    mean (each 128 fun _ => matrix) f
/-- The middle step. -/
def Middle : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (Γ : Suite G) (L : Limits)
  (A : Attacker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Bounded A n q →
  (Env.random K.ν).Pr (midGame ρ L (K.after ρ.lay) A) ≤ (Env.random K.ν).Pr (hybGame ρ L (K.after ρ.lay) A)
/-- From the second game to the network. -/
def Ideals : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (Γ : Suite G) (L : Limits)
  (A : Attacker K.face Γ α), G.Ok → ρ.Ok →
  (Env.random K.ν).Pr (hybGame ρ L (K.after ρ.lay) A) ≤ (Engine.Shared.game (naming L G) ρ (K.after ρ.lay)).chance (compile L A)
theorem compiles_of (h₁ : Reals) (h₂ : Middle) (h₃ : Ideals) : Compiles := fun G α K ρ Γ L A n q hG hρ hK hA =>
  (h₁ G α _ _ ρ Γ L A n q hA).trans (add_le_add_left ((h₂ G α K ρ Γ L A n q hG hρ hK hA).trans (h₃ G α K ρ Γ L A hG hρ)) _)
theorem realizes_of (h : Compiles) (hN : Names) (hE : Engine.ClaimSharedDrawn) : Realizes := fun G α K D ρ Γ L A n q hG hρ hK hA hD =>
  (h G α K ρ Γ L A n q hG hρ hK hA).trans (add_le_add_left (hE G α K D ρ _ _ hG (hN G L hG) hρ hD) _)
end MoulinBlock.EngineWire
