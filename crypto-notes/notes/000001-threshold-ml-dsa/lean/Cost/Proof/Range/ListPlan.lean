import Cost.Proof.Range.SeedJoin
import Cost.Proof.Range.Real
import Cost.Statement.RangeLists
/-! # Lists and digests on the machine: the parts of the proof -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open Circuit Shape
variable {F : Form} {G : Setting} {X : Full.Dealing G}

/-! ## Settings -/
/-- The sizes of a pool, with a name for each digest. -/
abbrev Pool.form (P : Pool) : Form := { P.toForm with U := 256 ^ 64, C := {i | i.val < P.toForm.G.f}, pre := [] }
class Sound (P : Pool) : Prop where out : P.Ok
instance {P : Pool} [h : Sound P] : Roomy P.form := ⟨let ⟨⟨a, b, c, _, d, e, f, g, i, _⟩, _⟩ := h.out; ⟨a, b, c, (by norm_num : 256 ^ 64 ≤ 2 ^ 512), d, e, f, g, i, Nat.zero_le _⟩⟩
variable {P : Pool}
/-- The setting of the game below, and that of the steps of a session with the corrupt places `S`. -/
abbrev Pool.inner (P : Pool) : View P.form := ⟨P.form.C, blank, fun pk _ => pk.encode, some [], fun pk _ => ((List.append_nil _).trans (List.nil_append pk.encode)).symm⟩
abbrev Pool.at (P : Pool) (κ : Fin P.G.U) (S : Finset (Party P.G)) : View P.form :=
  ⟨(P.B.inner κ S).bad, blank, fun pk _ => pk.encode ++ P.B.code (P.B.inner κ S), some (P.B.code (P.B.inner κ S)), fun pk _ => congrArg (· ++ P.B.code (P.B.inner κ S)) (List.nil_append pk.encode).symm⟩
example : P.inner.G = RangeKeys.Lists.bare (RangeKeys.Lists.bare P.G) := rfl
example (κ S) : (P.at κ S).G = (P.B.inner κ S).on := rfl
abbrev Pool.cut (P : Pool) [h : Sound P] : Cut P.G := Hashed.Plain.cut P.G (h.out.1.2.2.1.trans (by decide))
abbrev Pool.first (P : Pool) : Fin P.G.f ↪ Party P.G := Hashed.Plain.first P.toForm.G

/-! ## The game with seeds, on true coins -/
instance : Data (Full.Point G X) := ⟨fun
  | .h x => code (0, x) | .g e op => code (1, e, op) | .draw e σ => code (2, e, σ) | .seed e => code (3, e) | .coef e => code (4, e) | .mask κ i => code (5, κ, i)⟩
instance [Data X.Bits] : ∀ z : Full.Point G X, Data z.Ans := fun z => by cases z <;> infer_instance
/-- The oracles of that game: `H` at `γ`, `G` for `α`, `G_draw` for `δ`, and coins for `β`. -/
def fullPort (G : Setting) (X : Full.Dealing G) [Data X.Bits] (γ α δ β : ℕ) : Port (Full.Point G X) Full.Point.Ans where
  call x u := u = .inl (code x)
  reply _ r w := w = code r
  fee | .h x => toll γ (code (0, x)).size | .g .. => α | .draw .. => δ | _ => β
/-- The coins of a lot from its seed, by the specification's sampler. -/
def RouteCode (F : Form) : Prop := Made (2 ^ 16) fun c => ∀ (V : View F) k γ α δ β u,
  Vias lib 0 (dotPort V.G (γ + 2 ^ 11) (α + 2 ^ 11) (δ + 2 * β + 2 ^ 31)) (fullPort V.G (dealing V.G F.r k) γ α δ β) u Full.route c
def fullState (W : ℕ) : Rep (Full.State G) := fun s w => state W s.1 w.fst ∧ asSet s.2 w.snd
/-- The steps for a request in a session, if a lot costs `φ` and a coin `β`. -/
def turnFee (F : Form) (W γ φ β : ℕ) : Turn G X → ℕ
  | .ask _ x => (lots F x + 2 ^ 8) * φ + dealt' F x * (φ + 2 ^ 36) + 4 * toll (γ + 2 ^ 13) (W + 2 ^ 15) + 2 ^ 42 + 2 ^ 12 * W
  | .seeds _ => F.N * F.Λ * (β + 2 ^ 23) + 2 ^ 40 | _ => F.Λ * (φ + (β + 2 ^ 33)) + β + 2 ^ 30 + 2 ^ 6 * W
/-- The host of that game on a request, for all views. On (the code of (κ, request), the context, the state). -/
def FullCode (F : Form) : Prop := ∀ k ≤ 16, Made (2 ^ 19) fun c => ∀ (V : View F) [Data V.Γ.Sig] sk W γ α δ β a u s w κ (t : Turn V.G (dealing V.G F.r k)),
  Seeds.Neat (t.move κ) → (code t).size ≤ W → ctx V a u → fullState W s w → Ex lib 0 (fullPort V.G (dealing V.G F.r k) γ α δ β) (pair (code (κ, t)) (pair u w))
    (Full.host a sk (t.move κ) s) (both (sized (wide F)) (fullState W)) c (turnFee F W γ (α + δ + 2 * β + 2 ^ 32) β t)

/-! ## The layer for lists and names -/
abbrev Down (P : Pool) := Full.Move P.inner.G (dealing P.inner.G P.r P.k)
/-- The replies to dealings below, by pointer. -/
def noted : Rep (RangeKeys.Lists.Notes (RangeKeys.Lists.bare P.G)) := fun n w => table asCode (fun e : Fin P.G.U × Party P.G => n e.1 e.2) w
/-- The moves below that cost as a dealing or as the spare lots do. -/
def heavy : Down P → Bool | .base (.ask _ _ .spares) | .base (.ask _ _ .deal) | .base (.ask _ _ (.take _)) | .seeds .. => true | _ => false
/-- The port of moves below, where a move takes `f` steps, `f'` more if it is heavy and `f''` more for seeds, a query of `H` pays at `γ`, of `G` `α` and of `G_draw` `δ`. -/
abbrev downPort (P : Pool) {Z : Type} [Data Z] (V : Z → Type) [∀ z, Data (V z)] (W f f' f'' γ α δ : ℕ) (ζ : Z → ℕ) (Γ : ℕ) : Port (Down P ⊕ Z) (Two Full.Move.Reply V) :=
  movePort V Full.Move.isHash (fun y => Seeds.Fit W y ∧ ∀ i m, y ≠ .base (.sign i m)) (fun y r => ∀ x, (e : y = .base x) → Shows x (e ▸ r :)) (wide P.form) (fun y => f + (if heavy y then f' else 0) + if Seeds.isSeeds y then f'' else 0)
    (fun | .base (.hash x) => toll γ (code (0, x)).size | .draw .. => δ | _ => α) ζ Γ
/-- The points that a forger draws and keeps, and a port on which no other point is called. -/
def Coin : Full.Point G X → Prop | .seed _ | .coef _ | .mask .. => True | _ => False
def narrowed {Q Z : Type} {R : Q ⊕ Z → Type} (J : Port (Q ⊕ Z) R) (p : Z → Prop) : Port (Q ⊕ Z) R := { J with call := fun x u => J.call x u ∧ ∀ z, x = .inr z → p z }
/-- One request in a session, as the forger for lists plays it. On (the code of (κ, S, request), the context, the state, the notes). It makes at most
`N + 3` moves below, of which at most one is heavy unless it is charged here. -/
def TurnCode (P : Pool) : Prop := Made (2 ^ 22) fun c => ∀ W f f' f'' γ α δ β Γ a u κ S s w n v (t : Hashed.Steps P.B P.X κ S), Seeds.Neat (t.move κ) → (code t).size ≤ W →
  (P.B.inner κ S).Sound → ctx (P.at κ S) a u → fullState W s w → noted n v →
  Ex lib 0 (narrowed (downPort P (Full.Point.Ans (G := RangeKeys.Lists.bare P.G) (X := bareDealing P.X)) (W + 2 ^ 23) f f' f'' γ α δ (fun _ => β) Γ) Coin) (pair (code (κ, S, t)) (pair u (pair w v)))
    (RangeKeys.Lists.playTurn (P.B.inner κ S) P.first a κ s n t) (fun y z => both (sized (wide P.form)) (fullState W) y.1 z.fst ∧ noted y.2 z.snd) c
    (turnFee P.form W γ (α + δ + 2 * β + 2 ^ 33) β t + P.Λ * (α + δ + 2 * β + 2 ^ 33) + (P.N + 3) * (f + 2 ^ 32 + 2 ^ 6 * W + Γ) + f' +
      match t with | .seeds _ => f'' | _ => 0)
/-- The points of the functions for names, under the codes that they have among the further oracles. -/
inductive Spots (P : Pool) | first (x : Name P.B) | pad (session : Bool) (r : Fin (2 ^ (512 - P.N)))
abbrev Spots.Ans : Spots P → Type | first _ => Fin (2 ^ (512 - P.N)) | pad .. => Bits P.G
def Spots.law : (z : Spots P) → PMF z.Ans | first _ => unif _ | pad .. => unif _
instance : Data (Spots P) := ⟨fun | .first x => code (5, x) | .pad j r => code (6, j, r)⟩
instance : ∀ z : Spots P, Data z.Ans := fun z => by cases z <;> infer_instance
abbrev Lower (P : Pool) := Two (Full.Move.Reply (G := P.inner.G) (X := dealing P.inner.G P.r P.k)) (Spots.Ans (P := P))
variable [Sound P]
def spot : (x : Hashed.Lazy.Down P.X ⊕ Hashed.Lazy.Spot P.cut P.B) → Prog (Down P ⊕ Spots P) (Lower P) (Two Full.Move.Reply (Hashed.Lazy.Spot.Ans P.cut) x)
  | .inl y => call (R := Lower P) (.inl y) | .inr (.inl x) => call (R := Lower P) (.inr (.first x))
  | .inr (.inr (.inl r)) => call (R := Lower P) (.inr (.pad false r)) | .inr (.inr (.inr r)) => call (R := Lower P) (.inr (.pad true r))
abbrev spotPort (P : Pool) (W f f' f'' γ α δ Γ : ℕ) := downPort P (Spots.Ans (P := P)) W f f' f'' γ α δ (fun z => toll γ (code z).size) Γ
/-- The digest at a name, on its code. -/
def NameCode (P : Pool) [Sound P] : Prop := Made (2 ^ 16) fun c => ∀ W f f' f'' γ α δ Γ (x : Name P.B), Ex lib 0 (spotPort P W f f' f'' γ α δ Γ) (code x)
  ((Hashed.Lazy.answers (X := P.X) P.cut x).via spot) asCode c (toll γ ((code x).size + 16) + 4 * γ + 4 * (code x).size + 2 ^ 19)
abbrev Ring (P : Pool) := Fin P.size → (stock P.L).PK × (stock P.L).SK
abbrev Kept (P : Pool) := ((Rho × Mat) × Ring P) × Hashed.Lazy.Held P.B P.X
/-- The layer `toLate`, with the relation `S` on its states. -/
def late (S : Rep (Kept P)) : Plays ((Rho × Mat) × (Fin P.B.n → P.G.Γ.PK)) (Hashed.Move P.B P.X) Hashed.Move.Reply (Hashed.Forgery P.B)
    ((Rho × Mat) × Keys P.inner.G) (Down P ⊕ Spots P) (Lower P) (Forgery P.inner.G) where
  σ := Kept P
  first i := (fun k => ((i.1, fun j => (k j).1), (i.1, k), ⟨⟨fun _ => none, []⟩, fun _ => (.empty, ∅), fun _ _ => none, fun _ => none⟩)) <$>
    (each P.size fun _ => Hashed.Lazy.passH P.cut (stock P.L).keygen).via spot
  host x s := (fun y => (y.1, s.1, y.2)) <$> (Hashed.Lazy.acts P.cut P.first s.1.1 (fun j => (s.1.2 j).2) x s.2).via spot
  last f _ := pure ⟨f.pk, [], f.who, fun _ => (), f.msg, f.sigs⟩
  S := S
def Fit (W : ℕ) (y : Hashed.Move P.B P.X) : Prop := Neat y ∧ (code y).size ≤ W
abbrev roomy (P : Pool) : ℕ := ((P.N + 1) * (P.Λ + 2) + 2 * P.size + 1) * 2 ^ 18
/-- The steps of a move of the layer or of the forger, beside the moves below. -/
def moveFee (P : Pool) (W γ α δ : ℕ) : ℕ := (P.N + 2) * P.Λ * (α + δ + 2 ^ 34) + P.Λ * 2 ^ 37 + 2 ^ 8 * (α + δ) + 2 ^ 44 + signFee (γ + 2 ^ 12) P.L (W + 2 ^ 15) + 2 ^ 4 * toll (γ + 2 ^ 14) (W + 2 ^ 15) + 2 ^ 13 * W
def LateCode (P : Pool) [Sound P] : Prop := ∃ (S : ℕ → Rep (Kept P)) (N : Reduction), N.size ≤ 2 ^ 23 ∧ ∀ W f f' f'' γ α δ,
  Over (spotPort P (W + 2 ^ 23) f f' f'' γ α δ) N (late (S W)) Hashed.Move.isHash (Fit W) (fun _ _ => True) (known (num 0)) ⟨P.size * 2 ^ 30 + 2 ^ 24, roomy P, 0, 0⟩ (P.N + 3)
    (fun y => moveFee P W γ α δ + (P.N + 3) * (f + 2 ^ 33 + 2 ^ 7 * W) + f' + if isSeeds y then f'' else 0) (fun _ => 200) (fun a x => x.sigs = a.sigs ∧ (code x).size ≤ (code a).size) fun _ => 0
/-- With the functions for names aside, the layer is `toLate`. -/
def LateLaw (P : Pool) [Sound P] : Prop := ∀ S (A : Hashed.Adversary P.B P.X) i,
  Ladder.Same (Hashed.Lazy.toLate P.cut P.first A i) (aside (V := Full.Move.Reply) Spots.law ((late S).run A i))

/-! ## The forger -/
/-- On (the code of a query, the state): the query goes on under its tag below. -/
def forgerAns : Code := .comp .ask (.pair (.num 0) (.ite (.comp .fst .fst) (.pair (.num 1) (.pair (.ite (ap .eq (.comp .fst .fst) (.num 1)) (.num 1)
  (ap .add (.comp .fst .fst) (.num 1))) (.comp .snd .fst))) .fst))
def queryFees (g : ℕ) (y : Val) : ℕ := toll g (y.size + 16) + 7 * y.size + if y.fst = num 0 then 2 ^ 16 + 64 else 2 ^ 18 + if y.fst = num 2 then 1484 * g else if y.fst = num 1 then 66 * g else 4 * g
/-- An output whose list is not sound loses, so its list may be emptied. Then each identity has one place at most. -/
def tidy {G : Setting} {B : Book G} (f : Hashed.Forgery B) : Hashed.Forgery B := if f.L.Sound then f else { f with L := (fun _ => none, []) }
def tidied {G : Setting} {B : Book G} {X : Full.Dealing G} (A : Hashed.Adversary B X) : Hashed.Adversary B X := fun i => tidy <$> A i
def ForgerCert (P : Pool) : Prop := ∀ j : Fin P.size, ∃ M : Reduction, M.size ≤ 2 ^ 22 ∧ M.ans = forgerAns ∧ ∀ g W,
  ∃ U : Plays ((Rho × Mat) × (Fin P.B.n → P.G.Γ.PK)) (Hashed.Move P.B P.X) Hashed.Move.Reply (Hashed.Forgery P.B) Instance _ (Signs P) (Bytes × Sig),
    (∀ ζ, Monotone ζ → Cert (wireAt (2 ^ 21) (Signs P) g (signed g ζ)) M U Hashed.Move.isHash (Fit W) (fun _ _ => True) (known (num 0)) ⟨P.size * 2 ^ 30 + 2 ^ 24, roomy P, 2 ^ 21, 0⟩
      (fun _ => moveFee P W (2 * g + 2 ^ 11) (64 * g + 2 ^ 12) (1483 * g + 2 ^ 12) + ζ (W + 2 ^ 15)) (fun y => queryFees g (code y))
      (fun f => 2 ^ 24 + toll g ((code f).size + 320) + 2 ^ 6 * (code f).size) fun _ => 0) ∧
    ∀ A, (stock P.L).euf World.rom.env (Hashed.toEuf (tidied A) j) ≤ (World.romWith (Most.law (P := P))).euf65 false P.L (U.run A)

/-! ## The queries -/
def spotted : (z : Spots P) → Prog (Bytes ⊕ Most P) (Plain P) z.Ans
  | .first x => call (R := Plain P) (.inr (.first x)) | .pad j r => call (R := Plain P) (.inr (.pad j r))
abbrev Beneath (P : Pool) (I' α' : Type) := Plays ((Rho × Mat) × Keys P.inner.G) (Down P) Full.Move.Reply (Forgery P.inner.G) I' _ (Plain P) α'
/-- The bits that the copies hold and that a move writes, as the claim states them. -/
abbrev Holding (P : Pool) (E : Library) (M : Reduction) (φ : Shape) (room : ℕ) (x : Seeds.Caps) (s : Val) : Prop :=
  Stays (Plain P) E (2 ^ 21) (room + (P.most * P.N * P.Λ + 1) * 2 ^ 23) (fun _ => ((P.N + 2) * P.Λ + 2 ^ 8) * 2 ^ 33) M φ
    {y : Hashed.Move P.B P.X | ¬ y.isHash ∧ (code y).size ≤ x.w ∧ Neat y} s
/-- The routine for queries over a routine `ans` for the queries below. -/
def QueryCode (P : Pool) [Sound P] : Prop := ∃ routine : Code → Code,
  (∀ ans, (routine ans).size ≤ 3 * ans.size + 2 ^ 18 ∧ (ans.simple → (routine ans).simple) ∧ (Cost.Plain anyCall ans 2 → Cost.Plain anyCall (routine ans) 3)) ∧
  (∀ g (I' α' : Type) (B : Beneath P I' α') ans s u w (y : Hashed.Move P.B P.X), y.isHash → (∀ x : Down P, x.isHash → ∃ p, B.host x s = (·, s) <$> p ∧
      Ex lib 0 (wireAt (2 ^ 21) (Plain P) g (longest g)) (pair (code x) w) p (sized (2 ^ 21)) ans (Seeds.queryFees g (code x))) →
    ∃ p, ((Hashed.Lazy.reads P.cut () y).via spot).serve (B.mid spotted) s = (·, s) <$> p ∧
      Ex lib 0 (wireAt (2 ^ 21) (Plain P) g (longest g)) (pair (code y) (pair u w)) p (sized (2 ^ 21)) (routine ans) (queryFees g (code y))) ∧
  (∀ g E M x u v w, M.ans = routine (Seeds.seedAns tableAns .ask) → Laid P.inner.G w → ((Seeds.atop (tables P.r.b)).fill (pair v w)).Holds (pair v w) →
    Quickly P (Plain P) g E M (pair u (pair v w)) → Holding P E M (under (tables P.r.b)) ((P.n + 1) * cellBits) x (pair u (pair v w)) → Reads P (Plain P) g E M x (pair u (pair v w))) ∧
  (∀ g E M x u v w, M.ans = routine (Seeds.seedAns plainAns .ask) → ((Seeds.atop (known (num 0))).fill (pair v w)).Holds (pair v w) →
    Quickly P (Plain P) g E M (pair u (pair v w)) → Holding P E M (under (known (num 0))) 0 x (pair u (pair v w)) → Moves P (Plain P) g E M x (pair u (pair v w))) ∧
  ∀ g E (M : Reduction) s, M.ans = forgerAns → Passes g E M s

/-! ## The bound -/
/-- The forger in the first game. -/
abbrev start (A : Hashed.Adversary P.B P.X) : RangeKeys.Adversary P.inner.G := Hashed.Lazy.start P.cut P.first A
open RangeKeys.Lists (liftFew sent toRank) in
/-- The bound of `Hashed.Lazy.Unforgeable`, at the solvers that the programs for one signer play. -/
def Bounded (P : Pool) [Sound P] : Prop := ∀ (A : Hashed.Adversary P.B P.X) n m (v : Rules), Hashed.Asks A n m → v.Bounds Hashed.Move.isHash A → Hashed.Lazy.NotNegative v →
  let v' := (v.under (max · 1) (P.B.added (2 * P.L + 4) n)).under id ((Hashed.pool P.B fun _ => ∅).added 0 (n + 2))
  let c := P.inner.G.extra 0 (sent P.G (n + 2)) m
  Hashed.chance A ≤ Hashed.forged A + (v.collide 1 (2 * (n + 2)) (1 / 2 ^ 512) + 2 * v.factor 1 (n + 2) (2 ^ (512 - P.N) : ℕ)) +
    liftFew v' 0 0 ((if m ≤ 1 then 0 else World.rom.msis65 (toMsis (start A))) + liftFew v' c (v'.collide 2 c (1 / 2 ^ 512) + v'.factor 1 c (2 ^ 512)) (∑ j ∈ range P.most,
      (v'.set 2 (4 * P.n + 8 * m + 4 + c) P.n (P.n * (16 / 2 ^ 1000)) + 1.004 * (World.rom.mlwe65 (Short.keyProg P.r.widths (toRank (G := P.inner.G) P.first (start A) j)) +
        World.rom.stmsis65 (Short.sisOn (Short.hintLaw P.r.widths) (toRank (G := P.inner.G) P.first (start A) j)) + 1 / 2 ^ 199))))
end Cost.Range.Lists
