import Moulin.Engine.Simulator
import Moulin.Proof.Games.Eng.Spec
import Moulin.Proof.Stock.Plan
open Common Common.Coin Shared.Circuit.Stock
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α σ ι : Type}

/-- The ideal distribution, or that of the table sampler. -/
def Dist.pmf (exact : Bool) (l : Dist) : PMF ℤ := if exact then gauss l.aim.1 l.aim.2 else lawH 0 l.built
/-- All that surrounds one run: it takes each message and gives the reply. -/
abbrev Network (G : Setup) (σ : Type) := Sent G → σ → PMF (Got G × σ)
/-- The distribution of a party's result beside `h`, with exact draws or with the table samplers. -/
def flows (exact : Bool) (h : Network G σ) : PartyProg G α → σ → PMF (α × σ)
  | .ret a, s => .pure (a, s)
  | .coin n k, s => (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => flows exact h (k i) s
  | .ask (.draw l) k, s => (l.pmf exact).bind fun z => flows exact h (k z) s
  | .ask (.send m) k, s => (h m s).bind fun r => flows exact h (k r.1) r.2
/-- The distribution of a program that sends no message. -/
def lawD (exact : Bool) (p : PartyProg G α) : PMF α :=
  (flows exact (fun _ _ => .pure (⟨{}, 0, 0, (0, 0, 1, 0), 0, none⟩, ())) p ()).map (·.1)
def worth (exact : Bool) (h : Network G σ) (p : Steps G α) (s : σ) (g : α → σ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (flows exact h p.run s) fun r => r.1.elim 0 (g · r.2)
def Dom (c e : ℝ≥0∞) (p p' : Steps G α) : Prop := ∀ (σ : Type) (h : Network G σ) (s : σ) (g : α → σ → ℝ≥0∞),
  (∀ a s, g a s ≤ 1) → worth true h p s g ≤ c * worth true h p' s g + e
/-- The sums of the first round, the party's first message, and the part of the reply that serves the proof. -/
abbrev Log (G : Setup) := (Field G → O) × (Field G → O) × Option (O × O)
/-- The steps `p`, where the first round is noted and the first three tosses return the party's own value, as in the game. -/
def logged (p : Steps G α) : PartyProg G (Option α × Option (Log G)) := p.run.serve (fun
  | .draw l, u => (·, u) <$> draw l
  | .send m, u => (fun r : Got G => ({ r with coin := if m.echo = some .one ∨ m.echo = some .two ∨ m.echo = some .three then m.coin.getD r.coin else r.coin },
      u <|> some (r.body.ring, m.body.ring, r.rest))) <$>
    Coin.call (Port.send m)) none
/-- A program for the party `i₀`. -/
abbrev Code (G : Setup) := Scene G → Party G → FirstDraws G → Steps G (Kept G)
def Scene.run (D : Scene G) (j : Party G) (own : Code G) : Steps G (Kept G) := OptionT.mk <|
  (fun r => r.1.filter fun kept => ∃ y ∈ r.2, D.Sound y.1 y.2.1 y.2.2 kept) <$> logged do own D j (← drawn j)
/-- The matrices `Ae` and `W` lie in their subring. -/
def Crs.Rings (s : Crs G) : Prop := (∀ i e, In 16 (s.Ae i e)) ∧ ∀ j g e, In 16 (s.W j g e)
/-- The scene at the start of a run whose first honest party is `j`. -/
def Scene.Ok (D : Scene G) (j : Party G) : Prop := G.Ok ∧ D.t.Ok ∧ D.L.Fits D.t ∧ (honest D.t.old).head? = some j ∧
  D = ⟨D.s, D.t, D.L, 0, 0, 0, 0⟩ ∧ D.s.Rings

def hard (d : ℕ) : PartyProg G O := elt d (draw (.around 3.2 0))
def coveredReal : Code G := fun D j x => do
  let v : Fin 86 → O ← family fun i => hard (G := G) (if i.val < 2 then 1 else 128)
  D.covered (fun | .line .ca => D.plain (coverW v 0) .ca + coverE (G := G) v 0 .ca | .cm g => D.hide (coverW v 0) g
                   | .line (.cb g) => D.plain (coverW v 0) (.cb g) + coverE (G := G) v 0 (.cb g) | _ => 0) j x
def coveredFlat : Code G := fun D j x => do
  let u : Field G → O ← (flat : PartyProg G _)
  D.covered (fun | .line .ca => u (.line .ca) | .cm g => u (.cm g) | .line (.cb g) => u (.line (.cb g)) | _ => 0) j x
def staged (n : ℕ) : Code G := fun D j x => do
  let (w, e) ← secrets j (.around 3.2 0)
  let e0 : Fin 1 → O ← family fun _ => hard (G := G) 1; let e1 : Fin 1 → O ← family fun _ => hard (G := G) 1
  let nz : Fin 176 → O ← family fun _ => hard (G := G) 1
  let u : Field G → O ← (flat : PartyProg G _)
  D.formed (fun
    | .line (.ua i c) => if n < 1 then D.plain w (.ua i c) + e (.ua i c) else if i = j then u (.line (.ua i c)) else 0
    | .line (.ub g) => if n < 1 then D.plain w (.ub g) + e (.ub g) else u (.line (.ub g))
    | .kb r => if n < 2 then Γ • (w .sk) - D.s.ka r * w .uk + e1 r else u (.kb r)
    | .ka r => if n < 3 then D.s.ka r * w .sk + e0 r else u (.ka r)
    | .ct k => if n < 3 then D.s.a k * w .sk + (Moulin.P : ℤ) • nz k else u (.ct k) | _ => 0) j x
/-- The probability, on the string `s`, that an honest party's keys or phases are too long. -/
def long (exact : Bool) (s : Crs G) : ℝ≥0∞ := mean (lawD (G := G) exact do
    let v : Fin 4 → O ← family fun _ => elt 1 (draw .small)
    let nz : Fin 176 → O ← family fun _ => elt 1 (draw (.wide 16 9062201101803))
    pure (v, fun k => nz k - cen π0 (pos Q (s.a k * v 0 + nz k)))) fun r =>
  if (len2 r.2 : ℝ) ≤ (2 ^ (59.05 : ℝ)) ^ 2 ∧ len2 r.1 ≤ 1120 ^ 2 then 0 else 1
def spill (c : Coin3) : ℝ≥0∞ := mean (lawD (G := G) true (family fun _ : Fin 4 => elt 1 (draw .small))) fun v =>
  if ∀ r : Fin 1, size (challenge c * (v 0 * (v 0))) ≤ 17 * 2 ^ 15 ∧
    size (challenge c * (nth v (3 + r) * v 0 + nth v (2 + r) * v 1)) ≤ 17 * 2 ^ 15 then 0 else 1
def pow2 (e : ℝ) : ℝ≥0∞ := .ofReal (2 ^ e)
def grow (e : ℝ) : ℝ≥0∞ := .ofReal (Real.exp (2 ^ e))

def Tails : Prop := ∀ G : Setup, (∀ exact, mean (lawH 0 (crs (G := G))) (long exact) ≤ 3 * pow2 (-138)) ∧
  ∀ c, spill (G := G) c ≤ pow2 (-139)
inductive Asked (G : Setup) (ι : Type)
  | port (x : Port G) | hint (j : ℕ) (l : Dist) (m : ℕ) (d' : Fin m → ℕ) (f : (ι → O) → Fin m → O)
abbrev Asked.Reply : Asked G ι → Type | .port x => x.Reply | .hint _ _ m .. => Fin m → O
def Proper [Fintype ι] (d : ι → ℕ) (a : ℕ) (μ : List ℝ) : Coin.Prog (Asked G ι) Asked.Reply α → List ℕ → ℕ → Prop
  | .ret _, _, _ => True
  | .coin _ k, used, n => ∀ i, Proper d a μ (k i) used n
  | .ask (.port _) k, used, n => ∀ r, Proper d a μ (k r) used n
  | .ask (.hint j l _ d' f) k, used, n => j < μ.length ∧ j ∉ used ∧ l.aim.2 = 0 ∧ 3 ≤ l.aim.1 ∧ l.aim.1 ≤ 2 ^ 150 ∧
    (∀ r, d' r ∣ 16384) ∧ ∑ r, 16384 / d' r ≤ n ∧
    (∀ x y : Coord d → ℤ, f (build (x + y)) = f (build x) + f (build y)) ∧ (∀ x : Coord d → ℤ, ∀ r, In (d' r) (f (build x) r)) ∧
    (∀ x : Coord d → ℤ, a ^ 2 * (len2 (f (build x)) : ℝ) ≤ μ.getD j 0 * (l.aim.1 ^ 2 - 6.25) * ∑ k, (x k : ℝ) ^ 2) ∧
    ∀ r, Proper d a μ (k r) (j :: used) (n - ∑ r, 16384 / d' r)
def hintsOn (x : ι → O) (p : Coin.Prog (Asked G ι) Asked.Reply (Option α)) : Steps G α := OptionT.mk <| Prod.fst <$> p.serve (fun
  | .port y, _ => (·, ()) <$> Coin.call y
  | .hint _ l _ d' f, _ => (fun g => (f x + g, ())) <$> family fun r => elt (d' r) (draw l)) ()
def hintsFrom [Fintype ι] {d : ι → ℕ} (h : Hidden d) (p : Coin.Prog (Asked G ι) Asked.Reply (Option α)) : Steps G α :=
  OptionT.mk <| Prod.fst <$> p.serve (fun
  | .port y, _ => (·, ()) <$> Coin.call y
  | .hint j l _ d' f, _ => (fun g => (g.getD 0, ())) <$> (h.hint j l d' f).run) ()
def lossH (n m : ℕ) (v : ℝ) : ℝ := let δ := Shared.Games.Engine.delta; let s2 := √(v - 3.2 ^ 2); let s3 := 3.2 * s2 / √v
  ((1 + δ 2.5) / (1 - δ 2.5)) ^ m * (1 + 2 ^ (-1000 : ℝ)) ^ (n + m) *
    ((1 + δ √v) ^ 2 * (1 + δ 3.2) * (1 + δ s2) / ((1 - δ √v) ^ 2 * (1 - δ s2) * (1 - δ s3))) ^ n
def Hints : Prop := ∀ (G : Setup) (ι α : Type) [Fintype ι] (d : ι → ℕ) (a : ℕ) (l : Dist) (μ : List ℝ) (m : ℕ)
  (p : (ι → O) → Coin.Prog (Asked G ι) Asked.Reply (Option α)), (∀ i, d i ∣ 16384) → 0 < a → l.aim.2 = 0 → 0 < l.aim.1 →
  μ.length ≤ 4 → (∀ x ∈ μ, 2 ^ (-20 : ℝ) ≤ x ∧ x ≤ 1) → let v := ((a / l.aim.1) ^ 2 + μ.sum)⁻¹; 15 ≤ v → v ≤ 100 →
  (∀ x, Proper d a μ (p x) [] m) →
  let c := ENNReal.ofReal (lossH (Fintype.card (Coord d)) m v)
  let one : Steps G α := do let x : ι → O ← family fun i => elt (d i) (draw (G := G) l); hintsOn x (p x)
  let two : Steps G α := do
    let h ← hidden d a l μ; let x : ι → O ← family fun i => hard (G := G) (d i); hintsFrom h (p (h.known + (a : ℤ) • x))
  Dom c 0 one two ∧ Dom c 0 two one
def Covers : Prop := ∀ (G : Setup) (D : Scene G) j, D.Ok j → let real : Code G := fun D => D.party
  Dom (grow (-94)) 0 (D.run j real) (D.run j (coveredReal)) ∧ Dom (grow (-94)) 0 (D.run j (coveredReal)) (D.run j real)
def Forms : Prop := ∀ (G : Setup) (D : Scene G) j, D.Ok j → let e := long true D.s + pow2 (-139)
  Dom (grow (-83)) e (D.run j (coveredFlat)) (D.run j (staged 0)) ∧
  Dom (grow (-83)) (grow (-83) * e) (D.run j (staged 0)) (D.run j (coveredFlat))
/-- The two commitments bind: no short difference opens to zero. -/
def Crs.Binding (s : Crs G) : Prop :=
  (∀ d f : Fin 6 → O, (∀ i, In 16 (d i) ∧ In 16 (f i) ∧ size (d i) ≤ 256 * 4600 ∧ size (f i) ≤ 256 * 4600) →
    (∀ i, cen Q0 (∑ e, s.Ae i e * d e + f i) = 0) → d = 0 ∧ f = 0) ∧
  ∀ d f : O, size d ≤ 128 * 256 * 4600 → size f ≤ 128 * 256 * 4600 → cen Q0 (s.ca * d + f) = 0 → d = 0 ∧ f = 0
def Kernels : Prop := ∀ G : Setup, mean (lawH 0 (crs (G := G))) (fun s => if s.Binding then 0 else 1) ≤ 1 / 2 ^ 93000
/-- Each row of the trapdoors, over the corrupt parties of `P`, is short. -/
def Trapdoor.Short (π : Trapdoor G) (P : Finset (Party G)) : Prop := (∀ c g e, In 16 ((π c g).1 e) ∧ In 16 ((π c g).2 e)) ∧
  ∀ g, ∑ c ∈ P ∩ G.C, (len2 (π c g).1 + len2 (π c g).2) ≤ 4050 ^ 2
def Rows : Prop := ∀ G : Setup, G.Ok → mean (lawD (G := G) true (family fun _ : Party G => family fun _ : Fin 32 => do
    pure ((← family fun _ : Fin 6 => hard 16), (← family fun _ : Fin 6 => hard 16)))) (fun π : Trapdoor G =>
  if ∀ ρ, π.Short (G.on ρ) then 0 else 1) ≤ G.n / 2 ^ 295
/-- The keys `k` were read by short trapdoors, beside honest parties that drew from the table samplers. -/
def Scene.Reads (D : Scene G) (j : Party G) (V m : Field G → O) (k : O × O) : Prop :=
  ∃ (π : Trapdoor G) (x : Party G → FirstDraws G) (ms : Party G → Field G → O), π.Short D.t.old ∧
    (∀ c ∈ D.t.old ∩ G.C, ∀ g i, D.s.W c g i = pos Q0 (∑ e, (π c g).1 e * D.s.Ae e i + (π c g).2 i)) ∧
    k = readKeys π D.t.old j V ms (x · |>.w) ∧ ms j = m ∧ ∀ i ∈ (D.t.old \ G.C).erase j,
      x i ∈ (lawD false (drawn i)).support ∧ ms i = D.first (x i) ∧ ∀ e, V (.line (.ua i e)) = ms i (.line (.ua i e))
def Soundness : Prop := ∀ (G : Setup) (D : Scene G) j (σ : Type) (h : Network G σ) u, D.Ok j → D.s.Binding →
  mean (flows false h (logged do D.party j (← drawn j)) u) (fun r =>
    if ∃ kept ∈ r.1.1, ∃ y ∈ r.1.2, ∃ k ∈ y.2.2, D.Reads j y.1 y.2.1 k ∧ ¬ D.Sound y.1 y.2.1 y.2.2 kept then 1 else 0) ≤
  pow2 (-130.74) + long false D.s

/-- The tosses that test a dealing, each with its committee and the dealt values named before it. -/
abbrev Tossed (G : Setup) := List (ℕ × Points G × Coin)
/-- The toss `g` came after the values at the point 0, and what the honest receivers hold, were named. -/
def Fair (c : Tossed G) (ρ : ℕ) (g : Coin) (v : Points G) : Prop :=
  ∃ w, (ρ, w, g) ∈ c ∧ w none = v none ∧ ∀ i ∈ G.on ρ \ G.C, w (some i) = v (some i)
/-- The values at the point 0, and what each receiver holds. -/
def Account.points (a : Account G) (u : Secrets) : Points G | none => a.zero u | some i => a.holds u i
/-- The rules of the ideal functionality that the proof uses, for any game that holds it. -/
structure IdealRules (H : Bytes → Out) (U : Upper F) (base : U.σ → Tossed G) (coins : U.σ → Tossed G → U.σ)
    (takes : Task G → U.σ → Prop) (lay : Task G → Layout G) : Prop where
  set : ∀ w c, base (coins w c) = c ∧ (∀ c', coins (coins w c) c' = coins w c') ∧ coins w (base w) = w ∧
    ∀ t, takes t (coins w c) ↔ takes t w
  init : ∀ r ∈ (distM H U.init).support, base r.2 = []
  outer : ∀ x w c, F.outer x → distM H (U.answer x (coins w c)) = (distM H (U.answer x w)).map fun r => (r.1, coins r.2 c)
  enter : ∀ v e w c, distM H (U.enter v e (coins w c)) = (distM H (U.enter v e w)).map fun r => (r.1, coins r.2 c)
  fits : ∀ v e w, (¬ takes e.t w → distM H (U.enter v e w) = .pure (none, w)) ∧
    (takes e.t w → ∀ r ∈ (distM H (U.enter v e w)).support, r.1.isSome)
  toss : ∀ ρ v w, distM H ((F.box none (.toss ρ v)).serve U.answer w) = if (base w).length < G.R then
    (Common.unif Coin).map fun g => (some g, coins w ((ρ, v, g) :: base w)) else .pure (none, w)
  gate : ∀ v (a : Account G) u out w, a.L = lay a.t → a.Ok out → (honest a.t.old).head? = some a.h → a.lo none = 0 → a.Agrees u u →
    (∀ ρ ∈ a.t.to, Fair (base w) ρ a.last.g (a.points u)) →
    distM H ((F.box (some v) (.final a u out)).serve U.answer w) =
      (given prior (a.Agrees u)).bind fun u' => distM H (U.enter v (a.entry u' out) w)
  refuse : ∀ v (a : Account G) u out w, ¬ takes a.t w → distM H ((F.box (some v) (.final a u out)).serve U.answer w) = .pure (none, w)
  honest : ∀ v w (e e' : Outputs G), e.t = e'.t → e.told = e'.told → (∀ j ∈ e.t.old \ G.C, e.shares j = e'.shares j ∧
    e.wide j = e'.wide j) → (e.t.to.isSome → e.given = e'.given) → U.enter v e w = U.enter v e' w
variable (H : Bytes → Out) (ρ : Rules G) (𝒜 : Adv F α) (U : Upper F) (event : α → U.σ → Prop)
def Setting : Prop := G.Ok ∧ ρ.Ok ∧ ∃ base coins takes, IdealRules H U base coins takes ρ.lay ∧ ∀ f w c, event f (coins w c) ↔ event f w
def planted (μ : Crs G → Trapdoor G → Mode F) : ℝ := PrM H do
  let s ← crs
  let ((f, _), w) ← U.play fun k => do let π ← trapdoor; let s := s.withTrapdoor π; runs ρ s (μ s π) 𝒜 k
  pure (decide (event f w))
def gameAt (i : ℕ) (own : Option (Code G)) (back : Bool) : ℝ :=
  planted H ρ 𝒜 U event fun s π => hybrid ρ s π i own back
def won (i : ℕ) (back : Bool) (own : Code G) : ℝ := PrM H do solve ρ 𝒜 U event i back (← crs) own
def Always (p : ∀ (G : Setup) (F : Face G) (α : Type) (_ : Bytes → Out) (_ : Rules G) (_ : Adv F α)
    (U : Upper F), (α → U.σ → Prop) → Prop) : Prop :=
  ∀ G F α H ρ 𝒜 U event, Setting H ρ U event → p G F α H ρ 𝒜 U event
def Isolates : Prop := Always fun G _ _ H ρ 𝒜 U event => ∀ i back (s : Crs G), s.Rings →
  ∃ (σ : Type) (pre : PMF (Option (Scene G × Party G × σ))) (h : Network G σ) (g : Kept G → σ → ℝ≥0∞), (∀ a u, g a u ≤ 1) ∧
    (∀ y, some y ∈ pre.support → y.1.Ok y.2.1 ∧ ∃ π, y.1.s = s.withTrapdoor π) ∧
    ∀ own, distM H (solve ρ 𝒜 U event i back s own) true = mean pre (·.elim 0 fun y => worth true h (y.1.run y.2.1 own) y.2.2 g)
def Plants : Prop := Always fun G _ _ H ρ 𝒜 U event => chance H ρ U 𝒜 event ≤
  ∑ n ∈ range (32 * G.n), lwe H 16 Q0 6 6 (toPlant ρ 𝒜 U event n) + planted H ρ 𝒜 U event fun s _ => real ρ s
def Stops : Prop := Always fun G _ _ H ρ 𝒜 U event =>
  planted H ρ 𝒜 U event (fun s _ => real ρ s) ≤ gameAt H ρ 𝒜 U event 0 none false + soundnessError ρ.nb + G.n / 2 ^ 295
def Draws : Prop := Always fun _ _ _ H ρ 𝒜 U event => ∀ i, gameAt H ρ 𝒜 U event i none false ≤
  Real.exp (2 ^ (-75.791 : ℝ)) * gameAt H ρ 𝒜 U event i (some fun D => D.party) false
def Splits : Prop := Always fun _ _ _ H ρ 𝒜 U event => ∀ i,
  gameAt H ρ 𝒜 U event i (some fun D => D.party) false - won H ρ 𝒜 U event i false (fun D => D.party) ≤
    gameAt H ρ 𝒜 U event (i + 1) none false - won H ρ 𝒜 U event i true (fun D => D.party) ∧
  won H ρ 𝒜 U event i true (fun D => D.party) ≤ gameAt H ρ 𝒜 U event (i + 1) none false
def Hops : Prop := Always fun G _ _ H ρ 𝒜 U event => ∀ i back, let w := won H ρ 𝒜 U event i back
  |w (coveredReal) - w (coveredFlat)| ≤ lwe H 1 Q 1 3 (toCk ρ 𝒜 U event i back) ∧
  |w (staged 0) - w (staged 1)| ≤ ∑ j ∈ univ \ G.C, lwe H 16 Q0 6 38 (toRk ρ 𝒜 U event i back j) ∧
  |w (staged 1) - w (staged 2)| ≤ lwe H 1 Q 1 1 (toUk ρ 𝒜 U event i back) ∧
  |w (staged 2) - w (staged 3)| ≤ lwe H 1 Q 1 177 (toSk ρ 𝒜 U event i back)
def Redraws : Prop := Always fun _ _ _ H ρ 𝒜 U event => ∀ i,
  won H ρ 𝒜 U event i false (staged 3) = won H ρ 𝒜 U event i true (staged 3)
def Ends : Prop := Always fun _ _ _ H ρ 𝒜 U event =>
  gameAt H ρ 𝒜 U event ρ.nb none false = boxedAt H ρ 𝒜 U event
def Whole : Prop := Always fun _ _ _ H ρ 𝒜 U event =>
  chance H ρ U 𝒜 event ≤ bound ρ 𝒜 U event H (boxedAt H ρ 𝒜 U event)
end Moulin.Engine
