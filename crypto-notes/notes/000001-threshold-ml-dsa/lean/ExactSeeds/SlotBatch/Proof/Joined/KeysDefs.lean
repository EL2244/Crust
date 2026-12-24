import ExactSeeds.SlotBatch.Statement.KeyClaims
import ExactSeeds.SlotBatch.Proof.Joined.TopRun
/-! # Many keys: the worlds of the proof

The ideal step of key generation notes the names whose seed is drawn, in order, and may take one of these keys from outside. What runs
under a key is any family of worlds. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Suite
open SlotRuns (Engine Wire)
open SlotRuns.Engine (wires)
open SeedEngine.Setting (Call User Hash user frontBy sampler)
open Prep.Key (generating)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} (S : Suite Γ G)

/-- What runs under each key, and when a pair is a forgery there. A world that nobody has called is `none`. -/
structure Family where
  σ : S.Kid → Type
  start : (kid : S.Kid) → PMF (σ kid)
  answer : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → σ kid → PMF (kid.J.Answers x × σ kid)
  wins : (kid : S.Kid) → (G.H → G.Wires) → Option (σ kid) → Bytes → Sig → Prop
/-- The ideal step with the names whose seed was drawn. -/
abbrev Desk := Prep.Key.State S.E × List S.E.Dg
abbrev Tape := (z : S.E.Hash) → Option (Hash.Ans S.E z)
abbrev Ask := S.E.User ⊕ Prep.Key.Ask S.E
abbrev Told : Ask S → Type := Two (User.Ans S.E) Prep.Key.Ask.Ans
abbrev Under := (kid : S.Kid) × (G.H → G.Wires) × kid.J.Calls
/-- The calls below the two simulators. -/
abbrev Low := Ask S ⊕ Under S
abbrev Low.Ans : Low S → Type := Two (Told S) fun y => y.1.J.Answers y.2.2
abbrev Upper := S.E.Sim × Prep.Key.Book S.E S.K.c S.K.g
variable {S}
abbrev Family.All (F : Family S) := (kid : S.Kid) → Option (F.σ kid)
def Family.call (F : Family S) (kid : S.Kid) (key : G.H → G.Wires) (x : kid.J.Calls) (w : F.All) : PMF (kid.J.Answers x × F.All) :=
  (((w kid).elim (F.start kid) pure).bind (F.answer kid key x)).map fun y => (y.1, update w kid (some y.2))

/-- The ideal step. If `o` holds a seed and a key, the draw of number `k` takes them. -/
def stepWith (o : Option (Rho × Pair)) (k : ℕ) : (c : Ask S) → Desk S → Prog S.E.Hash (Hash.Ans S.E) (Told S c × Desk S)
  | .inl c, ((s, v), l) => (fun a => (a.1, (a.2, v), l)) <$> user S.X c s
  | .inr c, ((s, v), l) =>
    let step := generating S.π.matching S.K.reading S.K.expandA c
    if h : ∃ rid, c = .draw rid ∧ v rid = none ∧ ∃ R ∈ s.records rid, R.Joined then
      (fun a => (a.1, a.2, l ++ [h.choose])) <$> step (s, if l.length = k then update v h.choose o else v)
    else (fun a => (a.1, a.2, l)) <$> step (s, v)
/-- The same over the random oracle. -/
def base (o : Option (Rho × Pair)) (k : ℕ) : (c : Ask S) → Desk S × Tape S → PMF (Told S c × Desk S × Tape S) :=
  under (Env.random (Hash.law S.E)).answer (stepWith o k)
/-- The two simulators on a call of the engine. -/
def layers (c : S.E.Call) (u : Upper S) : Prog (Ask S) (Told S) ((Call.Ans S.E c × S.E.Sim) × Prep.Key.Book S.E S.K.c S.K.g) :=
  let up := call (R := Told S)
  (frontBy S.X S.π.matching (sampler S.K.tools) c u.1).serve (fun
    | .inl c, pages => (·, pages) <$> up (.inl c)
    | .inr c, pages => (Prep.Key.simulator S.π.link S.π.matching c pages).via fun y => up (.inr y)) u.2
def upper : (c : S.Down) → Upper S → Prog (Low S) (Low.Ans S) (c.Ans × Upper S)
  | .inl c, u => (fun y => (y.1.1, y.1.2, y.2)) <$> (layers c u).via fun z => call (R := Low.Ans S) (.inl z)
  | .inr z, u => (·, u) <$> call (R := Low.Ans S) (.inr z)
/-- The honest parties in key generation, over the engine and calls under keys. -/
def parties (C : Finset G.H) : (x : S.Calls) → S.Memory × Unit → Prog S.Down Down.Ans (S.Answers x × S.Memory × Unit) :=
  host (fun c => call (R := Down.Ans) (.inl c)) C fun kid key x (_ : Unit) => (·, ()) <$> call (R := Down.Ans) (.inr ⟨kid, key, x⟩)
variable (S) in
def memory₀ : S.Memory × Unit := (⟨0, fun _ => [], fun _ _ => none⟩, ())
variable (S) in
def upper₀ : Upper S := ((Bench.start S).sim, (Bench.start S).pages)
variable (S) in
def desk₀ : Desk S × Tape S := (((Bench.start S).state.1, []), fun _ => none)

/-! ## All keys true -/

variable (F : Family S) (C : Finset G.H)
/-- A seed is drawn under which a world was called before. -/
def Hit (w : F.All) (v v' : S.E.Dg → Option (Rho × Pair)) : Prop :=
  ∃ (kid : S.Kid) (y : Rho × Pair), w kid ≠ none ∧ v kid.1 = none ∧ v' kid.1 = some y ∧ y.1 = kid.2.1
abbrev Ground := (Desk S × Tape S) × F.All × Prop
def low (o : Option (Rho × Pair)) (k : ℕ) : (c : Low S) → Ground F → PMF (Low.Ans S c × Ground F)
  | .inl c, (d, w, hit) => (base o k c d).map fun r => (r.1, r.2, w, hit ∨ Hit F w d.1.1.2 r.2.1.1.2)
  | .inr ⟨kid, key, x⟩, (d, w, hit) => (F.call kid key x w).map fun r => (r.1, d, r.2, hit)
abbrev Left := (S.Memory × Unit) × Upper S × Ground F
def left (o : Option (Rho × Pair)) (k : ℕ) : (x : S.Calls) → Left F → PMF (S.Answers x × Left F) :=
  under (under (low F o k) upper) (parties C)
def Left.start : Left F := (memory₀ S, upper₀ S, desk₀ S, fun _ => none, False)
/-- An honest party has stored the key, and the pair is a forgery under it. -/
def Won (r : (S.Kid × Bytes × Sig) × Left F) : Prop :=
  (∃ i ∉ C, r.2.1.1.keys i r.1.1 ≠ none) ∧
    F.wins r.1.1 (fun i => (r.2.1.1.keys i r.1.1).getD 0) (r.2.2.2.2.1 r.1.1) r.1.2.1 r.1.2.2

/-! ## One key planted -/

/-- The points of holder `i` on the sharings of the key `s` that the holders keep, for the named points `y` of `C⁺`. -/
def truePoints (J : Setup Γ G) (A : Mat) (s : Pair) (y : G.H → G.Wires) (i : G.H) : G.Wires := fun c w t =>
  if Wire.batch c w = none ∧ J.keyed c w t then wires (Wire.value A s (Held.empty noRule)) y (some i) c w t else 0
/-- The points of `C⁺` on the key of a run, once a first party has passed. -/
def namedOn (d : Desk S) (rid : S.E.Dg) : Option (G.H → G.Wires) :=
  ((d.1.1.records rid).bind (·.first)).map fun y l => S.spread fun s x => y.2 s x (S.holder l)
variable (S) in
/-- A game for the one key with the seed `rho`. Each call comes with the named points. -/
structure Single (rho : Rho) where
  τ : Type
  first : τ
  hand : (G.H → G.Wires) → (x : (S.J (S.K.expandA rho)).Calls) → τ → PMF ((S.J (S.K.expandA rho)).Answers x × τ)
  wins : τ → Bytes → Sig → Prop
variable {rho : Rho} (O : Single S rho) (t : Vec 6 Fq) (k : ℕ)
def Single.cast {rho' : Rho} (e : rho' = rho) (y : G.H → G.Wires) (x : (S.J (S.K.expandA rho')).Calls) (u : O.τ) :
    PMF ((S.J (S.K.expandA rho')).Answers x × O.τ) := by subst e; exact O.hand y x u
abbrev Field := (Desk S × Tape S) × F.All × O.τ
def lowOn : (c : Low S) → Field F O → PMF (Low.Ans S c × Field F O)
  | .inl c, (d, w, u) => (base (some (rho, standIn t)) k c d).map fun r => (r.1, r.2, w, u)
  | .inr ⟨kid, key, x⟩, (d, w, u) =>
    if e : kid.2.1 = rho ∧ kid.2.2 = t ∧ d.1.2[k]? = some kid.1 then
      (O.cast e.1 ((namedOn d.1 kid.1).getD 0) x u).map fun r => (r.1, d, w, r.2)
    else (F.call kid key x w).map fun r => (r.1, d, r.2, u)
abbrev Right := (S.Memory × Unit) × Upper S × Field F O
def right : (x : S.Calls) → Right F O → PMF (S.Answers x × Right F O) := under (under (lowOn F O t k) upper) (parties C)
def Right.start : Right F O := (memory₀ S, upper₀ S, desk₀ S, fun _ => none, O.first)

/-- The call is an oracle call, or the points are named and it is for no party or for one in `D`. -/
def Allowed {J : Setup Γ G} (Y : Option (G.H → G.Wires)) (D : G.H → Prop) : J.Calls → Prop
  | .inl _ => True
  | .inr x => Y ≠ none ∧ ∀ i ∈ x.party, D i
/-- The world under a key with the seed `rho` and the key `s` is the single game, if the parties in `D` hold true points for the named
points `Y`. -/
structure Mirrors (s : Pair) where
  Match : (rid : S.E.Dg) → Option (G.H → G.Wires) → (G.H → Prop) → Option (F.σ (rid, rho, image (S.K.expandA rho) s)) → O.τ → Prop
  first : ∀ rid, Match rid none (fun _ => False) none O.first
  more : ∀ rid Y Y' D D' w u, Match rid Y D w u → (Y = none ∨ Y' = Y) → (∀ i, D i → D' i) → Match rid Y' D' w u
  step : ∀ rid Y D w u key x, Match rid Y D w u → (∀ y ∈ Y, ∀ i, D i → key i = truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y i) → Allowed Y D x →
    Coupled (fun r r' => r.1 = r'.1 ∧ Match rid Y D (some r.2) r'.2) 1 0
      ((w.elim (F.start (rid, rho, image (S.K.expandA rho) s)) pure).bind (F.answer (rid, rho, image (S.K.expandA rho) s) key x))
      (O.hand (Y.getD 0) x u)
  wins : ∀ rid y D w u key m σ, Match rid (some y) D w u → (∀ i, D i → key i = truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y i) →
    F.wins (rid, rho, image (S.K.expandA rho) s) key w m σ → O.wins u m σ

/-! ## Facts on the world with true keys -/

/-- The result comes from a pass on the name `rid`. -/
def Passed (d : Desk S) (j : S.E.H) (rid : S.E.Dg) (out : S.E.Result) : Prop :=
  ∃ R y κ, d.1.1.records rid = some R ∧ R.first = some (out.digest, y) ∧ d.1.2 rid = some κ ∧
    S.K.reading.shows R.req.prog out.shown = (κ.1, image (S.K.expandA κ.1) κ.2) ∧ ∀ s x, (out.held s x).map (·.point) =
      (R.req.prog.out s x).map fun u => (S.E.kind s).pts.fill ((S.E.kind s).slot u.wire.slot) S.E.plus.1
        (S.K.reading.wire R.req.prog (KeyBatch.sharings κ.2) s x) (y s x) j
/-- Run `n` of holder `j` is on the name `rid`. -/
def On (d : Desk S) (j : S.E.H) (n : ℕ) (rid : S.E.Dg) : Prop :=
  match d.1.1.stand j n with
  | .joined r | .going r _ => r = rid
  | .over => True
  | .passed out => Passed d j rid out
  | .idle => False
/-- Facts on the ideal step, where `N` holds the inputs that parties have taken. -/
structure Sane (N : Finset S.E.Name) (d : Desk S × Tape S) : Prop where
  records : ∀ rid R, d.1.1.1.records rid = some R → R.x ∈ N ∧ d.2 (.name R.x) = some rid ∧ S.X.parse R.x = some R.req ∧
    (R.spoiled → R.first = none ∧ d.1.1.2 rid ≠ none) ∧ ∀ g y, R.first = some (g, y) → d.1.1.1.made g ≠ none ∧ d.1.1.2 rid ≠ none
  apart : ∀ rid rid' R R' g y y', d.1.1.1.records rid = some R → d.1.1.1.records rid' = some R' → R.first = some (g, y) →
    R'.first = some (g, y') → rid = rid'
  order : d.1.2.Nodup ∧ (∀ rid ∈ d.1.2, d.1.1.2 rid ≠ none ∧ d.1.1.1.records rid ≠ none) ∧
    ∀ rid, d.1.1.2 rid ≠ none → rid ∈ d.1.2 ∨ ∃ R ∈ d.1.1.1.records rid, R.spoiled
/-- Facts on the memory of the parties. -/
structure Kept (m : S.Memory) (d : Desk S) : Prop where
  salts : ∀ i, m.salts i = d.1.1.count (S.holder i)
  runs : ∀ i, ∀ y ∈ m.runs i, On d (S.holder i) y.1 y.2.1 ∧
    (y.1 < d.1.1.count (S.holder i) ∨ (y.1 = d.1.1.count (S.holder i) ∧ d.1.1.salt (S.holder i) = none))
  keys : ∀ i kid p, m.keys i kid = some p → ∃ y κ, namedOn d kid.1 = some y ∧ d.1.2 kid.1 = some κ ∧
    kid.2 = (κ.1, image (S.K.expandA κ.1) κ.2) ∧ p = truePoints (S.J (S.K.expandA κ.1)) (S.K.expandA κ.1) κ.2 y i
def Good (N : Finset S.E.Name) (u : Left F) : Prop := Sane N u.2.2.1 ∧ Kept u.1.1 u.2.2.1.1
end ExactSeeds.SlotBatch.Joined.Proof.Keys
