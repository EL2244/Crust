import Rime.Proof.Box.Numbers
import Rime.Proof.End.Spec
open Common Common.Hop
noncomputable section
namespace Rime.Core
open Classical Finset Function Shared.Games Common
open Rime.Constants (Table wide onCoset centre coin)
structure Frame where (t : Rounding) (hidden na tries : ℕ) (dist : PieceDist) (widths : Set ℕ) (least : ℝ)
structure Try (t : Rounding) where (mu : Dig) (off : t.Off) (h V D : ℕ) (M : ℝ) (e : Pair) (u w : Vec 6 Fq)
inductive Call (t : Rounding) | f (y : Bytes) | deal (rest : Vec 6 Fq) | draw (a : Try t) | peek (m i : ℕ)
abbrev Call.Reply {t : Rounding} : Call t → Type
  | f _ => Out | deal _ => Option (Vec 6 Fq) | draw _ => Option (High × Option Pick) | peek .. => Option (Bool × Option Pair)
def Call.isOra {t : Rounding} : Call t → Bool | f _ => true | _ => false
structure Att where (mu : Dig) (pick : Option Pick) (coins : List Bool) (Z : Option Pair) (seen : Finset ℕ)
abbrev Cover := Bytes → Option Out
structure State where
  (rho : Key) (A : Mat) (g : Option Table) (star : Vec 6 Fq → Vec 6 Fq) (dealt : Option (Vec 6 Fq × Vec 6 Fq)) (lost : Bool)
  (atts : List Att) (set : Cover)
def base (g : Option Table) (y : Bytes) : P Out := match g with
  | some g => if y.length = 48 then pure (g fun i => y.getD i 0) else call y
  | none => call y
def read (g : Option Table) (set : Cover) (y : Bytes) : P Out := (set y).elim (base g y) pure
def points (mu : Dig) (C : Cells) (j : Fin 8) : Bytes := mu.bytes ++ w1Encode (C.w1 j)
def chals (g : Option Table) (o : Fin 8 → Out) : P (Fin 8 → Challenge) := each 8 fun j => sampleInBall <$> base g (take 48 (o j))
def pickAt (mu : Dig) (C : Cells) (o : Fin 8 → Out) (c : Fin 8 → Challenge) (j : Fin 8) : Pick := ⟨points mu C j, take 48 (o j), c j⟩
def Cover.put (s : Cover) (y : Fin 8 → Bytes) (v : Fin 8 → Option Out) (keep : Fin 8 → Prop) : Cover :=
  fun x => if h : ∃ j, keep j ∧ y j = x then v h.choose else s x
inductive Write | kept | all | called
inductive Mode | plain | loop (w : Write)
structure Kept where (w : Vec 6 Fq) (o : Fin 8 → Out) (pick : Option Pick) (Z : Option Pair) (set : Cover)
variable (F : Frame) (A : Mat) (g : Option Table) (star key : Vec 6 Fq) (a : Try F.t)
def Try.cells (w : Vec 6 Fq) : Cells := Rime.cells A F.hidden (F.t.sum a.off w)
def Try.law (c : Challenge) : PMF Pair := wide a.h a.V (centre a.D c a.e)
def Try.target (c : Challenge) : Vec 6 Fq := a.w + scale c (star + a.u)
def values (how : Write) (y : Fin 8 → Bytes) (J : Option (Fin 8 × Out)) (s : Cover) : P ((Fin 8 → Out) × Cover) :=
  let off (j : Fin 8) : Prop := J.map (·.1) ≠ some j
  let fix (o : Fin 8 → Out) : Fin 8 → Out := J.elim o fun J => update o J.1 J.2
  match how with
  | .kept => (fun o => (fix o, s)) <$> sample (unif _)
  | .all => (fun o => (fix o, s.put y (some <| o ·) off)) <$> sample (unif _)
  | .called => (fun o => (fix o, s.put y (fun _ => none) off)) <$> each 8 fun j => if off j then base g (y j) else pure 0
def again (how : Write) : ℕ → Cover → P (Option Kept)
  | 0, _ => pure none
  | n + 1, s => do
    let (J, out) ← sample (unif (Fin 8 × Out)); let c := sampleInBall (← base g (take 48 out))
    let Z ← sample (a.law F c); let w := Common.image A Z - a.target F star c; let C := a.cells F A w
    let (o, s) ← values g how (points a.mu C) (some (J, out)) s; let cs ← chals g o
    if choose F.hidden key C cs = some J then
      pure (some ⟨w, o, some (pickAt a.mu C o cs J), some Z, s.put (points a.mu C) (some <| o ·) fun j => how = .kept ∨ j = J⟩)
    else again how n s
def attempt (m : Mode) (ok : Bool) (s : Cover) : P (Option Kept) := do
  let w ← sample (unif (Vec 6 Fq)); let C := a.cells F A w; let how := match m with | .plain => .kept | .loop how => how
  let (o, s) ← values g how (points a.mu C) none s; let cs ← chals g o
  let p := (choose F.hidden key C cs).map (pickAt a.mu C o cs)
  let here (Z : Option Pair) : Kept := ⟨w, o, p, Z, s.put (points a.mu C) (some <| o ·) fun _ => how = .kept⟩
  match p, ok, m with
  | some p, true, .plain => (fun Z => some (here (some Z))) <$> sample (onCoset A (a.law F p.c) (w + a.target F star p.c))
  | some _, true, .loop how => again F A g star key a how F.tries s
  | _, _, _ => pure (some (here none))
def Att.shown (b : Att) : Prop := ∀ i < b.coins.length, i ∈ b.seen ∧ b.coins[i]? = some true
def answer (m : Mode) : (x : Call F.t) → State → P (x.Reply × State)
  | .f y, s => (·, s) <$> read s.g s.set y
  | .deal rest, s => pure <| if s.dealt = none then
      (some (s.star rest), { s with dealt := some (s.star rest, s.star rest + rest) }) else (none, s)
  | .draw a, s => match s.dealt with
    | some d => if ¬ s.lost ∧ s.atts.length < F.na ∧ a.V ∈ F.widths ∧ 1 ≤ a.h ∧ F.least ≤ a.M then do
        let coins := List.ofFn (← sample (each a.h fun _ => coin (1 / a.M)))
        (fun | some k => (some (F.t.high k.w, k.pick), { s with atts := s.atts ++ [⟨a.mu, k.pick, coins, k.Z, ∅⟩], set := k.set })
             | none => (none, { s with lost := true })) <$> attempt F s.A s.g d.1 d.2 a m (coins.all id) s.set
      else pure (none, s)
    | none => pure (none, s)
  | .peek n i, s => pure <| match s.atts[n]? with
    | some b => if b.pick.isSome ∧ i < b.coins.length then
        let b := { b with seen := insert i b.seen }
        (some (b.coins.getD i false, if b.shown then b.Z else none), { s with atts := s.atts.set n b })
      else (none, s)
    | none => (none, s)
inductive Win | claim (weak : Bool) | unset
def Wins : Win → State → Bytes → Prop
  | .claim true, s, x => ∀ b ∈ s.atts, x.take 64 ≠ b.mu.bytes
  | .claim false, s, x => ∀ b ∈ s.atts, b.shown → ∀ p ∈ b.pick, p.point = x → p.ctilde = List.replicate 48 0
  | .unset, s, x => ∀ b ∈ s.atts, b.coins.all id → ∀ p ∈ b.pick, p.point ≠ x
def ending (w : Win) (o : Bytes × Bytes) (s : State) : P Bool := s.dealt.elim (pure false) fun d =>
  (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, Wins w s x)) <$> pointOf (read s.g s.set) ⟨s.rho, s.A, high d.2⟩ o.1 o.2
def ideal (φ : Figures) (real guard : Bool) (m : Mode) (w : Win) : Game (Key × Mat) (Call.Reply (t := F.t)) (Bytes × Bytes) :=
  .on (fun _ : Bytes => unif Out) (do
    let (rho, A, g) ← sample (unif (Key × Mat × Table))
    let t ← sample (if real then (F.dist.exact).map (Common.image A) else unif _)
    pure ((rho, A), (⟨rho, A, some g, fun _ => t, none, guard && decide (¬ (φ.Good A ∧ φ.Even g)), [], fun _ => none⟩ : State)))
    (answer F m) (ending w)

def toKey (w : Win) : Layer (Key × Mat) (Call.Reply (t := F.t)) (Bytes × Bytes) (Mat × Vec 6 Fq) Nothing Bool where
  σ := State
  Z := Bytes
  V _ := Out
  ν _ := unif Out
  first i := do let rho ← sample (unif Key); pure ((rho, i.1), ⟨rho, i.1, none, fun _ => i.2, none, false, [], fun _ => none⟩)
  host x s := lower (answer F (.loop .kept) x s)
  last o s := lower (ending w o s)
def upper {α : Type} (p : P α) : Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) α := p.via fun y => call (Sum.inl y)
def toSis : Layer (Key × Mat) (Call.Reply (t := F.t)) (Bytes × Bytes) (Mat × Vec 6 Fq) (fun _ : Bytes => Out)
    (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) where
  σ := State
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := do let rho ← sample (unif Key); pure ((rho, i.1), ⟨rho, i.1, none, (i.2 - ·), none, false, [], fun _ => none⟩)
  host x s := upper (answer F (.loop .called) x s)
  last o s := upper <| match s.dealt, Strong.sigDecode o.2 with
    | some d, some y => (fun r => (r.1, r.2.1, y.z)) <$> recompute (read none s.set) ⟨s.rho, s.A, high d.2⟩ o.1 y
    | _, _ => pure ([], 0, 0)
def toMu : Layer (Key × Mat) (Call.Reply (t := F.t)) (Bytes × Bytes) ((Key × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig) where
  σ := State
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := pure (i.1, ⟨i.1.1, i.1.2, none, (i.2 - ·), none, false, [], fun _ => none⟩)
  host x s := upper (answer F (.loop .called) x s)
  last o s := upper <| match s.dealt, Strong.sigDecode o.2 with
    | some d, some y => (·, y) <$> digest (read none s.set) ⟨s.rho, s.A, high d.2⟩ o.1
    | _, _ => pure ([], ⟨[], 0, fun _ => false⟩)

variable (φ : Figures)
def loopFactor : ℝ := φ.e ^ 2 / (1 - (1 - φ.p0 / (8 * φ.e)) ^ F.tries)
abbrev Caller (t : Rounding) := Key × Mat → Prog (Call t) Call.Reply (Bytes × Bytes)
def endAdv (v : Gains) (B : Caller F.t) : ℝ := min (selfTarget ((toSis F).run B))
  (forge (fun _ => unif _) (rename ((toMu F).run B)) + (v.under id (16 * ((F.tries + 1) * F.na) + 16)).factor 2 2 (2 ^ 512))
def unsetBound (v : Gains) (B : Caller F.t) : ℝ :=
  let m := F.na * (F.tries + 1); let μ := 2 * m * φ.e * φ.cell; let x := |v.hideX 1 8 μ|; let e := |v.hideE 1 8 μ|
  (√(endAdv F v B + v.freshE 1 (8 * m + 8) m (φ.e * φ.cell)) + v.freshX 1 (8 * m + 8) m (φ.e * φ.cell)) ^ 2
    + (e + 2 * x * √(1 + e) + x ^ 2)
def endBound (v : Gains) (B : Caller F.t) (weak : Bool) : ℝ :=
  loopFactor F φ ^ F.na * (mlweAt F.dist.exact ((toKey F (.claim weak)).run B) + φ.dA + φ.dE +
    if weak then unsetBound F φ v B else φ.e ^ (2 * F.na) * (F.least / (F.least - 1) * (loopFactor F φ ^ F.na * unsetBound F φ v B)
      + 8 * F.na ^ 2 * φ.cell + 8 * F.na / 2 ^ 384))
def Frame.Fit : Prop := φ.Common F.t F.hidden F.dist F.widths ∧ 1 < F.least ∧ 1 ≤ F.tries
end Rime.Core
