import Rime.Estimates.Proof.Box.Numbers
import Rime.Proof.End.Spec
/-! # Suites 7 and 11: the ideal box and the solvers at the end of the chain

The ideal box signs from the image of the hidden piece alone. Its three solvers begin with one draw from an exact law:
toGrid with the map of Statement.Piece, and toSis and toMu with the law blind of the estimates. No sampler is written
for these draws. -/
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Finset Function Shared.Games Common
open Rime.Constants (Table wide onCoset centre coin)
/-- The parameters of the box: t signers, the steering parameter hidden, the cap na on attempts, the cap on the tries for
one attempt, the law of a piece, the variances of the estimates, the variances V that an attempt may name, and the
least M. -/
structure Frame where (t hidden na tries : ℕ) (dist : PieceDist) (hints : List (ℕ × ℕ)) (widths : Set ℕ) (least : ℝ)
/-- What the caller names for an attempt: μ, the sum off of the signers' cells less those of the last honest signer, the
number h of honest signers, V, L (as D) and M of the row, the part e of the honest signers' residuals that the hidden
piece does not give, a shift u of t*, and the sum w of the images of the other honest signers. -/
structure Try (t : ℕ) where (mu : Dig) (off : Wrap t) (h V D : ℕ) (M : ℝ) (e : Pair) (u w : Vec 6 Fq)
/-- f calls the hash of FIPS 204. deal takes the sum of the other images and shows t*, once. draw makes an attempt, and
shows the cells of the last honest signer's image and the pick. peek m i shows coin i of attempt m, and Z once all
coins of the attempt are shown and set. -/
inductive Call (t : ℕ) | f (y : Bytes) | deal (rest : Vec 6 Fq) | draw (a : Try t) | peek (m i : ℕ)
/-- The type of the reply to each call. -/
abbrev Call.Reply {t : ℕ} : Call t → Type
  | f _ => Out | deal _ => Option (Vec 6 Fq) | draw _ => Option (High × Option Pick) | peek .. => Option (Bool × Option Pair)
def Call.isOra {t : ℕ} : Call t → Bool | f _ => true | _ => false
/-- An attempt as the box keeps it: μ, the pick, the coins, Z, and the places of the coins that were shown. -/
structure Att where (mu : Dig) (pick : Option Pick) (coins : List Bool) (Z : Option Pair) (seen : Finset ℕ)
/-- The values written over the hash, by input. -/
abbrev Cover := Bytes → Option Out
/-- ρ and A, the table g of the hash at 48 bytes if it was drawn whole, the map star from the sum of the other images to
t*, the pair of t* and the key t once dealt, whether the game is lost, the attempts, and the written values. -/
structure State where
  (rho : Key) (A : Mat) (g : Option Table) (star : Vec 6 Fq → Vec 6 Fq) (dealt : Option (Vec 6 Fq × Vec 6 Fq)) (lost : Bool)
  (atts : List Att) (set : Cover)
/-- The hash with no written value: the table at an input of 48 bytes if there is a table, and otherwise a call. -/
def base (g : Option Table) (y : Bytes) : P Out := match g with
  | some g => if y.length = 48 then pure (g fun i => y.getD i 0) else call y
  | none => call y
/-- The written value at the input if there is one, and otherwise base. -/
def read (g : Option Table) (set : Cover) (y : Bytes) : P Out := (set y).elim (base g y) pure
/-- The challenge input μ ‖ w₁ for string j of the eight. -/
def points (mu : Dig) (C : Cells) (j : Fin 8) : Bytes := mu.bytes ++ w1Encode (C.w1 j)
/-- The eight challenges, from the first 48 bytes of the eight values. -/
def chals (g : Option Table) (o : Fin 8 → Out) : P (Fin 8 → Challenge) := each 8 fun j => sampleInBall <$> base g (take 48 (o j))
/-- The pick at string j: its challenge input, its challenge hash and its challenge. -/
def pickAt (mu : Dig) (C : Cells) (o : Fin 8 → Out) (c : Fin 8 → Challenge) (j : Fin 8) : Pick := ⟨points mu C j, take 48 (o j), c j⟩
/-- It writes v j at the input y j, for each j that keep passes. The value none takes a written value away. -/
def Cover.put (s : Cover) (y : Fin 8 → Bytes) (v : Fin 8 → Option Out) (keep : Fin 8 → Prop) : Cover :=
  fun x => if h : ∃ j, keep j ∧ y j = x then v h.choose else s x
/-- How a try gets the values at its eight challenge inputs. With kept they are uniform, and only the try that the attempt
keeps writes them. With all each try writes them. With called a try calls the hash, and only the programmed input of
the kept try is written. -/
inductive Write | kept | all | called
/-- plain draws the image w, then the values and the pick, and then Z on the coset that fits. loop draws the challenge and
Z first and computes w, and tries again until Steer picks the programmed string. -/
inductive Mode | plain | loop (w : Write)
/-- The outcome of an attempt: the image w, the eight values, the pick, Z and the written values. -/
structure Kept where (w : Vec 6 Fq) (o : Fin 8 → Out) (pick : Option Pick) (Z : Option Pair) (set : Cover)
variable (F : Frame) (A : Mat) (g : Option Table) (star key : Vec 6 Fq) (a : Try F.t)
/-- The offset and the eight strings of Steer, if the last honest signer's image is w. -/
def Try.cells (w : Vec 6 Fq) : Cells := Rime.cells A F.hidden (dec F.t (a.off + (encodeHigh w).wrap))
/-- The law of Z under the challenge c: the exact Gaussian with the variances of a sum of h nonces, around -c (e₁ / D, e₂
/ 4 D). -/
def Try.law (c : Challenge) : PMF Pair := wide a.h a.V (centre a.D c a.e)
/-- The part of the image of Z other than the last honest signer's image: w + c (t* + u). -/
def Try.target (c : Challenge) : Vec 6 Fq := a.w + scale c (star + a.u)
/-- The eight values of a try at the inputs y, with the given value at the place J if there is one, and the written values
after the try. -/
def values (how : Write) (y : Fin 8 → Bytes) (J : Option (Fin 8 × Out)) (s : Cover) : P ((Fin 8 → Out) × Cover) :=
  let off (j : Fin 8) : Prop := J.map (·.1) ≠ some j
  let fix (o : Fin 8 → Out) : Fin 8 → Out := J.elim o fun J => update o J.1 J.2
  match how with
  | .kept => (fun o => (fix o, s)) <$> sample (unif _)
  | .all => (fun o => (fix o, s.put y (some <| o ·) off)) <$> sample (unif _)
  | .called => (fun o => (fix o, s.put y (fun _ => none) off)) <$> each 8 fun j => if off j then base g (y j) else pure 0
/-- Up to n tries of the loop. A try draws a place J and a value for it, the challenge of that value and Z, and sets w to
fit. It is kept if Steer picks J. If no try is kept, the result is none. -/
def again (how : Write) : ℕ → Cover → P (Option Kept)
  | 0, _ => pure none
  | n + 1, s => do
    let (J, out) ← sample (unif (Fin 8 × Out)); let c := sampleInBall (← base g (take 48 out))
    let Z ← sample (a.law F c); let w := Common.image A Z - a.target F star c; let C := a.cells F A w
    let (o, s) ← values g how (points a.mu C) (some (J, out)) s; let cs ← chals g o
    if choose F.hidden key C cs = some J then
      pure (some ⟨w, o, some (pickAt a.mu C o cs J), some Z, s.put (points a.mu C) (some <| o ·) fun j => how = .kept ∨ j = J⟩)
    else again how n s
/-- One attempt, where ok says that all its coins are set. It draws a uniform image with its values and pick. If there is
a pick and ok holds, it draws Z on the coset (plain) or starts over with the loop. Otherwise the attempt has no Z. -/
def attempt (m : Mode) (ok : Bool) (s : Cover) : P (Option Kept) := do
  let w ← sample (unif (Vec 6 Fq)); let C := a.cells F A w; let how := match m with | .plain => .kept | .loop how => how
  let (o, s) ← values g how (points a.mu C) none s; let cs ← chals g o
  let p := (choose F.hidden key C cs).map (pickAt a.mu C o cs)
  let here (Z : Option Pair) : Kept := ⟨w, o, p, Z, s.put (points a.mu C) (some <| o ·) fun _ => how = .kept⟩
  match p, ok, m with
  | some p, true, .plain => (fun Z => some (here (some Z))) <$> sample (onCoset A (a.law F p.c) (w + a.target F star p.c))
  | some _, true, .loop how => again F A g star key a how F.tries s
  | _, _, _ => pure (some (here none))
/-- All coins of the attempt are shown and set. -/
def Att.shown (b : Att) : Prop := ∀ i < b.coins.length, i ∈ b.seen ∧ b.coins[i]? = some true
/-- How the box answers a call. A draw is refused before deal, after a loss, past the cap na, or outside the frame. If the
loop runs out of tries, the game is lost. -/
def answer (m : Mode) : (x : Call F.t) → State → P (x.Reply × State)
  | .f y, s => (·, s) <$> read s.g s.set y
  | .deal rest, s => pure <| if s.dealt = none then
      (some (s.star rest), { s with dealt := some (s.star rest, s.star rest + rest) }) else (none, s)
  | .draw a, s => match s.dealt with
    | some d => if ¬ s.lost ∧ s.atts.length < F.na ∧ a.V ∈ F.widths ∧ 1 ≤ a.h ∧ F.least ≤ a.M then do
        let coins := List.ofFn (← sample (each a.h fun _ => coin (1 / a.M)))
        (fun | some k => (some (encodeHigh k.w, k.pick), { s with atts := s.atts ++ [⟨a.mu, k.pick, coins, k.Z, ∅⟩], set := k.set })
             | none => (none, { s with lost := true })) <$> attempt F s.A s.g d.1 d.2 a m (coins.all id) s.set
      else pure (none, s)
    | none => pure (none, s)
  | .peek n i, s => pure <| match s.atts[n]? with
    | some b => if b.pick.isSome ∧ i < b.coins.length then
        let b := { b with seen := insert i b.seen }
        (some (b.coins.getD i false, if b.shown then b.Z else none), { s with atts := s.atts.set n b })
      else (none, s)
    | none => (none, s)
/-- claim true is the weak win, claim false the released win, and unset the event that the forgery's challenge input was
not programmed. -/
inductive Win | claim (weak : Bool) | unset
/-- For claim true, the μ of the forgery is that of no attempt. For claim false, its challenge input is the pick of no
attempt with all coins shown and set, but for a pick whose challenge hash is zero. For unset, it is the pick of no
attempt with all coins set, shown or not. -/
def Wins : Win → State → Bytes → Prop
  | .claim true, s, x => ∀ b ∈ s.atts, x.take 64 ≠ b.mu.bytes
  | .claim false, s, x => ∀ b ∈ s.atts, b.shown → ∀ p ∈ b.pick, p.point = x → p.ctilde = List.replicate 48 0
  | .unset, s, x => ∀ b ∈ s.atts, b.coins.all id → ∀ p ∈ b.pick, p.point ≠ x
/-- The verdict: the game is not lost, the signature verifies on the formatted message under the key t, with the hash as
written over, and Wins holds of its challenge input. -/
def ending (w : Win) (o : Bytes × Bytes) (s : State) : P Bool := s.dealt.elim (pure false) fun d =>
  (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, Wins w s x)) <$> pointOf (read s.g s.set) ⟨s.rho, s.A, high d.2⟩ o.1 o.2
/-- What the box shows first: ρ, A and the bare estimates. -/
abbrev Shown := (Key × Mat) × List Pair
/-- The ideal box as a game, where t* is the image of the hidden piece and the bare estimates are shown. With guard the
game is lost unless A is good and the table is even. -/
def hinted (φ : Figures) (guard : Bool) (m : Mode) (w : Win) : Game Shown (Call.Reply (t := F.t)) (Bytes × Bytes) :=
  .on (fun _ : Bytes => unif Out) (do
    let (rho, A, g) ← sample (unif (Key × Mat × Table))
    let x ← sample (Piece.hinted F.dist F.hints)
    pure (((rho, A), x.1), (⟨rho, A, some g, fun _ => Common.image A x.2, none, guard && decide (¬ (φ.Good A ∧ φ.Even g)), [],
      fun _ => none⟩ : State)))
    (answer F m) (ending w)
/-- The ideal box with a uniform t* and no estimates. -/
def ideal (φ : Figures) (guard : Bool) (m : Mode) (w : Win) : Game (Key × Mat) (Call.Reply (t := F.t)) (Bytes × Bytes) :=
  .on (fun _ : Bytes => unif Out) (do
    let (rho, A, g) ← sample (unif (Key × Mat × Table))
    let t ← sample (unif (Vec 6 Fq))
    pure ((rho, A), (⟨rho, A, some g, fun _ => t, none, guard && decide (¬ (φ.Good A ∧ φ.Even g)), [], fun _ => none⟩ : State)))
    (answer F m) (ending w)

/-- The distinguisher for the problem that hides the piece. It runs the map on its instance, simulates signing, keeps FIPS
204's hash as an oracle of its own, and accepts if the adversary wins. -/
def toGrid (w : Win) : Layer Shown (Call.Reply (t := F.t)) (Bytes × Bytes) Grid.Instance Nothing Bool where
  σ := State
  Z := Bytes
  V _ := Out
  ν _ := unif Out
  first i := do
    let x ← sample (Piece.toHints F.dist F.hints i); let rho ← sample (unif Key)
    pure (((rho, i.1), x.1), ⟨rho, i.1, none, fun _ => x.2, none, false, [], fun _ => none⟩)
  host x s := lower (answer F (.loop .kept) x s)
  last o s := lower (ending w o s)
/-- A program on the hash of FIPS 204, with each call sent to the problem's own hash. -/
def upper {α : Type} (p : P α) : Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) α := p.via fun y => call (Sum.inl y)
/-- The solver of SelfTargetMSIS. It draws estimates by the law blind, uses the target for the key, and reads μ, w₁ and z
off the forgery. -/
def toSis : Layer Shown (Call.Reply (t := F.t)) (Bytes × Bytes) (Mat × Vec 6 Fq) (fun _ : Bytes => Out)
    (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) where
  σ := State
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := do
    let rho ← sample (unif Key); let y ← sample (Piece.blind F.dist F.hints)
    pure (((rho, i.1), y), ⟨rho, i.1, none, (i.2 - ·), none, false, [], fun _ => none⟩)
  host x s := upper (answer F (.loop .called) x s)
  last o s := upper <| match s.dealt, Strong.sigDecode o.2 with
    | some d, some y => (fun r => (r.1, r.2.1, y.z)) <$> recompute (read none s.set) ⟨s.rho, s.A, high d.2⟩ o.1 y
    | _, _ => pure ([], 0, 0)
/-- The same simulation as a forger under a uniform key. It ends with μ and the signature. -/
def toMu : Layer Shown (Call.Reply (t := F.t)) (Bytes × Bytes) ((Key × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig) where
  σ := State
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := do
    let y ← sample (Piece.blind F.dist F.hints)
    pure ((i.1, y), ⟨i.1.1, i.1.2, none, (i.2 - ·), none, false, [], fun _ => none⟩)
  host x s := upper (answer F (.loop .called) x s)
  last o s := upper <| match s.dealt, Strong.sigDecode o.2 with
    | some d, some y => (·, y) <$> digest (read none s.set) ⟨s.rho, s.A, high d.2⟩ o.1
    | _, _ => pure ([], ⟨[], 0, fun _ => false⟩)

variable (φ : Figures)
/-- The factor that one attempt costs on the way from plain draws to the loop. It pays for the smoothing and for the cap
on tries. -/
def loopFactor : ℝ := φ.e ^ 2 / (1 - (1 - φ.p0 / (8 * φ.e)) ^ F.tries)
/-- A program that gets ρ and A, calls the box, and hands in a formatted message and a signature. -/
abbrev Caller (t : ℕ) := Key × Mat → Prog (Call t) Call.Reply (Bytes × Bytes)
/-- A program that gets ρ, A and the bare estimates, calls the box, and hands in a formatted message and a signature. -/
abbrev Reader (t : ℕ) := Shown → Prog (Call t) Call.Reply (Bytes × Bytes)
/-- The end of the chain: the smaller of the advantage in SelfTargetMSIS and that in forgery under a uniform key with all
of t shown, the latter with a term for renaming μ. -/
def endAdv (v : Gains) (B : Reader F.t) : ℝ := min (selfTarget ((toSis F).run B))
  (forge (fun _ => unif _) (rename ((toMu F).run B)) + (v.under id (16 * ((F.tries + 1) * F.na) + 16)).factor 2 2 (2 ^ 512))
/-- The bound on the event unset in the loop under a uniform t*: endAdv, one step of reprogramming by which the tries call
the hash, and one step of hiding for the inputs of discarded tries. -/
def unsetBound (v : Gains) (B : Reader F.t) : ℝ :=
  let m := F.na * (F.tries + 1); let μ := 2 * m * φ.e * φ.cell; let x := |v.hideX 1 8 μ|; let e := |v.hideE 1 8 μ|
  (√(endAdv F v B + v.freshE 1 (8 * m + 8) m (φ.e * φ.cell)) + v.freshX 1 (8 * m + 8) m (φ.e * φ.cell)) ^ 2
    + (e + 2 * x * √(1 + e) + x ^ 2)
/-- The bound on the ideal box: the factor of the grid times the advantage in the problem that hides the piece and the
end, where the released win adds the factor M/(M - 1). -/
def endBound (v : Gains) (B : Reader F.t) (weak : Bool) : ℝ :=
  loopFactor F φ ^ F.na * (φ.Fh * (Piece.problem F.dist F.hints ((toGrid F (.claim weak)).run B) + φ.dA + φ.dE +
    if weak then unsetBound F φ v B else φ.e ^ (2 * F.na) * (F.least / (F.least - 1) * (loopFactor F φ ^ F.na * unsetBound F φ v B)
      + 8 * F.na ^ 2 * φ.cell + 8 * F.na / 2 ^ 384)))
/-- The premises of the steps on the ideal box: the common facts on laws, a least M above 1, at least one try, and the
step to the problem that hides the piece. -/
def Frame.Fit : Prop := φ.Common F.t F.hidden F.widths ∧ 1 < F.least ∧ 1 ≤ F.tries ∧ 0 ≤ φ.Fh ∧
  Piece.Reduces F.dist F.hints φ.Fh
end Rime.Estimates.Rest.Core
