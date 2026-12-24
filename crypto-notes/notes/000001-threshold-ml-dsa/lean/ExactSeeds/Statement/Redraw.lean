import ExactSeeds.Statement.RoundsViews
/-! # The draw at a spoil, as a program

At a spoil the simulator of `Statement.Batch` needs the residues of all lines. There `redraw` gives them as a uniform draw,
given what has opened and the parts of the functionality. Here the same draw is a program that goes line by line. Each line
follows from values that are known, or it takes one uniform draw on an interval.

Nonce lines come first. A part that is not filled takes its coefficients from them, with zeros where it is short, and these
enter the nonces of attempts and the near places of the part. The two draws agree on openings and parts that can occur, and may differ
elsewhere. A second rule has the program as its coins. The simulations of `Statement.Rounds` and `Statement.RoundsViews` hold under it, so a reduction
can run the program.

**Limits.** The claims are on distributions and count no steps. The loops run over the lines, parts and gates of a request. The
forger names the request, the numbers of lines are any functions of it, and none of these has a cap. So a reading of the reduction
as cheap is for requests of bounded size. The bound is written out for one key. For many keys the claim is on the games, to which
the bounds for every rule apply. -/
noncomputable section
namespace ExactSeeds.Batch
open Classical Finset Lines Protocol Common.Regularity
open Common hiding law
open LowerBounds.Exact (law)
open scoped BigOperators

variable {Q α : Type} {R : Q → Type}
/-- One run for each of the first `n` lines, and 0 at the other indices. -/
def eachLine [Zero α] (n : ℕ) (p : ℕ → Prog Q R α) : Prog Q R (ℕ → α) :=
  (fun v l => if h : l < n then v ⟨l, h⟩ else 0) <$> each n fun l => p l
/-- One run for each of the six uses of digits. -/
def eachUse (p : Use → Prog Q R α) : Prog Q R (Use → α) := do
  let side (b : Bool) : Prog Q R (Part → α) := do
    let l ← p (.low, b); let k ← p (.kept, b); let f ← p (.fresh, b)
    pure fun | .low => l | .kept => k | .fresh => f
  let ι ← side false; let h ← side true
  pure fun u => if u.2 then h u.1 else ι u.1
/-- A uniform residue `s` modulo `q` with the top `h`. The sum `s + k` is congruent to a number in `[8191, 2^20)` if `h = 0`, and in
`[2^20 h, 2^20 (h + 1))` if not. -/
def withTop (k h : ℕ) : Prog Q R Fq :=
  (fun x : ℤ => (x : Fq) - k) <$> sample (if h = 0 then interval 8191 1040384 else interval (2 ^ 20 * h) 1048575)
/-- A uniform residue `s` modulo `p` that shows `t`, for a digit of `b` bits. The sum `s + 3` lies in `[3, 64)` if the line is dropped,
and in `[2^b h, 2^b (h + 1))` if it shows `h`. -/
def withShown (b : ℕ) (t : Option ℕ) : Prog Q R Fp :=
  (fun x : ℤ => (x : Fp) - 3) <$> sample (t.elim (interval 3 60) fun h => interval (2 ^ b * h) (2 ^ b - 1))
/-- The number of kept lines before line `l`. -/
def keptBefore (keep : ℕ → Prop) (l : ℕ) : ℕ := #{j ∈ range l | keep j}
/-- The coefficient at position `c` among the places of new parts, if its part is filled. Kept parts come first. -/
def filledAt {N : ℕ} (r : BatchReq N) (v : Parts) (c : ℕ) : Option ℤ :=
  if c < 768 * r.kept then (v.1 (c / 768)).map fun y => y ⟨c % 768, Nat.mod_lt _ (by decide)⟩
  else (v.2.1 ((c - 768 * r.kept) / 512)).map fun y => y ⟨(c - 768 * r.kept) % 512, Nat.mod_lt _ (by decide)⟩

variable {N : ℕ} {G : Program N} (s : Start G) (o : Opened) (v : Parts)
/-- **A nonce line** at a place of a filled part follows from the coefficient and the top. Each other line is uniform among the
residues with its top. -/
def nonceLine (l : ℕ) : Prog Q R Fq :=
  let h := o.top l
  if h = 0 then withTop G.k 0 else match filledAt s.r v (keptBefore (o.top · ≠ 0) l) with
    | some y => pure (y + 524287 - G.k + 2 ^ 20 * h)
    | none => withTop G.k h
/-- The coefficient at place `t` of new part `i`, from the residues `y` of nonce lines. -/
def coeffAt (y : ℕ → Fq) (P : Part) (i t : ℕ) : ℤ := (lineAt G s.r o.top P i t).elim 0 fun l => nonceOf G.k (y l)
/-- The nonce of attempt `a`, from new and carried parts. -/
def nonceAt (y : ℕ → Fq) (a : ℕ) : Vec 5 ℤ := fun t =>
  let p := s.r.attempts.getD a default
  if t.val < 768 then (if p.1.1 = s.b then coeffAt s o y .kept p.1.2 t else s.old a t)
  else if p.2.1 = s.b then coeffAt s o y .fresh p.2.2 (t - 768) else s.old a t
/-- Place `t` of part `i` is near. -/
def NearAt (y : ℕ → Fq) : Part → ℕ → ℕ → Prop
  | .low, a, t => ∃ h : t < 6 * 256, kindW (s.A.app (modq (nonceAt s o y a)) ⟨t, h⟩) ≠ .far
  | P, i, t => kindY (coeffAt s o y P i t) ≠ .far
/-- The bits of the place of slot `j` that the digit covers, as a number. The sorting gives them from the near places. -/
def placeAt (y : ℕ → Fq) (u : Use) (i j : ℕ) : ℕ :=
  num u.bits fun e => (G.lay u.1).place (fun t => if NearAt s o y u.1 i t then 1 else 0) j (u.shift + e)
/-- **A digit line** that serves slot `j` of part `i` follows from its top, the sum `ϑ` and the place. Each other line is uniform
among the residues that show what it showed. -/
def digitLine (y : ℕ → Fq) (u : Use) (l : ℕ) : Prog Q R Fp :=
  let c := keptBefore (o.digit u · ≠ none) l
  let i := c / (G.lay u.1).slots; let j := c % (G.lay u.1).slots
  match o.digit u l, o.theta u i j with
  | some h, some ϑ => pure (2 ^ u.bits * h + (ϑ ^^^ placeAt s o y u i j : ℕ) - 3)
  | t, _ => withShown u.bits t
/-- **The draw at a spoil.** Rounding lines and drawn residues of gates follow by subtraction, and masks are uniform. -/
def drawAtSpoil : Prog Q R Residues := do
  let y ← eachLine (G.lines s.r) (nonceLine s o v)
  let d ← eachUse fun u => eachLine (G.digits s.r u) (digitLine s o y u)
  let ζ ← masks G.slots s.r
  let summand (g : ℕ) (k : Fin (6 * 256)) := Function.update (s.known.summand g k) (s.known.lacks g k) (v.2.2 g k)
  pure { nonce := y, digit := d, mask := ζ, hidden := v.2.2
         round a := if a < s.r.attempts.length then
           fun k => 4190208 - 16 * s.A.app (modq (nonceAt s o y a)) k - o.diff a k else 0
         drawn g := if g < s.r.gates then fun k => ∑ e, ((summand g k (some e)).val : Fq) - o.sum g k else 0 }

/-! ## The rule with the program as its coins -/

section Rule
variable (Δ : Dealing G)
/-- The rule of `Statement.Rounds`, with the program in place of the conditional draw. -/
def Dealing.written : Rule := { Δ.rule with
  coins := fun (z, o) m => do
    let (k, f, _) ← ideal G z.r
    let ξ ← law (drawAtSpoil (z.start m.nonces) o
      (if ∀ F, z.Has F then o.parts G z.r m.kept m.fresh m.gates else o.parts G z.r k f m.gates))
    pure (z, m, { ξ with mask := 0 }, ← Δ.rest z.r) }
/-- Asks and answers are the same under both rules. Only the rule in their type changes. -/
def Dealing.ask : Ask N Δ.rule → Ask N Δ.written
  | .approve i m => .approve i m | .name r => .name r | .join i b => .join i b | .go b z x => .go b z x | .spoil b => .spoil b
  | .verdict i b x => .verdict i b x | .start i r => .start i r | .approved i n => .approved i n | .top a => .top a
  | .look r w a x => .look r w a x | .reply i n x => .reply i n x | .closeRun i n => .closeRun i n
  | .closeAttempt i a => .closeAttempt i a | .drop i k x => .drop i k x | .restart i => .restart i
@[inherit_doc Dealing.ask] def Dealing.answer : Answer Δ.written → Answer Δ.rule
  | .refused => .refused | .done => .done | .spoils x => .spoils x | .tops w => .tops w | .value x => .value x
  | .response z => .response z
end Rule
/-- The forger `toIdeal`, under the second rule. It runs the forger once. -/
def toWritten (W : World) (Γ : Profile) {G : Program Γ.N} (Δ : Dealing G) (B : Forger W Γ Δ) : Protocol.Forger W Γ Δ.written :=
  fun pk => (toIdeal W Γ Δ B pk).via fun
    | .inl y => call (R := Two W.R fun _ : Ask Γ.N Δ.written => Answer Δ.written) (.inl y)
    | .inr x => Δ.answer <$> call (R := Two W.R fun _ : Ask Γ.N Δ.written => Answer Δ.written) (.inr (Δ.ask x))
open Keys in
/-- The same for `keysToIdeal`. -/
def keysToWritten (W : World) (Γ : Profile) {G : Program Γ.N} (Δ : Dealing G) (B : KeyForger W Γ Δ) : Keys.Forger W Γ Δ.written :=
  (keysToIdeal W Γ Δ B).via fun
    | .inl y => call (R := Two W.R fun _ : KeyAsk Γ Δ.written => KeyAnswer Δ.written) (.inl y)
    | .inr x => (fun | .refused => .refused | .done => .done | .key pk => .key pk | .secret s => .secret s
                     | .inner a => .inner (Δ.answer a)) <$>
      call (R := Two W.R fun _ : KeyAsk Γ Δ.written => KeyAnswer Δ.written) (.inr (match x with
        | .generate => .generate | .spoil k => .spoil k | .store k => .store k | .under k x => .under k (Δ.ask x)))
/-- The chances `won` of an ordinary and a strong forgery are within the bound of `Protocol.Unforgeable`, where the reduction runs `B`
under the rule `ρ`. -/
def Within (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (Q L : ℕ)
    (B : Protocol.Forger (.plain H expandA) Γ ρ) (won : Bool → ℝ) : Prop :=
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (toOnline W Γ ρ C Q B)
  won false ≤ S.theta ^ Q * (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299) ∧
  won true ≤ S.theta ^ Q * (W.suf65 true (L + 1) B' +
    (𝔼 rho, min 1 (Q * (S.term (expandA rho) + ((L + 1) / 2 ^ 3600 + fine (expandA rho) / 2 + wide S.B (expandA rho))))) +
    Q / 2 ^ 299)

/-! ## The claims -/

/-- **The draw is written out.** For a sound program, openings that the simulator can show, and parts and summands that the
functionality can draw, the program has the distribution `redraw`. -/
def Written : Prop := ∀ (N : ℕ) (G : Program N) (s : Start G), G.Sound →
  ∀ o ∈ (openings G s.r).support, ∀ k f g ζ, (k, f, g, ζ) ∈ (ideal G s.r).support →
    law (drawAtSpoil s o (o.parts G s.r k f g)) = redraw G s o (o.parts G s.r k f g)
/-- **The simulation runs the program.** The claim `Simulated` holds under the second rule. -/
def WrittenSimulated : Prop := ∀ (W : World) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (strong : Bool) (B : Forger W Γ Δ), Γ.Valid → G.Sound → G.slots = Γ.σ → G.f = Γ.f →
  W.Pr (game W Γ Δ C cap strong B) = W.Pr (Protocol.game W Γ Δ.written C cap strong (toWritten W Γ Δ B))
/-- **The reduction runs the program.** The bound of `Unforgeable` holds for the reduction that samples the second rule at a spoil. -/
def WrittenUnforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G)
    (C : Finset (Fin Γ.N)) (Q L : ℕ) (B : Forger (.plain H expandA) Γ Δ), Γ.Valid → G.Sound → G.slots = Γ.σ → G.f = Γ.f →
  #C ≤ Γ.f → Γ.σ.delta < 1 →
  Within H expandA Γ Δ.written C Q L (toWritten _ Γ Δ B) fun strong => (World.plain H expandA).Pr (game _ Γ Δ C Q strong B)
/-- **Many keys.** The claim `GamesSimulated` on many keys holds under the second rule. -/
def WrittenKeys : Prop := ∀ (W : World) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (B : KeyForger W Γ Δ), Suits Γ G → let B' := keysToWritten W Γ Δ B
  (∀ strong, W.Pr (keysGame W Γ Δ C cap strong B) = W.Pr (Keys.game W Γ Δ.written C cap strong B')) ∧
  (∀ k, W.Pr (manyKeys W Γ Δ C cap k B) = W.Pr (Approvals.manyKeys W Γ Δ.written C cap k B')) ∧
  ∀ n, Generates W Γ Δ B n → Keys.Generates W Γ Δ.written B' n
end ExactSeeds.Batch
