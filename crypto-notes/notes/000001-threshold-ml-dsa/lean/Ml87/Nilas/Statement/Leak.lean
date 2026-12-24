import Ml87.Nilas.Statement.Bound
-- A copy of `Nilas.Statement.Leak` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas: the leak of one run

The game of `Nilas.Statement.Game` with one more move. **Leak** shows all that one run holds: its share and opening, and each
nonce with its opening and binding, used or not. The identity key and the party's other runs stay secret, the run goes on
answering requests, and the adversary may leak it again later. A party counts as sound for a certificate if it was never
corrupted, unless some run of it finished on the certificate's vouch and all such runs leaked, before or after their Finish. So
the claims hold for every vouch but those on which the party has runs and all of them leaked. A Leak before Open also lets the adversary
choose the key that this run finishes on, and so obtain the party's vouch for a key of its choice.

**Limits.** A run holds no lasting secret here: shares, openings and nonces are drawn fresh, as in the game with no Leak, so
that a Leak shows nothing of other runs partly by construction. The seed and the hedge of the specification are not modelled; there a
Leak that shows the party's lasting secret ends the hedge for its later runs.
A Leak only reads: no move copies a run or sets it back to an earlier state.

**The proof.** Forged vouches and MSIS are paid as in `Nilas.Statement.Bound`. For the rest, `spread` plays this game inside
the game with no Leak. There each run has a party number of its own, which holds a copy of its party's identity key
(`copies`), so that a Leak is a corruption of that number, after which `spread` plays the run itself. The reductions to MLWE and
SelfTargetMSIS are those of `Nilas.Statement.Bound` around `spread`. Since the keys below are copies, the claims are proved from
the steps of the proof of `Nilas.Bound` and are no corollary of it. The bounds keep their form, with `2 qS + n` moves in place of
`qS` and `extra` more calls of the oracles. Lists of keys and of runs stand for indexed tables: `copies` has `n (U + 1)` entries,
which the code here builds and scans, while an implementation would index them. The other limits of the game stay as its header lists them. -/
noncomputable section
namespace Nilas.Leak
open Common ShortLived Classical Function
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

/-! ## The game -/
/-- A move of the game, or a Leak of the run with this number. -/
abbrev Call := Move P I ⊕ ℕ
abbrev Reply : Call P I → Type := Two Move.Reply fun _ => Option (Run I.PK P.b)
variable {P I} in
def Call.isOracle : Call P I → Bool := Sum.elim Move.isOracle fun _ => false
variable {P I} in
def Call.isOffer : Call P I → Bool := Sum.elim Move.isOffer fun _ => false
/-- The game's state, and the numbers of the leaked runs. -/
abbrev Seen := State P I × List ℕ
/-- A Leak shows the run, changes nothing in it, and is noted if the run exists. -/
def host (a : Rho × Mat) : (x : Call P I) → Seen P I → Full P I (Reply P I x × Seen P I)
  | .inl x, g => (fun r => (r.1, r.2, g.2)) <$> Nilas.host P I a x g.1
  | .inr ℓ, g => pure (g.1.runs ℓ, g.1, if (g.1.runs ℓ).isSome then ℓ :: g.2 else g.2)
variable {P I} in
/-- The state in which a party also counts as corrupt if a run of it finished on `v` and all such runs leaked. -/
def exposed (a : Rho × Mat) (g : Seen P I) (v : Vouch) : State P I :=
  { g.1 with corrupt := (g.2.filterMap fun ℓ => ((g.1.runs ℓ).filter fun r => r.vouch a = some v ∧
      ∀ k r', g.1.runs k = some r' → r'.p = r.p → r'.vouch a = some v → k ∈ g.2).map (·.p)) ++ g.1.corrupt }
/-- The state that the test of a win reads: `exposed` at the certificate's vouch. -/
def tested (a : Rho × Mat) (out : Output I) (g : Seen P I) : Code I.PK P.b (State P I) := do
  let h ← G (.list out.L)
  pure (exposed a g ⟨h, out.c.S, out.c.pk a, out.c.terms⟩)
abbrev Adversary := (Rho × Mat) × List I.PK → Prog (Call P I) (Reply P I) (Output I)
/-- The game, for a test `wins` of a win. -/
def gameOf (wins : Rho × Mat → Output I → State P I → Code I.PK P.b Prop) (n : ℕ) (𝒜 : Adversary P I) : Code I.PK P.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (host P I a) (⟨keys, [], fun _ => none, 0, []⟩, [])).via (signing P I keys)
  wins a r.1 (← tested P I a r.1 r.2)
/-- The probability of a win as `Nilas.wins` tests it, by a party that is sound for the certificate. -/
def chance (n : ℕ) (𝒜 : Adversary P I) : ℝ := (lazy Point.law (gameOf P I (wins P I) n 𝒜) (fun _ => none) True).toReal
/-- The same with the whole verifier. -/
def verified (n : ℕ) (𝒜 : Adversary P I) : ℝ :=
  (lazy Point.law (gameOf P I (Verified.wins P I) n 𝒜) (fun _ => none) True).toReal
/-- An adversary of the game with no Leak, as an adversary of this one. -/
def quiet (𝒜 : Nilas.Adversary P I) : Adversary P I := fun i => (𝒜 i).via fun x => call (R := Reply P I) (.inl x)
/-- A bound on `chance` is a bound for the whole verifier, and an adversary that leaks nothing plays the game with no Leak. -/
def Covers : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n : ℕ),
  (∀ 𝒜, verified P I n 𝒜 ≤ chance P I n 𝒜) ∧ ∀ 𝒜, chance P I n (quiet P I 𝒜) = Nilas.chance P I n 𝒜

/-! ## Identity forgery and MSIS -/
/-- **MSIS**, as `Nilas.toMsis`. -/
def toMsis (n : ℕ) (𝒜 : Adversary P I) (a : Rho × Mat) : World.rom.Prog (Vec 7 Fq × Vec 8 Fq) := do
  let keys := List.ofFn (← each n fun _ => I.keygen)
  let r ← aside Point.law (((𝒜 (a, keys.map (·.1))).serve (host P I a) (⟨keys, [], fun _ => none, 0, []⟩, [])).via
    (plainly P I keys))
  let pts ← r.1.sigs.mapM fun s => (fun x => (x.2.1, s)) <$> recompute call (r.1.c.pk a) (formatted r.1.ctx r.1.M) s
  let pair := (pts.product pts).find? fun x => x.1.1 = x.2.1 ∧ x.1.2 ≠ x.2.2
  pure (pair.elim 0 fun x => (x.1.2.z - x.2.2.z, -(a.2.app (x.1.2.z - x.2.2.z))))
/-- The host of `toEuf`: a corruption of `p` is refused, and a Leak is answered, since no run holds an identity key. -/
def refusing (p : ℕ) (a : Rho × Mat) : (x : Call P I) → Seen P I → Full P I (Reply P I x × Seen P I)
  | .inl (.corrupt q), g => if q = p then pure (none, g) else host P I a (.inl (.corrupt q)) g
  | x, g => host P I a x g
/-- **Forged vouches**, as `Nilas.toEuf`. -/
def toEuf [Inhabited I.Sig] (n p : ℕ) (𝒜 : Adversary P I) : I.Forger (Bytes × I.Sig) := fun pk =>
  aside Point.law (do
    let a ← sample (unif (Rho × Mat))
    let made ← each n fun _ => (I.keygen.via fun y => call (R := Two (Two (fun _ => Out) fun _ => Option I.Sig) Point.Ans)
      (.inl (.inl y)))
    let keys := List.ofFn fun i => if i.val = p then (pk, (made i).2) else made i
    let r ← ((𝒜 (a, keys.map (·.1))).serve (refusing P I p a) (⟨keys, [], fun _ => none, 0, []⟩, [])).via (byOracle P I p keys)
    let h ← call (R := Two (Two (fun _ => Out) fun _ => Option I.Sig) Point.Ans) (.inr (Point.list r.1.L))
    let v : Vouch := ⟨h, r.1.c.S, r.1.c.pk a, r.1.c.terms⟩
    let place := (r.1.c.S.zip r.1.c.vouches).find? fun x => r.1.L.key x.1 = some pk
    pure (formatted vouchContext v.bytes, place.elim default (·.2)))

/-! ## This game inside the game with no Leak -/
/-- `U + 1` copies of the list of identity keys: number `n k + p` holds the key of party `p`. -/
def copies {α : Type} (U : ℕ) (keys : List α) : List α := (List.replicate (U + 1) keys).flatten
/-- Programs that make moves of the game with no Leak. -/
abbrev Below := Prog (Move P I) Move.Reply
/-- What `spread` keeps: a state with the identity keys, the corrupt parties and the runs that it has taken over, and the
runs that it has not, each with its party. -/
abbrev Kept := State P I × List (ℕ × ℕ)
/-- The game's own code for a move, played on the kept state. -/
def onKept (a : Rho × Mat) (x : Move P I) (s : Kept P I) : Below P I (x.Reply × Kept P I) :=
  (fun r => (r.1, r.2, s.2)) <$> ((Nilas.host P I a x s.1).via (signing P I s.1.keys)).via fun y => call (Move.point y)
/-- Takes over the runs that `pick` names: run `ℓ` of party `p` has the number `n (ℓ + 1) + p` below, which is corrupted. -/
def takeOver (n : ℕ) (pick : ℕ × ℕ → Bool) (s : Kept P I) : Below P I (Kept P I) := do
  let g ← (s.2.filter pick).foldlM (fun (g : State P I) e => do
    let r ← call (Move.corrupt (n * (e.1 + 1) + e.2))
    pure { g with runs := update g.runs e.1 ((r.bind (·.2.head?)).map fun r => { r with p := e.2 }) }) s.1
  pure (g, s.2.filter (!pick ·))
/-- A request to run `ℓ` goes below, unless the run was taken over. -/
def toRun (a : Rho × Mat) (ℓ : ℕ) (x : Move P I) (s : Kept P I) : Below P I (x.Reply × Kept P I) :=
  if (s.1.runs ℓ).isSome then onKept P I a x s else (·, s) <$> call x
/-- How `spread` answers each call. It takes `U` Offers. -/
def relay (n U : ℕ) (a : Rho × Mat) : (x : Call P I) → Kept P I → Below P I (Reply P I x × Kept P I)
  | .inl (.point x), s => (·, s) <$> call (Move.point x)
  | .inl (.offer p L i), s => if p < n ∧ p ∉ s.1.corrupt ∧ s.1.next < U then do
      match ← call (Move.offer (n * (s.1.next + 1) + p) L i) with
      | .ok y => pure (.ok y, { s.1 with next := s.1.next + 1 }, (s.1.next, p) :: s.2)
      | .error e => pure (.error e, s)
    else pure (.error .malformed, s)
  | .inl (.open ℓ S ds salt sum terms), s => toRun P I a ℓ (.open ℓ S ds salt sum terms) s
  | .inl (.commit ℓ), s => toRun P I a ℓ (.commit ℓ) s
  | .inl (.finish ℓ ops), s => toRun P I a ℓ (.finish ℓ ops) s
  | .inl (.reveal ℓ k salt ds sum ctx M), s => toRun P I a ℓ (.reveal ℓ k salt ds sum ctx M) s
  | .inl (.answer ℓ k ops), s => toRun P I a ℓ (.answer ℓ k ops) s
  | .inl (.other p ctx M), s => onKept P I a (.other p ctx M) s
  | .inl (.corrupt p), s => takeOver P I n (·.2 = p) s >>= onKept P I a (.corrupt p)
  | .inr ℓ, s => (fun s => (s.1.runs ℓ, s)) <$> takeOver P I n (·.1 = ℓ) s
/-- The identity keys: the first `n` numbers below make no run, and corrupting them gives the keys. -/
def fetch (n : ℕ) (pks : List I.PK) : Below P I (List (I.PK × I.SK)) :=
  (·.filterMap id) <$> (List.range n).mapM fun p =>
    (fun r => pks[p]?.bind fun pk => r.map fun r => (pk, r.1)) <$> call (Move.corrupt p)
/-- **The adversary below.** -/
def spread (n U : ℕ) (𝒜 : Adversary P I) : Nilas.Adversary P I := fun i => do
  let keys ← fetch P I n i.2
  (·.1) <$> (𝒜 (i.1, keys.map (·.1))).serve (relay P I n U i.1) (⟨keys, [], fun _ => none, 0, []⟩, [])
/-- `Nilas.toCore` with `U + 1` copies of the `n` identity keys. A reduction reads number `j` as key `j mod n`. -/
def toCoreOn (n U u : ℕ) (ℬ : Nilas.Adversary P I) : ShortLived.Adversary (signer P) := fun a =>
  aside Priv.law (do
    let keys := copies U (List.ofFn (← each n fun _ => I.keygen.via fun y => core P I (.hash y)))
    let r ← (ℬ (a, keys.map (·.1))).serve (coreHost P I U u a) ⟨⟨keys, [], fun _ => none, 0, []⟩, fun _ => none, fun _ => none,
      fun _ => 0, fun _ => 0, fun _ => none, fun _ => none, fun _ => 0⟩
    pure (formatted r.1.ctx r.1.M, r.1.sigs))
/-- **The layer** for the guess `u`. A Leak of run `u` ends the guess, and a Leak of another run costs nothing. -/
def toCore (n U u : ℕ) (𝒜 : Adversary P I) : ShortLived.Adversary (signer P) := toCoreOn P I n U u (spread P I n U 𝒜)

/-! ## The claims -/
/-- At most `qS` moves other than oracle calls, Leaks among them, at most `U` Offers, and at most `w` signatures. -/
def Moves (𝒜 : Adversary P I) (qS U w : ℕ) : Prop := ∀ i,
  (𝒜 i).Calls (fun x => !x.isOracle) qS ∧ (𝒜 i).Calls Call.isOffer U ∧ Leaves (fun o => o.sigs.length ≤ w) (𝒜 i)
/-- The calls of the oracles that `spread` makes for the runs that it took over and for the identity keys. -/
def extra (qS qI : ℕ) : ℕ := qS * (P.T + 5 + qI)
variable [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
def outside (n w : ℕ) (𝒜 : Adversary P I) : ℝ :=
  ∑ p ∈ Finset.range n, I.euf (Env.random fun _ => unif Out) (toEuf P I n p 𝒜) +
    if 1 < w then World.rom.msis87 (toMsis P I n 𝒜) else 0
def latticeAt (n U u : ℕ) (𝒜 : Adversary P I) : ℝ :=
  keyFactor (signer P) W eS * World.rom.mlwe87 (toKey W (toCore P I n U u 𝒜)) +
    endFactor (signer P) W eS * World.rom.stmsis87 (toSis W (toCore P I n U u 𝒜))
/-- `Nilas.classicalSide` at the reductions and counts of this game. -/
def classicalSide (n q qS U w qI : ℕ) (𝒜 : Adversary P I) : ℝ :=
  let N : ℝ := calls P n (q + extra P qS qI) (2 * qS + n) w qI
  outside P I n w 𝒜 + N * (2 * N + handles P U) / 2 ^ 512 + handles P U * (N + handles P U) / 2 ^ 384 +
    ∑ u ∈ Finset.range U, (P.cap * (N + 4 * P.cap + 8 * w + 4) * μ + latticeAt P I W eS n U u 𝒜)
/-- `Nilas.rulesSide` at the reductions and counts of this game, with the rules passed through `spread`. -/
def rulesSide (n qS U w qI : ℕ) (𝒜 : Adversary P I) (v : Rules) : ℝ :=
  let m := own P n (2 * qS + n) w qI
  let v := v.under id (extra P qS qI)
  outside P I n w 𝒜 + 2 * v.collide 1 m (1 / 2 ^ 512) + handles P U ^ 2 / 2 ^ 385 +
    (√(∑ u ∈ Finset.range U, ((v.under (fun k => max k 2) m).set 1 (4 * P.cap + 8 * w + 4) P.cap (P.cap * μ) +
        latticeAt P I W eS n U u 𝒜) +
      v.hideE 1 m (handles P U / 2 ^ 384) + v.factor 1 m (2 ^ 512) + m * handles P U / 2 ^ 512) +
      v.hideX 1 m (handles P U / 2 ^ 384)) ^ 2
/-- **Nilas is unforgeable when runs leak**, against a classical adversary with at most `q` calls of the oracles. -/
def Bound : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
  (n q qS U w qI : ℕ) (𝒜 : Adversary P I), (signer P).Fit W eS μ → Bounded I qI → Moves P I 𝒜 qS U w →
  (∀ i, (𝒜 i).Calls Call.isOracle q) → chance P I n 𝒜 ≤ classicalSide P I W eS μ n q qS U w qI 𝒜
/-- **The same under the rules on oracles.** At the classical shadow of a quantum adversary the terms are advantages of the
reductions run on the shadow; `Nilas.Statement.LeakQuantum` makes them advantages of quantum programs. -/
def BoundRules : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
  (n qS U w qI : ℕ) (𝒜 : Adversary P I) (v : Rules), (signer P).Fit W eS μ → Bounded I qI → Moves P I 𝒜 qS U w →
  v.Bounds Call.isOracle 𝒜 → chance P I n 𝒜 ≤ rulesSide P I W eS μ n qS U w qI 𝒜 v
end Nilas.Leak
