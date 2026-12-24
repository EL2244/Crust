import Freshet.Dealing.Statement.Showing
/-! # Freshet: tables whose entries name no session

In the preparation's game (`Dealing.Statement.Game`) the entries of a table enter `tab` under the number `κ K + k` of their key,
so they name their session, and the reduction to the views game reads the session there. The specification and the code have
no such numbers. This file removes them. Its game is the one with leaves and their showing (`Dealing.Statement.Showing`), with
one change: a party hashes the entries by the place `k` of their key in the session, from 0 (`ents`, `table`). So two sessions
may hash equal entries, and only the digest `pd` of the plan and keys, which stands in front of the input, keeps them apart.

A forger in this game gives a forger in the game with leaves (`toNumbered`). It notes the session of each `pd` that it sees, and
renumbers the entries in each call of `G(table, …)` by the session noted for the first 64 bytes of the input. An honest party
may be the first to compute a `pd`. So the reduction keeps each honest party's plan and keys, which follow from the accepted
requests, and calls the digest itself after an accepted table. The two runs part only if a fresh `pd` meets an earlier one, or
the first 64 bytes of an earlier input of `G(table, …)`. This costs `(qh + qm)²/2^512`. So the joined bounds hold here, with
the loss of the locks paid once for the one list of parties. The reduction's own calls move each term from `qh` to
`qh + (f + 1) qm` calls, so a move counts as 70 calls of `G` in place of 61 at 25 parties with one key a session (0.2 bits).

**What still differs from the specification.** Here `pd` is one call of an oracle at the number of the session, the plan and the
key vectors `t`. The specification hashes the session's identifier `sid` into the deal's digest and this into the plan's digest, and
puts the encoded keys `(ρ, t₁)` beside that digest in the input of `tab`. So the step rests on two features of all games of this folder:
a number stands for `sid` in each oracle of the dealing, and deals and plans are compared as values. No claim carries the bounds
over this step. These events would have to be paid.
* Two digests of the chain collide, or a call holds one before it is drawn, which is of the order of `Q²/2^512`.
* A call of the table's hash holds the true `t₁` of a key before the opening, when a reduction does not know `t` yet. The pad of an honest
  lot hides `t` until then, up to the guesses of hidden values that `lossDeal` pays, and a value of `t₁` has mass under `2^-4900` in the mean over the matrix
  (Lemma 1 of `proofs/freshet-quantum.md`).
* Two sessions have one `tab`. A signed notarize vote names `tab` and no session, so it would then pass in both, while the games here
  read it from the record of one session. This needs a collision of `pd` or `tab`.

All other limits of the two games stay. The tie to the code rests on the preparation's game, and not on this one. -/
noncomputable section
namespace Freshet.Dealing.Unnumbered
open Common ShortLived Classical Finset Function
open Showing (Code up)

variable {G : Setting}
/-- The entries of a table, by view of the session. -/
abbrev Entries (G : Setting) := Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))
/-- The entries as `G(table, …)` takes them here: for place `k` of a key in its session and each of its views, the number of the
nonce among the key's nonces and the `w₁`. No session enters. -/
def ents (entries : Entries G) (k : ℕ) (n : Fin G.L) : Option (Fin G.L × Vec 6 (ZMod 16)) :=
  if h : k * G.L + n.val < G.V then (entries ⟨_, h⟩).map fun e => (⟨e.1.val % G.L, Nat.mod_lt _ n.pos⟩, e.2) else none
/-- The step of honest party `l` at a request for a table. It is that of `act`, with these entries in the hash. -/
def table (s : State G) (κ : Fin G.U) (l : Party G) (entries : Entries G) (extra : Bytes) : O G (Option Unit × State G) :=
  let p := s.proc κ l
  match p.plan with
  | some π => if s.HoldsPlan κ l π ∧ (∀ k, p.keys k ≠ none) ∧ p.table = none ∧ Plan.Entries π entries then do
      let pd ← read (.tab κ π fun k => (p.keys k).getD 0)
      let tab ← read (.g (.table (List.ofFn pd ++ extra) (ents entries)))
      pure (some (), s.put κ l { p with table := some (tab, entries) })
    else pure (none, s)
  | none => pure (none, s)
/-- The host answers all other moves as in the game with leaves. -/
def host (a : Rho × Mat) (sk : Party G → G.Γ.SK) : (x : Showing.Move G) → State G → Code G (x.Reply × State G)
  | .base (.ask κ l (.table entries extra)), s => if l ∈ G.C then pure (none, s) else up (table s κ l entries extra)
  | x, s => Showing.host a sk x s
def game (𝒜 : Showing.Adversary G) : Code G (Ending G) := do
  let a ← sample (unif (Rho × Mat))
  let k ← up (each G.N fun _ => G.Γ.keygen.via fun x => read (.h x)); let pub := fun i => (k i).1
  let r ← (𝒜 (a, pub)).serve (host a fun i => (k i).2) .empty
  pure ⟨a, pub, r.1, ← up (passes a pub r.1), r.2⟩
def chance (𝒜 : Showing.Adversary G) (E : Ending G → Prop) : ℝ :=
  (lazy Showing.Point.law (E <$> game 𝒜) (fun _ => none) True).toReal

/-! ## The forger in the game with leaves -/
/-- What it keeps: the session noted for each `pd`, and the plan and the keys of each honest process. -/
structure Notes (G : Setting) where
  (names : Bytes → ℕ) (plan : Fin G.U → Party G → Option (Plan G)) (keys : Fin G.U → Party G → Fin G.K → Option (Vec 6 Fq))
abbrev Lower (G : Setting) := Prog (Showing.Move G) Showing.Move.Reply
def oracle (z : Point G) : Lower G (Option z.Ans) := call (Showing.Move.base (.call z))
/-- The entries under the numbers of the keys of session `κ`. -/
def shift (κ : ℕ) (e : Ents G) : Ents G := fun j => if κ * G.K ≤ j then e (j - κ * G.K) else fun _ => none
/-- It calls the digest of a plan and keys, and notes the session for the answer. -/
def noted (κ : Fin G.U) (π : Plan G) (t : Fin G.K → Vec 6 Fq) (n : Notes G) : Lower G (Option Dig × Notes G) :=
  (fun pd : Option Dig => (pd, { n with names := pd.elim n.names fun d => update n.names (List.ofFn d) κ })) <$>
    oracle (.tab κ π t)
/-- After party `l` has accepted a request, it notes the plan, or the key that the openings give, or the session of `pd`. -/
def after (κ : Fin G.U) (l : Party G) : Ask G → Notes G → Lower G (Notes G)
  | .echoPlan π, n => pure { n with plan := update n.plan κ (update (n.plan κ) l (some π)) }
  | .key k ops, n => match n.plan κ l with
    | some π => do
      let o ← each (β := Option (Dig × RangeKeys.Cover G.toSetting)) G.D fun i =>
        oracle (.commit (κ, π.place (.inl k) i) (ops i))
      let t := π.sum k - ∑ i, ((o i).getD 0).2.1
      pure { n with keys := update n.keys κ (update (n.keys κ) l (update (n.keys κ l) k (some t))) }
    | none => pure n
  | .table .., n => match n.plan κ l with
    | some π => Prod.snd <$> noted κ π (fun k => (n.keys κ l k).getD 0) n
    | none => pure n
  | _, n => pure n
def plays : (x : Showing.Move G) → Notes G → Lower G (x.Reply × Notes G)
  | .base (.call (.tab κ π t)), n => noted κ π t n
  | .base (.call (.g (.table x e))), n => (·, n) <$> oracle (.g (.table x (shift (n.names (x.take 64)) e)))
  | .base (.ask κ l y), n => do
    let r ← call (Showing.Move.base (.ask κ l y))
    if r.isSome then (r, ·) <$> after κ l y n else pure (r, n)
  | x, n => (·, n) <$> call x
/-- **The reduction.** It passes each move on, and renumbers the entries in calls of `G(table, …)`. -/
def toNumbered (𝒜 : Showing.Adversary G) : Showing.Adversary G := fun i =>
  Prod.fst <$> (𝒜 i).serve plays ⟨fun _ => 0, fun _ _ => none, fun _ _ _ => none⟩

/-! ## Claims -/
/-- **The numbers of keys can be dropped from a table.** In any setting, each event at the end of this game is at most
`(qh + qm)²/2^512` more likely than in the game with leaves under `toNumbered`, which makes at most `D = f + 1` more calls for each
move that is no call. -/
def Reduces : Prop := ∀ (G : Setting) (𝒜 : Showing.Adversary G) (qh qm : ℕ), (∀ i, (𝒜 i).Calls Showing.Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) qm) →
  (∀ E, chance 𝒜 E ≤ Showing.chance (toNumbered 𝒜) E + ((qh + qm : ℕ) : ℝ) ^ 2 / 2 ^ 512) ∧
    (∀ i, (toNumbered 𝒜 i).Calls Showing.Move.isHash (qh + G.D * qm)) ∧ ∀ i, (toNumbered 𝒜 i).Calls (fun x => !Showing.Move.isHash x) qm
/-- The two small terms that leaves and unnumbered tables add. -/
def added (G : Setting) (qh qm : ℕ) : ℝ := ((qh + G.D * qm : ℕ) : ℝ) / 2 ^ 256 + ((qh + qm : ℕ) : ℝ) ^ 2 / 2 ^ 512
/-- **The forgery theorem with leaves, on tables that name no session.** -/
def Unforgeable : Prop := ∀ (G : Setting) (w : ℕ), G.Fit → G.SchemeCalls w → ∀ (W : Widths) (eS μ e δ : ℝ),
  G.views.S.Fit W eS μ → 0 ≤ e → Core.ImageNear G.views.S e δ → 0 ≤ δ →
  ∀ (o₀ : G.views.S.Off) (𝒜 : Showing.Adversary G) (qh qm : ℕ),
  (∀ i, (𝒜 i).Calls Showing.Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) qm) →
  chance 𝒜 Ending.Forged ≤ bound w W eS μ e δ o₀ (Showing.toBase (toNumbered 𝒜)) (qh + G.D * qm) qm + added G qh qm
/-- **The same with one term of MLWE for each key.** -/
def UnforgeableLate : Prop := ∀ (G : Setting) (w : ℕ), G.Fit → G.SchemeCalls w → ∀ (W : Widths) (eS μ e δ : ℝ),
  G.views.S.Fit W eS μ → 0 ≤ e → Core.Late.RawNear W e δ → 0 ≤ δ → ∀ (𝒜 : Showing.Adversary G) (qh qm : ℕ),
  (∀ i, (𝒜 i).Calls Showing.Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) qm) →
  chance 𝒜 Ending.Forged ≤ boundLate w W eS e δ (Showing.toBase (toNumbered 𝒜)) (qh + G.D * qm) qm + added G qh qm
end Freshet.Dealing.Unnumbered
