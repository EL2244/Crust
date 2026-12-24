import Rime.Statement
/-! # Rime: the bound for signers that hedge the salt

The game is that of Rime/Statement.lean, but before each Commit the host replaces the coordinator's salt by the first 32 bytes of
SHAKE256 on the head "rime/keygen/hedge", the party's seed, the salt and 32 bytes x. This is the same random function that the
adversary and all other steps call. The adversary names x with the request, so it may repeat or choose these bytes, and an adversary that draws x and
does not read it again plays a sound source. The claim is Lemma A of proofs/resets-rime.md for static corruption and classical
calls. No state or offer is copied, as in the game with no hedge. -/
noncomputable section
namespace Rime.Hedge
open Classical Finset Function Common
open Model (Tests Counts Move Output setting signer code)
variable {ρ : Row} {W : World ρ.n} {α : Type} (w : Encoding.Wire (setting ρ W))

/-- The input of the hedge. -/
def input (seed salt x : Key) : Bytes := Encoding.frame "rime/keygen/hedge" [seed.bytes, salt.bytes, x.bytes]
/-- The first 32 bytes of an answer. -/
def salted (o : B (code w).L) : Key := (Whole.stream o).cut 0 32
/-- Each move comes with 32 bytes, which Commit alone reads. -/
abbrev Heard : (shakes w).O ⊕ Move ρ W × Key → Type := Two (shakes w).Rep fun y => y.1.Reply
abbrev Player (α : Type) := Model.Keys ρ W → Prog ((shakes w).O ⊕ Move ρ W × Key) (Heard w) α
/-- The host hedges the salt of a Commit under the seed of the process's party, and else answers as in the game with no hedge. -/
def host : (y : (shakes w).O ⊕ Move ρ W × Key) → Model.State ρ W → Prog (shakes w).Z (shakes w).V (Heard w y × Model.State ρ W)
  | .inl o, s => Model.host checks (shakes w) (.inl o) s
  | .inr (.request m (.commit hd salt), x), s => (s.processes[m]?).elim (pure (none, s)) fun p =>
      .ask (.inr (.o (input (s.seed p.2.i) salt x))) fun o => Model.host checks (shakes w) (.inr (.request m (.commit hd (salted w o)))) s
  | .inr (y, _), s => Model.host checks (shakes w) (.inr y) s
/-- The probability that A forges, with the wins and counts of forgeChance. -/
def chance (k : Counts) (fewest : Prop) (weak : Bool) (A : Player w (Output ρ W)) : ℝ :=
  (Game.on (shakes w).ν (Model.setup.via (shakes w).text) (host w) fun f s => (Model.final k fewest weak (f, 0) s).via (shakes w).text).chance A

/-! ## The adversary of the game with no hedge -/
/-- What it notes: the party of each process, and a table of the answers that it drew, by party, salt and x. -/
structure Noted where (parties : List (Fin ρ.n)) (drawn : Fin ρ.n × Key × Key → Option (B (code w).L))
abbrev Bare := Prog ((shakes w).O ⊕ Move ρ W) (Model.Replies (shakes w))
def move (y : Move ρ W) : Bare w y.Reply := call (R := Model.Replies (shakes w)) (.inr y)
/-- It passes each call and each move on, and draws the hedged salt itself. -/
def unhedge : (y : (shakes w).O ⊕ Move ρ W × Key) → Noted w → Bare w (Heard w y × Noted w)
  | .inl o, t => (·, t) <$> call (R := Model.Replies (shakes w)) (.inl o)
  | .inr (.request m (.commit hd salt), x), t => (t.parties[m]?).elim (pure (none, t)) fun i =>
      (t.drawn (i, salt, x)).elim (sample (unif _)) pure >>= fun o =>
        (·, { t with drawn := update t.drawn (i, salt, x) o }) <$> move w (.request m (.commit hd (salted w o)))
  | .inr (.recover i r, _), t => (fun b => (b, if b then { t with parties := t.parties ++ [i] } else t)) <$> move w (.recover i r)
  | .inr (y, _), t => (·, t) <$> move w y
variable {w}
def Player.bare (A : Player w α) : Model.Player (shakes w) α := fun vk => Prod.fst <$> (A vk).serve (unhedge w) ⟨[], fun _ => none⟩

/-- The term: twice the chance that a call, of the adversary or of honest code, holds a seed, or that two seeds are equal. -/
def term (ρ : Row) (qH qM : ℕ) : ℝ := ((2 * ρ.n * (qH + 2 ^ 19 * (qM + 2)) + ρ.n ^ 2 : ℕ) : ℝ) / 2 ^ 256
/-- **A hedged salt is a free salt.** The two chances differ by the term at most, in both directions. The adversary with no hedge makes no more calls and moves,
and the term is at most four units of the bound with numbers. -/
def Free : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (w : Encoding.Wire (setting ρ W)) (A : Player w (Output ρ W)) qH qM,
  (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM →
  (∀ k fewest weak, |chance w k fewest weak A - forgeChance w k fewest weak A.bare| ≤ term ρ qH qM) ∧
    Calls A.bare qH ∧ Moves A.bare qM ∧ term ρ qH qM ≤ 4 * unit ρ qH qM
/-- The bounds with numbers, with identity keys under EUF-CMA and in the game with named rnd. -/
def Numbers : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k, Premises (W := W) U i w k → Capped W →
  ∀ weak (A : Player w (Output ρ W)) qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM → let ε := unit ρ qH qM
    (∀ δ d, GivesUp W δ →
      chance w k True weak A ≤ 4 * ε + ∑ h ∈ univ \ W.C, partyTerms (W := Model.counting W h) weak U i (inner h A.bare) ε
        (identityTerms (W := Model.counting W h) δ d (inner h A.bare) ε qM) ∧
      chance w k False weak A ≤ 4 * ε + partyTerms weak U i (direct A.bare) ε (identityTerms δ d (direct A.bare) ε qM)) ∧
    chance w k True weak A ≤ 4 * ε + ∑ h ∈ univ \ W.C, partyTerms (W := Model.counting W h) weak U i (inner h A.bare) ε
      (namedRndTerms (W := Model.counting W h) (inner h A.bare)) ∧
    chance w k False weak A ≤ 4 * ε + partyTerms weak U i (direct A.bare) ε (namedRndTerms (direct A.bare))
end Rime.Hedge
