import MoulinTables.Statement.Two.Game
import MoulinTables.Statement.Claims

/-! # Frazil in two rounds: the simulator and the theorem

The model, the costs and the points against proofs/frazil.md are those of three rounds (`Simulator` and `Claims`). The call for an attempt draws 385
values for each known seed. A term for bad values of SampleInBall stands in place of the term `Q Q_h 2^-379` of that file. The known error now reads the challenge,
which is drawn apart from the pieces. The garbled tables, rows and bundles, and the chains, locks, pads and showings that realize Answer and
Reclaim (Lemma 3 there), are no part of these claims. The end is key-only forgery with `t` given. The step to the standard's own game (`Common/LowBits`,
with about `2^38` signing queries, where proofs/frazil.md asks for `10^7`) is not joined. One call for an attempt costs the forger `2^28.6` draws at 17 of 25 beside 8. -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits smoothFactor)
variable {p : Profile}

/-! ## The simulator -/
/-- The response of an attempt, drawn from public values. -/
def Split.response (s : Split p) (C : Finset p.Party) (a : Name) : PMF Pair := do
  let x ← p.row.table
  indep₂ (fun i => let H := p.wide a i \ C
      gauss (√(#H) * p.dev.1) (p.row.step₁ * x.1 i + q * (∑ j ∈ H, s.base₁ j i).val / 2 ^ p.row.n + ∑ j ∈ H, s.move₁ j i))
    fun i => let H := p.narrow a i \ C
      gauss (√(#H) * p.dev.2) (p.row.step₂ * x.2 i + q * (∑ j ∈ H, s.base₂ j i).val / 2 ^ (p.row.n - 1) + ∑ j ∈ H, s.move₂ j i)
variable (p) in
/-- The plan for a live position holds its attempt, the challenge, `v` and the verdict. It stands under the name in the place of the kit, which List
tests to be that of the attempt. Honest preparers ask under the planned challenge alone. -/
structure Sim where
  covers : Name → Cover p.row p.seeds := fun _ => ⟨0, 0, 0⟩
  ahead : Name → Ahead := fun _ => {}
  plans : Name → Option (Name × Chal × Fm p.seeds × Bool) := fun _ => none
  shifts : Toss × Listing p × ℕ → Option Plus := fun _ => none
/-- The walk along a complete list, from position `i` on. It gives the values that the hash shall take. -/
def walk (A : Mat) (l : Listing p) (κ : Toss) : List Position → ℕ → Bool → Sim p → PMF (Writes × Sim p)
  | [], _, _, s => pure ([], s)
  | x :: rest, i, live, s => do
    let r ← lookUp s.shifts (κ, l, i); let h := s.ahead x.attempt
    let o ← if live then pure h.values else unif (Fin 16 → Out)
    let v ← unif (Fm p.seeds); let b ← biased (.ofReal ((s.covers x.attempt).rate p.digit (h.chal.getD 0) v))
    let tested := live && h.chal.isSome
    let plans := if tested then update s.plans x.kit (some (x.attempt, h.chal.getD 0, v, b)) else s.plans
    let w ← walk A l κ rest (i + 1) (tested && !b) { s with shifts := r.2, plans }
    pure ((l.msg, List.ofFn fun j => (p.candidate A x.commit r.1 j, o j)) :: w.1, w.2)
/-- The answers of the simulator. -/
def simulate (k : Public) : (x : Ask p) → Sim p → Prog Seed (fun _ => Out) ((x.Reply × Writes) × Sim p)
  | .key, s => pure ((some k, []), s)
  | .attempt a known, s => (fun r => ((r, []), { s with covers := update s.covers a ⟨known, r.1, r.2⟩ })) <$> sample (unif _)
  | .coin _, s => pure (((), []), s)
  | .commit a C split, s => do
    let o ← sample (unif (Fin 16 → Out)); let c ← each 16 fun j => sampleInBall <$> call fun i => o j (i.castLE (by norm_num))
    let e ← sample (unif (Vec 5 Fq)); let z ← sample (split.response C a); let Ω ← sample (unif (Vec 6 Fq))
    let Ω := (firstAdmitted c).elim Ω fun c => image k.1.2 z - scale c k.2
    pure (((e, Ω - k.1.2.app e), []), { s with ahead := update s.ahead a ⟨o, firstAdmitted c, modq z.1 - e⟩ })
  | .plus κ l i, s => (fun r => ((r.1, []), { s with shifts := r.2 })) <$> sample (lookUp s.shifts (κ, l, i))
  | .complete l, s => do
    let κ ← sample (unif Toss); let w ← sample (walk k.1.2 l κ (l.positions.take 16) 0 true s)
    pure ((κ, w.1.take 16), w.2)
  | .answer a c, s => (fun v => ((((s.plans a).elim v fun π => if π.1 = a ∧ π.2.1 = c then π.2.2.1 else v,
      (s.plans a).bind fun π => if π.2.2.2 then some (s.ahead a).response else none), []), s)) <$> sample (unif (Fm p.seeds))
variable (p) in
/-- The simulator alone, as a signer of `Common/KeyOnly` whose own steps are not used. -/
abbrev bare : Signer where
  Call := Ask p
  Reply := Ask.Reply
  State := Vault p
  Side := Unit
  Sim := Sim p
  key := pure 0
  start := {}
  step k x s := sample (Vault.answer k x s)
  valid _ := True
  simStart := {}
  sim := simulate
/-- The key-only forger. It runs the adversary once, with the honest preparers around it, beside the simulator. -/
def forger (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (k : Public) : P (Bytes × Sig) :=
  toNma (bare p) (Prod.fst <$> around C C' Q A) k

/-! ## One use -/
/-- Items are drawn once and before use. An attempt is committed once, the vault opens it once, and a coin shows once. A party may send a body for a
reclaimed attempt twice, which these calls do not show. An attempt of an earlier complete
list stands there after a position that has passed. An answer comes in the latest list of its attempt, after refusals at all earlier positions. -/
def Allows (u : Used) : Ask p → Prop
  | .attempt a _ => .attempt a ∉ u.made
  | .coin n => .coin n ∉ u.made
  | .commit a .. => .attempt a ∈ u.made ∧ a ∉ u.committed
  | .complete l => .coin l.coin ∈ u.made ∧ l.coin ∉ u.tossed ∧ (l.positions.map (·.attempt)).Nodup ∧ ∀ x ∈ l.positions,
      x.attempt ∈ u.committed ∧ x.attempt ∉ u.tested ∧
      ∀ n, ∀ l' ∈ u.lists n, ∀ i : ℕ, ∀ y ∈ l'[i]?, y.attempt = x.attempt → ∃ z ∈ l'.take i, (n, z.attempt) ∈ u.passed
  | .answer a c => a ∉ u.tested ∧ Fit c ∧ ∃ l ∈ u.lists (u.latest a), ∃ i : ℕ, ∃ x ∈ l[i]?,
      x.attempt = a ∧ ∀ z ∈ l.take i, z.attempt ∈ u.tested ∧ (u.latest a, z.attempt) ∉ u.passed
  | _ => True
def noted (u : Used) : (x : Ask p) → x.Reply → Used
  | .attempt a _, _ => { u with made := insert (.attempt a) u.made }
  | .coin n, _ => { u with made := insert (.coin n) u.made }
  | .commit a .., _ => { u with committed := insert a u.committed }
  | .complete l, _ => { u with
      tossed := insert l.coin u.tossed, lists := update u.lists l.coin (some l.positions)
      latest := fun a => if ∃ x ∈ l.positions, x.attempt = a then l.coin else u.latest a }
  | .answer a _, z => { u with tested := insert a u.tested, passed := if z.2 = none then u.passed else insert (u.latest a, a) u.passed }
  | _, _ => u
/-- Each call of the vault on each path is allowed, whatever the replies are. -/
def Obeys {α : Type} : Code p α → Used → Prop
  | .ret _, _ => True
  | .draw _ k, u => ∀ b, Obeys (k b) u
  | .ask (.inl _) k, u => ∀ r, Obeys (k r) u
  | .ask (.inr x) k, u => Allows u x ∧ ∀ r, Obeys (k r) (noted u x r)
/-- **One use** (what Lemma 2 (a) and (b) say of the calls). -/
def OneUse : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : Adversary p α), p.Ok → C ⊆ C' → #C' ≤ p.f →
  Obeys (around C C' Q A) {}

/-! ## The theorem -/
/-- The adversary makes at most `h` calls of the hash and `m` other calls. -/
def Adversary.Calls {α : Type} (A : Adversary p α) (h m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧ Law.Calls Sum.isRight A m
/-- Key-only forgery of stock ML-DSA-65 with `t` given, with the term for collisions. -/
def endTerm (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) : ℝ :=
  World.rom.nma65 true (forger C C' Q A) + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512
/-- **The theorem, for one key,** at the order 256. -/
def Unforgeable : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ),
  p.Ok → C ⊆ C' → #C' ≤ p.f → Q ≤ 2 ^ 65 → A.Calls h m →
  Pr (game C C' Q A) ≤ p.row.floor Q h m + smoothFactor ^ (3 * Q) * Real.exp (Q * p.row.loss) * endTerm C C' Q A h m ^ (1 - 1 / 256 : ℝ)
/-- **In numbers.** Beside the floor, the end term is raised by at most `0.21 + a/256` bits from `2^-a` on. At `2^65` attempts the floor is `2^-94` on row 2s,
where `2^-128` lies under it from `2^31` attempts on, and `2^-192` from one attempt on. On rows 2 and 2f the far end adds at most `2^-460`, and the floor is under `2^-204` for `h` and `m` up to
`2^128`, and under `2^-216` for `m` up to `2^110`. -/
def InNumbers : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (a : ℝ),
  p.Ok → C ⊆ C' → #C' ≤ p.f → Q ≤ 2 ^ 65 → A.Calls h m →
  Pr (game C C' Q A) ≤ p.row.floor Q h m + 2 ^ (0.21 + a / 256) * max (endTerm C C' Q A h m) (bits a)
/-- The forger calls the hash once for each call of the hash, and at most 544 times for each other call of the adversary. -/
def ForgerCalls : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (k : Public),
  A.Calls h m → Law.Calls (fun _ => true) (forger C C' Q A k) (h + 544 * m)

end MoulinTables.Two
