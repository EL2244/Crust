import RimeEarned.Statement.NoCheck
import RimeCapped.Witness.ControlClaims
import RimeCapped.Witness.Stock
import RimeCapped.Witness.RowsClaims
import RimeCapped.Witness.Any.RowsClaims
/-! # Witnesses and controls for earned responses

The premises can be met and both wins can occur. On credits alone the count is reached, and it passes its bound without a rule. Sessions are played in toys that do not
meet the premises of the theorems, with one attempt in a list and no copy. No claim says how often a run signs. -/
noncomputable section
namespace RimeEarned.Wit
open Classical Finset Function Relation Common RimeCapped Row
open RimeCapped.Wit (Lead Steady smallChoice first flat)

/-! ## Credits alone -/
/-- The pairs K; D of the sixteen rows of Table 6 of proofs/rime-earned.md, and the price at C = 16 D. -/
def pairs : List (ℕ × ℕ) := [(9, 19), (68, 121), (556, 852), (186, 284), (9, 19), (103, 184), (40, 77), (121, 199), (12, 25), (5, 9), (17, 32),
  (10, 21), (16, 30), (60, 115), (47, 82), (250, 357)]
def price (D : ℕ) : Price := ⟨D, 16 * D, 4⟩
/-- **The count is reached.** If K + D ≤ C + 1, one caller gets ⌊n K/D⌋ responses from n sessions. The sixteen prices meet this and C ≥ max(K, 4 D), and
Q = ⌊2^44/D⌋ covers them at Q_a = 2^44. -/
def Reached : Prop := (∀ K (pr : Price), 1 ≤ pr.D → K + pr.D ≤ pr.C + 1 → ∀ n, ∃ w : Credit.World Unit Unit,
    ReflTransGen (Credit.Step K pr) ⟨0, 0, 0, 0⟩ w ∧ w.att () = n * K ∧ w.copies () = 0 ∧ w.res () = n * K / pr.D) ∧
  ∀ x ∈ pairs, let pr := price x.2; 1 ≤ pr.D ∧ x.1 + pr.D ≤ pr.C + 1 ∧ max x.1 (4 * pr.D) ≤ pr.C ∧ pr.Covers x.1 (2 ^ 44) 0 (2 ^ 44 / x.2)
inductive Rule | test | key | load | act | refund | ceiling | commit
/-- One further step at the price 19: a response with no (E1), a credit that passes to another key, a credit that another caller loads, two responses that
pass one test, a charge that comes back at Expire, a copy with no ceiling, and a rise at Commit, before any attempt has passed Open. -/
inductive Slip : Rule → Credit.World Bool Bool → Credit.World Bool Bool → Prop
  | test (w k u) : Slip .test w { w with credit := update w.credit (k, u) (w.credit (k, u) - 19), res := update w.res k (w.res k + 1) }
  | key (w k k' u) : Slip .key w { w with credit := update (update w.credit (k, u) 0) (k', u) (w.credit (k, u)) }
  | load (w k u u') : Slip .load w { w with credit := update w.credit (k, u') (w.credit (k, u)) }
  | act (w k u) : 19 ≤ w.credit (k, u) →
      Slip .act w { w with credit := update w.credit (k, u) (w.credit (k, u) - 2 * 19), res := update w.res k (w.res k + 2) }
  | refund (w k u) : 0 < w.res k → Slip .refund w { w with credit := update w.credit (k, u) (w.credit (k, u) + 19) }
  | ceiling (w k u v) : Slip .ceiling w { w with credit := update w.credit (k, u) v, copies := update w.copies k (w.copies k + 1) }
  | commit (w k u) : Slip .commit w { w with credit := update w.credit (k, u) (min 304 (w.credit (k, u) + 9)) }
/-- **Each rule is needed.** At K = 9, D = 19 and C = 304 the bound of the counting lemma fails with each further step, and from credits that start at 19. -/
def Passed : Prop := let past (w : Credit.World Bool Bool) := ∃ k, w.att k + w.copies k * 304 < 19 * w.res k
  (∀ r, ∃ w, ReflTransGen (fun a b => Credit.Step 9 (price 19) a b ∨ Slip r a b) ⟨0, 0, 0, 0⟩ w ∧ past w) ∧
    ∃ w, ReflTransGen (Credit.Step 9 (price 19)) ⟨fun _ => 19, 0, 0, 0⟩ w ∧ past w

/-! ## The games can be played and won -/
section
variable {ρ : Row} {U α : Type} (pr : Price) (D : Draws ρ) (i : Fin ρ.T)
/-- Requests of the base, sent by the caller u. -/
def sentBy (u : U) (p : Lead D α) : Prog (Request ρ U) (Request.Reply D) α := p.via fun m => call (Request.base u m)
/-- The chance that the caller's result meets E. -/
def sees (B : Prog (Request ρ U) (Request.Reply D) α) (E : α → Prop) : ℝ :=
  Pr <| aside (V' := Two (Cell.Ans D) fun _ => Dig) (fun | .inl c => c.law D | .inr _ => unif Dig) <| show Code D Prop from do
    let a ← sample (unif (Rho × Mat))
    (← sample (D.search 64)).elim (pure False) fun (x, _) => (E ·.1) <$> B.serve (party pr D i a x) start
/-- The session h goes through Sign, beside corrupt parties whose seeds are 0. -/
def signed (gid : Dig) (h : ℕ) (msg : Bytes) (e : Fin ρ.J) : OptionT (Lead D) Unit := do
  let (_, sd) ← RimeCapped.Wit.begin D i gid h 0
  let live ← OptionT.mk (call (Move.refine h (update 0 i sd) fun _ => some e) : Lead D _)
  let sd' ← OptionT.mk (call (Move.reveal h msg live) : Lead D _)
  discard (OptionT.mk (call (Move.sign h (update 0 i sd')) : Lead D _))
/-- Commit and Open of n sessions, from the number h on. -/
def spare (gid : Dig) (h n : ℕ) : Lead D Unit := (List.range n).forM fun k => discard (RimeCapped.Wit.begin D i gid (h + k) 0).run
/-- The caller true opens n sessions and takes one more through Sign. Then the caller false asks for the response j, and after it the caller true, who opens m
further sessions and asks again. -/
def asker (n m : ℕ) (gid : Dig) (msg : Bytes) (e : Fin ρ.J) (j : Fin ρ.K) :
    Prog (Request ρ Bool) (Request.Reply D) (Answer (Vec 5 ℤ) × Answer (Vec 5 ℤ) × Answer (Vec 5 ℤ)) := do
  sentBy D true do discard (call (Move.deal 0)); call (Move.name gid); spare D i gid 0 n; discard (signed D i gid n msg e).run
  let r ← call (Request.respond false n [j]); let r' ← call (Request.respond true n [j])
  sentBy D true (spare D i gid (n + 1) m)
  pure (r, r', ← call (Request.respond true n [j]))
end
/-- The reply to a request for one response after n sessions: wait if they earn less than D, and else the response. -/
def Due {β : Type} (pr : Price) (K n : ℕ) (r : Answer β) : Prop := if min pr.C (n * K) < pr.D then r = .wait else ∃ z, r = .sent [z]
/-- The toy of the base with nine attempts in a session. -/
def toy : Row := { RimeCapped.Wit.toy 256 with K := 9, ns := 9 }
/-- **A response is earned.** Let no draw or test fail. The other caller is surely refused, and the state stays. Its owner gets what is due. After a wait the state
stays and further sessions count, and after a response the attempt gives no second one. A toy with K = 9 meets the premises. So at D = 19 two sessions give wait and
a third gives the response, and at D = 0, where (E1) tests nothing, one session gives it. -/
def Plays : Prop := (∀ (ρ : Row) (pr : Price) (D : Draws ρ) i k n m gid msg e j, Steady D k → (∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) →
    1 ≤ pr.cap → sees pr D i (asker D i n m gid msg e j) (fun r => r.1 = .refused ∧ Due pr ρ.K (n + 1) r.2.1 ∧
      if r.2.1 = .wait then Due pr ρ.K (n + 1 + m) r.2.2 else ∀ z, r.2.2 ≠ .sent z) = 1) ∧
  ∃ D : Draws toy, Steady D 0 ∧ ∀ A x keys e, (places (ρ := toy) A x keys e).isSome
section
variable {G : Sharing} (pr : Price) (D : Any.Draws G) (gid : Dig) (S : Any.Signers G) (l : Fin G.ρ.T)
/-- Commit and Open of the session h at the signer with the place l, beside corrupt signers whose seeds are 0. It gives the first seed. -/
def beginAny (h : ℕ) : OptionT (Any.Wit.Lead D) Seed := do
  let c ← OptionT.mk (call (Any.Move.commit (S.at l)) : Any.Wit.Lead D _)
  let d ← (each _ fun n => do pure ((← Any.Wit.ask D (.low gid (S.at n) 0)).1, (← Any.Wit.ask D (.high gid (S.at n) 0)).1) : Any.Wit.Lead D _)
  OptionT.mk (call (Any.Move.open h S (update d l (c.1, c.2.1)) 0))
def signedAny (h : ℕ) (msg : Bytes) (e : Fin G.ρ.J) : OptionT (Any.Wit.Lead D) Unit := do
  let sd ← beginAny D gid S l h
  let live ← OptionT.mk (call (Any.Move.refine h (update 0 l sd) fun _ => some e) : Any.Wit.Lead D _)
  let x ← OptionT.mk (call (Any.Move.reveal h msg live) : Any.Wit.Lead D _)
  discard (OptionT.mk (call (Any.Move.sign h (update 0 l x.1) 0) : Any.Wit.Lead D _))
def askerAny (n : ℕ) (msg : Bytes) (e : Fin G.ρ.J) (j : Fin G.ρ.K) :
    Prog (AnySet.Request G Bool) (AnySet.Request.Reply D) (Answer Any.Masked × Answer Any.Masked) := do
  Prog.via (fun m => call (AnySet.Request.base (S.at l, true) m)) do
    discard (call (Any.Move.deal 0)); call (Any.Move.name gid)
    (List.range n).forM fun h => discard (beginAny D gid S l h).run
    discard (signedAny D gid S l n msg e).run
  let r ← call (AnySet.Request.respond (S.at l, false) n [j])
  pure (r, ← call (AnySet.Request.respond (S.at l, true) n [j]))
end
/-- **The first two replies for any signer set,** at a set with one holder, with the check at key generation or at Open. The toy of the base meets the premises. -/
def PlaysAny : Prop := (∀ (G : Sharing) (pr : Price) (D : Any.Draws G) late k n gid (S : Any.Signers G) l msg e j, Any.Wit.Steady D k →
    S.honest = {S.at l} → 1 ≤ pr.cap →
    Pr (aside (V' := Two (Any.Cell.Ans D) Any.Keyed.Ans) (fun | .inl c => c.law D | .inr c => c.law) (show Any.Code D Prop from do
      let a ← sample (unif (Rho × Mat)); let key ← sample D.key; let checks ← sample D.checks
      (fun r => r.1.1 = .refused ∧ Due pr G.ρ.K (n + 1) r.1.2) <$>
        (askerAny D gid S l n msg e j).serve (AnySet.party pr D late a key checks) AnySet.start)) = 1) ∧
  ∀ C, Any.Wit.Steady (Any.Wit.toyDraws C) 2 ∧ ∃ (S : Any.Signers (Any.Wit.toy C)) (l : _), S.honest = {S.at l}
/-- The caller of lean/RimeCapped/Witness/Any/Claims.lean that guesses the hidden piece, for any signer set. -/
def guessAny {G : Sharing} {U : Type} (D : Any.Draws G) (u : Any.Party G × U) (x : Pair) (msg : Bytes) : AnySet.Attacker D U := fun y =>
  (Any.Wit.guess D x msg y).via fun m => call (AnySet.Request.base u m)
/-- **A known piece loses each game.** Both wins have at least the chance of the guess, with the check at key generation or at Open. -/
def Wins : Prop := (∀ (ρ : Row) pr (D : Draws ρ) (U : Type) (u : U) i cp w x msg, ((D.search 64).toOuterMeasure {r | ∃ l, r = some (x, l)}).toReal ≤
    chance pr D i cp w fun y => sentBy D u (RimeCapped.Wit.guess D x msg y)) ∧
  ∀ (G : Sharing) pr (D : Any.Draws G) (U : Type) (u : Any.Party G × U) late cp w x msg,
    (mean D.key fun k => mean D.checks fun s => ind (k.piece G.C = x ∧ k.Passes s)).toReal ≤ AnySet.chance pr D late cp w (guessAny D u x msg)

/-! ## The premises of Theorem 1 of proofs/rime-earned.md -/
/-- **Three rows at Q_a = 2^44.** Rows 16, 17 and 18 of specs/rime-capped-any.md bear the prices 4, 6 and 12. With the widest tests and some
samplers all premises of the bound in numbers hold, for a caller that wins with positive chance. The row for the sessions also meets the premises for one signer
set, with samplers. The path has the key 0 and plays no session, so no rate follows. -/
def RowsLive : Prop := ∀ x ∈ [(16, 4), (17, 6), (18, 12)], ∃ r ∈ Any.rows, r.number = x.1 ∧ r.Qa = 2 ^ 44 ∧ ∀ C,
  let t := Any.Wit.widest r; let G := r.sharing t C; let κ := r.choice (1 / 2 ^ 60) 0
  t.Sound ∧ Earned G.ρ (price x.2) 0 ∧ Any.Fit G κ r.shape.ℓ ∧ (Fit G.ρ κ ∧ ∃ D : Draws G.ρ, D.Near κ) ∧ ∃ D : Any.Draws G, D.Near κ ∧
    ∀ (u : Any.Party G × Unit) msg, AnySet.Counted D (guessAny D u 0 msg) 4 1 ∧ Any.hashes G 4 (4 * 1) ≤ 2 ^ 128 ∧
      ∀ w, 0 < AnySet.chance (price x.2) D false 0 w (guessAny D u 0 msg)

/-! ## Rows with no check -/
/-- The small stock rows of the base, with K = 9, Q_a = 2^44, Q = ⌊Q_a/19⌋ and levels from 0 to 1 in 40 steps. -/
def stepped (ρ : Row) : Row := { ρ with K := 9, ns := 9, Qa := 2 ^ 44, Q := 2 ^ 44 / 19, Z := 40, level := fun z => z / 40 }
def bare (m : ℕ) : Row := stepped (RimeCapped.Wit.stock m)
def bareAny (m : ℕ) (C : Any.Wit.One) : Sharing := let G := Any.Wit.stock m C
  { G with ρ := stepped G.ρ, check := fun x _ => InRange G.ρ x }
def rated (ρ : Row) (b : ℕ) : Choice := { smallChoice with p := rate ρ b }
/-- **The premises of Lemma 2 can be met,** with samplers under which the checks pass with positive chance. Some levels have the rate 1 and some do not, and the
premises of the base fail at the whole row for each choice. These rows admit each challenge of weight 49. They are small and no rows of section 6, and no claim
puts the bound of Theorem 1 under 1 there. -/
def BareFits : Prop := ∀ m, 1 ≤ m → ∀ hm : m ≤ 256,
  (let ρ := bare m; let κ := rated ρ 130
    Unchecked ρ ∧ (ρ.σ1 ^ 2 = 20 / 3 ∧ ρ.σ2 ^ 2 = 20 / 3) ∧ Fit (above ρ ρ.Z) κ ∧ Earned ρ (price 19) 0 ∧ (0 < cut ρ 130 ∧ cut ρ 130 < ρ.Z) ∧
      (∃ D : Draws (above ρ (cut ρ 130)), D.Near κ ∧ 0 < D.passRate) ∧ ρ.admits (first hm) flat ∧ ∀ κ', ¬ Fit ρ κ') ∧
  ∀ C, let G := bareAny m C; let κ := rated G.ρ (130 + 2)
    Unchecked G.ρ ∧ Shared G 2 ∧ Any.Fit (AnySet.above G G.ρ.Z) κ 2 ∧ (∀ x s, G.check x s ↔ InRange G.ρ x) ∧ Earned G.ρ (price 19) 0 ∧
      (0 < cut G.ρ (130 + 2) ∧ cut G.ρ (130 + 2) < G.ρ.Z) ∧ (∃ D : Any.Draws (AnySet.above G (cut G.ρ (130 + 2))), D.Near κ ∧ AnySet.fails D < 1) ∧
      G.ρ.admits (first hm) flat ∧ ∀ κ' ℓ, ¬ Any.Fit G κ' ℓ
/-- The sizes, variances, grids, widths, M, K and Q_a of row 1 of Table 6 of proofs/rime-earned.md, with no lever and no check. Offsets, scores and the peak are those of row 1 of
specs/rime-capped.md. The values χ, Ω₀ and the levels are ours. -/
def shape (admits : Places 34 → Challenge → Prop) : Row where
  T := 9; m := 34; J := 2 ^ 16; K := 9; ns := 9; Qa := 2 ^ 44; Q := 2 ^ 44 / 19; nc := 0; Z := 40; L := 24; L' := 4; L'' := 58; nK := 2 ^ 32
  V1 := 42333 ^ 2; VA := 13333 ^ 2; VB := 7000 ^ 2; NA := 1.0013 / 21824; NA' := 1.0013 / 21824; NB := 1.001 / 5456
  offset e i := if i.divNat = 0 then Ints.monomial (e % 512) i.modNat else if i.divNat = 1 then Ints.monomial (e / 512) i.modNat else 0
  score b := min ((min b.val (24 - b.val) - 6) ^ 3) 139
  gain b := min b.val (24 - b.val)
  S0 := 31287; stock := false; σ1 := 5.19; σ2 := 1.721; υ1 := 0; υ2 := 0; M := 1.397; η := 0; P := 490; pool1 := 0; pool2 := 0
  χ := 40000; ϑ1 := 0; ϑ2 := 0; B := 0; Ω0 := 125; level z := 0.05 + z / 800; count := 0
  passes c := c ∈ Ball ∧ Peak 490 c
  admits := admits
  check x _ := (∀ i, |(real x).1 i| ≤ 20 * 5.19) ∧ ∀ p, |(real x).2 p| ≤ 20 * 1.721
/-- The row with the widest sound admission, and the choices of row 1 of Table 7 of proofs/rime-earned.md. -/
def nine : Row := shape fun I c => (c ∈ Ball ∧ Peak 490 c) ∧ (shape fun _ _ => False).Admissible I c
def nineChoice : Choice where
  ζ := 0.14; ε := 1 / 2 ^ 1500; δ := 1 / 2 ^ 300; ζ' := 1 / 2 ^ 8; g0 := 110; a := 8192; R := 32; Γ0 := 3.2e-9; d0 := 1 / 2 ^ 57
  p := rate nine 130; piece := 2816 / 2 ^ 80; nonce := 1 / 2 ^ 60; finer := 0
/-- **A row of the real size with no check** meets the premises of Lemma 2 at the price 19, and with its top level alone those of Theorem 1. It admits a written
pair, and the rate at its top level is under 2^-200. No share of admitted pairs is claimed. Its M is sized for a key check, no claim puts the bound of Theorem 1
under 1 at this row, and the row serves the lemma on pieces. -/
def NineFits : Prop := Unchecked nine ∧ Fit (above nine nine.Z) nineChoice ∧ Earned nine (price 19) 0 ∧ (0 < cut nine 130 ∧ cut nine 130 < nine.Z) ∧
  (∃ D : Draws (above nine (cut nine 130)), D.Near nineChoice ∧ 0 < D.passRate) ∧
  nine.admits (first (by decide)) flat ∧ topRate nine ≤ 1 / 2 ^ 200
/-- Row 19 of specs/rime-capped-any.md (7 of 10, K = 18, Q_a = 2^44), with one slot for each attempt, Q = ⌊Q_a/38⌋, no check, and our χ, Ω₀ and levels. -/
def seven : Any.Ints := Any.rows[18]'(by decide)
def sevenRow (admits : Places seven.m → Challenge → Prop) : Row := { seven.row (Any.Wit.widest seven) with
  ns := 18, Q := 2 ^ 44 / 38, nc := 0, χ := 20000, ϑ1 := 0, ϑ2 := 0, B := 0, Ω0 := 110, level := fun z => 0.07 + z / 500, admits := admits
  check := fun _ _ => True }
def sevenOfTen (C : {U : Finset (Fin seven.shape.N) // #U = seven.T - 1}) : Sharing :=
  let ρ := sevenRow fun I c => (c ∈ Ball ∧ Peak 490 c) ∧ (sevenRow fun _ _ => False).Admissible I c
  { seven.sharing (Any.Wit.widest seven) C with ρ := ρ, check := fun x _ => InRange ρ x }
/-- **A sharing of the real size with no check** meets the premises of Lemma 2 at the price 38, at each corrupt set. It admits a written pair, and the rate at its
top level is under 2^-300. No share of admitted pairs is claimed. Its M is sized for a key check, no claim puts the bound of Theorem 1 under 1 at this row, and
the row serves the lemma on rests, on grid pieces with noise of groups. -/
def SevenFits : Prop := ∀ C, let G := sevenOfTen C; let κ := { seven.choice (1 / 2 ^ 60) 0 with p := rate G.ρ (130 + 9) }
  (G.ρ.T = 7 ∧ G.N = 10 ∧ G.ρ.Qa = 2 ^ 44) ∧ Unchecked G.ρ ∧ Shared G 9 ∧ Any.Fit (AnySet.above G G.ρ.Z) κ 9 ∧ (∀ x s, G.check x s ↔ InRange G.ρ x) ∧
    Earned G.ρ (price 38) 0 ∧ (0 < cut G.ρ (130 + 9) ∧ cut G.ρ (130 + 9) < G.ρ.Z) ∧
    (∃ D : Any.Draws (AnySet.above G (cut G.ρ (130 + 9))), D.Near κ ∧ AnySet.fails D < 1) ∧ G.ρ.admits (first (m := seven.m) (by decide)) flat ∧
    2 ^ 9 * topRate G.ρ ≤ 1 / 2 ^ 300
/-- Row 14 of specs/rime-capped-any.md (3 of 5 on stock pieces, K = 1, its χ and an Ω₀ just above its own), with no check, Q_a = 2^44, Q = ⌊Q_a/8⌋,
M = exp(0.78) in place of 1.46, and levels of our own. -/
def fourteen : Any.Ints := Any.rows[13]'(by decide)
def freeRow (admits : Places fourteen.m → Challenge → Prop) : Row := { fourteen.row (Any.Wit.widest fourteen) with
  Qa := 2 ^ 44, Q := 2 ^ 44 / 8, nc := 0, M := Real.exp 0.78, Ω0 := 89.7, level := fun z => √(0.0117 + z ^ 2 / 200000), admits := admits
  check := fun _ _ => True }
def free (C : {U : Finset (Fin fourteen.shape.N) // #U = fourteen.T - 1}) : Sharing :=
  let ρ := freeRow fun I c => (c ∈ Ball ∧ Peak 490 c) ∧ (freeRow fun _ _ => False).Admissible I c
  { fourteen.sharing (Any.Wit.widest fourteen) C with ρ := ρ, check := fun x _ => InRange ρ x }
def freeChoice (p : ℕ → ℝ) : Choice := { fourteen.choice (1 / 2 ^ 60) 0 with a := 16384, R := 32, Γ0 := 4e-10, p := p }
/-- **A row with no check at which the leading terms are small.** It meets the premises of both theorems with no check at the price 8, for any set and read for one set
(three parties, grid pieces as wide as a rest). It admits a written pair, the factor exp(Λ/a) is at most 2, and ε_Z is at most 2^-126. The other terms are not
bounded here, and MetFree in Keygen has a pass rate near 1. -/
def FreeFits : Prop := ∀ C, let G := free C; let ρ := G.ρ
  (ρ.T = 3 ∧ G.N = 5 ∧ G.stock ∧ ρ.Qa = 2 ^ 44) ∧ Unchecked ρ ∧ Earned ρ (price 8) 0 ∧ ρ.admits (first (m := fourteen.m) (by decide)) flat ∧
  (let κ := freeChoice (rate ρ (130 + 5))
   Any.Fit (AnySet.above G ρ.Z) κ 5 ∧ (∀ x s, G.check x s ↔ InRange ρ x) ∧ (∃ D : Any.Draws (AnySet.above G (cut ρ (130 + 5))), D.Near κ ∧ AnySet.fails D < 1) ∧
     Real.exp (Any.loss G κ / κ.a) ≤ 2 ∧ Any.overTerm 5 G ≤ 1 / 2 ^ 126) ∧
  let κ := freeChoice (rate ρ 130)
  Fit (above ρ ρ.Z) κ ∧ (∃ D : Draws (above ρ (cut ρ 130)), D.Near κ ∧ 0 < D.passRate) ∧ Real.exp (loss ρ κ / κ.a) ≤ 2 ∧ overTerm ρ ≤ 1 / 2 ^ 126
/-- **The lemma on pieces needs its premises.** At the small stock row with the level -1 each piece fails. With the level 0 and an Ω₀ under the true Ω a piece
fails with a chance of at least 1/9. -/
def Needed : Prop := ∀ m, 1 ≤ m → m ≤ 256 →
  (let ρ : Row := { RimeCapped.Wit.stock m with level := fun _ => -1 }
   (∀ I c, ρ.admits I c → Admissible I c) ∧ mean ρ.piece (fun x => ind ¬ Mild ρ 130 (real x)) = 1) ∧
  let ρ : Row := { RimeCapped.Wit.stock m with level := fun _ => 0, Ω0 := -200 }
  1 / 9 ≤ mean ρ.piece fun x => ind ¬ Mild ρ 130 (real x)
end RimeEarned.Wit
