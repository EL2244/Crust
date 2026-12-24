import Glaze.Game.Statement.Closed
import Glaze.Game.Statement.Forging

/-! # Glaze with pool and argument: the rules are needed

The controls of `Statement/Forging`, in the game that `Closed` bounds. Each changed scheme differs from `scheme₃` by the rules that it drops: the check of the openings of the other
members at Answer, the window at Prove, or the single use of a block at Reveal. With all rules kept, scheme, model, advantage and counts are those of `Closed` (`AllKept₃`).
A network with `T - 1` corrupt parties runs the seven steps of each pool and the real argument, finds `s₁` and forges (`Forged₃`), with few calls (`Cheap₃`). `ClosedNeeds` puts this
in the setting and the counts of `Closed`, with no premise left. The coins, the dealer, the oracles and the draws are ideal as there. At a second use each score is drawn anew, as in `operate`. -/
noncomputable section
namespace Glaze.Game.Untested
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (κ : Duties)

/-! ## The changed schemes -/
/-- `inner`, with the rules of `κ` on the window and on single use. -/
def Duties.inner (i : Party Γ.ρ) (run : ℕ) (sent : Party Γ.ρ → Option Four) (x : Command (types Γ) ⊕ In Γ) (s : State₂ Γ) :
    Calls₂ Γ (Said Γ × State₂ Γ) :=
  (fun r => (r.1.1.1, r.1.2, r.2)) <$> ((Duties.scheme { κ with proofs := True } Γ).step i run x () s.1).serve (adapt i s.1.2.2.pair sent) s.2
def Duties.step₂ (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) : Calls₂ Γ (Said₂ Γ × State₂ Γ) :=
  (outer i x s).via fun | .inl y => call y | .inr y => κ.inner i run y.1 y.2.1 y.2.2
/-- `argue`, where an opening counts as checked if the rule on proofs is not kept. Views and shares of the link are checked under all rules. -/
def Duties.argue (i : Party Γ.ρ) (os : Party Γ.ρ → Option Opening) : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Kept × Option Opening →
    Calls₃ Γ (Two (Hashes₂ Γ) Ask₂.Ans y × Kept × Option Opening)
  | .inr (.verify r c), s => if κ.proofs then Game.argue i os (.inr (.verify r c)) s else pure (true, s)
  | y, s => Game.argue i os y s
abbrev Duties.scheme₃ (Γ : Setting) : Scheme (types Γ) (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) (Hashes₃ Γ) := { Game.scheme₃ Γ with
  step i run x _ s := if Empty₃ x then pure (((.inner .refused, none), []), s) else
    (fun r => (((r.1.1, r.2.2), []), r.1.2, r.2.1)) <$>
      (κ.step₂ i run (x.map id (·.1)) s.1).serve (κ.argue i (x.elim (fun _ _ => none) (·.2))) (s.2, none) }
/-- The caps of `model₃`. -/
def Duties.model₃ (Γ : Setting) (Qa Qs Qr : ℕ) : Model (κ.scheme₃ Γ) := { Model.static fun c => c.T - 1 with
  allows w := (Game.model₃ Γ Qa Qs Qr).allows ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩ }
def Duties.advantage₃ (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) (A : Adversary (κ.scheme₃ Γ) (Forgery (types Γ))) : ℝ :=
  let M := κ.model₃ Γ n.Qa n.Qs Qr; M.adv (world₃ Γ).env C (M.unapproved 0) A
def Duties.Counted₃ (n : Numbers) (A : Adversary (κ.scheme₃ Γ) (Forgery (types Γ))) : Prop :=
  ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM
/-- **With all rules kept, these are scheme, model, advantage and counts of `Closed`.** -/
def AllKept₃ : Prop := ∀ Γ, let κ : Duties := ⟨True, True, True⟩
  κ.scheme₃ Γ = scheme₃ Γ ∧ (∀ Qa Qs Qr, HEq (κ.model₃ Γ Qa Qs Qr) (model₃ Γ Qa Qs Qr)) ∧
  HEq (κ.advantage₃ (Γ := Γ)) (advantage₃ (Γ := Γ)) ∧ HEq (κ.Counted₃ (Γ := Γ)) (Counted₃ (Γ := Γ))

/-! ## The network -/
namespace Probe
variable (P : Probe Γ)
abbrev Net₃ (Γ : Setting) := OptionT (Prog (Move (κ.scheme₃ Γ)) Move.Reply)
variable {κ} in
def move₃ {α : Type} (x : Move (κ.scheme₃ Γ)) (read : x.Reply → Option α) : Net₃ κ Γ α := .mk (read <$> call x)
variable {κ} in
/-- A step of the honest member, with the openings `os`. -/
def step₃ {α : Type} (x : In₂ Γ) (read : Said₂ Γ → Option α) (os : Party Γ.ρ → Option Opening := fun _ => none) : Net₃ κ Γ α :=
  move₃ (.step P.i 0 (.inr (x, os))) (·.bind (read ·.1.1))
/-- Calls of the oracles of sessions and of pools, and code of the argument. -/
def ofSession (z : Ora Γ) : Net₃ κ Γ z.Ans := move₃ (.oracle (.inr (.inl (.inl z)))) some
def ofPool (z : Ora₂ Γ) : Net₃ κ Γ z.Ans := move₃ (.oracle (.inr (.inl (.inr z)))) some
def ofProof {α : Type} (p : Code₃ Γ α) : Net₃ κ Γ α :=
  .mk (some <$> p.via fun z => call (Q := Move (κ.scheme₃ Γ)) (R := Move.Reply) (.oracle (.inr (.inr z))))
variable (pub : Public × Pair) (st : Captured (κ.scheme₃ Γ)) (tr mu : Bytes) (id : B32)
/-- The key that the cheater `l` shares with the honest member. -/
def pair (l : Party Γ.ρ) : B32 := (st l).elim 0 (·.1.1.2.2.pair P.i)
/-- What a pool leaves with the network: the commitments of the cheaters, the seed of the toss and the reply to Commit. -/
abbrev Prepared (Γ : Setting) := (Party Γ.ρ → Option Made) × Dig × Dig × Block Γ (Pad 10)
/-- A pool of one block, up to Commit. The cheaters commit to zeros if proofs are checked. They name shares that cancel the pads of the honest member, so
that their own padded shares and links are zero, and `j` cancels the pad on the check share. -/
def prepare₃ : Net₃ κ Γ (Prepared Γ) := do
  let secret : Said₂ Γ → Option B32 := fun | .secret s => some s | _ => none
  let made ← forMembers P.C none fun l => if κ.proofs then some <$> ofProof κ (commitPool id l 1 fun _ => (⟨0, 0, 0, 0⟩, 0)) else pure none
  let pads ← each (1 * Γ.ρ.K) fun n => forMembers P.C 0 fun l => ofPool κ (.pads (P.pair κ st l) id (min P.i l) (max P.i l) n)
  move₃ (.ideal none ⟨.make id P.S 1 P.i fun n => Pi.single P.j (if h : n < 1 * Γ.ρ.K then signed P.S P.i (pads ⟨n, h⟩) else 0), rfl⟩) (·)
  let own ← P.step₃ (.pool1 id P.S 1) fun | .line x => some x | _ => none
  let lines ← forMembers P.C own fun l => do
    pure ((made l).elim 0 (·.tree.top), ← ofPool κ (.tossCommit id l 0), ← ofPool κ (.checkCommit id l 0))
  let secrets : Party Γ.ρ → B32 := update 0 P.i (← P.step₃ (.pool2 id lines) secret)
  let links ← P.step₃ (.pool3 id secrets) fun | .links l => some l | _ => none
  let checks : Party Γ.ρ → B32 := update 0 P.i (← P.step₃ (.pool4 id (links.getD · 0)) secret)
  let commit ← P.step₃ (.pool5 id checks) fun | .commit d => some d | _ => none
  let seed ← ofPool κ (.toss tr id (onSet P.S fun l => ((lines l).1, (lines l).2.1, secrets l)))
  let view ← ofPool κ (.view seed (← ofPool κ (.checkSeed id seed (onSet P.S fun l => ((lines l).2.2, checks l)))) links)
  let pad ← forMembers P.C 0 fun l => ofPool κ (.checkPad (P.pair κ st l) id view (min P.i l) (max P.i l))
  let x : Party Γ.ρ → Ext := Pi.single P.j (-signed P.S P.i pad)
  let commits ← forMembers P.C commit fun l => ofPool κ (.shareCommit id l (x l) 0)
  let opening ← P.step₃ (.pool6 id commits) fun | .opening y salt => some (y, salt) | _ => none
  P.step₃ (.pool7 id (update (x ·, 0) P.i opening)) fun _ => some ()
  P.step₃ (.commit id 0) fun | .inner (.commit cm padded) => some (made, seed, cm, padded) | _ => none
/-- Reveal to Answer, as in `hear`. Cheaters that committed prove the score `-B²/2`, and the network gives up if their work runs out. If proofs are not checked, `j` names the score
that takes the sum to the start of the window. -/
def hear₃ (δ : Pad 10) (x : Prepared Γ) : Net₃ κ Γ Heard := do
  let a := number 0 P.n
  let cms ← forMembers P.C x.2.2.1 fun l => ofSession κ (.padCommit id l 0 0)
  let pads ← forMembers P.C 0 fun l => each _ fun n => ofSession κ (.cellPad id l 0 0 n)
  let sd ← P.step₃ (.reveal id 0 cms fun n => x.2.2.2 n + ∑ l, pads l n + δ) fun | .inner (.seed sd) => some sd | _ => none
  let o ← P.step₃ (.score id 0 (update 0 P.i sd)) fun | .inner (.scores o) => some o | _ => none
  let pad ← ofSession κ (.cellPad id P.i 0 sd P.n)
  let p ← (← steered Γ.rules (fun y => move₃ (.oracle (.inl y)) some) pub.1 mu (x.2.2.2 P.n - pad + δ)).getM
  let os (l) := if l ∈ P.C then -(Γ.ρ.half : Score) else o P.n
  let os := if κ.proofs then os else update os P.j (os P.j + Γ.ρ.start - ∑ l ∈ P.S, os l)
  let ct ← P.step₃ (.prove id 0 P.n os) fun | .proved (.proved ct ..) _ => some ct | _ => none
  let shown ← forMembers P.C none fun l => (x.1 l).elim (pure none) fun m => do
    let w ← ofPool κ (.tossOut x.2.1 l a)
    ofProof κ (m.prove id l ⟨a, ct, p.c, w, ← ofPool κ (.link x.2.1), -Γ.ρ.half, 0⟩ (lowEnd (shell w.shift w.shift')))
  if ∃ l, ∃ o ∈ shown l, ∀ p, o.proof.shown p = none then .fail else
  let z ← P.step₃ (.answer id 0 fun l => some ((ct, P.n, os l), 0)) (fun | .inner (.response z) => some z | _ => none) shown
  let r ← masks (fun l => ofSession κ (.mask (P.pair κ st l) ct a)) P.S P.i
  pure (p.c, z - r + ∑ l ∈ P.C, timesShare (Γ := Γ) p.c ((st l).elim 0 (·.1.1.2.2.key.share P.S l)) - scale p.c (modq pub.2.1))
/-- One answer from a pool. -/
def ask₃ : Net₃ κ Γ Heard := do P.hear₃ κ pub st mu id 0 (← P.prepare₃ κ st tr id)
/-- Two answers on one nonce, and their difference. -/
def askTwice₃ (δ : Pad 10) : Net₃ κ Γ Heard := do
  let x ← P.prepare₃ κ st tr id
  pure ((← P.hear₃ κ pub st mu id 0 x) - (← P.hear₃ κ pub st mu id δ x))
/-- The honest member approves the message, and the pools run in turn. Least squares on the answers gives a value, which signs `M'` with the nonce zero. -/
def forger₃ (pool : Public × Pair → Captured (κ.scheme₃ Γ) → Bytes → Bytes → B32 → Net₃ κ Γ Heard) (M' : Bytes) :
    Adversary (κ.scheme₃ Γ) (Forgery (types Γ)) := fun (pub, st) => do
  let hash (y : Bytes) := call (Q := Move (κ.scheme₃ Γ)) (R := Move.Reply) (.oracle (.inl y))
  let _ ← call (Q := Move (κ.scheme₃ Γ)) (.step P.i 0 (.inl (.sign ⟨holding pub.1, P.S, P.M, ()⟩)))
  let tr := take 64 (← hash pub.1.pk.encode); let mu ← digest hash pub.1.pk P.M
  let l ← P.ids.filterMapM fun id => (pool pub st tr mu id).run
  pure ⟨holding pub.1, M', ← signZero hash pub.1.pk M' (leastSquares l)⟩
end Probe

/-! ## The claims -/
/-- **Without the check of proofs or without the window the network forges from `2⁴⁷` pools, and without single use it forges from one pool.** -/
def Forged₃ : Prop := ∀ (κ : Duties) (Γ : Setting) (n : Numbers) Qr (P : Probe Γ) M' r, M' ≠ P.M → Γ.ρ ∈ rows → P.Fits n.Qa n.Qs → P.ids.length ≤ Qr →
  Γ.R.NearHaar → Γ.Δ.Sound r → let wins pool := κ.advantage₃ P.C n Qr (P.forger₃ κ pool M')
  (¬ (κ.window ∧ κ.proofs) → n.Qs ≤ 2 ^ 64 → 2 ^ 47 ≤ P.ids.length → 1 - 2⁻¹ ^ 59 - r / 2 ^ 699 ≤ wins (P.ask₃ κ)) ∧
    (κ = ⟨True, True, False⟩ → P.ids.length = 1 → 2⁻¹ ^ 25 - r / 2 ^ 699 ≤ wins (P.askTwice₃ κ · · · · · fun _ => 512))
/-- **The two forgers meet the counts** at `2²⁶` oracle calls and 17 other moves a pool. -/
def Cheap₃ : Prop := ∀ (κ : Duties) Γ (P : Probe Γ) δ M' (n : Numbers), Γ.ρ ∈ rows → 2 ^ 26 * P.ids.length + 7 ≤ n.q → 17 * P.ids.length + 1 ≤ n.qM →
  κ.Counted₃ n (P.forger₃ κ (P.ask₃ κ) M') ∧ κ.Counted₃ n (P.forger₃ κ (P.askTwice₃ κ · · · · · δ) M')
/-- **In the setting of `Closed` and within its counts.** On each listed set the forgers meet all premises of `Closed`, whose bound at these counts is under
`2⁻⁶⁵ + 2.2 x` for the advantage `x` at the lattice problems. -/
def ClosedNeeds : Prop := ∀ ρ ∈ rows, ∀ (L : Finset (Party ρ) → Prop) S, #S = ρ.T → L S →
  let n := Numbers.proved (2 ^ 72) (2 ^ 64) (2 ^ 74) (2 ^ 52)
  n.total ≤ 2 ^ 180 ∧ (∀ x ≥ 0, n.inPrint (2 ^ 64) x ≤ 2⁻¹ ^ 65 + 2.2 * x) ∧
  (∃ (P : Probe (ρ.written L)) (U : PieceSet ρ), P.S = S ∧ P.C ⊆ U.1 ∧ ∀ M' ≠ P.M, ∀ κ : Duties, ¬ (κ.window ∧ κ.proofs) →
    let A := P.forger₃ κ (P.ask₃ κ) M'; κ.Counted₃ n A ∧ 1 - 2⁻¹ ^ 58 ≤ κ.advantage₃ P.C n (2 ^ 64) A) ∧
  ∃ (P : Probe (ρ.written L)) (U : PieceSet ρ), P.S = S ∧ P.C ⊆ U.1 ∧ ∀ M' ≠ P.M, let κ : Duties := ⟨True, True, False⟩
    let A := P.forger₃ κ (P.askTwice₃ κ · · · · · fun _ => 512) M'; κ.Counted₃ n A ∧ 2⁻¹ ^ 26 ≤ κ.advantage₃ P.C n (2 ^ 64) A

end Glaze.Game.Untested
