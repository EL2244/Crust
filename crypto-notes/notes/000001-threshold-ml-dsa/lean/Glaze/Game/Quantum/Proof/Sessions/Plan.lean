import Glaze.Game.Quantum.Statement.Sessions
import Glaze.Game.Proof.Sessions.Plan
import Common.Hops.Statement.Boxes
/-! # Sessions against quantum calls: the parts

The real game is cut at a *desk* that holds the typed oracles, the seeds of pads and the keys of hidden pairs under handles. All steps that read the
adversary's gains are steps between two desks, for any caller. The last desk is then coupled with the classical game around the translator. -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Function Classical JointTest
open Finset hiding image
open Sess (ruling top₀ given₀ Unsigned)
variable {Γ : Setting}

/-! ## The desk -/
/-- `ask` is a call of the adversary and `look` one of an honest party. `seal` commits to a fresh seed for a site and gives commitment and pads, `open` shows
that seed, `pair` is a mask of two hidden parties, and `list` notes a commitment that a list names at a site. -/
inductive Desk (Γ : Setting)
  | ask (z : Ora Γ) | look (z : Ora Γ) | «seal» (a : Site Γ) | «open» (a : Site Γ) | pair (i l : Party Γ.ρ) (ct : Dig) (n : ℕ)
  | list (a : Site Γ) (cm : Dig)
abbrev Desk.Ans : Desk Γ → Type
  | ask z | look z => z.Ans | «seal» _ => Dig × Block Γ (Pad 10) | «open» _ => B32 | pair .. => Response | list .. => Unit
def Desk.isAsk : Desk Γ → Bool | ask _ => true | _ => false
variable (U : Finset (Party Γ.ρ))
/-- The first desk: true oracles. A site that is sealed again gets a new seed. A pair with a party of `U`, or of equal parties, gets zero. -/
def first : Game Unit (Desk.Ans (Γ := Γ)) Bool := .on (V := Ora.Ans) Ora.law
  ((fun K => ((), K, fun _ => 0)) <$> sample (Common.unif (Sess.Keys Γ))) (σ := Sess.Keys Γ × (Site Γ → B32)) (fun
    | .ask z, s | .look z, s => (·, s) <$> call z
    | .seal a, s => do
      let sd ← sample (Common.unif B32); let cm ← call (R := Ora.Ans) (.padCommit a.1 a.2.2 a.2.1 sd)
      let pads ← each Γ.ρ.K fun k => call (R := Ora.Ans) (.cellPad a.1 a.2.2 a.2.1 sd k)
      pure ((cm, pads), s.1, update s.2 a sd)
    | .open a, s => pure (s.2 a, s)
    | .pair i l ct n, s => if i ∉ U ∧ l ∉ U ∧ i ≠ l then (·, s) <$> call (R := Ora.Ans) (.mask (s.1 (min i l) (max i l)) ct n) else pure (0, s)
    | .list .., s => pure ((), s))
  fun b _ => pure b
/-- The state of the last desk. `bad` is set by a site that is sealed twice, past `2¹⁶` blocks or opened unsealed, by a commitment that meets a listed or a looked-up
one at its site, and by two looked-up contents that are equal. -/
structure Late (Γ : Setting) where
  (sealed : Site Γ → Option (Sown Γ) := fun _ => none) (shown : Set (Site Γ) := ∅)
  (masks : Party Γ.ρ × Party Γ.ρ × Dig × ℕ → Option Response := fun _ => none)
  (listed : Set (Site Γ × Dig) := ∅) (seen : Set (Mine Γ × Dig) := ∅) (bad : Prop := False)
/-- What was sealed at the site, if its seed is `sd` and was shown. -/
def Late.under (s : Late Γ) (a : Site Γ) (sd : B32) : Option (Sown Γ) := (s.sealed a).filter fun x => a ∈ s.shown ∧ x.1 = sd
/-- The answer to a typed call, from the private tables and the seeds that were shown. -/
def Late.read (s : Late Γ) : (z : Ora Γ) → Prog (Mine Γ) Mine.Ans z.Ans
  | .padCommit id i b sd => (s.under (id, b, i) sd).elim (call (R := Mine.Ans) (.digest id i b sd)) fun x => pure x.2.1
  | .cellPad id i b sd k => (s.under (id, b, i) sd).elim
      (do (· k) <$> call (R := Mine.Ans) (.pads id i b (← call (R := Mine.Ans) (.digest id i b sd)))) fun x => pure (x.2.2 k)
  | .content id tag b mu cms sums => call (R := Mine.Ans) (.content id tag b mu cms sums)
  | .mask key ct n => call (R := Mine.Ans) (.mask key ct n)
/-- The state after an honest party has looked up `z` and got `v`. -/
def Late.looked (s : Late Γ) : (z : Ora Γ) → z.Ans → Late Γ
  | .padCommit id i b sd, v => if s.under (id, b, i) sd ≠ none then s else
      { s with listed := insert ((id, b, i), v) s.listed, bad := s.bad ∨ ∃ x ∈ s.sealed (id, b, i), x.2.1 = v }
  | .content id tag b mu cms sums, v => let z := Mine.content id tag b mu cms sums
      { s with seen := insert (z, v) s.seen, bad := s.bad ∨ ∃ z' ≠ z, (z', v) ∈ s.seen }
  | _, _ => s
/-- The last desk. Commitments, pads, seeds and masks of hidden parties are fresh draws. It is won only with no flag. -/
def last : Game Unit (Desk.Ans (Γ := Γ)) Bool := .on (V := Mine.Ans) Mine.law (pure ((), ({} : Late Γ))) (fun
    | .ask z, s => (·, s) <$> s.read z
    | .look z, s => (fun v => (v, s.looked z v)) <$> s.read z
    | .seal a, s => (fun x => (x.2, { s with
        sealed := update s.sealed a (some x), bad := s.bad ∨ s.sealed a ≠ none ∨ 2 ^ 16 ≤ a.2.1 ∨ (a, x.2.1) ∈ s.listed })) <$>
        sample (Common.unif (Sown Γ))
    | .open a, s => pure ((s.sealed a).elim 0 (·.1), { s with shown := insert a s.shown, bad := s.bad ∨ s.sealed a = none })
    | .pair i l ct n, s => if i ∉ U ∧ l ∉ U ∧ i ≠ l then
        (fun r => (r.1, { s with masks := r.2 })) <$> cell s.masks (min i l, max i l, ct, n) (sample (Common.unif Response)) else pure (0, s)
    | .list a cm, s => pure ((), if s.sealed a = none then { s with listed := insert (a, cm) s.listed } else s))
  fun b s => pure (b && decide (¬ s.bad))
/-- The caller seals a site once, below `2¹⁶` blocks, and opens only what it has sealed. -/
def Orderly {α : Type} : Prog (Desk Γ) Desk.Ans α → Set (Site Γ) → Prop
  | .ret _, _ => True
  | .draw p k, S => ∀ b ∈ p.support, Orderly (k b) S
  | .ask (.seal a) k, S => a ∉ S ∧ a.2.1 < 2 ^ 16 ∧ ∀ r, Orderly (k r) (insert a S)
  | .ask (.open a) k, S => a ∈ S ∧ ∀ r, Orderly (k r) S
  | .ask (.ask _) k, S | .ask (.look _) k, S | .ask (.pair ..) k, S | .ask (.list ..) k, S => ∀ r, Orderly (k r) S

/-! ## The parties over the desk -/
abbrev Over (Γ : Setting) := Prog (Desk Γ ⊕ Bytes) (Two Desk.Ans fun _ => Out)
def desk (x : Desk Γ) : Over Γ x.Ans := call (R := Two Desk.Ans fun _ => Out) (.inl x)
def hash (x : Bytes) : Over Γ Out := call (R := Two Desk.Ans fun _ => Out) (.inr x)
/-- The check, which calls no oracle. -/
def checked (c : Option (Party Γ.ρ)) (x : Ask Γ) (z : Sess.Pools Γ) : Over Γ (x.Ans × Sess.Pools Γ) :=
  (check c x z).via fun | .inl y => hash y | .inr y => desk (.look y)
/-- `Sess.real`, with seeds and keys of hidden pairs under handles. The seeds and hidden keys in the vaults are not read. -/
def parties (k : Public) : (y : Sess.Inner Γ) → Sess.Real Γ → Over Γ (y.Ans × Sess.Real Γ)
  | .hash x, s => (·, s) <$> hash x
  | .ora z, s => (·, s) <$> desk (.ask z)
  | .ask c x, s => (fun r => (r.1, { s with pools := r.2 })) <$> checked c x s.pools
  | .act i (.commit id S b), s => do
    let (cm, pads) ← desk (.seal (id, b, i))
    let (r, z) ← (each Γ.ρ.K fun n => do
      match ← Game.ask (.twist id (number b n)), (s.vault i).listed (id, number b n) with
      | some w, some p => do
        let d ← sample (committed Γ.ρ k.1.2 (Γ.Δ.rest (s.vault i).key S i) p (w i)); pure (some d, cells (image k.1.2 d.2) + pads n)
      | _, _ => pure (none, 0) : Calls Γ _).serve (fun
        | .inl (.inl y), z => (·, z) <$> hash y | .inl (.inr y), z => (·, z) <$> desk (.look y) | .inr x, z => checked (some i) x z) s.pools
    pure ((cm, fun n => (r n).2), ⟨update s.vault i { s.vault i with
      drawn := fun x => if h : ∃ n, x = (id, number b n) then (r h.choose).1 else (s.vault i).drawn x }, z⟩)
  | .act i (.open id b v), s => do
    let _ ← each Γ.ρ.N fun l => desk (.list (id, b, l) (v.cms l)); (·, s) <$> desk (.open (id, b, i))
  | .act i (.respond id S n ct c _), s => do
    let r ← masks (fun l => if l ∈ U then desk (.look (.mask ((s.vault i).pair l) ct n)) else desk (.pair i l ct n)) S i
    pure (modq (((s.vault i).drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) c ((s.vault i).key.share S i) + r, s)
  | .act i x, s => (fun r => (r.1.1, ⟨update s.vault i r.1.2, r.2⟩)) <$> (operate k i x (s.vault i)).serve (fun
      | .inl (.inl y), z => (·, z) <$> hash y | .inl (.inr y), z => (·, z) <$> desk (.look y) | .inr x, z => checked (some i) x z) s.pools
variable (n : Numbers) (U : PieceSet Γ.ρ)
/-- The game above the desk, as a layer whose private oracle is `H`. -/
def above : Layer (Handed Γ) (Move.Reply (S := scheme Γ)) (Forgery (types Γ)) Unit (Desk.Ans (Γ := Γ)) Bool where
  σ := Public × Sess.Top Γ × Sess.Real Γ
  Z := Bytes
  V _ := Out
  ν _ := Common.unif Out
  first _ := do
    let a ← sample (Common.unif (Rho × Mat)); let d ← sample (Sess.dealing Γ); let K ← sample (Common.unif (Sess.Keys Γ))
    let k : Public := (a, image a.2 d.secret)
    pure (given₀ U k d K, k, top₀ U k (d.estimate ∅), Sess.real₀ k d K)
  host x s := (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> (ruling U n.Qa n.Qs s.1 x s.2.1).serve (parties U.1 s.1) s.2.2
  last f s := (fun ok => decide (ok ∧ Unsigned s.1 (f, s.2.1))) <$> accepts hash 55 s.1.pk f.msg f.sig

/-! ## The parts -/
/-- The price of a message to the desk, in calls of the boxes. -/
def Desk.cost : Desk Γ → ℕ | .ask _ | .open _ | .pair .. => 0 | _ => 1
/-- **Part A.** From the first desk to the last, for each orderly caller. The caller's gains are `v` behind a layer that forwards and makes `w` calls
of its own, and its messages cost at most `w`. -/
def Hops : Prop := ∀ (Γ : Setting) (U : Finset (Party Γ.ρ)) (D : Caller (Desk.Ans (Γ := Γ))) (v : Gains) (w : ℕ), Signed v →
  (v.under (max · 1) w).Bounds Desk.isAsk D → Sess.Costs Desk.cost (D ()) w → Orderly (D ()) ∅ → let m := #Uᶜ
  Near ((first U).chance D) ((last U).chance D) (v.hideX 1 (2 * w) (m.choose 2 / 2 ^ 256) + v.hideX 1 (2 * w) (1 / 2 ^ 256))
    (v.hideE 1 (2 * w) (m.choose 2 / 2 ^ 256) + m.choose 2 ^ 2 / 2 ^ 257 + v.hideE 1 (2 * w) (1 / 2 ^ 256) +
      v.factor 1 (2 * w) (2 ^ 512) + v.collide 1 (2 * w) (1 / 2 ^ 512) + 2 * w / 2 ^ 512)
/-- **Part B.** The game is the layer over the first desk. The caller around the filled adversary is orderly and keeps the counts. -/
def Cut : Prop := (∀ (Γ : Setting) (n : Numbers) (U : PieceSet Γ.ρ) B, Γ.ρ ∈ rows →
    (model Γ n.Qa n.Qs).adv (world Γ).env U.1 plainWin B ≤ (first U.1).chance ((above n U).run B) ∧ Orderly ((above n U).run B ()) ∅) ∧
  Each fun Γ n C U _ A v => let D := (above n U).run (fill (model Γ n.Qa n.Qs) C A); let w := 2 ^ 17 * (n.qM + 1)
    (v.under (max · 1) w).Bounds Desk.isAsk D ∧ Sess.Costs Desk.cost (D ()) w
/-- A win, or a stop of the watch, in the classical game. -/
def ended (B : Adversary (scheme Γ) (Forgery (types Γ))) : ℝ := (world Γ).Pr do
  let r ← Sess.watchedRun n U B
  pure (((← accepts (world Γ).hash 55 r.2.2.pk r.1.1.msg r.1.1.sig) ∧ Unsigned r.2.2 r.1) ∨ r.2.1.stop ≠ none)
/-- **Part C.** Over the last desk, the game is the classical one around the translator. -/
def Tied : Prop := ∀ (Γ : Setting) (n : Numbers) (U : PieceSet Γ.ρ) B, Γ.ρ ∈ rows →
  (last U.1).chance ((above n U).run B) ≤ ended n U ((translator U.1 _).run B)
/-- **Part D.** The classical parts and the core bound that chance. -/
def Ends : Prop := Each fun Γ n C U j A v =>
  ended n U ((translator U.1 _).run (fill (model Γ n.Qa n.Qs) C A)) ≤ bound n v Γ.ρ.m (keyOnly (shownDeal U) (forger n C U j A))

end Glaze.Game.Quantum.Sessions
