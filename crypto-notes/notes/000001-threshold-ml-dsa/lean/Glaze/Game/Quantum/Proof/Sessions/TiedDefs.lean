import Glaze.Game.Quantum.Proof.Sessions.Plan
/-! # The last desk and the game around the translator: hosts and the invariant -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched)
variable {Γ : Setting}

/-- What both sides share: the corrupt set, the caps, the key, the keys of pairs, the hash and the private tables as functions. -/
structure Ctx (Γ : Setting) where
  (U : PieceSet Γ.ρ) (Qa Qs : ℕ) (k : Public) (K : Sess.Keys Γ) (g : Bytes → Out) (M : (z : Mine Γ) → z.Ans)
variable (F : Ctx Γ)

/-! ## Hosts -/
/-- The answer to a typed call, where `un` gives what lies under a seed that was shown. -/
def rd (un : Site Γ → B32 → Option (Sown Γ)) : (z : Ora Γ) → z.Ans
  | .padCommit id i b sd => (un (id, b, i) sd).elim (F.M (.digest id i b sd)) (·.2.1)
  | .cellPad id i b sd k => (un (id, b, i) sd).elim (F.M (.pads id i b (F.M (.digest id i b sd))) k) (·.2.2 k)
  | .content id tag b mu cms sums => F.M (.content id tag b mu cms sums)
  | .mask key ct n => F.M (.mask key ct n)
/-- The desk after a seal, an opening and a listing. -/
def sealAt (D : Late Γ) (a : Site Γ) (x : Sown Γ) : Late Γ :=
  { D with sealed := update D.sealed a (some x), bad := D.bad ∨ D.sealed a ≠ none ∨ 2 ^ 16 ≤ a.2.1 ∨ (a, x.2.1) ∈ D.listed }
def openAt (D : Late Γ) (a : Site Γ) : Late Γ := { D with shown := insert a D.shown, bad := D.bad ∨ D.sealed a = none }
def listAt (D : Late Γ) (a : Site Γ) (cm : Dig) : Late Γ := if D.sealed a = none then { D with listed := insert (a, cm) D.listed } else D
/-- The last desk and the hash, under fixed functions. -/
def deskLaw : (x : Desk Γ ⊕ Bytes) → Late Γ → PMF (Two Desk.Ans (fun _ => Out) x × Late Γ)
  | .inl (.ask z), D => .pure (rd F D.under z, D)
  | .inl (.look z), D => .pure (rd F D.under z, D.looked z (rd F D.under z))
  | .inl (.seal a), D => (Common.unif (Sown Γ)).map fun x => (x.2, sealAt D a x)
  | .inl (.open a), D => .pure ((D.sealed a).elim 0 (·.1), openAt D a)
  | .inl (.pair i l ct n), D => if i ∉ F.U.1 ∧ l ∉ F.U.1 ∧ i ≠ l then (D.masks (min i l, max i l, ct, n)).elim
      ((Common.unif Response).map fun v => (v, { D with masks := update D.masks (min i l, max i l, ct, n) (some v) })) fun v => .pure (v, D)
      else .pure (0, D)
  | .inl (.list a cm), D => .pure ((), listAt D a cm)
  | .inr x, D => .pure (F.g x, D)
abbrev LSt (Γ : Setting) := Sess.Real Γ × Late Γ
abbrev RSt (Γ : Setting) := (Sess.Real Γ × Sess.Watch Γ) × Sess.Table Γ
/-- The hosts of the control layer, and of the operations of party `i`. -/
def leftIn : (y : Sess.Inner Γ) → LSt Γ → PMF (y.Ans × LSt Γ) := under (deskLaw F) (parties F.U.1 F.k)
def rightIn : (y : Sess.Inner Γ) → RSt Γ → PMF (y.Ans × RSt Γ) := under (tabled F.g) (watched F.U F.k)
abbrev leftOp (i : Party Γ.ρ) (y : Op Γ) := leftIn F (.act i y)
abbrev rightOp (i : Party Γ.ρ) (y : Op Γ) := rightIn F (.act i y)
/-- What answers the translator. -/
def below : (x : Move (scheme Γ) ⊕ Mine Γ) → Sess.Top Γ × RSt Γ → PMF (Two Move.Reply Mine.Ans x × Sess.Top Γ × RSt Γ)
  | .inl x, u => under (rightIn F) (ruling F.U F.Qa F.Qs F.k) x u
  | .inr z, u => .pure (F.M z, u)
/-- The same for calls that are no steps, which leave log and ledgers alone. -/
def side : (x : Move (scheme Γ) ⊕ Mine Γ) → RSt Γ → PMF (Two Move.Reply Mine.Ans x × RSt Γ)
  | .inl (.oracle (.inl x)), v => .pure (F.g x, v)
  | .inl (.oracle (.inr z)), v => rightIn F (.ora z) v
  | .inl (.ideal c x), v => if ∀ i ∈ c, i ∈ F.U.1 then (rightIn F (.ask c x) v).map fun r => (some r.1, r.2) else .pure (none, v)
  | .inl (.corrupt _), v | .inl (.step ..), v => .pure (none, v)
  | .inr z, v => .pure (F.M z, v)
/-- The hosts of whole moves. -/
def leftMove := under (leftIn F) (ruling F.U F.Qa F.Qs F.k)
def rightMove := under (below F) (translating F.U.1)
/-- The desk has set its flag, or the watch has stopped. -/
def Stop (u : LSt Γ) (v : RSt Γ) : Prop := u.2.bad ∨ v.1.2.stop ≠ none

/-! ## The translation -/
abbrev Made (Γ : Setting) := Site Γ → Option Dig
abbrev Stand (Γ : Setting) := Site Γ × Dig → Option (Sown Γ)
abbrev Twins (Γ : Setting) := Site Γ → Option (Dig × Dig)
/-- The commitment on the right, and the shift of the sums. -/
def cmR (st : Stand Γ) (a : Site Γ) (cm : Dig) : Dig := (st (a, cm)).elim cm (·.2.1)
def shift (st : Stand Γ) (a : Site Γ) (cm : Dig) : Block Γ (Pad 10) := (st (a, cm)).elim 0 fun x => x.2.2 - F.M (.pads a.1 a.2.2 a.2.1 cm)
/-- The commitment was made by the hidden party, or has a stand-in. Its translation is then fixed. -/
def Known (md : Made Γ) (st : Stand Γ) (a : Site Γ) (cm : Dig) : Prop := md a = some cm ∨ st (a, cm) ≠ none
/-- The point of a content on the right. -/
def moved (st : Stand Γ) (id : B32) (tag : Dig) (b : ℕ) (mu : Bytes) (cms : Party Γ.ρ → Option Dig) (sums : Block Γ (Pad 10)) : Ora Γ :=
  .content id tag b mu (fun l => (cms l).map (cmR st (id, b, l))) (sums + ∑ l, (cms l).elim 0 (shift F st (id, b, l)))
/-- The contents of one block of one party, on the left and on the right. -/
def Tw (tw : Twins Γ) (ct ct' : Dig) : Prop := ∃ a, tw a = some (ct, ct')
/-- The stage of block `b` of pool `id` at party `i`, on both sides. -/
inductive StageRel (md : Made Γ) (st : Stand Γ) (tw : Twins Γ) (id : B32) (b : ℕ) (i : Party Γ.ρ) (S : Finset (Party Γ.ρ)) :
    Stage Γ → Stage Γ → Prop
  | fresh : tw (id, b, i) = none → StageRel md st tw id b i S .fresh .fresh
  | committed (cm) : md (id, b, i) = some cm → tw (id, b, i) = none → StageRel md st tw id b i S (.committed cm) (.committed cm)
  | bound (v ct v' ct') : tw (id, b, i) = some (ct, ct') → v'.msg = v.msg →
      (∀ l ∈ S, Known md st (id, b, l) (v.cms l) ∧ v'.cms l = cmR st (id, b, l) (v.cms l)) →
      v'.sums = v.sums + ∑ l ∈ S, shift F st (id, b, l) (v.cms l) → StageRel md st tw id b i S (.bound v ct) (.bound v' ct')
  | scored (ct ct' picks o) : tw (id, b, i) = some (ct, ct') → StageRel md st tw id b i S (.scored ct picks o) (.scored ct' picks o)
  | proved (ct ct' n c os) : tw (id, b, i) = some (ct, ct') → StageRel md st tw id b i S (.proved ct n c os) (.proved ct' n c os)
  | used : StageRel md st tw id b i S .used .used
/-- The ledgers of party `i`. -/
structure LedgerRel (md : Made Γ) (st : Stand Γ) (tw : Twins Γ) (i : Party Γ.ρ) (l l' : Ledger Γ) : Prop where
  approved : l'.approved = l.approved
  absent : ∀ id, l.pools id = none → l'.pools id = none ∧ ∀ b, tw (id, b, i) = none
  held : ∀ id p, l.pools id = some p → ∃ stage, l'.pools id = some { p with stage := stage } ∧
    ∀ b, StageRel F md st tw id b i p.set (p.stage b) (stage b)

/-! ## The check -/
/-- The statements that were proved, with their pools. -/
def pv (z : Sess.Pools Γ) (x : B32 × Claimed Γ) : Option ℤ := (z x.1).bind (·.proved x.2)
/-- The pools agree but for proved statements. -/
def Level (z z' : Sess.Pools Γ) : Prop := ∀ id, (z id).map (fun p => { p with proved := fun _ => none }) =
  (z' id).map fun p : Pool Γ => ({ p with proved := fun _ => none } : Pool Γ)
/-- The check takes this proof under any content, with no draw. -/
def Holds (z : Sess.Pools Γ) (id : B32) (n : ℕ) (l : Party Γ.ρ) (c : Chal) (o : Score) (r : ℤ) : Prop :=
  ∃ q ∈ z id, (q.tag ≠ none ∧ l ∈ q.set ∧ n < q.blocks * Γ.ρ.K) ∧ ∃ w ∈ q.twists n, ∃ E ∈ q.shares n,
    ∃ e ∈ (q.entries l).bind (· n), e.Proves Γ.ρ (w l) c r (o - E l)
structure Proofs (tw : Twins Γ) (spare : Dig) (pr : B32 × Claimed Γ → Option ℤ) (z z' : Sess.Pools Γ) : Prop where
  level : Level z z'
  noted : ∀ id n l ct c o, l ∈ F.U.1 → pv z (id, n, l, ct, c, o) = pr (id, n, l, ct, c, o)
  holds : ∀ id n l ct c o r, pr (id, n, l, ct, c, o) = some r → Holds z' id n l c o r
  corrupt : ∀ id n l ct' c o, l ∈ F.U.1 → pv z' (id, n, l, ct', c, o) ≠ none →
    ct' = spare ∨ ∃ ct, Tw tw ct ct' ∧ pr (id, n, l, ct, c, o) ≠ none
  left : ∀ id n l ct c o, l ∉ F.U.1 → pv z (id, n, l, ct, c, o) ≠ none →
    ∃ ct', tw (id, n / Γ.ρ.K, l) = some (ct, ct') ∧ pv z' (id, n, l, ct', c, o) ≠ none
  right : ∀ id n l ct' c o, l ∉ F.U.1 → pv z' (id, n, l, ct', c, o) ≠ none →
    ∃ ct, tw (id, n / Γ.ρ.K, l) = some (ct, ct') ∧ pv z (id, n, l, ct, c, o) ≠ none
/-- A pool in a ledger has its pool in the check and its entries in the vault. -/
def Backed (led : Party Γ.ρ → Ledger Γ) (R : Sess.Real Γ) : Prop := ∀ i id p, (led i).pools id = some p → i ∉ F.U.1 ∧
  (∃ q ∈ R.pools id, q.blocks = p.blocks ∧ (p.tag ≠ none → q.tag ≠ none)) ∧ ∀ n < p.blocks * Γ.ρ.K, (R.vault i).listed (id, n) ≠ none

/-! ## Seeds, contents and masks -/
/-- The table holds the commitment and the pads of the seed. -/
def Has (T : Sess.Table Γ) (a : Site Γ) (x : Sown Γ) : Prop :=
  T (.padCommit a.1 a.2.2 a.2.1 x.1) = some x.2.1 ∧ ∀ n, T (.cellPad a.1 a.2.2 a.2.1 x.1 n) = some (x.2.2 n)
structure Seeds (md : Made Γ) (op : Site Γ → Option (Sown Γ)) (st : Stand Γ) (tw : Twins Γ) (sl : Site Γ → Option (Sown Γ))
    (sh : Set (Site Γ)) (listed : Set (Site Γ × Dig)) (seed : Party Γ.ρ → B32 × ℕ → B32) (cm : Made Γ)
    (view : Site Γ → Option (View Γ)) (sn T : Sess.Table Γ) : Prop where
  made : md = fun a => (sl a).map (·.2.1)
  watch : cm = md
  opened : ∀ a, op a = if a ∈ sh then sl a else none
  shown : ∀ a, (a ∈ sh → sl a ≠ none) ∧ (a ∉ sh → view a = none)
  sealed : ∀ a y, sl a = some y → a.2.2 ∉ F.U.1 ∧ seed a.2.2 (a.1, a.2.1) = y.1 ∧ Has T a y
  seen : ∀ z v, sn z = some v → T z = some v
  /-- The table holds commitments and pads under stand-in seeds and sealed seeds alone. -/
  table : ∀ a sd, Sess.Touched T a.1 a.2.2 a.2.1 sd → (∃ c x, st (a, c) = some x ∧ x.1 = sd) ∨ ∃ y, sl a = some y ∧ y.1 = sd
  stand : ∀ a c x, st (a, c) = some x → Has T a x ∧ sn (.padCommit a.1 a.2.2 a.2.1 x.1) = some x.2.1 ∧ md a ≠ some c ∧ md a ≠ some x.2.1 ∧
    (sl a = none → (a, c) ∈ listed) ∧ ∃ i : Party Γ.ρ, x.1 0 = .ofNat _ i ∧ tw (a.1, a.2.1, i) ≠ none
  apart : ∀ a c x c' x', st (a, c) = some x → st (a, c') = some x' → x.2.1 = x'.2.1 → c = c'
structure Contents (md : Made Γ) (st : Stand Γ) (tw : Twins Γ) (spare : Dig) (looked : Set (Mine Γ × Dig)) (seen : Sess.Table Γ) : Prop where
  twin : ∀ id b i ct ct', tw (id, b, i) = some (ct, ct') → ∃ tag mu cms sums, mu ≠ [] ∧ (.content id tag b mu cms sums, ct) ∈ looked ∧
    seen (moved F st id tag b mu cms sums) = some ct' ∧ ∀ l c, cms l = some c → Known md st (id, b, l) c
  value : ∀ id tag b mu cms sums v, (.content id tag b mu cms sums, v) ∈ looked → v = F.M (.content id tag b mu cms sums)
  left : ∀ z z' v, (z, v) ∈ looked → (z', v) ∈ looked → z = z'
  right : ∀ id tag b mu cms sums id' tag' b' mu' cms' sums' v, seen (.content id tag b mu cms sums) = some v →
    seen (.content id' tag' b' mu' cms' sums') = some v → (Ora.content id tag b mu cms sums : Ora Γ) = .content id' tag' b' mu' cms' sums'
  spare : seen (.content 0 0 0 [] (fun _ => none) 0) = some spare
structure Masks (tw : Twins Γ) (mk : Party Γ.ρ × Party Γ.ρ × Dig × ℕ → Option Response) (T : Sess.Table Γ) : Prop where
  left : ∀ i l ct n v, i < l → i ∉ F.U.1 → l ∉ F.U.1 → mk (i, l, ct, n) = some v → ∃ ct', Tw tw ct ct' ∧ T (.mask (F.K i l) ct' n) = some v
  right : ∀ i l ct' n v, i < l → i ∉ F.U.1 → l ∉ F.U.1 → T (.mask (F.K i l) ct' n) = some v → ∃ ct, Tw tw ct ct' ∧ mk (i, l, ct, n) = some v

/-! ## The invariant -/
/-- The notes hold the ledgers of the left side, and `led` those of the right side. -/
structure Good (N : Notes Γ) (led : Party Γ.ρ → Ledger Γ) (u : LSt Γ) (v : RSt Γ) : Prop where
  key : N.key = F.k
  pair : ∀ l ∈ F.U.1, ∀ i, N.pair l i = F.K (min l i) (max l i)
  lone : Sess.Lone F.U F.K
  keys : ∀ i, (v.1.1.vault i).pair = fun l => F.K (min i l) (max i l)
  vault : ∀ i, u.1.vault i = { v.1.1.vault i with seed := 0 }
  ledger : ∀ i, LedgerRel F N.made N.stand N.twin i (N.ledger i) (led i)
  backed : Backed F N.ledger v.1.1
  proofs : Proofs F N.twin N.spare N.proved u.1.pools v.1.1.pools
  seeds : Seeds F N.made N.opened N.stand N.twin u.2.sealed u.2.shown u.2.listed (fun i => (v.1.1.vault i).seed) v.1.2.cm v.1.2.view
    v.1.2.seen v.2
  contents : Contents F N.made N.stand N.twin N.spare u.2.seen v.1.2.seen
  masks : Masks F N.twin u.2.masks v.2
/-- The logs agree on what the rules and the verdict read. -/
structure Logs (w w' : Log (scheme Γ)) : Prop where
  started : ∀ i run t, w.Started i run t ↔ w'.Started i run t
  joins : joins w = joins w'
  answers : answers w = answers w'
def Inv (s : Sess.Top Γ × LSt Γ) (s' : Notes Γ × Sess.Top Γ × RSt Γ) : Prop :=
  Logs s.1.1 s'.2.1.1 ∧ s'.1.ledger = s.1.2 ∧ Good F s'.1 s'.2.1.2 s.2 s'.2.2
/-- A move gives one reply and keeps the invariant, unless a side stops. -/
def Keeps (x : Move (scheme Γ)) : Prop := ∀ s s', Inv F s s' →
  Coupled (fun r r' => Stop r.2.2 r'.2.2.2 ∨ r.1 = r'.1 ∧ Inv F r.2 r'.2) 1 0 (leftMove F x s) (rightMove F x s')

/-! ## What a step must meet -/
/-- The answers of `Notes.echo`. -/
def echoed (N : Notes Γ) (z : Sess.Pools Γ) (y : Said Γ) : (x : Op Γ) → x.Ans
  | .hash x => F.g x
  | .ora z => rd F (fun a sd => (N.opened a).filter (·.1 = sd)) z
  | .join .. => (y matches .done)
  | .tag id => (z id).bind (·.tag)
  | .commit .. => match y with | .commit cm padded => (cm, padded) | _ => 0
  | .«open» .. => 0
  | .score _ _ n _ => match y with | .scores o => ((anyOf fun k => n % Γ.ρ.K = k.val).map o).getD 0 | _ => 0
  | .prove .. => (y matches .proved ..)
  | .check .. => false
  | .respond .. => 0
/-- After the party's step on both sides: the translator's reply is the left one, it finds the left ledger, and the invariant holds. -/
def Closes (led : Party Γ.ρ → Ledger Γ) (N : Notes Γ) (i : Party Γ.ρ) (run : ℕ) (x x' : In Γ) (r : (Said Γ × Ledger Γ) × LSt Γ)
    (r' : (Said Γ × Ledger Γ) × RSt Γ) : Prop :=
  ∀ y ∈ (lawWith (side F) (N.after F.U.1 i run x x' r'.1.1) r'.2).support, y.2.1.2.stop ≠ none ∨ y.1.1 = r.1.1 ∧
    (∀ e ∈ (fixed (echoed F y.1.2 y.2.1.1.pools r.1.1) (control F.k i run (.inr x) (N.ledger i))).support, e.2 = r.1.2) ∧
    Good F { y.1.2 with ledger := update N.ledger i r.1.2 } (update led i r'.1.2) r.2 y.2
/-- The claim for one input of a step, with no log. -/
def StepOk (x : In Γ) : Prop := ∀ N led u v i run, Good F N led u v →
  ∀ r ∈ (lawWith (side F) (N.before F.U.1 i run x) v).support, r.2.1.2.stop ≠ none ∨ match r.1.1 with
    | none => i ∉ F.U.1 ∧ ∀ y ∈ (lawWith (leftOp F i) (control F.k i run (.inr x) (N.ledger i)) u).support,
        y.2.2.bad ∨ y.1 = (.refused, N.ledger i) ∧ Good F r.1.2 led y.2 r.2
    | some x' => ((i ∈ F.U.1 ∨ (x matches .join .. | .answer ..)) → Good F r.1.2 led u r.2) ∧ (i ∉ F.U.1 →
        Coupled (fun y y' => Stop y.2 y'.2 ∨ Closes F led r.1.2 i run x x' y y') 1 0
          (lawWith (leftOp F i) (control F.k i run (.inr x) (N.ledger i)) u) (lawWith (rightOp F i) (control F.k i run (.inr x') (led i)) r.2))

end Glaze.Game.Quantum.Sessions.Pairing
