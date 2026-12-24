import Glaze.Game.Quantum.Statement.Pool
import Glaze.Game.Quantum.Databases.Statement
import Glaze.Game.Proof.Pool.Plan
/-! # The pool against quantum calls: the worlds and the parts

The game keeps the layers of `Proof/Pool/Defs`: caller, upper layer and coins. A *bureau* stands in place of the base. It reads commitments from the cells and all other
oracles from the calls below. The worlds differ in the bureau alone, by a level from 0 to 6. -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
variable {Γ : Setting} {α Z : Type} {V : Z → Type}

/-- The oracles below a world: `H`, the typed oracles of sessions but for masks, the adversary's own oracles, and the two copies of `Mine₂`. -/
abbrev Ground (V : Z → Type) : (Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ → Type := Two (Hashes Γ) (Two V Mine₂.Ans)
abbrev Work (V : Z → Type) (Γ : Setting) := Extract.Code (Cell₂ Γ) (Label Γ × Dig) Dig (Ground (Γ := Γ) V)
def ground (x : (Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ) : Work V Γ (Ground V x) := call (R := Call.Reply Dig (Ground V)) (.other x)
def lifted (p : Deep₂ Γ α) : Work V Γ α := p.via fun
  | .hash c => call (R := Call.Reply Dig (Ground V)) (.hash c) | .extract t => call (R := Call.Reply Dig (Ground V)) (.extract t)
  | .other z => ground (.inr (.inr z))
/-- The state of the bureau: keys, lists, salts, values that were committed, private cells of honest pairs, and the flag. -/
structure Bureau (Γ : Setting) extends Lists Γ where
  K : Party Γ.ρ → Party Γ.ρ → B32
  (salts : Label Γ → Option B32 := fun _ => none) (value : Label Γ → Ext := 0) (listed : Set (Label Γ × Dig) := ∅)
  (pairs : (z : Ora₂ Γ) → Option z.Ans := fun _ => none) (masks : Party Γ.ρ × Party Γ.ρ × Dig × ℕ → Option Response := fun _ => none) (bad : Prop := False)
namespace Bureau
variable (C : Finset (Party Γ.ρ)) (level : ℕ) (s : Bureau Γ)
def key (a b : Party Γ.ρ) : B32 := s.K (min a b) (max a b)
/-- A typed oracle of sessions. Masks come from the first copy. -/
def session : (z : Ora Γ) → Work V Γ z.Ans
  | .mask key ct n => ground (.inr (.inr (.inl (.inl (.mask key ct n)))))
  | z => ground (.inl (.inr z))
/-- The point `z key` of the pair `a, b`. From level 1 on, honest pairs have private cells. -/
def pad (a b : Party Γ.ρ) (z : B32 → Ora₂ Γ) {β : Type} (e : ∀ k, (z k).Ans = β) : Work V Γ (β × Bureau Γ) :=
  if 1 ≤ level ∧ a ∉ C ∧ b ∉ C then (s.pairs (z 0)).elim
    ((fun v => (cast (e 0) v, { s with pairs := update s.pairs (z 0) (some v) })) <$> sample (z 0).law) fun v => pure (cast (e 0) v, s)
  else (fun v => (cast (e _) v, s)) <$> lifted (s.read (z (s.key a b)))
/-- An honest party looks a commitment up. From level 4 on, the flag rises if the value is an honest commitment at another point than the opened one, or if it
was measured with another preimage. -/
def look (h : Label Γ) (x : Ext) (salt : B32) : Work V Γ (Dig × Bureau Γ) :=
  (fun v => (v, { s with bad := s.bad ∨ 4 ≤ level ∧ (s.made h = some v ∧ s.opened h ≠ some (salt, x, v) ∨
    s.made h ≠ some v ∧ ∃ y ∈ s.found (h, v), y ≠ some (x, if ∃ o ∈ s.opened h, o.1 = salt then none else some salt)) })) <$> lifted (s.commitment h x salt)
/-- Up to level 1 a commitment is the cell at its salt. From level 2 on it is drawn, and its salt is drawn when it opens. -/
def make (h : Label Γ) (x : Ext) : Work V Γ (Dig × Bureau Γ) :=
  if 2 ≤ level then (fun v => (v, { s with
      made := update s.made h (some v), value := update s.value h x, bad := s.bad ∨ 6 ≤ level ∧ (h, v) ∈ s.listed })) <$> sample (Common.unif Dig)
  else do let r ← cell s.salts h (sample (Common.unif B32)); (·, { s with salts := r.2 }) <$> lifted (s.commitment h x r.1)
def «show» (h : Label Γ) : Work V Γ (B32 × Bureau Γ) := (fun r => (r.1, { s with
    salts := r.2
    opened := if 2 ≤ level then update s.opened h ((s.made h).map (r.1, s.value h, ·)) else s.opened
    bad := s.bad ∨ 6 ≤ level ∧ ∀ k : Fin 32, k ≠ 0 → r.1 k = 0 })) <$> cell s.salts h (sample (Common.unif B32))
/-- How the bureau answers the calls of the coins and of the upper layer. -/
def serve : (x : PadOp Γ ⊕ Rest Γ) → Bureau Γ → Work V Γ (Two (fun _ => Coin) Rest.Ans x × Bureau Γ)
  | .inl (id, a, b, n), s | .inr (.inl (.known id a b n)), s => if a = b then pure (0, s) else s.pad C level a b (.pads · id (min a b) (max a b) n) fun _ => rfl
  | .inr (.inl (.ora z)), s => (·, s) <$> session z
  | .inr (.inl (.pub z)), s | .inr (.inr (.inr (.ask z))), s => (·, s) <$> lifted (s.read z)
  | .inr (.inl (.key a b)), s => pure (if a ∈ C ∨ b ∈ C then s.key a b else 0, s)
  | .inr (.inl (.mask a b ct n)), s => if a = b then pure (0, s) else if 1 ≤ level ∧ a ∉ C ∧ b ∉ C then
      (fun r => (r.1, { s with masks := r.2 })) <$> cell s.masks (min a b, max a b, ct, n) (sample (Common.unif Response))
    else (·, s) <$> session (.mask (s.key a b) ct n)
  | .inr (.inl (.check id v a b)), s => if a = b then pure (0, s) else s.pad C level a b (.checkPad · id v (min a b) (max a b)) fun _ => rfl
  | .inr (.inr (.inl (.ask z))), s => s.look level z.1 z.2.1 z.2.2
  | .inr (.inr (.inl (.make h x))), s => s.make level h x
  | .inr (.inr (.inl (.show h))), s => s.show level h
  | .inr (.inr (.inl .seen)), s => pure (fun _ => none, s)
  | .inr (.inr (.inr (.fix ..))), s | .inr (.inr (.inr (.ready ..))), s => pure ((), s)
/-- From level 3 on, the commitments of an accepted list are measured. -/
def hold (kind : Fin 3) (id : B32) (S : Finset (Party Γ.ρ)) (cms : Party Γ.ρ → Dig) : Work V Γ (Bureau Γ) := if 3 ≤ level then
    S.toList.foldlM (fun s l => (fun t => { s with toLists := t, listed := insert ((kind, id, l), cms l) s.listed }) <$>
      lifted (s.find (kind, id, l) (cms l))) s else pure s
/-- From level 6 on, fresh values at the points `zs`. -/
def fill (zs : List (Ora₂ Γ)) : Work V Γ (Bureau Γ) := if 6 ≤ level then
    zs.foldlM (fun s z => if s.written z = none then (fun v => { s with toLists := s.write z v }) <$> sample z.law else pure s) s else pure s
/-- From level 5 on, a fresh seed at the point `z`. From level 6 on the points under it have cells of their own. -/
def draw (z : {z : Ora₂ Γ // z.Ans = Dig}) (under : Dig → List (Ora₂ Γ)) : Work V Γ (Bureau Γ) := if 5 ≤ level ∧ s.written z.1 = none then do
    let seed ← sample (Common.unif Dig); let t := s.write z.1 (cast z.2.symm seed)
    Bureau.fill level { s with
      toLists := if 6 ≤ level then { t with seeds := insert seed s.seeds } else t, bad := s.bad ∨ seed ∈ s.seeds } (under seed)
  else pure s
/-- As `Clerk.tosses` and `Clerk.checks`, on the seats of the upper layer. -/
def tosses (u : Up Γ) (tr : Bytes) (id : B32) : Work V Γ (Bureau Γ) :=
  (List.finRange Γ.ρ.N).foldlM (fun s i => (do
      let p ← (u.seats i id).filter fun p : Seat Γ => 2 ≤ p.step
      pure (p, ← s.secrets 0 id p.set fun l => (p.lines l).2.1)).elim (pure s) fun (p, x) =>
    s.draw level ⟨.toss tr id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, x l)), rfl⟩ fun seed =>
      .link seed :: p.set.toList.flatMap fun l => (List.range p.size).map (.tossOut seed l)) s
def checks (u : Up Γ) (id : B32) : Work V Γ (Bureau Γ) :=
  (List.finRange Γ.ρ.N).foldlM (fun s i => (do
      let p ← (u.seats i id).filter fun p : Seat Γ => 4 ≤ p.step
      pure (p, ← s.secrets 1 id p.set fun l => (p.lines l).2.2)).elim (pure s) fun (p, x) => do
    let z := Ora₂.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, x l))
    let s ← s.draw level ⟨z, rfl⟩ fun seed => (List.range p.size).map (.weights seed)
    s.fill level [.view p.seed ((s.written z).getD 0) ((List.range p.size).map p.links)]) s
end Bureau
abbrev Under (Γ : Setting) := Up Γ × CoinSt Γ × Bureau Γ
variable (C : Finset (Party Γ.ρ)) (Qa Qs Qr level : ℕ)
/-- A call of the upper layer, over coins and bureau. -/
def through (x : Mid Γ) (s : Under Γ) : Work V Γ (x.Ans × Under Γ) := (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$>
  ((upper C Qa Qr x s.1).serve (coinLayer C false) s.2.1).serve (Bureau.serve C level) s.2.2
/-- The calls of the caller. The adversary's calls of the pool's oracles are read with no flag. A list is measured before it is accepted, and seeds are drawn after a secret
has opened. A step that its party refuses by its number looks nothing up. -/
def middle : (x : Mid Γ ⊕ Bytes) → Under Γ → Work V Γ (Two Mid.Ans (fun _ => Out) x × Under Γ)
  | .inr y, s => (·, s) <$> ground (.inl (.inl y))
  | .inl (.ora₂ z), s => (·, s) <$> lifted (s.2.2.read z)
  | .inl (.pool i tr id x), s => (s.1.seats i id).elim (pure (none, s)) fun p => match x with
    | .pool2 _ lines => if i ∉ C ∧ p.step = 1 ∧ lines i = p.own then do
        let b ← (← s.2.2.hold level 0 id p.set fun l => (lines l).2.1).hold level 1 id p.set fun l => (lines l).2.2
        let r ← through C Qa Qr level (.pool i tr id x) (s.1, s.2.1, b)
        (fun b => (r.1, r.2.1, r.2.2.1, b)) <$> r.2.2.2.tosses level r.2.1 (r.2.1.tr.getD tr) id
      else pure (none, s)
    | .pool3 .. => if p.step = 2 then through C Qa Qr level (.pool i tr id x) s else pure (none, s)
    | .pool4 .. => if i ∉ C ∧ p.step = 3 then do
        let r ← through C Qa Qr level (.pool i tr id x) s; (fun b => (r.1, r.2.1, r.2.2.1, b)) <$> r.2.2.2.checks level r.2.1 id
      else pure (none, s)
    | .pool5 .. => if p.step = 4 then through C Qa Qr level (.pool i tr id x) s else pure (none, s)
    | .pool6 _ commits => if i ∉ C ∧ p.step = 5 ∧ commits i = p.commit then do
        through C Qa Qr level (.pool i tr id x) (s.1, s.2.1, ← s.2.2.hold level 2 id p.set commits) else pure (none, s)
    | .pool7 .. => if p.step = 6 then through C Qa Qr level (.pool i tr id x) s else pure (none, s)
    | _ => pure (none, s)
  | .inl x, s => through C Qa Qr level x s
/-- Matrix, deal and pair keys. -/
abbrev Setup (Γ : Setting) := (Rho × Mat) × Deal Γ.ρ × (Party Γ.ρ → Party Γ.ρ → B32)
def setup (Γ : Setting) : PMF (Setup Γ) := do
  pure (← Common.unif (Rho × Mat), ← given (deal Γ.ρ) Γ.Δ.pass, ← Common.unif _)
def Setup.key (u : Setup Γ) : Public := (u.1, image u.1.2 u.2.1.secret)
/-- What the adversary is given. -/
def handed (u : Setup Γ) : (types Γ).Pub × (Party Γ.ρ → Option (scheme₂ Γ).State) :=
  ((u.key, u.2.1.estimate ∅), fun i => if i ∈ C then some (dealt u.key u.2.1 u.2.2 i, fun _ => none) else none)
/-- The key of two honest parties is the key of no other pair. -/
def Lone (K : Party Γ.ρ → Party Γ.ρ → B32) : Prop := ∀ i l i' l', i < l → i' ≤ l' → i ∉ C → l ∉ C → K i l = K i' l' → i = i' ∧ l = l'
/-- **The world of a level**, as a front for the adversary. It is won by a forgery with no flag. -/
def world (u : Setup Γ) : Extract.Front (Two (Move.Reply (S := scheme₂ Γ)) V) (Forgery (types Γ)) (Cell₂ Γ) (Label Γ × Dig) Dig (Ground (Γ := Γ) V) Prop where
  σ := (Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)) × Under Γ
  start := ((⟨(handed C u).1, C.toList.map .corrupt⟩, fun i => ({}, { key := u.2.1.heldBy i, pair := 0 })), {}, {},
    { K := u.2.2, bad := 6 ≤ level ∧ ¬ Lone C u.2.2 })
  host
    | .inl x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (calling C Qa Qs Qr u.key x s.1).serve (middle C Qa Qr level) s.2
    | .inr z, s => (·, s) <$> ground (.inr (.inl z))
  last f s := (fun r => r.1 ∧ ¬ s.2.2.2.bad) <$> (((model₂ Γ Qa Qs Qr).unapproved 0 f ⟨s.1.1, fun i => (dealt u.key u.2.1 0 i, fun _ => none), {}⟩).via
    Hybrid.oracles).serve (middle C Qa Qr level) s.2
/-- The laws of the oracles below. -/
def laws (ν : (z : Z) → PMF (V z)) : (x : (Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ) → PMF (Ground V x)
  | .inl (.inl _) => Common.unif Out | .inl (.inr z) => z.law | .inr (.inl z) => ν z | .inr (.inr z) => Mine₂.law z
variable (ν : (z : Z) → PMF (V z)) (𝒜 : Quantal (scheme₂ Γ) V)
/-- The chance of a win with a true random oracle on the cells, and with the database. -/
def truly : ℝ := (Env.random (laws ν)).Pr do
  let u ← sample (setup Γ)
  aside (fun _ : Cell₂ Γ => Common.unif Dig) (((world C Qa Qs Qr level u).run (𝒜.shadow (handed C u))).via fun
    | .hash c => call (Sum.inr c) | .extract _ => pure none | .other x => call (Sum.inl x))
def deeply : ℝ := (Env.random (laws ν)).Pr do
  let u ← sample (setup Γ)
  Extract.simulated mark₂ ((world C Qa Qs Qr level u).player 𝒜 (handed C u)) 𝒜.start

/-! ## The parts -/
/-- A claim for all quantum adversaries within the counts, where `c` bounds all classical calls. -/
def All (claim : ∀ (Γ : Setting) (_ : Finset (Party Γ.ρ)) (_ : Numbers) (_Qr : ℕ) (Z : Type) (V : Z → Type) (_ : (z : Z) → PMF (V z))
    (_ : Quantal (scheme₂ Γ) V) (_q _d _c : ℝ) (_M : ℕ), Prop) : Prop :=
  ∀ Γ C n Qr Z V [∀ z, Countable (V z)] ν 𝒜 (q d h M : ℕ), Γ.ρ ∈ rows → #C < Γ.ρ.T → Quantal.Counts 𝒜 q d h M → claim Γ C n Qr Z V ν 𝒜 q d (poolReads h M) M
/-- **Part L.** The game is world zero. -/
def Laid : Prop := All fun _ C n Qr _ _ ν 𝒜 _ _ _ _ => advantage₂ C n Qr (𝒜.plays ν) ≤ truly C n.Qa n.Qs Qr 0 ν 𝒜
/-- **Part K.** Pair keys. -/
def Keyed : Prop := All fun Γ C n Qr _ _ ν 𝒜 q d c _ => Near (truly C n.Qa n.Qs Qr 0 ν 𝒜) (truly C n.Qa n.Qs Qr 1 ν 𝒜)
  (2 * √(d * q * Γ.ρ.N.choose 2 / 2 ^ 256)) (c * Γ.ρ.N.choose 2 / 2 ^ 256 + Γ.ρ.N ^ 4 / 2 ^ 257)
/-- **Part S.** Secrets and salts. -/
def Salted : Prop := All fun _ C n Qr _ _ ν 𝒜 q d c _ => Near (truly C n.Qa n.Qs Qr 1 ν 𝒜) (truly C n.Qa n.Qs Qr 2 ν 𝒜) (2 * √(d * q / 2 ^ 256)) (c / 2 ^ 256)
/-- **Part X.** Extraction disturbs little. -/
def Measured : Prop := All fun _ C n Qr _ _ ν 𝒜 q _ c M =>
  √(truly C n.Qa n.Qs Qr 2 ν 𝒜) ≤ √(deeply C n.Qa n.Qs Qr 3 ν 𝒜) + 8 * (q + c) * √(2 ^ 6 * (M + 1) / 2 ^ 512)
/-- **Part B.** Commitments bind. -/
def Bound : Prop := All fun _ C n Qr _ _ ν 𝒜 q _ c _ => deeply C n.Qa n.Qs Qr 3 ν 𝒜 ≤ deeply C n.Qa n.Qs Qr 4 ν 𝒜 + 72 * (q + c) ^ 3 / 2 ^ 512
/-- **Part R.** Seeds are drawn when the last secret opens. -/
def Drawn : Prop := All fun _ C n Qr _ _ ν 𝒜 q _ c _ => Near (deeply C n.Qa n.Qs Qr 4 ν 𝒜) (deeply C n.Qa n.Qs Qr 5 ν 𝒜)
  (√((q + c) * (2 * Qr) / 2 ^ 256)) ((q + c) * (2 * Qr) / 2 ^ 256)
/-- **Part D.** Points under a seed have cells of their own, and fresh values rarely clash. -/
def Parted : Prop := All fun Γ C n Qr _ _ ν 𝒜 q d c _ => Near (deeply C n.Qa n.Qs Qr 5 ν 𝒜) (deeply C n.Qa n.Qs Qr 6 ν 𝒜)
  (2 * √(d * q * (2 * Qr) / 2 ^ 512)) ((c + 2 * Qr) * (2 * Qr) / 2 ^ 512 + c / 2 ^ 256 + Γ.ρ.N ^ 4 / 2 ^ 257)
/-- **Part T.** World six is the layered game around the clerk, with private pads for honest pairs. -/
def Tied : Prop := All fun _ C n Qr _ _ ν 𝒜 _ _ _ _ => deeply C n.Qa n.Qs Qr 6 ν 𝒜 ≤
  Hybrid.odds (Hybrid.run C n.Qa Qr true false false (Hybrid.caller C n.Qa n.Qs Qr ((clerked C 𝒜).plays (both ν Mine₂.law)))) (·.1.1.1)
/-- **Part E.** The classical hops bound that chance. -/
def Ends : Prop := All fun Γ C n Qr _ _ ν 𝒜 _ _ _ M => let B := (clerked C 𝒜).plays (both ν Mine₂.law)
  Hybrid.odds (Hybrid.run C n.Qa Qr true false false (Hybrid.caller C n.Qa n.Qs Qr B)) (·.1.1.1) ≤
    advantage n C (realize C n.Qa n.Qs Qr B) + poolLoss { n with q := 2 ^ 25 * (M + 1), qM := M } Qr Γ.ρ.N

end Glaze.Game.Quantum.Pool
