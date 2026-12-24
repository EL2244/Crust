import Glaze.Game.Quantum.Proof.Pool.Plan
import Glaze.Game.Quantum.Proof.Pool.TiedTools
/-! # World six and the layered game over common tables

The draws of world six that a table can hold are read from further oracles, and so are the tables of the layered game but for the tosses. -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}

/-- Code that queries the database of commitments. -/
abbrev Coded (Γ : Setting) (R : Q → Type) := Extract.Code (Cell₂ Γ) (Label Γ × Dig) Dig R
/-- Where the bureau takes its values: the oracles below, pads and masks of honest pairs, salts, commitments, and the shift of a check share. -/
structure Kit (V : Z → Type) (Γ : Setting) (R : Q → Type) where
  gr : (x : (Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ) → Prog Q R (Ground V x)
  hid : (z : Ora₂ Γ) → Bureau Γ → Prog Q R z.Ans
  msk : Party Γ.ρ → Party Γ.ρ → Dig → ℕ → Bureau Γ → Prog Q R Response
  slt : Label Γ → Bureau Γ → Prog Q R B32
  com : Ext → Label Γ → Ext → Bureau Γ → Prog Q R Dig
  lag : Party Γ.ρ → B32 → Seat Γ → (Party Γ.ρ → B32) → Bureau Γ → Prog Q R Ext
namespace Bureau
variable (s : Bureau Γ)
def padded (z : Ora₂ Γ) (v : z.Ans) : Bureau Γ := { s with pairs := update s.pairs z (some v) }
def masked (a b : Party Γ.ρ) (ct : Dig) (n : ℕ) (v : Response) : Bureau Γ := { s with masks := update s.masks (min a b, max a b, ct, n) (some v) }
def fixed (h : Label Γ) (x : Ext) (v : Dig) : Bureau Γ :=
  { s with made := update s.made h (some v), value := update s.value h x, bad := s.bad ∨ (h, v) ∈ s.listed }
def shown (h : Label Γ) (v : B32) : Bureau Γ := { s with
  salts := update s.salts h (some v), opened := update s.opened h ((s.made h).map (v, s.value h, ·)), bad := s.bad ∨ ∀ k : Fin 32, k ≠ 0 → v k = 0 }
end Bureau
namespace Kit
variable (κ : Kit V Γ R) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)
def raise (p : Work V Γ α) : Coded Γ R α := p.via fun
  | .hash c => call (R := Call.Reply Dig R) (.hash c) | .extract t => call (R := Call.Reply Dig R) (.extract t) | .other x => lift (κ.gr x)
def pad (s : Bureau Γ) (a b : Party Γ.ρ) (z : B32 → Ora₂ Γ) {β : Type} (e : ∀ k, (z k).Ans = β) : Coded Γ R (β × Bureau Γ) :=
  if a ∉ C ∧ b ∉ C then (fun v => (cast (e 0) v, s.padded (z 0) v)) <$> lift (κ.hid (z 0) s) else κ.raise (s.pad C 6 a b z e)
/-- The bureau of level six, where a commitment is made for the value less `σ`. -/
def serve (σ : Ext) : (x : PadOp Γ ⊕ Rest Γ) → Bureau Γ → Coded Γ R (Two (fun _ => Coin) Rest.Ans x × Bureau Γ)
  | .inl (id, a, b, n), s | .inr (.inl (.known id a b n)), s => if a = b then pure (0, s) else κ.pad C s a b (.pads · id (min a b) (max a b) n) fun _ => rfl
  | .inr (.inl (.mask a b ct n)), s => if a ≠ b ∧ a ∉ C ∧ b ∉ C then (fun v => (v, s.masked a b ct n v)) <$> lift (κ.msk a b ct n s)
    else κ.raise (Bureau.serve C 6 (.inr (.inl (.mask a b ct n))) s)
  | .inr (.inl (.check id v a b)), s => if a = b then pure (0, s) else κ.pad C s a b (.checkPad · id v (min a b) (max a b)) fun _ => rfl
  | .inr (.inr (.inl (.make h x))), s => (fun v => (v, s.fixed h x v)) <$> lift (κ.com σ h x s)
  | .inr (.inr (.inl (.show h))), s => (fun v => (v, s.shown h v)) <$> lift (κ.slt h s)
  | x, s => κ.raise (Bureau.serve C 6 x s)
def through (σ : Ext) (x : Mid Γ) (s : Under Γ) : Coded Γ R (x.Ans × Under Γ) := (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$>
  ((upper C Qa Qr x s.1).serve (coinLayer C false) s.2.1).serve (κ.serve C σ) s.2.2
def middle : (x : Mid Γ ⊕ Bytes) → Under Γ → Coded Γ R (Two Mid.Ans (fun _ => Out) x × Under Γ)
  | .inr y, s => (·, s) <$> lift (κ.gr (.inl (.inl y)))
  | .inl (.ora₂ z), s => (·, s) <$> κ.raise (lifted (s.2.2.read z))
  | .inl (.pool i tr id x), s => (s.1.seats i id).elim (pure (none, s)) fun p => match x with
    | .pool2 _ lines => if i ∉ C ∧ p.step = 1 ∧ lines i = p.own then do
        let b ← κ.raise ((← κ.raise (s.2.2.hold 6 0 id p.set fun l => (lines l).2.1)).hold 6 1 id p.set fun l => (lines l).2.2)
        let r ← κ.through C Qa Qr 0 (.pool i tr id x) (s.1, s.2.1, b)
        (fun b => (r.1, r.2.1, r.2.2.1, b)) <$> κ.raise (r.2.2.2.tosses 6 r.2.1 (r.2.1.tr.getD tr) id)
      else pure (none, s)
    | .pool3 .. => if p.step = 2 then κ.through C Qa Qr 0 (.pool i tr id x) s else pure (none, s)
    | .pool4 .. => if i ∉ C ∧ p.step = 3 then do
        let r ← κ.through C Qa Qr 0 (.pool i tr id x) s; (fun b => (r.1, r.2.1, r.2.2.1, b)) <$> κ.raise (r.2.2.2.checks 6 r.2.1 id)
      else pure (none, s)
    | .pool5 _ y => if p.step = 4 then do κ.through C Qa Qr (← lift (κ.lag i id p y s.2.2)) (.pool i tr id x) s else pure (none, s)
    | .pool6 _ commits => if i ∉ C ∧ p.step = 5 ∧ commits i = p.commit then do
        κ.through C Qa Qr 0 (.pool i tr id x) (s.1, s.2.1, ← κ.raise (s.2.2.hold 6 2 id p.set commits)) else pure (none, s)
    | .pool7 .. => if p.step = 6 then κ.through C Qa Qr 0 (.pool i tr id x) s else pure (none, s)
    | _ => pure (none, s)
  | .inl x, s => κ.through C Qa Qr 0 x s
def world (u : Setup Γ) : Extract.Front (Two (Move.Reply (S := scheme₂ Γ)) V) (Forgery (types Γ)) (Cell₂ Γ) (Label Γ × Dig) Dig R Prop where
  σ := (Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)) × Under Γ
  start := (Pool.world (V := V) C Qa Qs Qr 6 u).start
  host
    | .inl x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (calling C Qa Qs Qr u.key x s.1).serve (κ.middle C Qa Qr) s.2
    | .inr z, s => (·, s) <$> lift (κ.gr (.inr (.inl z)))
  last f s := (fun r => r.1 ∧ ¬ s.2.2.2.bad) <$> (((model₂ Γ Qa Qs Qr).unapproved 0 f ⟨s.1.1, fun i => (dealt u.key u.2.1 0 i, fun _ => none), {}⟩).via
    Hybrid.oracles).serve (κ.middle C Qa Qr) s.2
/-- The adversary in the world of the kit, with the database. -/
def game (𝒜 : Quantal (scheme₂ Γ) V) (u : Setup Γ) : Prog Q R Prop :=
  Extract.simulated mark₂ ((κ.world C Qa Qs Qr u).player 𝒜 (handed C u)) 𝒜.start
end Kit

/-! ## Three kits -/
/-- Salts, pads of honest pairs, and the masks and pads of the layered game. -/
inductive Extra (Γ : Setting) | salt (h : Label Γ) | hidden (z : Ora₂ Γ) | mask (z : Ora Γ) | pub (z : Ora₂ Γ)
abbrev Extra.Ans : Extra Γ → Type | salt _ => B32 | hidden z => z.Ans | mask z => z.Ans | pub z => z.Ans
def Extra.law : (x : Extra Γ) → PMF x.Ans | salt _ => Common.unif B32 | hidden z => z.law | mask z => z.law | pub z => z.law
abbrev Wide (V : Z → Type) : ((Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ) ⊕ Extra Γ → Type := Two (Ground V) Extra.Ans
abbrev Full (V : Z → Type) : (((Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ) ⊕ Extra Γ) ⊕ Hybrid.Point Γ → Type := Two (Wide V) fun _ => Dig
/-- All draws are made in place. -/
def kit₀ : Kit V Γ (Ground (Γ := Γ) V) where
  gr := call
  hid z s := (s.pairs z).elim (sample z.law) pure
  msk a b ct n s := (s.masks (min a b, max a b, ct, n)).elim (sample (Common.unif Response)) pure
  slt h s := (s.salts h).elim (sample (Common.unif B32)) pure
  com _ _ _ _ := sample (Common.unif Dig)
  lag _ _ _ _ _ := pure 0
/-- Pads, masks and salts come from tables. -/
def kit₁ : Kit V Γ (Wide (Γ := Γ) V) where
  gr x := call (R := Wide V) (.inl x)
  hid z _ := call (R := Wide V) (.inr (.hidden z))
  msk a b ct n s := call (R := Wide V) (.inr (.mask (.mask (s.key a b) ct n)))
  slt h _ := call (R := Wide V) (.inr (.salt h))
  com _ _ _ _ := sample (Common.unif Dig)
  lag _ _ _ _ _ := pure 0
def extra (x : Extra Γ) : Prog _ (Full (Γ := Γ) V) x.Ans := call (R := Full V) (.inl (.inr x))
def floor (x : (Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ) : Prog _ (Full (Γ := Γ) V) (Ground V x) := call (R := Full V) (.inl (.inl x))
def entry (x : Hybrid.Point Γ) : Prog _ (Full (Γ := Γ) V) Dig := call (R := Full V) (.inr x)
/-- The view that step 5 reads. -/
def Lists.viewOf (s : Lists Γ) (id : B32) (S : Finset (Party Γ.ρ)) (size : ℕ) (seed : Dig) (lines : Party Γ.ρ → Line) (links : ℕ → Four)
    (x : Party Γ.ρ → B32) : Dig :=
  (s.written (.view seed ((s.written (.checkSeed id seed (onSet S fun l => ((lines l).2.2, x l)))).getD 0) ((List.range size).map links))).getD 0
variable (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)
/-- Commitments come from a table too, at the point that the layered game reads. -/
def kit₂ : Kit V Γ (Full (Γ := Γ) V) where
  gr := floor
  hid z _ := extra (.hidden z)
  msk a b ct n s := extra (.mask (.mask (s.key a b) ct n))
  slt h _ := extra (.salt h)
  com σ h x s := if s.made h = none then do entry (h, x - σ, ← extra (.salt h)) else sample (Common.unif Dig)
  lag i id p x s := signed p.set i <$> forMembers (p.set ∩ C) 0 fun l =>
    let z := Ora₂.checkPad (s.key l i) id (Lists.viewOf s.toLists id p.set p.size p.seed p.lines p.links x) (min i l) (max i l)
    do pure ((← floor (.inr (.inr (.inl (.inr z))))) - (← extra (.pub z)))

/-! ## The layered game over the tables -/
abbrev OnFull (V : Z → Type) (Γ : Setting) := Prog _ (Full (Γ := Γ) V)
variable (K : Party Γ.ρ → Party Γ.ρ → B32)
def pairKey (a b : Party Γ.ρ) : B32 := K (min a b) (max a b)
/-- The base with private pads for honest pairs and no set toss. It keeps the table of tosses alone. -/
def lowest : (x : PadOp Γ ⊕ Rest Γ) → Tab (Ora₂.Ans (Γ := Γ)) → OnFull V Γ (Two (fun _ => Coin) Rest.Ans x × Tab (Ora₂.Ans (Γ := Γ)))
  | .inl (id, a, b, n), T => (·, T) <$> if a = b then pure 0 else if a ∉ C ∧ b ∉ C then extra (.hidden (.pads 0 id (min a b) (max a b) n))
      else extra (.pub (.pads (pairKey K a b) id (min a b) (max a b) n))
  | .inr (.inl (.ora (.mask key ct n))), T => (·, T) <$> extra (.mask (.mask key ct n))
  | .inr (.inl (.ora z)), T => (·, T) <$> floor (.inl (.inr z))
  | .inr (.inl (.pub z)), T => (·, T) <$> extra (.pub z)
  | .inr (.inl (.key a b)), T => pure (if a ∈ C ∨ b ∈ C then pairKey K a b else 0, T)
  | .inr (.inl (.mask a b ct n)), T => (·, T) <$> if a = b then pure 0 else extra (.mask (.mask (pairKey K a b) ct n))
  | .inr (.inl (.check id v a b)), T => (·, T) <$> if a = b then pure 0 else if a ∉ C ∧ b ∉ C then extra (.hidden (.checkPad 0 id v (min a b) (max a b)))
      else extra (.pub (.checkPad (pairKey K a b) id v (min a b) (max a b)))
  | .inr (.inl (.known id a b n)), T => (·, T) <$> if a ≠ b ∧ (a ∈ C ∨ b ∈ C) then extra (.pub (.pads (pairKey K a b) id (min a b) (max a b) n)) else pure 0
  | .inr (.inr (.inl (.ask z))), T => (·, T) <$> entry z
  | .inr (.inr (.inl (.make h x))), T => (·, T) <$> do entry (h, x, ← extra (.salt h))
  | .inr (.inr (.inl (.show h))), T => (·, T) <$> extra (.salt h)
  | .inr (.inr (.inl .seen)), T => pure (fun _ => none, T)
  | .inr (.inr (.inr (.ask z))), T => sample (ro Ora₂.law z T)
  | .inr (.inr (.inr (.fix ..))), T | .inr (.inr (.inr (.ready ..))), T => pure ((), T)
abbrev Over (Γ : Setting) := Up Γ × CoinSt Γ × Tab (Ora₂.Ans (Γ := Γ))
def storey : (x : Mid Γ ⊕ Bytes) → Over Γ → OnFull V Γ (Two Mid.Ans (fun _ => Out) x × Over Γ)
  | .inr y, s => (·, s) <$> floor (.inl (.inl y))
  | .inl x, s => (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((upper C Qa Qr x s.1).serve (coinLayer C false) s.2.1).serve (lowest C K) s.2.2
abbrev Hall (Γ : Setting) := (Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)) × Over Γ
/-- The game below the clerk. -/
def hall (k : Public) : (x : Move (scheme₂ Γ) ⊕ Z ⊕ Mine₂ Γ) → Hall Γ → OnFull V Γ (Beneath V x × Hall Γ)
  | .inl x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (calling C Qa Qs Qr k x s.1).serve (storey C Qa Qr K) s.2
  | .inr z, s => (·, s) <$> floor (.inr z)
def Hall.start (u : Setup Γ) : Hall Γ := ((⟨(handed C u).1, C.toList.map .corrupt⟩, fun i => ({}, { key := u.2.1.heldBy i, pair := 0 })), {}, {}, fun _ => none)
def verdict (u : Setup Γ) (f : Forgery (types Γ)) (s : Hall Γ) : OnFull V Γ Prop := Prod.fst <$>
  (((model₂ Γ Qa Qs Qr).unapproved 0 f ⟨s.1.1, fun i => (dealt u.key u.2.1 0 i, fun _ => none), {}⟩).via Hybrid.oracles).serve (storey C Qa Qr u.2.2) s.2
/-- The layered game around the clerk. -/
def clerkGame (𝒜 : Quantal (scheme₂ Γ) V) (u : Setup Γ) : OnFull V Γ Prop :=
  ((clerked C 𝒜).shadow (handed C u)).serve (hall C Qa Qs Qr u.2.2 u.key) (Hall.start C u) >>= fun r => verdict C Qa Qs Qr u r.1 r.2
/-- The chance of a true result on fixed tables. -/
def onTables (g : (x : Q) → R x) (p : Prog Q R Prop) : ℝ≥0∞ := mean (lawWith (Env.fixed g).answer p ()) fun r => ind r.1
def wideLaws (ν : (z : Z) → PMF (V z)) : (x : _) → PMF (Wide (Γ := Γ) V x) | .inl x => laws ν x | .inr x => x.law
def fullLaws (ν : (z : Z) → PMF (V z)) : (x : _) → PMF (Full (Γ := Γ) V x) | .inl x => wideLaws ν x | .inr _ => Common.unif Dig

/-! ## The parts -/
/-- A claim for each deal. -/
def Dealt (claim : ∀ (Γ : Setting) (_ : Finset (Party Γ.ρ)) (_Qa _Qs _Qr : ℕ) (Z : Type) (V : Z → Type) (_ : Quantal (scheme₂ Γ) V) (_ : Setup Γ), Prop) :
    Prop := ∀ Γ C Qa Qs Qr Z V 𝒜 u (q d h M : ℕ), Γ.ρ ∈ rows → Quantal.Counts 𝒜 q d h M → claim Γ C Qa Qs Qr Z V 𝒜 u
def Tabled₁ : Prop := Dealt fun _ C Qa Qs Qr _ _ 𝒜 u => ∀ g, onTables g (Extract.simulated mark₂ ((world C Qa Qs Qr 6 u).player 𝒜 (handed C u)) 𝒜.start) ≤
  onTables g (aside Extra.law (kit₁.game C Qa Qs Qr 𝒜 u))
def Tabled₂ : Prop := Dealt fun _ C Qa Qs Qr _ _ 𝒜 u => ∀ g, onTables g (kit₁.game C Qa Qs Qr 𝒜 u) ≤
  onTables g (aside (fun _ => Common.unif Dig) ((kit₂ C).game C Qa Qs Qr 𝒜 u))
def Knitted : Prop := Dealt fun _ C Qa Qs Qr _ _ 𝒜 u => ∀ g, onTables g ((kit₂ C).game C Qa Qs Qr 𝒜 u) ≤ onTables g (clerkGame C Qa Qs Qr 𝒜 u)
def Housed : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (Z : Type) (V : Z → Type) ν (𝒜 : Quantal (scheme₂ Γ) V),
  (mean (setup Γ) fun u => mean (lawWith (ro (fullLaws ν)) (clerkGame C Qa Qs Qr 𝒜 u) fun _ => none) fun r => ind r.1) ≤
    mean (Hybrid.run C Qa Qr true false false (Hybrid.caller C Qa Qs Qr ((clerked C 𝒜).plays (both ν Mine₂.law)))) fun e => ind e.1.1.1
theorem tied_of (a : Tabled₁) (b : Tabled₂) (c : Knitted) (e : Housed) : Tied := by
  intro Γ C n Qr Z V _ ν 𝒜 q d h M row _ cnt
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (le_trans ?_ (e Γ C n.Qa n.Qs Qr Z V ν 𝒜))
  rw [Env.law_sample_seq, ← mean_ind_true, mean_bind]
  refine mean_mono _ fun u _ => ?_
  rw [Env.mean_law]
  refine (mean_pure _ _).le.trans ((random_le _ (a Γ C _ _ _ Z V 𝒜 u q d h M row cnt)).trans ?_)
  rw [← law_both (laws ν) Extra.law (wideLaws ν) (fun _ => rfl) (fun _ => rfl) _ ind]
  refine (random_le _ (b Γ C _ _ _ Z V 𝒜 u q d h M row cnt)).trans ?_
  rw [← law_both (wideLaws ν) (fun _ => Common.unif Dig) (fullLaws ν) (fun _ => rfl) (fun _ => rfl) _ ind]
  exact random_le _ (c Γ C _ _ _ Z V 𝒜 u q d h M row cnt)
end Glaze.Game.Quantum.Pool
