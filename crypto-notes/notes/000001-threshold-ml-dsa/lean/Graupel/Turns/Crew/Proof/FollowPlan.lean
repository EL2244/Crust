import Common.Hops.Proof.Eval
import Graupel.Turns.Crew.Proof.WrapsPlan
/-! # Graupel by turns: the game placed and Graupel's game around the wrapper, at one table -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Finset Function Common Common.Threshold Common.Hop
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

/-! ## States -/
/-- The state with Graupel's views v in its signing runs. -/
def lowRun (v : Digest) : Run E → Run E
  | .opened t rid _ μ x kept => .opened t rid v μ x kept | .told t rid _ live => .told t rid v live | x => x
def lowered (s : State E) (v : ℕ → Digest) : State E := { s with run := fun r => lowRun (v r) (s.run r) }
def bareRun : Run E → Run E
  | .coinCommitted t _ tid _ c => .coinCommitted t 0 tid 0 c
  | .coinOpened t _ tid o L => .coinOpened t 0 tid o L
  | .opened t rid v μ x kept => .opened t rid v μ x fun a => (kept a).map blank
  | .told t rid v live => .told t rid v fun a => (live a).map fun k => (blank k.1, k.2)
  | x => x
def bareBatch : Batch E → Batch E
  | .committed t kept => .committed t fun a => (kept a).map fun k => (blank k.1, k.2)
  | .ready t v x kept => .ready t v x fun a => (kept a).map blank
  | .dropped => .dropped
def bareSecrets (p : Secrets) : Secrets := { p with share := 0, keys := fun j => if j ∈ C then p.keys j else 0 }
/-- The wrapper's copy of the state s. -/
def bare (s : State E) : State E := ⟨bareSecrets C s.secrets, fun r => bareRun (s.run r), fun rid => (s.batch rid).map bareBatch⟩
/-- The view of a signing run. -/
def Shows (v : Digest) : Run E → Prop | .opened _ _ w .. | .told _ _ w _ => w = v | _ => True

/-! ## Answers at a table -/
variable (ora : (z : Graupel.Oracle) → z.Ans) (cell : (c : PrfCall) → c.Ans)
/-- The answers to a party's calls, where hidden gives the values under keys of honest parties. -/
def told (hidden : (c : PrfCall) → c.Ans) (p : Secrets) : (x : Call E) → x.Ans
  | .oracle z => ora z
  | .hash y => F.hash y
  | .prf j y => if j ∈ C then F.prf (p.keys j) y else hidden ((min p.id j, max p.id j), y)
/-- The cells at the view v. -/
def cellAt : (c : PrfCall) → Digest → c.Ans
  | (k, .pad lo hi m x), v => cell (k, .pad lo hi m { x with view := v })
  | (k, .coins i s u x), v => cell (k, .coins i s u { x with view := v })
  | (k, .gate lo hi _ towards), v => cell (k, .gate lo hi v towards)
def hashesOf (l : List (Call E)) : List (HashInput E) := l.filterMap fun | .hash y => some y | _ => none
/-- One of Graupel's steps with no draw, four times: by turns with cells at Graupel's views (T), in Graupel's game (G), and
on the copy with each of the two views (a and b). -/
def Pure : Prop := ∀ (E : Evaluator) (F : Primitives E) C ora cell (s : State E) (v : ℕ → Digest) r w (x : Graupel.Input),
  s.secrets.id ∉ C → Shows w (s.run r) → (∀ t, x ≠ .start t) → (∀ S rid I m, x ≠ .sign S rid I m) →
  let p := s.secrets; let d := lowered s v; let q := bareSecrets C p
  let onT := told F C ora (fun c => cellAt cell c (lowView F (v r) x (viewIn c.2))) p
  let on0 := told F C ora (fun c => zero c.2) q
  let T := eval onT (Graupel.step s r x); let G := eval (told F C ora cell p) (Graupel.step d r x)
  let pa := Graupel.step (dressed (bare C d) r (some w) x) r x; let pb := Graupel.step (dressed (bare C d) r none x) r x
  let a := eval on0 pa; let b := eval on0 pb
  let listed := (hashesOf (Hop.asked onT (Graupel.step s r x))).flatMap (twins (v r))
  let v' := update v r (match T.1 with | .valueShares _ => lowView F (v r) x 0 | _ => v r)
  NoDraw (Graupel.step s r x) ∧ NoDraw (Graupel.step d r x) ∧ NoDraw pa ∧ NoDraw pb ∧ G.2 = lowered T.2 v' ∧
  (∀ w m k, G.1 ≠ .openers w m k) ∧
  (G.1 = .refused → T = (.refused, s) ∧ listed = []) ∧
  (G.1 = .dropped → T.1 = .dropped ∧ bare C G.2 = halt (bare C d) r ∧ listed = [] ∧ ∀ w, Shows w (T.2.run r)) ∧
  (G.1 ≠ .refused → G.1 ≠ .dropped → T.1 = mend G.1 a.1 b.1 ∧ bare C G.2 = settle b.2 r G.1 ∧
    Shows (viewOf (a.2.run r)) (T.2.run r) ∧ listed ⊆ hashesOf (Hop.asked on0 pb) ++ hashesOf (Hop.asked on0 pa)) ∧
  (∀ r' ≠ r, T.2.run r' = s.run r') ∧
  (∀ o y, x = .openers o → G.1 = .valueShares y → (∃ y', T.1 = .valueShares y') ∧ ∃ t rid w live, T.2.run r = .told t rid w live) ∧
  ∀ u y, x = .values u → G.1 = .responseShares y → ∃ y', T.1 = .responseShares y'

/-! ## The relation -/
abbrev Low := Config (Graupel.scheme F.toPrimitives (Z.f + 1) Z.N)
variable (g : (c : Cells) → c.Ans)
def oraOf (z : Graupel.Oracle) : z.Ans := g (.inl (.inl z))
def cellOf (c : PrfCall) : c.Ans := g (.inl (.inr c))
def muOf (pk : PK) (m : Bytes) : Bytes := eval (fun y => oraOf g (.H y)) (digest (call (R := fun _ : Bytes => Out)) pk m)
def firstOf (seen : List (Bytes × Bytes)) (μ msg : Bytes) : Bytes := ((seen.find? (·.1 = μ)).map (·.2)).getD msg
/-- Graupel's gate values of the record's party, and its mask. -/
def gatesOf (p : Secrets) (e : Record) (towards : Party → Party) : ByParty Key := fun j => if j ∈ e.crew.erase e.party then
  some (told F C (oraOf g) (cellOf g) p (.prf j (.gate (min e.party j) (max e.party j) (F.hash e.low) (towards j)))) else none
def maskOf (p : Secrets) (e : Record) (a : Attempt) : Opener :=
  oraOf g (.gate (F.hash e.low) e.party (xorAll (gatesOf F C g p e fun _ => e.party)) a)
variable (table : Table) (handle : Digest) (c : Config (scheme F Z)) (u : Late) (γ : Ghost E) (d : Low F Z)
/-- What an event of Graupel's log stands for. -/
def Stands (i : Party) (r : ℕ) : Command Graupel.types ⊕ Graupel.Input → Graupel.Output → Prop
  | .inl cmd, y => (∃ t, cmd = .other (.inl t) ∧ ∀ w m k, y ≠ .openers w m k) ∨ ∃ e ∈ γ.opened, e.party = i ∧ e.run = r ∧
      cmd = .sign ⟨⟨table.pk, committee (Z.f + 1) Z.N⟩, e.crew, firstOf γ.seen e.μ e.msg, .inr (e.rid, e.attempts)⟩ ∧
      ∃ m k, y = .openers (F.hash e.low) m k
  | .inr x, y => (∀ w m k, y ≠ .openers w m k) ∧
      (∀ o v, x = .openers o → y = .valueShares v → (∃ v', .step i r (.inr x) (Output.other (.valueShares v')) [] ∈ c.log.events) ∧
        ∃ e ∈ γ.opened, e.party = i ∧ e.run = r ∧ u.Open C handle (e.session F)) ∧
      ∀ o v, x = .values o → y = .responseShares v → ∃ v', .step i r (.inr x) (Output.other (.responseShares v')) [] ∈ c.log.events
structure Logs : Prop where
  pub : c.log.pub = table ∧ d.log.pub = table
  corrupt : (∀ i : Party, c.log.Corrupt i ↔ i ∈ C) ∧ ∀ i : Party, d.log.Corrupt i ↔ i ∈ C
  quiet : ∀ i r x y n, .step i r x y n ∈ c.log.events → n = []
  started : ∀ i r t, d.log.Started i r t → ∃ t', c.log.Started i r t'
  blocks : Graupel.blocks F.toPrimitives _ _ d.log ≤ blocks F Z c.log
  attempts : Graupel.attempts F.toPrimitives _ _ d.log ⊆ attempts F Z c.log
  events : ∀ i r x y n, .step i r x y n ∈ d.log.events → n = notes y ∧ Stands F Z C table handle c u γ i r x y
  records : ∀ e ∈ γ.opened, ∃ cmd m k, asked cmd = some (e.signers, e.msg, e.rid, e.attempts) ∧
    .step e.party e.run (.inl cmd) (Output.openers (F.hash e.high) e.crew m k) [] ∈ c.log.events ∧
    (e.party ∈ e.signers → cmd = .sign ⟨holding Z table.pk, e.signers, e.msg, .opening e.rid e.attempts⟩)
  unique : ∀ e ∈ γ.opened, ∀ e' ∈ γ.opened, e.party = e'.party → e.run = e'.run → e = e'
  approvals : ∀ x, .approval x ∈ u.sent → ∃ j run D msg v, .step j run
    (.inl (.sign ⟨holding Z table.pk, x.signers, msg, .approval x.rid D⟩)) (Output.approvals v) [] ∈ c.log.events ∧
    x.lo = min j x.receiver ∧ x.hi = max j x.receiver ∧ j ≠ x.receiver ∧ (x.μ, msg) ∈ γ.seen
variable (w : Config (scheme F Z)) (side : Side E)
structure Rel : Prop where
  log : w.log = c.log
  logs : Logs F Z C table handle c u γ d
  sound : Sound F Z C handle c.state u γ
  sizes : ∀ i ∉ C, let p := (c.state i : State E).secrets; p.table = table ∧ p.T = Z.f + 1 ∧ p.N = Z.N
  lowered : ∀ i ∉ C, d.state i = lowered (c.state i) (γ.under i)
  copies : ∀ i ∉ C, w.state i = bare C (d.state i)
  views : ∀ i ∉ C, ∀ r, Shows (side.view i r) ((c.state i : State E).run r)
  same : side.signers = u.signers ∧ side.sent = u.sent ∧ side.touched = u.touched ∧ side.seen = γ.seen
  hashed : γ.hashed ⊆ side.hashed ∧ Apart F.toPrimitives side.hashed
  below : ∀ e ∈ γ.opened, ∃ o : Attempt → Opener, let p := (c.state e.party : State E).secrets
    side.below e.party (F.hash e.high) = (F.hash e.low,
      fun a => if a ∈ e.attempts then some (xor (o a) (maskOf F C g p e a)) else none, gatesOf F C g p e id) ∧
    ∀ a ∈ e.attempts, u.hides (e.session F) a = if (e.session F, a) ∈ side.flipped then o a else 0
  flipped : ∀ x a, (x, a) ∈ side.flipped → ∃ e ∈ γ.opened, x = e.session F ∧ a ∈ e.attempts
  seen : ∀ y ∈ γ.seen, y.1 = muOf g table.pk y.2

/-! ## The two hosts -/
abbrev Left := Config (scheme F Z) × Late × Ghost E
abbrev Right := (Config (scheme F Z) × Side E) × Low F Z × List (HashInput E)
/-- Graupel's game on random functions answers the wrapper's moves, and the table its private calls. -/
def lowHost : (y : Move (Graupel.scheme F.toPrimitives (Z.f + 1) Z.N) ⊕ Private) → Low F Z × List (HashInput E) →
    Here (Two Move.Reply Private.Ans y × Low F Z × List (HashInput E))
  | .inl m, s => Graupel.hosting F.toPrimitives (Z.f + 1) Z.N oraCell (listing F.toPrimitives C oraCell prfCell) m s
  | .inr z, s => (·, s) <$> ownCell z
def leftHost := hosting F Z (Ghost.answer F C call) fun r x s _ => Ghost.act F Z C call lowCell r x s
def rightHost (x : Move (scheme F Z)) (s : Right F Z) : Here (x.Reply × Right F Z) := (fun y => (y.1.1, y.1.2, y.2)) <$>
  (hosting F Z (answer C) (fun r x s _ => act C r x s) x s.1).serve (lowHost F Z C) s.2
def Tied (s : Left F Z) (t : Right F Z) : Prop := Rel F Z C g table handle s.1 s.2.1 s.2.2 t.2.1 t.1.1 t.1.2
/-- The move keeps the relation, or the wrapper lists a collision. -/
def Sim (x : Move (scheme F Z)) : Prop := ∀ s t (X X' : _ → ℝ≥0∞), Tied F Z C g table handle s t →
  (∀ r s' t', Tied F Z C g table handle s' t' → X (r, s') ≤ X' (r, t')) → (∀ y, X y ≤ 1) →
  (∀ r (t' : Right F Z), ¬ Apart F.toPrimitives t'.1.2.hashed → 1 ≤ X' (r, t')) →
  avg (fixed g (leftHost F Z C x s)) X ≤ avg (fixed g (rightHost F Z C x t)) X'
def All (p : ∀ (E : Evaluator) (_ : Primitives E) (_ : Sizes) (_ : Finset Party) (_ : (c : Cells) → c.Ans), Table → Digest → Prop) :
    Prop := ∀ E F Z C g table handle, p E F Z C g table handle
def Oracles : Prop := Keeps → OneSet → All fun _ F Z C g table handle => ∀ z, Sim F Z C g table handle (.oracle z)
/-- Steps by the kind of input that the command or message gives. -/
def Steps (P : Option Input → Prop) : Prop := Keeps → OneSet → Pure → All fun _ F Z C g table handle => ∀ i r x,
  (∀ p, P (input Z p x)) → Sim F Z C g table handle (.step i r x)
def Openings : Prop := Steps fun y => ∀ z ∈ y, ∃ S rid I m, z = .opening S rid I m
def Approvings : Prop := Steps fun y => ∀ z ∈ y, ∃ S rid D m, z = .approval S rid D m
def Others : Prop := Steps fun y => ∀ z ∈ y, ∃ x, z = .other x
/-- A forgery by turns gives a forgery in Graupel's game. -/
def Ends : Prop := OneSet → All fun _ F Z C g table handle => ∀ moment f s t, Z.f + 1 ≤ Z.T → Tied F Z C g table handle s t →
  fixed g (verdict F Z (forging F Z moment) f s.1.log) true ≤ fixed g (((toGraupel F Z C).last f t.1).serve (lowHost F Z C) t.2 >>=
    fun y => Graupel.verdict F.toPrimitives (Z.f + 1) Z.N .answered oraCell y.1 y.2.1) true
def Joined : Prop := Oracles → Openings → Approvings → Others → Ends → Pure → Follows
end Graupel.Turns.Crew.Follow
