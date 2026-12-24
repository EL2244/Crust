import Gyre.Async.Links.Statement.Quantum
import Quantum.Witness.Examples
/-! # Records and lasting links deliver

The claims of Links/Statement bound what an adversary gains on links. The claims here go the other way: links carry the
messages of a run. A *courier* turns any program over ideal frames into an adversary on links. For each arrival it
fetches the card and the capsule of the pair, has the message sealed in a slot whose context is the number of the
message, and hands the record to the process. It passes the last test as often as the program does over
frames that join paired parties alone and never tell that two messages are equal, but for the chance that the set-up of
the links fails. No guess of a tag or of a key enters the bound.

A *script* is a fixed list of actions of an arena. OnLinks says that a script which passes a test in the arena also
passes it on records and on lasting links, within the premises of the bounds of Links/Statement. -/
open Gyre.Async.Game Common Quantum Adaptive.Records Adaptive.Records.Net Adaptive.Tables
noncomputable section
namespace Gyre.Async.Links.Witness
open Gyre.Async.Arith Gyre.Async.Base Classical
section
variable {G I α K T : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T]
/-- Ideal frames that deliver between the parties that J joins, and never tell that two messages are equal. -/
def framesOn (J : N.P → N.P → Prop) : (x : N.Ideal) → N.St → Prog G RG (x.Reply N × N.St)
  | .pub x, s => N.pub x s
  | .arrive p i, s => if ∀ y ∈ (N.out s)[i]?, J y.1 y.2.1 then N.frames (.arrive p i) s else pure (none, s)
  | .same .., s => pure (False, s)
/-- The game over these frames. -/
def idealOn (J : N.P → N.P → Prop) (B : I → Prog N.Ideal (Ideal.Reply N) α) : Prog G RG Prop := do
  let y ← N.start; let r ← (B y.1).serve (framesOn J) y.2
  N.win r.1 r.2
/-- The arrivals among the calls on ideal frames. -/
def arrivals : N.Ideal → Bool | .arrive .. => true | _ => false
/-- Message i goes to the process p as a record. -/
def post (p : N.Pid) (i : ℕ) : Prog (N.Real ℕ T) Real.Reply (Option N.View) :=
  call (Real.pub .look) >>= fun v => v.heads[i]?.elim (pure none) fun y =>
    call (Real.seal i ⟨y.1, y.2.1, i, y.2.2⟩) >>= fun w => w.elim (pure none) fun w => call (Real.open p ⟨y.1, y.2.1, i, y.2.2⟩ w.1 w.2)
/-- A call on ideal frames, made on records. -/
def posted : (x : N.Ideal) → Prog (N.Real ℕ T) Real.Reply (x.Reply N)
  | .pub x => call (Real.pub x) | .arrive p i => post p i | .same .. => pure False
/-- The courier on records. -/
def poster (B : I → Prog N.Ideal (Ideal.Reply N) α) (v : I) : Prog (N.Real ℕ T) Real.Reply α := (B v).via posted
variable (Λ : Link N K ℕ T)
/-- Some pair of the link has the ends a and b. -/
def Paired (a b : N.P) : Prop := ∃ e, s(a, b) = s(Λ.who (Λ.lo e), Λ.who (Λ.hi e))
/-- Message i goes to the process p on the link: card, capsule and record. The high end takes the card, and the low end
the capsule. -/
def deliver (pub : Λ.box.Public) (p : N.Pid) (i : ℕ) : Prog Λ.Call Link.Call.Reply (Option N.View) :=
  call (Link.Call.pub .look) >>= fun v => v.heads[i]?.elim (pure none) fun y =>
    let k : N.Slot ℕ := ⟨y.1, y.2.1, i, y.2.2⟩; let c : Λ.Cn := Classical.arbitrary _
    (pick (Λ.Joins · k)).elim (pure none) fun e =>
      call (Link.Call.admin (.card e)) >>= fun s => s.elim (pure none) fun s =>
        call (Link.Call.admin (.wrap e (pub.1 e) c s)) >>= fun s' => (s'.bind (·.2)).elim (pure none) fun s' =>
          let hi : Λ.Setup := (.inl (pub.1 e, c), s); let lo : Λ.Setup := (.inr (pub.2 e), s')
          let down := k.src = Λ.who (Λ.hi e) ∧ k.dst = Λ.who (Λ.lo e)
          call (Link.Call.seal e (if down then hi else lo) i k) >>= fun w => w.elim (pure none) fun w =>
            call (Link.Call.open e (if down then lo else hi) p k w.1 w.2)
/-- A call on ideal frames, made on the link. -/
def delivered (pub : Λ.box.Public) : (x : N.Ideal) → Prog Λ.Call Link.Call.Reply (x.Reply N)
  | .pub x => call (Link.Call.pub x) | .arrive p i => deliver Λ pub p i | .same .. => pure False
/-- The courier on lasting links, a classical adversary. -/
def courier (B : I → Prog N.Ideal (Ideal.Reply N) α) : Λ.Foe :=
  ⟨Wit.one 1, Wit.first 1, fun v => _root_.Quantum.after ((B v.1).via (delivered Λ v.2.1)) .ret⟩
/-- The chance that party j signs the text t with a signature that passes the test. -/
def passing (b : Λ.Γ.Book Λ.n) (j : Fin Λ.n) (t : Text Λ.E Λ.EK Λ.CT) : ℝ :=
  Textbook.pr (Λ.Γ.sign (b.key j).2 (Λ.text t)) fun o => ∃ s ∈ o, Λ.Γ.checks (b.key j).1 (Λ.text t) s
/-- The set-up works under the identity keys b and the coins z: in each pair the low end decapsulates the secret of the
high end, and a signature on the card or on the capsule passes with chance ρ or more. -/
def Works (ρ : ℝ) (b : Λ.Γ.Book Λ.n) (z : Λ.box.Coins) : Prop := let m := Λ.box.deal (fun e => (Λ.gen (z.1 e)).1) z
  ∀ e, m.value (.got e) = m.value (.sent e) ∧ ρ ≤ passing Λ b (Λ.lo e) (.card e (m.pub.1 e)) ∧
    ρ ≤ passing Λ b (Λ.hi e) (.capsule e (m.pub.1 e) (m.pub.2 e))
/-- The chance of keys and coins under which the set-up works. -/
def works (ρ : ℝ) : ℝ := Textbook.pr ((Λ.Γ.start Λ.n).bind fun b => (unif Λ.box.Coins).map (b, ·)) fun y => Works Λ ρ y.1 y.2
end
/-- **Records deliver.** The courier passes the last test, with no clash, as often as the program does over frames that never tell
that two messages are equal. -/
def RecordsDeliver : Prop := ∀ (G I α T : Type) (RG : G → Type) (N : Net G RG I α) [Fintype T] [Nonempty T] (E : Env G RG)
  (B : I → Prog N.Ideal (Ideal.Reply N) α), E.Pr (idealOn (fun _ _ => True) B) ≤ E.Pr ((real 0).run (poster (T := T) B) ())
/-- **Lasting links deliver.** With m arrivals between paired parties, the courier loses the chance that the set-up fails,
and the factor ρ for each of its 2 m signatures. -/
def LinksDeliver : Prop := ∀ (G I α K T : Type) (RG : G → Type) (N : Net G RG I α) [Fintype T] [Nonempty T] [Fintype K] [Nonempty K]
  (Λ : Link N K ℕ T) (E : Env G RG) (B : I → Prog N.Ideal (Ideal.Reply N) α) (ρ : ℝ) (m : ℕ), 0 ≤ ρ → ρ ≤ 1 →
  (∀ v, Law.Calls arrivals (B v) m) → E.Pr (idealOn (Paired Λ) B) * works Λ ρ * ρ ^ (2 * m) ≤ Link.real E 0 (courier Λ B)

variable {L : Type} (G : Arena L) (last : Last G) (big : Filter G.Inp) (n most : ℕ)
/-- **A run passes the test on records and on lasting links.** Take the code of any byte format. Some length B, finite set F
of lawful actions with short slots, and number a up to most leave no misfit in a run of a lawful actions. Some chance c, which is
positive on all large sets of inputs and depends on no link, bounds these from below:
- for each type of tags, the chance of some adversary on records, which makes a moves and no query;
- the chance of some adversary on each link that pairs the honest parties below n, each with itself too, but for the set-up of
the link. The adversary meets the counts of the bounds on links.

One such link, with toy primitives, has a set-up that always works. -/
def OnLinks : Prop := ∀ φ : Format L, ∃ (B ℓ a : ℕ) (F : Finset G.A) (c : G.Inp → ℝ),
  let κ : Code G := padded φ (fun _ _ _ => B) B (· ∈ F)
  a ≤ most ∧ (∀ b, κ.admits b → Quantum.Lazy.short ℓ (G.base b)) ∧
  (∀ S (𝒜 : Adversary G), (∀ v, (𝒜 v).Calls (!queries G ·) a ∧ (𝒜 v).Calls (strange κ) 0) → chance G (Misfit κ) S 𝒜 = 0) ∧
  (∀ᶠ S in big, 0 < c S) ∧
  (∀ (T : Type) [Fintype T] [Nonempty T], ∃ A : _ → Prog ((net κ).Real ℕ T) Real.Reply Forgery,
    (∀ v, Law.Calls asks' (A v) 0 ∧ Law.Calls moves' (A v) a ∧ Law.Calls opens (A v) a) ∧
    ∀ S, c S ≤ (world G last S).Pr ((real 0).run A ())) ∧
  (∀ (K T : Type) [Fintype T] [Nonempty T] [Fintype K] [Nonempty K] (Λ : Link (net κ) K ℕ T),
    (∀ i < n, ∀ j < n, ¬ G.cor i → ¬ G.cor j → Paired Λ i j) → ∃ A : Λ.Foe, Counted A 0 0 (2 * a) 0 a a ∧
      ∀ S (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1 → c S * works Λ ρ * ρ ^ (2 * a) ≤ Link.real (world G last S) 0 A) ∧
  ∀ (T : Type) [Fintype T] [Nonempty T], ∃ Λ : Link (net κ) (Fin 256) ℕ T, (∀ i < n, ∀ j < n, Paired Λ i j) ∧ works Λ 1 = 1
end Gyre.Async.Links.Witness
