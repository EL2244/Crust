import MoulinHelped.Adaptive.OnBytes.Proof.SharpPlan
/-! # The step for ML-KEM in parts -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Rg
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
variable {G : Setup} (k : Kit G)

/-- The point that a call reads, with tables if ideal is set. -/
def pointOf (ideal : Bool) (s : Ring G) : RingCall G → Option PairPoint
  | .ask key y => some (s.point ideal key y)
  | .mine n y => some (s.under ideal n y)
  | .theirs h ct y => some (match s.made.findIdx? fun c => ideal ∧ c.host = h ∧ c.ct = ct with
    | some n => s.under ideal n y | none => s.point ideal (s.decaps k h ct) y)
  | _ => none
/-- The ring, the reads so far (each with its point in the tables and its point in the protocol, newest first), and for each pair of hosts the ring and
the points in the tables just before the first fall of one of the two, or now. -/
structure Seen (G : Setup) where (s : Ring G) (l : List (PairPoint × PairPoint)) (snap : Party G × Party G → Ring G × List PairPoint)
def Seen.after (σ : Seen G) (x : RingCall G) (s : Ring G) : Seen G :=
  let l := ((pointOf k true σ.s x).bind fun a => (pointOf k false σ.s x).map (a, ·)).toList ++ σ.l
  ⟨s, l, fun p => if p.1 ∈ s.down ∨ p.2 ∈ s.down then σ.snap p else (s, l.map (·.1))⟩
/-- The ring with tables, watched. -/
def watch (fin : Bool → Seen G → Prop) : Game (Party G → Bytes) (RingCall.Reply (G := G)) Bool :=
  .on (V := fun _ : PairPoint => Stream) (fun _ => unif _) ((fun r => (r.1, ⟨r.2, [], fun _ => (r.2, [])⟩)) <$> Ring.first k)
    (fun x σ => (fun r => (r.1, σ.after k x r.2)) <$> Ring.answer k true x σ.s) fun b σ => pure (decide (fin b σ))
def Matched (l : List (PairPoint × PairPoint)) : Prop := ∀ a ∈ l, ∀ b ∈ l, (a.1 = b.1 ↔ a.2 = b.2)
def Failed (s : Ring G) : Prop := ∃ c ∈ s.made, s.decaps k c.host c.ct ≠ c.key
def Spread (s : Ring G) : Prop := (s.made.map (·.ct)).Nodup
/-- Decaps ran on a ciphertext before Encaps gave it. -/
def Tried (s : Ring G) : Prop := ∃ c ∈ s.made, (c.host, c.ct) ∈ s.tried
def Sound (s : Ring G) : Prop := Spread s ∧ ¬ Tried s
def Found (p : Party G × Party G) (z : Ring G × List PairPoint) : Prop :=
  Spread z.1 ∧ ∃ n, (∃ c ∈ z.1.made[n]?, (c.sender, c.host) = p) ∧ z.1.Met z.2 n
/-- A claim on fair callers. -/
def OnFair (claim : (G : Setup) → Kit G → RingCaller G → Prop) : Prop := ∀ (G : Setup) (k : Kit G) (B : RingCaller G),
  (∀ y m, (k.K.enc y m).1.length = 1568) → (∀ pk, RingFair [] (B pk)) → claim G k B

def Coupled : Prop := ∀ (G : Setup) (k : Kit G) (B : RingCaller G), (ring k false).chance B ≤ (watch k fun b σ => b ∨ ¬ Matched σ.l).chance B
def Unmatched : Prop := OnFair fun _ k B =>
  (watch k fun _ σ => (¬ Matched σ.l ∨ Tried σ.s) ∧ ¬ Failed k σ.s ∧ Spread σ.s ∧ ∀ p ∈ k.pairs, ¬ Found p (σ.snap p)).chance B = 0
def Fails : Prop := OnFair fun _ k B => (watch k fun _ σ => Failed k σ.s).chance B ≤ (#k.pairs * k.r : ℝ) * k.K.fail
def Clashes : Prop := OnFair fun _ k B => (watch k fun _ σ => ¬ Spread σ.s).chance B ≤ (#k.pairs * k.r : ℝ) ^ 2 * k.K.clash
def Planted : Prop := OnFair fun _ k B => ∀ p,
  (watch k fun _ σ => Found p (σ.snap p)).chance B ≤ (ManyKeys.game k.K Unit k.r true).chance ((toKem k p).run B)
def Guessing : Prop := OnFair fun _ k B => ∀ p (c : ℕ), (∀ pk, Law.Calls Rg.reads (B pk) c) →
  (ManyKeys.game k.K Unit k.r false).chance ((toKem k p).run B) ≤ 4 * c / 2 ^ 256
end MoulinHelped.Adaptive.OnBytes.Linking.Rg
