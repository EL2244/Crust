import RimeCapped.Levers.Proof.Any.Rejection.State
/-! # Two hosts over the common state

In the first host an *engine* gives the laws of the draws of one attempt, with a hidden value for each attempt. In the second host indices and refinements are
ideal, and a *toss* gives the laws of the draws of one team, with a hidden value for each team. -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open RimeCapped.Reject (chal)
open Reject (Deal withRank planted)
open scoped ENNReal
variable {ρ : Row} {G : Sharing}

/-- draw gives the indices modulo the cells, refine the keep bit, shown the index of an attempt that was not kept, reveal the index and the refinement, flag a value
if the flag is set, and release the refined nonce. nil is the value of an attempt that is not read again. -/
structure Engine (ρ : Row) where
  H : Type
  nil : H
  draw : PMF (ρ.Low × H)
  refine : ρ.Low → ρ.Places → H → PMF (Bool × H)
  shown : ρ.Low → Option (ρ.Places) → H → PMF ρ.Index
  reveal : ρ.Low → ρ.Places → H → PMF (ρ.Index × Vec 6 ℤ × H)
  flag : ρ.Places → Vec 6 Fq → Challenge → Centre → H → PMF (Option H)
  release : ρ.Places → Vec 6 Fq → Challenge → Centre → H → PMF Pair
/-- What the law of a hidden value may read of the public record. -/
inductive View (ρ : Row)
  | gone | fresh (l : ρ.Low) | refined (l : ρ.Low) (I : ρ.Places) (keep : Bool) | aimed (I : ρ.Places) (w : Vec 6 Fq)
  | flagged (I : ρ.Places) (w : Vec 6 Fq) (c : Challenge) (x : Centre)
def Try.view (u : Try G) : View G.ρ := match u.stage, u.kept with
  | .done, _ => .gone
  | _, none => u.val.tried.elim (.fresh u.val.low) (.refined u.val.low · false)
  | .shown, some v => .aimed v.I u.val.w
  | .flagged, some v | .answered, some v => .flagged v.I u.val.w u.val.c u.val.x
  | _, some v => .refined u.val.low v.I true
def Shared.view (t : Shared G) (n : Name G) : View G.ρ := if n ∈ t.taken then .gone else (t.log.attempts n).elim .gone Try.view
def Engine.take (E : Engine ρ) : View ρ → E.H → PMF Pair
  | .flagged I w c x, h => E.release I w c x h
  | _, _ => .pure 0
/-- The sum of the nonces of a list of attempts with the views V. Each is read once. -/
def Engine.takeAll (E : Engine G.ρ) : List (Name G) → (Name G → View G.ρ) → (Name G → E.H) → PMF (Pair × (Name G → E.H))
  | [], _, a => .pure (0, a)
  | n :: l, V, a => (E.take (V n) (a n)).bind fun y => (takeAll E l (update V n .gone) (update a n E.nil)).map fun r => (y + r.1, r.2)
variable (κ : Choice) (A : Mat) (g : Seed → Out) (key : Key G)
/-- The last response, from the sum y of the nonces. -/
def response (T : Crew G) (y : Pair) : Vec 5 ℤ := y.1 + ∑ l ∈ T.S.honest, scale T.val (key.answering l T.S)
def Engine.act (E : Engine G.ρ) (t : Shared G) (a : Name G → E.H) : {c : Core.Call G} → Plan G c → PMF (c.Reply × Shared G × (Name G → E.H))
  | _, .calm r k b => .pure (r, { t with key := k, books := b }, a)
  | _, .hash y => (ro (fun _ => unif Out) y t.table).map fun r => (r.1, t.hashed y r.2, a)
  | _, .draw i ℓ join => E.draw.bind fun r => (unif G.ρ.Keys).map fun keys =>
      (some (r.1, keys), t.drawn κ i ℓ join r.1 keys, update a (t.next i) r.2)
  | _, .drop n _ u => .pure (false, t.dropped n u, a)
  | _, .refine n _ u e I => (E.refine u.val.low I (a n)).map fun r => (r.1, t.refined κ n u e I r.1, update a n r.2)
  | _, .unkept n _ u => (withRank (E.shown u.val.low u.val.tried (a n))).map fun k => (some (k.1, none, k.2), t.ended n u, update a n E.nil)
  | _, .reveal n aim u v => (E.reveal u.val.low v.I (a n)).bind fun r => (unif (Deal G.ρ)).map fun o =>
      (some (r.1, some (steps v.I r.2.1), o.2), t.revealed g n u aim v.I r.1 r.2.1 o, update a n r.2.2)
  | _, .refuse n u far => .pure (false, t.refused n u far, update a n E.nil)
  | _, .flag n u T I y v => (E.flag v.I u.val.w T.val (key.rest n.1 T.S) (a n)).map fun r =>
      (r.isSome, t.flagged κ key n u T I y r.isSome, update a n (r.getD E.nil))
  | _, .answer n u T I => .pure (some none, t.answered n u T I, a)
  | _, .release n u T I => (E.takeAll (members T) t.view a).map fun r => (some (some (response key T r.1)), t.released κ key n u T I, r.2)
def Engine.host (E : Engine G.ρ) (c : Core.Call G) (s : Shared G × (Name G → E.H)) : PMF (c.Reply × Shared G × (Name G → E.H)) :=
  E.act κ g key s.1 s.2 (plan A key c s.1)
/-- The mean of φ over the caller's result and the last common state. -/
def Engine.value (E : Engine G.ρ) (φ : Forgery → Shared G → ℝ≥0∞) (B : Core.Player G) : ℝ≥0∞ :=
  mean (lawWith (E.host κ A g key) B (.start g, fun _ => E.nil)) fun r => φ r.1 r.2.1

/-! ## The engines -/
/-- The signer, whose hidden value is the nonce with its refinement, and from Reveal on the refined nonce. -/
def signer (Λ : Laws ρ) : Engine ρ where
  H := Pair × Vec 6 ℤ
  nil := 0
  draw := (Λ.nonce A).map fun y => (low (index (image A y)), y, 0)
  refine _ I h := (Λ.finer A h.1 I).map fun r => (r.isSome, h.1, r.getD 0)
  shown _ _ h := .pure (index (image A h.1))
  reveal _ _ h := .pure (index (image A h.1), h.2, (h.1.1, h.1.2 + h.2), 0)
  flag I _ c x h := (Λ.accept (theta I c x h.1)).map fun b => if b then some h else none
  release _ _ _ _ h := .pure h.1
/-- The laws of an index, of a refinement given the index, and of a flag and a released nonce given the refined point. -/
structure Reads (ρ : Row) where
  index : PMF ρ.Index
  finer : ρ.Index → ρ.Places → PMF (Option (Vec 6 ℤ))
  flag : ρ.Places → Vec 6 Fq → Challenge → Centre → PMF Bool
  release : ρ.Places → Vec 6 Fq → Challenge → Centre → PMF Pair
abbrev Held (ρ : Row) := ρ.Index × Vec 6 ℤ
/-- The engine that holds the index and the refinement up to Reveal, and no nonce. -/
def Reads.engine (L : Reads ρ) : Engine ρ where
  H := Held ρ
  nil := 0
  draw := L.index.map fun k => (low k, k, 0)
  refine _ I h := (L.finer h.1 I).map fun r => (r.isSome, h.1, r.getD 0)
  shown _ _ h := .pure h.1
  reveal _ _ h := .pure (h.1, h.2, 0)
  flag I w c x h := (L.flag I w c x).map fun b => if b then some h else none
  release I w c x _ := L.release I w c x
/-- A refined nonce on the coset of w, with its flag. -/
def tested (accept : ℝ → PMF Bool) (I : ρ.Places) (w : Vec 6 Fq) (c : Challenge) (x : Centre) : PMF (Pair × Bool) :=
  (onCoset 0 A 0 I w).bind fun y => (y, ·) <$> accept (theta I c x y)
/-- The readings of an exact nonce, and the ideal ones. -/
def exactReads (accept : ℝ → PMF Bool) : Reads ρ where
  index := (Reject.exactReads A 0 accept).index
  finer := (Reject.exactReads A 0 accept).finer
  flag I w c x := Prod.snd <$> tested A accept I w c x
  release I w c x := Prod.fst <$> given (tested A accept I w c x) (·.2)
def idealReads : Reads ρ where
  index := unif _
  finer := idealFiner
  flag _ _ _ _ := coin (1 / ρ.M)
  release I w c x := onCoset 0 A (-ρ.shift c x) I w

/-! ## The host with a hidden value for each team -/
/-- join gives the first value, aim the values of H at the candidates with the rank, for a score, and flag the coin of a member. lead runs when the attempt that joined responds and
is not the last, and last gives the sum of the nonces. Both get the law of this sum. -/
structure Toss (G : Sharing) where
  H : Type
  nil : H
  join : Signers G → PMF H
  aim : Signers G → ((Fin G.ρ.G → Challenge) → Fin G.ρ.G → ℕ) → H → PMF (Deal G.ρ × H)
  flag : Party G → H → PMF (Bool × H)
  lead : PMF Pair → H → PMF H
  last : PMF Pair → H → PMF (Pair × H)
/-- One Gaussian for the sum of the nonces of a team. -/
def summedLaw (t : Shared G) (T : Crew G) (I : G.ρ.Places) : PMF Pair :=
  onCoset (ρ := G.ρ.summed #T.S.honest) 0 A (-G.ρ.shift T.val (∑ l ∈ T.S.honest, key.rest l T.S)) I
    (∑ l ∈ T.S.honest, ((t.log.attempts (l, T.num l)).map (·.val.w)).getD 0)
abbrev Known (G : Sharing) := Shared G × (Name G → Held G.ρ)
def Toss.act (E : Toss G) (t : Shared G) (a : Name G → Held G.ρ) (b : Name G → E.H) :
    {c : Core.Call G} → Plan G c → PMF (c.Reply × Known G × (Name G → E.H))
  | _, .calm r k books => .pure (r, ({ t with key := k, books := books }, a), b)
  | _, .hash y => (ro (fun _ => unif Out) y t.table).map fun r => (r.1, (t.hashed y r.2, a), b)
  | _, .draw i ℓ join => (unif G.ρ.Index).bind fun k => (unif G.ρ.Keys).bind fun keys => (join.elim (.pure E.nil) (E.join ·.S)).map fun h =>
      (some (low k, keys), (t.drawn κ i ℓ join (low k) keys, update a (t.next i) (k, 0)), update b (t.next i) h)
  | _, .drop n _ u => .pure (false, (t.dropped n u, a), b)
  | _, .refine n _ u e I => (idealFiner (a n).1 I).map fun r =>
      (r.isSome, (t.refined κ n u e I r.isSome, update a n ((a n).1, r.getD 0)), b)
  | _, .unkept n _ u => (unif (Fin G.ρ.k)).map fun ν => (some ((a n).1, none, ν), (t.ended n u, a), b)
  | _, .reveal n aim u v => let k := (a n).1; let r := (a n).2
    ((t.log.aims n u aim).filter fun z => ¬ ∃ j, asked z v.I k r j ∈ t.met).elim
      ((unif (Deal G.ρ)).map fun d => (some (k, some (steps v.I r), d.2), (t.revealed g n u aim v.I k r d, a), b)) fun z =>
      (E.aim z.2.1.S (z.2.2.1.rate v.I (spot z v.I k r)) (b z.1)).map fun o =>
        (some (k, some (steps v.I r), o.1.2), (t.revealed g n u aim v.I k r o.1, a), update b z.1 o.2)
  | _, .refuse n u far => .pure (false, (t.refused n u far, a), b)
  | _, .flag n u T I y _ => let m := u.team.getD n
    (E.flag n.1 (b m)).map fun r => (r.1, (t.flagged κ key n u T I y r.1, a), update b m r.2)
  | _, .answer n u T I => if u.team = some n then
      (E.lead (summedLaw A key t T I) (b n)).map fun h => (some none, (t.answered n u T I, a), update b n h)
    else .pure (some none, (t.answered n u T I, a), b)
  | _, .release n u T I => let m := u.team.getD n
    (E.last (summedLaw A key t T I) (b m)).map fun r => (some (some (response key T r.1)), (t.released κ key n u T I, a), update b m r.2)
def Toss.host (E : Toss G) (c : Core.Call G) (s : Known G × (Name G → E.H)) : PMF (c.Reply × Known G × (Name G → E.H)) :=
  E.act κ A g key s.1.1 s.1.2 s.2 (plan A key c s.1.1)
def Toss.value (E : Toss G) (φ : Forgery → Shared G → ℝ≥0∞) (B : Core.Player G) : ℝ≥0∞ :=
  mean (lawWith (E.host κ A g key) B ((.start g, 0), fun _ => E.nil)) fun r => φ r.1 r.2.1.1
/-- Each value is drawn when it shows. The hidden value is the law of the sum. -/
def late (G : Sharing) : Toss G where
  H := Option (PMF Pair)
  nil := none
  join _ := .pure none
  aim _ _ h := (unif (Deal G.ρ)).map (·, h)
  flag _ h := (coin (1 / G.ρ.M)).map (·, h)
  lead p _ := .pure (some p)
  last p h := (h.getD p).map (·, none)
/-- The coins of all parties. -/
def coins (G : Sharing) : PMF (Party G → Bool) := each _ fun _ => coin (1 / G.ρ.M)
/-- The coins, given that all honest signers have a 1, or given that they do not. -/
def coinsIf (S : Signers G) (all : Bool) : PMF (Party G → Bool) := if all then given (coins G) fun b => ∀ l ∈ S.honest, b l else Sim.short S
/-- A team of h holders is armed with chance (g/k)/M^h, by the law p. -/
def arming (S : Signers G) (p : PMF (Option Out)) : PMF (Option Out) := (coin (G.ρ.g / G.ρ.k / G.ρ.M ^ #S.honest)).bind fun b => if b then p else .pure none
/-- The values and the rank after planting, and whether the planted value is the pick. -/
def planting (s : (Fin G.ρ.G → Challenge) → Fin G.ρ.G → ℕ) (arm : Option Out) : PMF (Deal G.ρ × Bool) :=
  (unif (Deal G.ρ)).bind fun d => (unif (Fin G.ρ.g)).map fun i : Fin G.ρ.g => planted g s arm d i.val false
abbrev Cell (G : Sharing) := (Party G → Bool) × Option Out × Option Pair
/-- If g values are fit, the coins follow the plant and the arm is used up. Else nothing is read. -/
def spend (S : Signers G) (h : Cell G) (z : Deal G.ρ × Bool) : PMF (Deal G.ρ × Cell G) :=
  if #(firsts (chal g ∘ z.1.1)) = G.ρ.g then (coinsIf S z.2).map fun b => (z.1, b, none, h.2.2) else .pure (z.1, h)
/-- The team is armed at the join by the law p, the coins are tossed at the aim, and the sum is drawn when the attempt that joined responds. A coin that
was read is tossed again. -/
def early (G : Sharing) (g : Seed → Out) (p : PMF (Option Out)) : Toss G where
  H := Cell G
  nil := (fun _ => false, none, none)
  join S := (arming S p).map fun o => (fun _ => false, o, none)
  aim S s h := (planting g s h.2.1).bind (spend g S h)
  flag l h := (coin (1 / G.ρ.M)).map fun b => (h.1 l, update h.1 l b, h.2)
  lead p h := p.map fun z => (h.1, h.2.1, some z)
  last p h := (h.2.2.elim p .pure).map fun z => (z, h.1, h.2.1, none)
end RimeCapped.Levers.Any.Teams
