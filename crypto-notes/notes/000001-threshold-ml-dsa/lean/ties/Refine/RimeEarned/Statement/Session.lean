import Refine.RimeEarned.Statement.Public
/-! # The process and the steps of a party (section 8) -/
noncomputable section
namespace Refine.RimeEarned
open Classical Finset Rust Fips204 RimeCapped
variable (φ : Fns)

/-! ## Keys and processes -/
/-- The rest X and the first part Z of the answering share. -/
structure Formed where (X Z : ℕ → ℤ)
/-- Party i with kappa_i, kappa_il by l, and what it forms for a signer set, if all tests pass. Sections 5 to 7 give these. -/
structure Signer where (g : Group) (i : ℕ) (own : Bytes) (pair : ℕ → Bytes) (form : (set : ℕ) → Option Formed)
/-- A key with the date at which it was taken up. -/
structure Held where (a : Signer) (date : ℕ)
/-- credit gives the credit under a gid and an account. The rests that a process keeps are those that form gives, so they do not
show here. -/
structure Process where (names : Bytes) (made : ℕ) (accounts : List Bytes) (keys : List Held) (credit : (gid account : Bytes) → ℕ)
section
def Process.new (machine process : Bytes) : Process := ⟨machine ++ process, 0, [], [], fun _ _ => 0⟩
variable (p : Process)
def Process.key (gid : Bytes) : Option Held := p.keys.find? (·.a.g.gid = gid)
def Process.«admit» (account : Bytes) : Process := if account ∈ p.accounts then p else { p with accounts := p.accounts ++ [account] }
def Process.takeUp (a : Signer) (date : ℕ) : Bool × Process :=
  if date = 0 ∨ (p.key a.g.gid).isSome then (false, p) else (true, { p with keys := p.keys ++ [⟨a, date⟩] })
def Process.seat (x : Held) : Bytes := p.names ++ le 8 x.date ++ le 2 x.a.i
def Process.set (gid account : Bytes) (cr : ℕ) : Process :=
  { p with credit := fun g c => if g = gid ∧ c = account then cr else p.credit g c }
/-- (E1). A key that the process does not hold has no price, and (C0) refuses its states. -/
def Process.Covers (gid account : Bytes) (n : ℕ) : Prop := ∀ x ∈ p.key gid, n * x.a.g.ρ.D ≤ p.credit gid account
end

/-! ## States -/
/-- What names a state, with the row under which it was made. -/
structure Name where (ρ : Row) (seat gid account cm : Bytes)
/-- After Commit. seeds is sd and then sd', and fine holds the pads p''. -/
structure Committed where (owner : Name) (cm' tk seeds : Bytes) (fine : List ℕ) (nonces : ℕ → Nonce)
structure Opened extends Committed where (set : ℕ) (formed : Formed) (fd list : Bytes) (S : List ℕ) (vw : Bytes)
/-- A kept attempt: the image of its offset, its places, the sum S' once it is live, and its nonce. -/
structure Kept where (o : ℕ → ℕ) (I S' : List ℕ) (y n : ℕ → ℤ)
/-- vw is the view that the last step left. -/
structure Refined where
  (owner : Name) (tk seeds : Bytes) (set : ℕ) (formed : Formed) (list : Bytes) (base : List ℕ) (kept : ℕ → Option Kept) (vw : Bytes)
structure Revealed extends Refined where (mu : Bytes)
/-- An attempt whose flag is set. -/
structure Ready where (y : ℕ → ℤ) (c : R) (ctilde : Bytes) deriving Inhabited
/-- given counts the responses that were paid, on a fixed set also those that did not fit and never left. -/
structure Flagged where (owner : Name) (set : ℕ) (Z : ℕ → ℤ) (vw : Bytes) (ready : ℕ → Option Ready) (given : ℕ)

/-! ## Tags and responses -/
def prime : ℕ := 2 ^ 20 - 3
namespace Signer
variable (a : Signer)
/-- The other signers. -/
def others (set : ℕ) : List ℕ := (a.g.ρ.members set).erase a.i
/-- Tag from i to l under their key. The purposes are TAGS = 17 and MASKS = 18. -/
def tag (key : Bytes) (i l : ℕ) (vw : Bytes) : Bytes := (φ.block key 17 0 (φ.H "tag" [vw, le 2 i, le 2 l])).take 32
/-- The tags that the party sends, and those that it expects (C9). A fixed set has none. -/
def tags (set : ℕ) (vw : Bytes) : Bytes := if a.g.ρ.kind = .fixed then [] else (a.others set).flatMap fun l => tag φ (a.pair l) a.i l vw
def expects (set : ℕ) (vw : Bytes) : Bytes := if a.g.ρ.kind = .fixed then [] else (a.others set).flatMap fun l => tag φ (a.pair l) l a.i vw
/-- Values(l, n). -/
def values (l n : ℕ) (lb : Bytes) : ℕ → ℤ := unpacked 20 ((List.range n).flatMap (φ.block (a.pair l) 18 · lb))
/-- Mask(l), unless it is short. -/
def mask (lb : Bytes) (l : ℕ) : Option (ℕ → ℤ) := let n := 256 * a.g.ρ.l
  if a.g.ρ.kind = .groups then
    let v := ((List.range 1849).map (a.values φ l 34 lb)).filter (· < (prime : ℤ)); if n ≤ v.length then some (v[·]!) else none
  else some (a.values φ l (640 * a.g.ρ.l ⌈/⌉ 136) lb)
/-- The masked response to attempt j, unless a mask is short. -/
def masked (set : ℕ) (vw : Bytes) (Z : ℕ → ℤ) (j : ℕ) (x : Ready) : Option Bytes := do
  let lb := φ.H "mask" [vw, le 2 j, x.ctilde, signs x.c]
  let m ← (a.others set).mapM fun l => (a.mask φ lb l).map fun v p => if a.i < l then v p else -v p
  pure (packed 20 a.g.ρ.l fun p => (x.y p + times x.c Z p + (m.map (· p)).sum) % (if a.g.ρ.kind = .groups then prime else 2 ^ 20))
/-- The response in the clear, if it fits. -/
def clear (Z : ℕ → ℤ) (x : Ready) : Option Bytes := let z (p : ℕ) := x.y p + times x.c Z p
  if ∀ p < 256 * a.g.ρ.l, -2 ^ 18 ≤ z p ∧ z p < 2 ^ 18 then some (packed 19 a.g.ρ.l fun p => z p + 2 ^ 18) else none
/-- The responses to a list of attempts, unless a mask is short. -/
def responses (set : ℕ) (vw : Bytes) (Z : ℕ → ℤ) (l : List (ℕ × Ready)) : Option Bytes :=
  if a.g.ρ.kind = .fixed then let z := l.map (a.clear Z ·.2); some (le 1 (bitsToInteger (z.map (·.isSome))) ++ z.flatMap (·.getD []))
  else (l.mapM fun x => a.masked φ set vw Z x.1 x.2).map List.flatten
end Signer
/-- A seed that fails its digest names the coordinator, which tests each seed before it relays it. -/
def Why.relayed : Why → Why | .party _ => .coordinator | w => w

/-! ## Steps -/
/-- What a step after Commit gives: the next state with its reply, nothing to a stranger (E0), the reply wait (E1), or the end of
the state. At the second and the third the state stays. -/
inductive Step (α : Type) | next (x : α) (reply : Bytes) | stranger | wait (reply : Bytes) | ended (w : Why)
/-- (E0), then the step, which leaves the process p as it was if it refuses. -/
def Name.runs {α : Type} (n : Name) (p : Process) (account : Bytes) (r : Except Why (α × Bytes × Process)) : Step α × Process :=
  if account ≠ n.account then (.stranger, p) else match r with | .ok (x, b, p') => (.next x b, p') | .error w => (.ended w, p)
/-- (C0) -/
def Name.fits (n : Name) (p : Process) (step : ℕ) (b : Bytes) : Except Why Signer := do
  let x ← must .refused (p.key n.gid); need (n.seat = p.seat x ∧ n.account ∈ p.accounts) .refused
  need (73 ≤ b.length) .malformed; need (b.take 65 = le 1 step ++ n.cm) .refused; pure x.a
variable (p : Process) (account : Bytes)

/-- The count made rises once the request has passed line 0. The purpose is TOKEN = 15. -/
def commit (fresh b : Bytes) : Except Why (Committed × Bytes) × Process :=
  match (do
    need (b.length = 73) .malformed; need (num b 0 1 = 1 ∧ fresh ≠ List.replicate 48 0) .refused
    let x ← must .refused (p.key (part b 1 64)); need (account ∈ p.accounts) .refused; pure x : Except Why Held) with
  | .error w => (.error w, p)
  | .ok x => (·, { p with made := (p.made + 1) % 2 ^ 64 }) do
    let a := x.a; let ρ := a.g.ρ; let st := le 8 p.made ++ le 8 x.date ++ p.names
    let tk := (φ.block a.own 15 0 (φ.H "token" [a.g.gid, le 2 a.i, fresh, st])).take 64
    let y ← must .nobody (every ρ.K (nonce φ ρ a.g.A tk)); let seeds := φ.H "seeds" [tk] 96
    let (cm, low) ← must .nobody (a.g.low φ a.i (seeds.take 48))
    let (cm', top, fine) ← must .nobody (a.g.high φ a.i (seeds.drop 48))
    pure (⟨⟨ρ, p.seat x, a.g.gid, account, cm⟩, cm', tk, seeds, fine, y⟩,
      echo φ b [] ++ cm ++ cm' ++ (List.range ρ.K).flatMap fun j => ρ.encA ((List.range ρ.nP).map fun p =>
        (((y j).k p + nth low (ρ.nP * j + p) + ρ.steps p * top (ρ.nP * j + p)) % (16 * ρ.steps p)).toNat))

/-- The application names the signer set (C1), and holds the file F (C1'). -/
def Committed.open (d : Committed) (F : File) (set : ℕ) (b : Bytes) : Step Opened × Process := d.owner.runs p account do
  let a ← d.owner.fits p 2 b
  let ρ := a.g.ρ; let listAt := 137 + ρ.setLen; let stop := listAt + 128 * ρ.T; let list := part b listAt (128 * ρ.T)
  need (b.length = stop + ρ.K * ρ.lenA) .malformed
  let S ← must .malformed (a.g.sums (b.drop stop))
  need (part b 137 ρ.setLen = (le 8 set).take ρ.setLen ∧ ρ.Quorum set ∧ a.i ∈ ρ.members set) .refused
  need (part list (128 * (ρ.members set).idxOf a.i) 128 = d.owner.cm ++ d.cm') .coordinator
  need (F.gid = d.owner.gid ∧ part b 73 64 = F.fd) .refused
  let formed ← must .fault (a.form set)
  pure (⟨d, set, formed, F.fd, list, S, a.g.view φ F.fd set list (b.drop stop)⟩, echo φ b [] ++ d.seeds.take 48,
    p.set d.owner.gid account (min ρ.C (p.credit d.owner.gid account + ρ.K)))

/-- The application holds the file F (C11). -/
def Opened.refine (o : Opened) (F : File) (b : Bytes) : Step Refined × Process := o.owner.runs p account do
  let a ← o.owner.fits p 3 b
  let ρ := a.g.ρ; let bitsAt := 73 + 48 * ρ.T; let stop := bitsAt + bitsLen ρ.K; let seeds := part b 73 (48 * ρ.T)
  need (F.gid = o.owner.gid ∧ F.fd = o.fd) .refused; need (stop ≤ b.length) .malformed
  let named ← must .malformed (takeBits ρ.K (part b bitsAt (bitsLen ρ.K)))
  need (b.length = stop + 2 * named.count true) .malformed
  let base ← (a.g.unpadded φ (ρ.members o.set) o.list seeds o.S).mapError Why.relayed
  let kept (j : ℕ) : Option (Kept × Bytes) := if ¬ named[j]! then none else do
    let mine := part base (ρ.nP * j) ρ.nP; let img := (F.off a.g (num b (stop + 2 * (named.take j).count true) 2) mine).2
    let I ← a.g.places φ o.vw seeds j mine img
    let (r, n) ← finer φ ρ o.tk j (o.nonces j) I
    pure (⟨img, I, [], (o.nonces j).y, n⟩,
      ρ.encB ((List.range ρ.nR).map fun i => ((r i + nth o.fine (ρ.nR * j + i)) % ρ.L'').toNat))
  pure (⟨o.owner, o.tk, o.seeds, o.set, o.formed, o.list, base, fun j => (kept j).map (·.1),
      a.g.view₂ φ o.vw seeds (part b bitsAt (bitsLen ρ.K)) (b.drop stop)⟩,
    echo φ b [] ++ bitsToBytes ((List.range ρ.K).map (kept · |>.isSome)) ++ ((List.range ρ.K).flatMap fun j => (kept j).elim [] (·.2)), p)

/-- The application approves gid, ctx and msg (C6). Of several live attempts that fail, the last one gives the reason. -/
def Refined.reveal (r : Refined) (gid ctx msg b : Bytes) : Step Revealed × Process := r.owner.runs p account do
  let a ← r.owner.fits p 4 b
  let ρ := a.g.ρ; let sumsAt := 73 + bitsLen ρ.K
  need (sumsAt ≤ b.length) .malformed
  let live ← must .malformed (takeBits ρ.K (part b 73 (bitsLen ρ.K)))
  let stop := sumsAt + ρ.lenB * live.count true; let len := num b stop 1
  need (stop + 1 + len ≤ b.length) .malformed
  let kept (j : ℕ) : Except Why Kept := do
    let S' ← must .malformed (ρ.decB (part b (sumsAt + ρ.lenB * (live.take j).count true) ρ.lenB))
    let x ← must .refused (r.kept j); pure { x with S' := S' }
  let _ ← ((List.range ρ.K).filter (live[·]!)).reverse.mapM kept
  need (gid = r.owner.gid ∧ part b (stop + 1) len = ctx ∧ b.drop (stop + 1 + len) = msg) .refused
  let mu := a.g.mu φ ctx msg; let vw := a.g.view₃ φ r.vw mu (part b 73 (bitsLen ρ.K)) (part b sumsAt (ρ.lenB * live.count true))
  pure (⟨{ r with kept := fun j => if live[j]! then (kept j).toOption else none, vw := vw }, mu⟩,
    echo φ b [] ++ r.seeds.drop 48 ++ a.tags φ r.set vw, p)

def Revealed.sign (v : Revealed) (b : Bytes) : Step Flagged × Process := v.owner.runs p account do
  let a ← v.owner.fits p 5 b
  let ρ := a.g.ρ; let tagsAt := 73 + 48 * ρ.T; let seeds := part b 73 (48 * ρ.T)
  need (b.length = tagsAt + ρ.tagLen * (ρ.T - 1)) .malformed
  let pads ← (a.g.highs φ (ρ.members v.set) v.list seeds).mapError Why.relayed
  need (b.drop tagsAt = a.expects φ v.set v.vw) .nobody
  let ready (j : ℕ) : Option Ready := do
    let x ← v.kept j; let y ← a.g.picks φ v.mu v.vw seeds v.base pads j x.o x.I x.S'
    if Admits ρ x.I y.c ∧ Accepts (ρ.exponent v.formed.X y.c x.y x.n x.I) (number (φ.stream v.tk 4 j 0 0 12))
    then some ⟨x.y, y.c, y.ctilde⟩ else none
  pure (⟨v.owner, v.set, v.formed.Z, v.vw, ready, 0⟩, echo φ b [] ++ bitsToBytes ((List.range ρ.K).map (ready · |>.isSome)), p)

/-- (E0), (E1), and then (C0), (C8'), the responses and the charge. -/
def Flagged.respond (f : Flagged) (b : Bytes) : Step Flagged × Process :=
  if account = f.owner.account ∧ ¬ p.Covers f.owner.gid account ((b.length - 73) / 2) then (.wait (wait φ b), p) else
  f.owner.runs p account do
    let a ← f.owner.fits p 6 b
    let ρ := a.g.ρ; let ready (j : ℕ) := (f.ready j).getD default
    let l ← must .malformed (decode (fun l => l ≠ [] ∧ l.Pairwise (· < ·) ∧ ∀ j ∈ l, j < ρ.K) (·.flatMap (le 2)) (b.drop 73))
    need ((∀ j ∈ l, (f.ready j).isSome) ∧ f.given + l.length ≤ 4) .refused
    let z ← must .nobody (a.responses φ f.set f.vw f.Z (l.map fun j => (j, ready j)))
    pure ({ f with ready := fun j => if j ∈ l then none else f.ready j, given := f.given + l.length },
      echo φ b (l.flatMap fun j => picked (ready j).ctilde (ready j).c) ++ z,
      p.set f.owner.gid account (p.credit f.owner.gid account - l.length * ρ.D))
end Refine.RimeEarned
