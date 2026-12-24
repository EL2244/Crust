import Std.Data.HashSet
/-! Relay, pool and template policy (not consensus). One pool type, used twice: payments (shielded and lane) and stamps on pooled payments. -/
namespace LedgerRules.Relay
def up (a b : Nat) : Nat := (a + b - 1) / b
/-- logical size: the largest share of a block that a payment takes, in 1/500 -/
def units (cells body sec outs : Nat) : Nat := max (max 1 cells) (max (up body 3800) (max (up sec 3900) outs))
/-- class c ≥ 1: the fee is at least 2^(c-1) times the conventional fee m u; 0: unpaid -/
def payCls (m top fee u : Nat) : Nat := if fee < m * u then 0 else min top ((fee / (m * u)).log2 + 1)
/-- a stamp on s payments has size s and, for a fee, the score 2s - 1, less 1 if its anchor is below the closers' -/
def score (s : Nat) (low : Bool) : Nat := 2 * s - 1 - low.toNat
def topCls (fee s : Nat) : Nat := if s < 2 ∨ fee + 2 < 2 * s then 0 else s.log2 + 1
structure Par where
  m : Nat            -- fee a unit
  cls : Nat → Nat → Nat
  (U β cap blk : Nat)      -- most pool room of an item; bytes a unit; pool and block, in units
  (W k : Nat)              -- largest logical size; least step of a replacement
structure Item (α : Type) where
  val : α
  keys : List Nat                 -- pool words and lane ids (for a stamp: its payments)
  (fee u bytes last w : Nat)      -- u: room in the pool, min w U; last height at which it can be mined; w: logical size
  aged : Bool := false            -- a stamp held since an earlier tip
  t : Nat := w                    -- size in a block: w before padding
structure Pool (α : Type) where
  l : List (Item α) := []      -- class falling, then oldest first
  floor : Nat := 1             -- above every class evicted since the tip
variable {α σ : Type} (P : Par)
def Item.c (x : Item α) : Nat := if x.aged then 1 else P.cls x.fee x.w
def clash (x y : Item α) : Bool := y.keys.any x.keys.contains
def size (l : List (Item α)) : Nat := (l.map (·.u)).sum
def wt (l : List (Item α)) : Nat := (l.map (·.w)).sum
def tw (l : List (Item α)) : Nat := (l.map (·.t)).sum
def fees (l : List (Item α)) : Nat := (l.map (·.fee)).sum
/-- the longest prefix within r units -/
def fit : Nat → List (Item α) → List (Item α) × List (Item α)
  | _, [] => ([], [])
  | r, y :: t => if y.u ≤ r then let z := fit (r - y.u) t; (y :: z.1, z.2) else ([], y :: t)
inductive No | form | unpaid | lapsing | rival | full deriving DecidableEq, Repr
/-- a replacement takes the room of what it replaces -/
def pad (p : Pool α) (x : Item α) : Item α := { x with u := max x.u (size (p.l.filter (clash x))), w := max x.w (wt (p.l.filter (clash x))) }
/-- Admission for the block of height h. Runs before any proof or signature is checked, and again after. Gives the pool and what left it. -/
def offerW (cl : Item α → Bool) (h : Nat) (p : Pool α) (x0 : Item α) : Except No (Pool α × List (Item α)) :=
  if x0.u = 0 ∨ P.U < x0.u ∨ P.β * x0.u < x0.bytes ∨ x0.keys = [] ∨ x0.w < x0.u ∨ P.W < x0.w then .error .form
  else if x0.c P = 0 ∨ x0.fee < P.m * x0.w then .error .unpaid
  else if x0.last < h + 3 then .error .lapsing else
  let riv := p.l.filter cl; let x := { x0 with u := max x0.u (size riv), w := max x0.w (wt riv) }
  if P.U < x.u ∨ x.fee < fees riv + P.m * x.w + P.k ∨ riv.any (x.c P ≤ ·.c P) ∨ P.W < x.w then .error .rival else
  let rest := p.l.filter (!cl ·); let a := rest.filter (x.c P ≤ ·.c P); let b := rest.filter (·.c P < x.c P)
  if x.c P < p.floor ∨ P.cap < size a + x.u ∨ P.blk * (x.last - h - 2) < size a + x.u ∨ P.U < x.w ∧ 2 ≤ a.countP (P.U < ·.w) then .error .full
  else let z := fit (P.cap - size a - x.u) b
    .ok (⟨a ++ x :: z.1, max p.floor ((z.2.head?.map (·.c P + 1)).getD 0)⟩, riv ++ z.2)
def offer (h : Nat) (p : Pool α) (x : Item α) := offerW P (clash x) h p x
/-- compiled form: one pass over the pool's keys -/
def offerF (h : Nat) (p : Pool α) (x : Item α) := let s := Std.HashSet.ofList x.keys; offerW P (·.keys.any s.contains) h p x
@[csimp] theorem offer_eq : @offer = @offerF := by
  funext α P h p x; unfold offer offerF clash; congr; funext y; congr; funext k; simp
/-- a new tip: what is no longer valid leaves; the floor falls -/
def tip (p : Pool α) (ok : Item α → Bool) : Pool α := ⟨p.l.filter ok, 1⟩
/-- the evicted e go before the shelf s (the newest leave first): a block's worth of each class -/
def shelve (s e : List (Item α)) : List (Item α) := [7, 6, 5, 4, 3, 2, 1].flatMap fun d => (fit P.blk ((e ++ s).filter (·.c P == d))).1
/-- at a tip, shelf and what a reorg gives back are offered again; what a full pool refuses or evicts is set aside -/
def again (h : Nat) (z : Pool α × List (Item α)) (x : Item α) : Pool α × List (Item α) := match offer P h z.1 x with
  | .ok r => (r.1, (r.2 ++ z.2).filter (!clash x ·)) | .error y => if y = .full ∧ P.cap < size z.1.l + P.U then (z.1, z.2 ++ [x]) else z
/-- stamps at a new tip: scored again, and open to one better stamp of any class -/
def age (p : Pool α) (ok : Item α → Bool) (f : Item α → Nat) : Pool α := ⟨(p.l.filter ok).map fun x => { x with aged := true, fee := f x }, 1⟩
/-- Template: in pool order, whatever fits the room r and passes the native rules on the state so far. -/
def tmpl (step : σ → Item α → Option σ) : Nat → σ → List (Item α) → List (Item α)
  | _, _, [] => []
  | r, s, x :: t => match (if x.t ≤ r then step s x else none) with
    | some s' => x :: tmpl step (r - x.t) s' t | none => tmpl step r s t
def plain (l : List (Item α)) := tmpl (fun _ _ => some ()) P.blk () l
/-- at every fourth height a wide item leads, if the block then pays most -/
def lead (h : Nat) (l : List (Item α)) : List (Item α) := if h % 4 = 0 then
  (l.filter (P.U < ·.t)).foldl (fun b x => let c := x :: l.filter (·.keys.head? != x.keys.head?); if fees (plain P b) < fees (plain P c) then c else b) l else l
/-- Self-test. a passes, a ++ l fails: a longer prefix that passes, and the piece that spoils it. -/
def bis {m} [Monad m] (ok : List α → m Bool) : Nat → List α → List α → m (List α × Option α)
  | k + 1, a, x :: y :: t => do
    let l := x :: y :: t; let h := l.length / 2
    if ← ok (a ++ l.take h) then bis ok k (a ++ l.take h) (l.drop h) else bis ok k a (l.take h)
  | _, a, l => pure (a, l.head?)
def tested {m} [Monad m] (ok : List α → m Bool) (a l : List α) : m (List α × Option α) := do
  if ← ok (a ++ l) then pure (a ++ l, none) else bis ok l.length a l
/-- After a failed stamp: k tests on halves; gives what passed in some group and what failed alone. -/
def sift {m} [Monad m] (ok : List α → m Bool) : Nat → List (List α) → List α × List α → m (List α × List α)
  | k + 1, l :: r, z => do
    if ← ok l then sift ok k r (z.1 ++ l, z.2) else match l with
      | [x] => sift ok k r (z.1, x :: z.2) | _ => sift ok k (l.take (l.length / 2) :: l.drop (l.length / 2) :: r) z
  | _, _, z => pure z
/-- leaf: bytes of a cell's wallet proofs -/
def pay (m : Nat) (leaf := 162300) : Par := ⟨m, payCls m 8, 64, leaf + 7700, 2000, 500, 500, 0⟩
def top : Par := ⟨0, topCls, 500, 64000, 1000, 1000, 500, 1⟩
/-- hosts: the fee of class c; the bump is in RelayHost.lean -/
def feeAt (m u c : Nat) : Nat := m * u * 2 ^ (c - 1)
end LedgerRules.Relay
