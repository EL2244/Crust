import Sylvanite.Witness.TokDesk.Play
/-! Weakened clients. Each drops one rule of the machine or changes one behaviour; a name in front is the
function concerned. They are not translations. Both versions of the list exist from the start, so
attacks through the publication of a version have no machine here. -/
namespace Sylvanite.Tok.Desk.Weak
open Client

variable {B : Lib}
def noKey : Entry := ⟨0, [], 0, 0⟩
/-- A visit does `a` before it reads the wallet, at the position `keyGet`; `f` goes on from the result. -/
def before (a : Act) (f : Config B → Memory → Plan → Bytes → Next B ℕ Unit Purse) : Mach B where
  start c m op x o n := let y : Next B ℕ Unit Purse := Client.start c m op x o n
    match y.2.1 with | .takeRead p => (y.1, .keyGet p noKey [], a) | _ => y
  step c m x ev := match x, ev with
    | .keyGet p .., .bytes b => if p.op = 0 then f c m p b else Client.step c m x ev
    | _, _ => Client.step c m x ev
def looks (m : Memory) (p : Plan) : Next B ℕ Unit Purse := (m, .takeRead p, .readW)

/-- `start`: a challenge asks for the list (only the step is shown). -/
def fetching : Kind' := fun _ => before .list fun _ m p _ => looks m p
/-- `take_swap` to `need_key`: without a token, a challenge starts a request. -/
def demanding : Kind' := fun _ => { step := fun c m x ev => match x, Client.step c m x ev with
  | .takeRead p, (m', _, .fail .empty) => (m', .dueRead p, .read 0)
  | _, y => y }
/-- `live`, with keys from a stored record: a token is shown only under the stored key. -/
def keyGated : Kind' := fun B => let μ : Mach B := before (.read 1) fun _ m p b => looks { m with loaded := b } p
  { μ with step := fun c m x ev => match μ.step c m x ev with
    | (m', .takeSwap t, a) => if t.inp.keyId = B.sha m.loaded then (m', .takeSwap t, a) else stop m' .noKey
    | y => y }
/-- A failed session stops showing. -/
def countGated : Kind' := fun B => before (.read 3) fun _ m p b =>
  if recent ((B.readTimes b).getD []) p.now = [] then looks m p else stop m .budget
/-- The date of the first list is stored, and its parity decides later visits. One bit stands in for an
identifier. -/
def tagged : Kind' := fun B => let μ : Mach B := before (.read 6) fun _ m p b => if beVal b % 2 = 0 then looks m p else stop m .directory
  { μ with step := fun c m x ev => match x, ev, μ.step c m x ev with
    | .list .., .bytes b, (m', .dueSwap p, .swap _ old new) => (m', .keySeal p noKey old new, .swap 6 [] (b.take 8))
    | .keySeal p _ old new, _, _ => (m, .dueSwap p, .swap 0 old new)
    | _, _, y => y }
/-- `choose` without cells: a challenge opens a cell, which later requests name. -/
def opening : Kind' := fun _ => {
  start := fun c m op x o n => match (Client.start c m op x o n : Next _ ℕ Unit Purse) with
    | (m', _, .fail .challenge) => (m', .keyGet (plan c 0 0 n) noKey o, .read 6)
    | y => y
  step := fun c m x ev => match x, ev, Client.step c m x ev with
    | .keyGet p _ o, .bytes b, y => if p.op ≠ 0 then y else (m, .keySeal p noKey [] [], .swap 6 b (b ++ o))
    | .keySeal .., _, _ => stop m .challenge
    | .keyCheck p e _, .bytes b, _ => (m, .beginRead { p with url := p.url ++ b } e 1, .read 3)
    | _, _, (m', .beginRead p e 0, _) => (m', .keyCheck p e [], .read 6)
    | _, _, y => y }
/-- `start`: any number of tries in a visit. -/
def repeating : Kind' := fun _ => { start := fun c m => Client.start c { m with shown := false } }
/-- One record for all tokens. -/
def oneShelf : Kind' := fun _ => { home := fun _ => 0 }
/-- `live`: tokens serve until their key ends. -/
def keeping : Kind' := fun _ => { step := fun c m x ev => match x, ev with
  | .takeRead p, .wallet old (some w) => (w.held.find? (p.Fit ·)).elim (stop m .empty) fun t =>
      (m, .takeSwap t, .swapW old ⟨w.version + 1, w.held.erase t⟩)
  | _, _ => Client.step c m x ev }
/-- `add_read`: new tokens are shown at once. -/
def hasty : Kind' := fun B => { keeping B with home := fun _ => 0 }
/-- A refill asks only if the wallet runs low. -/
def thrifty : Kind' := fun _ => {
  home := fun _ => 0, barring := false
  start := fun c m op x o n => match (Client.start c m op x o n : Next _ ℕ Unit Purse) with
    | (m', .dueRead p, _) => (m', .takeRead p, .readW)
    | y => y
  step := fun c m x ev => match x, ev with
    | .takeRead p, .wallet _ (some w) => if p.op = 0 then Client.step c m x ev else
        if 2 ≤ w.held.countP (fun t => p.Fit t ∧ p.now < t.ends) then (m, .idle, .count 0) else (m, .dueRead p, .read 0)
    | _, _ => Client.step c m x ev }
/-- The key at the time of the request, not at the start of the period. -/
def punctual : Kind' := fun B => { step := fun c m x ev => match x, ev, Client.step c m x ev with
  | .list .., .bytes b, (m', .dueSwap p, a) =>
      (m', .dueSwap { p with key := (B.list b c.window p.now).toOption.bind (B.current · c.kind.value p.now) }, a)
  | _, _, y => y }
/-- A stored key stays in use. -/
def loyal : Kind' := fun _ => { step := fun c m x ev => match x, ev with
  | .keyRead p e, .bytes old => Client.step c m (.keyRead p (if num(digestBytes) ≤ old.length then { e with key := old } else e)) ev
  | _, _ => Client.step c m x ev }
/-- No deadline at all; the attack uses a refill that ends in the period of its tokens. -/
def timeless : Kind' := fun _ => { life := fun _ => 2 ^ 40 }
/-- Visits have no deadline. -/
def tardy : Kind' := fun _ => { life := fun op => if op = 1 then 3600 else 2 ^ 40 }
/-- `begin_swap`, without locks: refills overlap, and the swap of the count shows its history. -/
def unleased : Kind' := fun _ => { leased := false }
/-- After forgetting, a refill under way stores its tokens. -/
def unbarred : Kind' := fun _ => { barring := false }
/-- `due` of desk.rs: refills start at any time. -/
def eager : Kind' := fun _ => { due := fun _ => true }
/-- `list`: the date is tested against the clock only. -/
def clocked : Kind' := fun _ => { timely := fun _ _ => true }
/-- `list`: lists of any age serve. -/
def dateless : Kind' := fun _ => { timely := fun _ _ => true, step := fun c m x ev => match x, ev with
  | .list p .., .bytes b => Client.step c m x (.bytes (be 8 p.now ++ b.drop 8))
  | _, _ => Client.step c m x ev }
/-- `config_ok`: any limit on failures, so the room in the count shows. -/
def cramped : Kind' := fun _ => { roomy := false }
/-- A request that carries the record of failures. -/
def telling : Kind' := fun _ => { step := fun c m x ev => match x, ev with
  | .beginRead p e n, .bytes old => Client.step c m (.beginRead { p with url := p.url ++ old } e n) ev
  | _, _ => Client.step c m x ev }
/-- One lock for visits and refills. -/
def locked : Kind' := fun _ => { shared := true }
/-- The lease of a refill that froze does not lapse. So long a lease does not fit the field of `Mem`, which `look` shows as zero. -/
def sticky : Kind' := fun _ => { hold := 2 ^ 40, mask := fun m => { m with lease := 0 } }
/-- A token stays in the wallet when it is shown. -/
def twice : Kind' := fun _ => { step := fun c m x ev => match Client.step c m x ev with
  | (m', .takeSwap t, .swapW old new) => (m', .takeSwap t, .swapW old { old with version := new.version })
  | y => y }
/-- No blinding: the request shows a nonce. -/
def bare' : Kind' := fun _ => { clear := true }

/-- The client itself, with a part of its state hidden from the test of the exchange. -/
def masked (f : Mem → Mem) : Kind' := fun _ => { mask := f }

end Sylvanite.Tok.Desk.Weak
