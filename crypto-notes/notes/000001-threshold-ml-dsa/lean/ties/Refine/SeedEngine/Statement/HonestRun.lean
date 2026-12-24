import Refine.SeedEngine.Statement.HonestCheck
import Refine.SeedEngine.Statement.LinkJoined
import Refine.SeedEngine.Statement.Safe
/-! # Targets keep to one table of points and values

These claims read no code, and they cover the plans on fields (OnFields). A table lists the points of all holders, the values of all wires and all public vectors of a batch. A target
holds a part of it at each time. The claims say that replies show the values of the table, and that draws, sums of bits and the messages and replies of rounds
keep a target to it. No claim shows this of the steps of the link or of gifts. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The points by holder and wire, the values of wires, the public vectors, and the values of points that are handed in. -/
structure Table where
  points : ℕ → ℕ → Vec
  (values publics handed : ℕ → Vec)
/-- The points, values and public vectors that holder j holds stand in the table. -/
structure Table.Covers (T : Table) (j : ℕ) (x : Mem) : Prop where
  points : ∀ w, (x.points w).There → x.points w = T.points j w
  values : ∀ w, (x.values w).There → x.values w = T.values w
  publics : ∀ u, (x.publics u).There → x.publics u = T.publics u
/-- The value that place p shows: the input less its mask, or the form less the mask. -/
def Table.shown (T : Table) (P : Plan) (p : ℕ) : Vec :=
  let s := step P p
  match s.kind with
  | .Input _ => (s.out.elim .none fun a => T.values a.val).sub (s.mask.elim .none fun a => T.values a.val)
  | _ => masked T.values s (T.handed p)
/-- The wires that a kept, open or loose place reads are shared in its slot with degree f. What is handed in is shared with a degree
d. There are more senders than d, than f, and than 2f if the form has a product. -/
def Table.Backs (T : Table) (P : Plan) (x : ℕ → Party) (p : ℕ) : Prop :=
  let s := step P p
  let On := Shares P s.ring s.count.val s.slot.val s.senders.val
  (∀ w ∈ s.mask.toList.map (·.val) ++ s.form.elim [] formWires, On P.terms.f.val (T.points · w) (T.values w)) ∧
  ∃ d < (members s.senders.val).card, P.terms.f.val ≤ d ∧
    s.form.elim (On d (fun j => (x j).mem.handed p) (T.handed p)) fun f => f.products.val ≠ [] → 2 * P.terms.f.val ≤ d
def Weighted (s : Step) : Prop := s.kind = .Kept ∨ s.kind = .Open ∨ IsLoose s

/-- **Replies show values.** At each input, kept, open or loose place, packed or not, each target that gets the place reads the value
that the table gives. -/
def RepliesShow : Prop := ∀ aes P k r g x x' m u (T : Table) (reply : ℕ → Bytes) c, Sending aes P k r g x x' m → r ≤ rounds P →
  (∀ j ∈ allTargets P, T.Covers j (x j).mem) → (∀ p ∈ places P r, Weighted (step P p) → T.Backs P x p) →
  coordinate P ⟨g, some r, u⟩ ((allTargets P).map m) = (.ok ((allTargets P).map reply), c) →
  ∀ i < (places P r).length, let s := step P (places P r)[i]!
    (Weighted s ∨ ∃ j, s.kind = .Input j) → ∀ j ∈ allTargets P, (IsLoose s → Gets s j) →
      (x' j).openedAt (reply j) i = some (T.shown P (places P r)[i]!, .none)

/-- The table holds the wire and the public vectors that place p gives after the reply e. -/
def Table.Takes (T : Table) (P : Plan) (j p : ℕ) (e : Vec × Vec) : Prop :=
  let s := step P p
  (∀ a ∈ s.mask, ∀ o ∈ s.out, T.points j o.val = (T.points j a.val).add e.1) ∧ (∀ u ∈ s.public, T.publics u.val = e.1) ∧
    ∀ u ∈ s.voids, T.publics u.val = e.2
/-- The table holds the sum of bits w as holder j forms it. -/
def Table.Forms (T : Table) (P : Plan) (j w : ℕ) : Prop :=
  T.points j w = (formed P ⟨T.points j, T.values, T.publics, T.handed, []⟩ w j).points w ∧
    ((∀ U, (node P w).op ≠ .OfSet U) → T.values w = linear (node P w) T.values T.publics)
/-- The table holds the points and values that the holder of k draws from the stream u. -/
def Table.Draws (T : Table) (aes : Cipher) (P : Plan) (k : keys.Keys) (u : Use) (rid : Bytes) : Prop := ∀ x w,
  ((drawn aes P k u rid x).points w = x.points w ∨ (drawn aes P k u rid x).points w = T.points k.me.val w) ∧
  ((drawn aes P k u rid x).values w = x.values w ∨ (drawn aes P k u rid x).values w = T.values w)
/-- **A target keeps to the table** when it draws, forms sums of bits, sends the message of a round, and takes a reply. -/
def KeepsTable : Prop := ∀ aes k (x : Party) (T : Table), OnFields x.plan → x.me ∈ allTargets x.plan → T.Covers x.me x.mem →
  (∀ u, k.me.val = x.me → T.Draws aes x.plan k u x.rid → T.Covers x.me (drawn aes x.plan k u x.rid x.mem)) ∧
  ((∀ w ∈ x.waiting[x.done]!, w < x.plan.nodes.val.length ∧ T.Forms x.plan x.me w) → T.Covers x.me x.form.mem) ∧
  (∀ a, x.stage = .Prepared → x.done ≠ rounds x.plan → x.send aes k = .ok a → T.Covers x.me a.2.mem) ∧
  ∀ reply a, x.stage = .Sent → x.take aes k reply = .ok a →
    (∀ i < (places x.plan (x.done + 1)).length, ∀ e, x.openedAt reply i = some e → T.Takes x.plan x.me (places x.plan (x.done + 1))[i]! e) →
    T.Covers x.me a.2.mem

/-! ## A whole batch -/
/-- The memory that holds the values of wires in the place of points. -/
def Table.mem (T : Table) : Mem := ⟨T.values, T.values, T.publics, T.handed, []⟩
/-- The points of all preparers share the values of wire w in its slot with degree f. -/
def Table.Shares (T : Table) (P : Plan) (w : ℕ) : Prop :=
  Batch.Shares P (node P w).ring (node P w).count.val (node P w).slot.val (preparers P) P.terms.f.val (T.points · w) (T.values w)
/-- The wires of lines with no slot, whose lane s stands in slot s. -/
def Spread (P : Plan) (w : ℕ) : Prop := ∃ L ∈ P.lines.val, L.slot = none ∧ L.form.linear.map (·.val) = some w
/-- Rules on slots, panels and wires that the other files do not list. -/
structure Placed (P : Plan) : Prop where
  panels : 2 * P.terms.f.val < (members P.parties.wide.val).card ∧ P.terms.f.val < (members P.parties.narrow.val).card ∧
    (P.parties.folds = true ∨ 3 * P.terms.f.val < (members (preparers P)).card)
  apart : (P.steps.val.flatMap fun s => (s.mask.toList ++ s.out.toList).map (·.val)).Nodup ∧
    (P.steps.val.flatMap fun s => (s.public.toList ++ s.voids.toList).map (·.val)).Nodup
  sums : ∀ w < P.nodes.val.length, (∀ a ∈ operands (node P w).op, (node P a).slot = (node P w).slot ∧ ¬ Spread P a) ∧
    (∀ U, (node P w).op = .OfSet U → (members U.val).card ≤ P.terms.f.val) ∧ (Spread P w → (node P w).op = .Given) ∧
    ((node P w).op = .Shown → ∃ s ∈ P.steps.val, s.out.map (·.val) = some w)
  masks : ∀ s ∈ P.steps.val, ∀ a ∈ s.mask, (∀ o ∈ s.out, (node P o.val).slot = (node P a.val).slot) ∧
    (s.form = none → s.kind = .Kept → (node P a.val).slot.val = 0 ∧ s.slot.val = 0)
  lines : ∀ L ∈ P.lines.val, ∀ s ∈ L.slot, ∀ w ∈ formWires L.form ++ L.wire.toList.map (·.val), (node P w).slot = s ∧ ¬ Spread P w
  folds : ∀ f ∈ P.folds.val, (∀ a ∈ f.last, (node P a.1.val).slot.val = 0 ∧ ¬ Spread P a.1.val ∧ (step P a.2.val).slot.val = 0) ∧
    (∀ s < 1 + f.further.val.length, let w := (nats (f.blinds :: f.further.val))[s]!; (node P w).slot.val = s ∧ ¬ Spread P w) ∧
    (f.ring = .F → f.further.val.length + 1 = P.terms.slots.val ∨ ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (node P w).slot.val = 0)
  link : (∀ d ∈ dealers P, ∀ w ∈ nuWires d, (node P w).slot.val = 0 ∧ ¬ Spread P w) ∧ ∀ i < P.ties.val.length, ∀ w ∈ sides P i, ¬ Spread P w

/-- The table follows the rules of the plan for wires that are drawn, formed from others or shown. -/
structure Table.Ruled (T : Table) (aes : Cipher) (P : Plan) (setup : Bytes) (seed : ℕ → Bytes) (k : ℕ → keys.Keys) (rid : Bytes) : Prop where
  drawn : ∀ w < P.nodes.val.length, ∀ r a, (node P w).op = .Drawn r a →
    T.values w = pieceSum aes P.terms setup seed rid (region P r.val) (node P w) a.val ∧
    ∀ j ∈ members (preparers P), T.points j w = (drawn aes P (k j) (region P r.val).stream rid T.mem).points w
  formed : ∀ w < P.nodes.val.length, Local (node P w).op → (∀ j ∈ members (preparers P), T.Forms P j w) ∧
    (∀ U, (node P w).op = .OfSet U → (T.values w).Fills (deg P) 1 .Bit (node P w).count.val) ∧
    ∀ p ∈ coefficients (node P w).op, (T.publics p).Fills (deg P) 1 .Bit (node P w).count.val
  shown : ∀ s ∈ P.steps.val, ∀ a ∈ s.mask, ∀ o ∈ s.out, (T.values o.val).Fills (deg P) 1 s.ring s.count.val ∧
    ∀ j ∈ members (preparers P), T.points j o.val = (T.points j a.val).add ((T.values o.val).sub (T.values a.val))
/-- **A table that follows the rules shares all wires**, if it shares those that are given. -/
def TableShares : Prop := ∀ (T : Table) aes P setup seed k rid, OnFields P → Placed P → Agree P.terms setup seed k →
  T.Ruled aes P setup seed k rid → (∀ w ∈ givens P, ¬ Spread P w → T.Shares P w) → ∀ w < P.nodes.val.length, ¬ Spread P w → T.Shares P w

/-- The states of all targets and of the coordinator in a run that has gone through so far. The table covers what targets hold before
each message and after each reply. -/
inductive Going (aes : Cipher) (P : Plan) (k : ℕ → keys.Keys) (T : Table) : (ℕ → Party) → Coordinator → Prop
  | join (s : ℕ → name.Salt) q held (x : ℕ → Party) (m : ℕ → Bytes) (y : ℕ → Party) u :
      (∀ j ∈ allTargets P, start (k j) (s j) q held P = .ok (x j, m j) ∧ (x j).take aes (k j) (x j).kept = .ok (.ok (), y j)) →
      (∀ j ∈ allTargets P, T.Covers j (y j).mem) → Going aes P k T y ⟨rid q held, some 1, u⟩
  | gift x c j y : Going aes P k T x c → Gift (x j) y → Going aes P k T (Function.update x j y) c
  | settle x c j : Going aes P k T x c → (x j).settle.1 = .ok () → Going aes P k T (Function.update x j (x j).settle.2) c
  | round x c (z x' y : ℕ → Party) m (reply : ℕ → Bytes) c' r : Going aes P k T x c →
      (∀ j ∈ allTargets P, (x j).prepare = .ok (.ok (), z j) ∧ T.Covers j (z j).mem) → Sending aes P k r c.g z x' m → r ≤ rounds P →
      coordinate P c ((allTargets P).map m) = (.ok ((allTargets P).map reply), c') →
      (∀ j ∈ allTargets P, (x' j).take aes (k j) (reply j) = .ok (.ok (), y j) ∧ T.Covers j (y j).mem) → Going aes P k T y c'
/-- All wires are shared, the blinds of a ring hold one value in all slots, and all rows hold on the values. -/
structure Table.Sound (T : Table) (P : Plan) : Prop where
  shared : ∀ w < P.nodes.val.length, ¬ Spread P w → T.Shares P w
  spread : ∀ w, Spread P w → ∀ s < P.terms.slots.val,
    OnCurve (pointE (deg P)) (slotE P.terms s) (preparers P) P.terms.f.val (fun j => (T.points j w).ks.getD s 0) ((T.values w).ks.getD s 0) ∧
    OnCurve Check.pointF (Check.slotF s) (preparers P) P.terms.f.val (fun j => (T.points j w).fs.getD s 0) ((T.values w).fs.getD s 0)
  blinds : ∀ f ∈ P.folds.val, ∀ w ∈ f.further.val, T.values w.val = T.values f.blinds.val
  rows : ∀ f ∈ P.folds.val, if f.ring = .K then Check.RowsHold Check.checkK P f T.mem else Check.RowsHold Check.checkF P f T.mem
/-- **An honest batch passes.** Let a run go through all rounds, and let all targets send the message of Verdict. If the table is sound
and the gap of the ties is zero on its values, as GapZero says, the coordinator answers and each target ends with its digest. -/
def BatchPasses : Prop := ∀ aes P k (T : Table) x c (z x' : ℕ → Party) m, RunOk P → OnFields P → Placed P → T.Sound P → Going aes P k T x c →
  (∀ j ∈ allTargets P, (x j).prepare = .ok (.ok (), z j) ∧ T.Covers j (z j).mem ∧ T.Covers j ((z j).withBlinds aes (k j)).mem ∧
    ∀ y ∈ (z j).link, ∑ s ∈ Finset.range P.terms.slots.val, gapOf P y T.mem s = 0) →
  Sending aes P k (rounds P + 1) c.g z x' m →
  ∃ reply : ℕ → Bytes, (coordinate P c ((allTargets P).map m)).1 = .ok ((allTargets P).map reply) ∧
    ∀ j ∈ allTargets P, ((x' j).finish (reply j)).1 = .ok c.g

end Refine.SeedEngine.Batch
