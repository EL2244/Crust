import Refine.Frazil.Statement.Ends
import Refine.Frazil.Statement.Honest
/-! # An honest list runs to its end

Sections 6 and 7 of specs/frazil.md, on the specification alone: T signers that follow it, and a coordinator that follows it. -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Desk
open Common (Bytes Vec)

/-- What the signers share at one position: what the coordinator keeps of the attempt, û, g₀Γ or Γ̂, r̂, μ and the verdict bits; in three
rounds the batch and the slot of the kit; and in two rounds the turn, K and Δ of each garbler, and the keys that the walk reads at v. -/
structure Shared where
  held : Held
  (u γ : List ℕ)
  mask : ℕ
  μ : Vec 5 Fq
  bit : ℕ → Bool
  rid : Bytes
  (slot turn : ℕ)
  (K Δ : ℕ → List ℕ)
  read : ℕ → List Bytes × List Bytes
/-- A list: the group, the keys, the signers, μ, the coin with its batch, the positions with their digests, s₁ and the shared values. -/
structure Scene where
  aes : Cipher
  g : key.Group
  all : seed_engine.keys.Keys
  S : ℕ
  s : ℕ → list.Signer
  (μ rid : Bytes)
  coin : Ident
  positions : List (Ident × Ident)
  digests : List (Bytes × Ident)
  s₁ : Vec 5 Fq
  shared : ℕ → Shared
/-- Numbers that share v modulo m. -/
def SharesM (m d S : ℕ) (y : ℕ → ℕ) (v : ℕ) : Prop := SharesN (pointM m) 0 d S y (v : ZMod m)

namespace Scene
variable (x : Scene)
abbrev p := x.g.profile
/-- The list of signer j at its start with its answer, d₁, and the coin. -/
def start (j : ℕ) : Opened × Bytes := starts x.aes (x.s j) x.S x.μ x.coin x.rid x.positions x.digests
def first : Bytes := listDigest x.g x.S x.μ x.coin x.digests
def shown : Bytes := kBytes ((ofBatch x.aes x.all x.rid).ownK (coinAt x.coin.2) 0) ++ kBytes ((ofBatch x.aes x.all x.rid).ownK (coinAt x.coin.2 + 2) 0)
section
variable (i : ℕ) (y : Chosen)
/-- At position i under the pick y: the number v, the verdict bit, and the response e + μ + c s₁. -/
def number : ℕ := maskedPoint (m₀ x.p) y.pick.c (x.shared i).u (x.shared i).γ (x.shared i).mask
def verdict : Bool := (x.shared i).bit (if Three x.p then firstCell x.p (x.number i y) else arcOf x.p (endOf x.p (x.number i y)))
def z : Vec 5 Fq := (x.shared i).held.e + (x.shared i).μ + Common.scale y.pick.c x.s₁
variable (m : Store) (j : ℕ)
/-- The key k^b of signer j, the key that the coordinator tries at the bit 0, and the points of the response. -/
def key (b : ℕ) : Bytes :=
  let seed n := (ofBatch x.aes x.all (x.shared i).rid).ownK (seedAt x.positions[i]!.2.2 j + n) (2 ^ j)
  if Three x.p then kBytes (seed 0 + b * seed 2) else ((m.attempt x.positions[i]!.1).map fun a => bytes (a.1.keys.val[b]!).val).getD []
def tried : Bytes := if Three x.p then x.key i m j 0 else ((x.shared i).read (x.number i y)).2[j]!
def points : Bytes := ((m.attempt x.positions[i]!.1).map fun a => pack 23 ((List.range (bundles x.p)).map fun t =>
  (respond (lanes x.p) (laneWeight x.p · j) (lanePoints (x.s j).share) ((nats a.1.data.packed.val)[·]!) y.pick.c t).val)).getD []
end

/-- The memories m hold the items of position i, and their points share its values. Walks gives the last part. -/
def Holds (m : ℕ → Store) (i : ℕ) : Prop :=
  let (p, f, v, n) := (x.p, x.p.f.val, x.shared i, x.positions[i]!)
  ∃ (a : ℕ → stock.Ready) (k : ℕ → items.Kit) (steps : ℕ → List ℕ) (μ : ℕ → Vec 5 Fq),
  (∀ j ∈ members x.S, ((m j).attempt n.1).map (fun h => (h.1, h.2.turn.val, nats h.2.steps.val.val)) = some (a j, v.turn, steps j) ∧
    IsDigits (a j).w.val v.held.w ∧
    ∀ t < bundles p, ((nats (a j).data.packed.val)[t]! : Fq) = ∑ l : Fin (5 * 256) with l.val / lanes p = t, laneWeight p (l.val % lanes p) j * μ j l) ∧
  (∀ l < 256, SharesM (m₀ p) f x.S (fun j => (nats (a j).data.u.val)[l]!) v.u[l]!) ∧
  (∀ l < 128, SharesM (m₀ p) f x.S (fun j => (nats (if Three p then (x.s j).share.gamma else (a j).data.gamma).val)[l]!) v.γ[l]!) ∧
  SharesM (m₀ p) f x.S (fun j => (k j).mask.val) v.mask ∧ (∀ l, Shares pointQ (-(l.val % lanes p + 1 : ℕ)) f x.S (μ · l) (v.μ l)) ∧
  if Three p then v.held.tables = none ∧ v.slot < p.slots.val ∧
    (∀ j ∈ members x.S, (a j).kit = none ∧ (k j).slot.val = v.slot ∧ ((m j).kit n.2).map (fun h => (h.1.1, bytes h.2.rid.val)) = some (k j, v.rid)) ∧
    ∀ c < cells p, Shares (pointE (deg p)) (slotK p v.slot) f x.S (fun j => inE (deg p) (nats (k j).bits.val)[c]!) (v.bit c).toNat
  else (∀ j ∈ members x.S, (a j).kit = some (k j)) ∧
    (∀ g ≤ f, ∀ l < 52, SharesM (M₀ p) f x.S (fun j => (nats (a j).data.labels.val)[52 * g + l]!) (v.K g)[l]! ∧
      SharesM (M₀ p) f x.S (fun j => (steps j)[52 * (rising (garblers p v.turn n.1.2))[g]! + l]!) (v.Δ g)[l]!) ∧
    ∃ L ∈ v.held.tables, ∀ terms w, sumTerms p terms = some (w, (List.range (5 * (f + 1))).map fun c => primeLabel p (v.K (c / 5)) (v.Δ (c / 5)) (c % 5) w) →
      let b := v.bit (arcOf p (endOf p w))
      openKeys x.g n.1 L terms = some (some (v.read w)) ∧
        ∀ j ∈ members x.S, (if b then (v.read w).2 else (v.read w).1)[j]! = bytes ((a j).keys.val[b.toNat]!).val
/-- The key is shared in each lane, all items are held, and the coordinator works on this list. -/
structure Ready (b : Board) (m : ℕ → Store) : Prop where
  key : ∀ l < lanes x.p, ∀ i, Shares pointQ (-(l + 1 : ℕ)) x.p.f.val x.S (fun j => lanePoints (x.s j).share l i) (x.s₁ i)
  items : ∀ i < x.positions.length, x.Holds m i ∧ b.kept x.positions[i]!.1 = some (x.shared i).held
  task : b.task = some (x.S, x.μ) ∧ 0 < b.schedule.width.val

/-- **The invariant.** The coordinator holds f and has sent a Step with this reply, and the signers hold the lists o before they read it. -/
structure Awaits (b : Board) (f : Live) (reply : Bytes) (o : ℕ → Opened) (m : ℕ → Store) : Prop where
  ready : x.Ready b m ∧ b.run = some f ∧ FitLive x.p f
  view : f.coin = x.coin ∧ f.positions = x.positions ∧ f.first = x.first ∧ f.shown = x.shown ∧ 0 < f.asked + (f.named - f.opened)
  plain : f.index = false ∧ f.due = []
  picks : ∀ i, ∀ y ∈ f.picks[i]?, b.pickAt x.g x.μ f i = some (some y)
  digest : ∃ d, Team x.g x.all x.S x.s d o ∧ f.d = stepDigest d f.asked ((f.picks.drop f.named).flatMap (challengeBytes ·.pick)) reply
  reply : reply = if f.named = 0 then x.shown else pack 49 (((f.picks.take f.named).zipIdx.drop f.opened).map fun y => x.number y.2 y.1)
  lists : ∀ j ∈ members x.S, (o j).positions = x.positions ∧ (o j).mu = x.μ ∧ (o j).first = x.first ∧ (o j).points = (x.start j).1.points ∧
    (o j).picks = (f.picks.take f.named).map (·.taken) ∧ (o j).numbers.length = f.named ∧ (o j).accept.length = f.opened ∧
    (if f.named = 0 then (o j).steps = 0 else (o j).steps ≠ 0 ∧ (o j).shown = x.shown) ∧ (f.opened = 0 → (o j).chain = (x.start j).1.chain)
  numbers : ∀ i < f.named, ∀ y ∈ f.picks[i]?, SharesM (m₀ x.p) x.p.f.val x.S (fun j => (o j).numbers[i]!) (x.number i y)
  chains : f.chains = if f.opened = 0 then [] else (rising x.S).map (o · |>.chain)

/-- After n positions were named and k opened, the coordinator sends the next Step on as many positions as the schedule asks, and the
invariant holds. Or it closes the list, since all positions have opened or Pick fails on one of those that it would ask for. -/
def Goes (b : Board) (n k : ℕ) (o : ℕ → Opened) (m : ℕ → Store) (r : Move Next) : Prop :=
  let asked := min (if k < n then b.schedule.ahead.val else b.schedule.width.val) (x.positions.length - n)
  (∃ f reply, f.named = n ∧ f.asked = asked ∧ f.opened = k ∧ x.Awaits r.2 f reply o m ∧
    r.1 = .ok (.step ((rising x.S).map (paid x.p b.owed[·]! ++ entry 1 x.coin (le 1 f.asked ++ reply))))) ∨
  ∃ counts f, f.coin = x.coin ∧ f.positions = x.positions ∧ f.opened = k ∧ f.due = [] ∧ r = ({ b with run := none, counts }.close x.g f).resume x.g ∧
    (k = x.positions.length ∨ ∃ i, n ≤ i ∧ i < n + asked ∧ ∃ y ∈ shiftOf x.shown x.first i, chosen (matrix x.g) x.μ (x.shared i).held.w y = none)
/-- **Premise on the bodies of this round.** A response at the bit 1 is short, and the points at the bit 0, read under the keys that the
coordinator tries, are refused. -/
def Sound (f : Live) (m : ℕ → Store) : Prop := ∀ i, f.opened ≤ i → i < f.opened + f.bodies x.p → ∀ y ∈ f.picks[i]?,
  if x.verdict i y then Common.size (Common.centred (x.z i y)) < 2 ^ 21
  else response x.p x.S ((rising x.S).map fun j => locked f.d i j (x.tried i y (m j) j) (locked f.d i j (x.key i (m j) j 1) (x.points i y (m j) j)))
    (x.shared i).held.e = none
end Scene

/-- **The invariant does not read the wait,** so a list goes on after a late approval as one that was approved at List. -/
def Unheld : Prop := ∀ (x : Scene) b f reply o m (w : ℕ → Bool), x.Awaits b f reply o m → x.Awaits b f reply (fun j => { o j with waits := w j }) m

/-- **List.** The answers open the coin, and the first Step goes out, or the list closes where Pick fails on a position that this Step would ask for. -/
def Begins : Prop := ∀ (x : Scene) (b : Board) m r, Team x.g x.all x.S x.s x.first (x.start · |>.1) → x.Ready b m →
  0 < x.positions.length → x.positions.length ≤ 16 → b.run = some ⟨x.coin, x.positions, x.first, x.first, [], [], [], 0, 0, 0, false, []⟩ →
  b.round x.g ((rising x.S).map (x.start · |>.2)) = some r → x.Goes b 0 0 (x.start · |>.1) m r

/-- **A round.** The step of no list refuses. A holder runs it if no wait holds it back (Fit.Entries). If no position that opens has the bit 1, the list goes on or ends. Else the first such position
gives e + μ + c s₁, each signer is owed a Show with its accept key, and the round gives the signature if the format holds and Verify
accepts. -/
def Rounds : Prop := ∀ (x : Scene) (b : Board) f reply o m, x.Awaits b f reply o m →
  (∀ j ∈ members x.S, ∀ e, (o j).step x.aes (x.s j) (m j) f.asked reply ≠ some (.error e)) ∧
  ∀ (y : ℕ → Bytes × Opened × Store) r, (∀ j ∈ members x.S, (o j).step x.aes (x.s j) (m j) f.asked reply = some (.ok (y j))) → x.Sound f m →
    b.round x.g ((rising x.S).map (y · |>.1)) = some r →
    match ((f.picks.zipIdx.drop f.opened).take (f.bodies x.p)).find? fun c => x.verdict c.2 c.1 with
    | none => x.Goes b (f.named + f.asked) (f.opened + f.bodies x.p) (y · |>.2.1) (y · |>.2.2) r
    | some c => let keys := (rising x.S).map fun j => x.key c.2 (m j) j 1
      (∀ j ∈ members x.S, Holder.Accepts (y j).2.1 c.2 (x.key c.2 (m j) j 1) ∧ (x.key c.2 (m j) j 1).length = keyBytes x.p) ∧
      ∃ counts chains, let b' := { b with run := none, counts }.show x.g { f with opened := c.2 + 1, chains } keys
        r = match signature x.g x.μ (x.z c.2 c.1) c.1 with
          | some sig => (.ok (.signed sig), { b' with task := none })
          | none => b'.resume x.g

/-- **The premises can be met** under each Listed row, on one position with the commitment 0 and the verdict bit 1, and in two rounds on rich streams.
One scene serves all messages μ. If Pick passes, the round on the answers to List gives a Step, and the invariant holds. The clause on
Sound forces s₁ = 0, no witness is given for the bit 0 or for a later Step, and these states are not shown to fit the claims on code. -/
def RunMet : Prop := Words64 → ∀ [Ext], ∀ p, Listed p → Three p ∨ Rich → ∃ (x₀ : Scene) (b₀ : Board) (m : ℕ → Store), x₀.p = p ∧
  x₀.positions.length = 1 ∧ (x₀.shared 0).held.w = 0 ∧ ∀ μ, let x : Scene := { x₀ with μ }
  let b : Board := { b₀ with task := some (x.S, μ), run := some ⟨x.coin, x.positions, x.first, x.first, [], [], [], 0, 0, 0, false, []⟩ }
  Team x.g x.all x.S x.s x.first (x.start · |>.1) ∧ x.Ready b m ∧ (∀ i y, x.verdict i y) ∧ (∀ f m, x.Sound f m) ∧
    ∀ y ∈ shiftOf x.shown x.first 0, (chosen (matrix x.g) μ 0 y).isSome →
      ∃ out b' f reply, b.round x.g ((rising x.S).map (x.start · |>.2)) = some (.ok (.step out), b') ∧ x.Awaits b' f reply (x.start · |>.1) m

end Refine.Frazil.Honest
