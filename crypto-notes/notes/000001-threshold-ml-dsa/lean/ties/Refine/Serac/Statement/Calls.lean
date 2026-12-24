import Refine.Serac.Statement.Labels
import Refine.Serac.Statement.Joined
/-! # The calls for weights, wraps, locks, own keys and hand pads

Labels treats the streams of pads under layer keys. The model also draws a table for weights, wraps, locks, the keys of an answer and hand pads, with one independent
value for each label. Here each of these values is read from a named call, and different labels of the model give different calls. So two uses under one label, or a
wrap or lock whose input leaves out a key, fail a claim. No claim says that values read from a uniform stream are uniform. These claims lie outside Claim. -/
noncomputable section
namespace Refine.Serac
open Rust serac Refine.SeedEngine
open Refine.Mldsa (read)
open Common (Bytes)

/-- A use of the oracle after the message, on the digest d of a view and at signer j. -/
inductive Use
  | weights (d : Bytes) | wrap (d : Bytes) (j : ℕ) (k : K × F × Six) | lock (d : Bytes) (j : ℕ) (k : Four)
  | answerWrap (d : Bytes) (j : ℕ) (ξ : Six) | answerLock (d : Bytes) (j : ℕ) (ξ : Twin) | release (kid d : Bytes)
namespace Use
def query : Use → Query
  | weights d => ("serac/weights", d)
  | wrap d j k => ("serac/wrap", d ++ le 1 j ++ three k)
  | lock d j k => ("serac/lock", d ++ le 1 j ++ (three (front k) ++ kBytes k.2.2.2))
  | answerWrap d j ξ => ("serac/answer-wrap", d ++ le 1 j ++ sixBytes ξ)
  | answerLock d j ξ => ("serac/answer-lock", d ++ le 1 j ++ sixBytes ξ.1 ++ kBytes ξ.2)
  | release kid d => ("serac/release", kid ++ d)
def tape (u : Use) : Tape := oracle u.query.1 u.query.2
/-- Digests have 64 bytes, and numbers fit their byte. -/
def Formed : Use → Prop
  | weights _ => True
  | wrap d j _ | lock d j _ | answerWrap d j _ | answerLock d j _ => d.length = 64 ∧ j < 256
  | release _ d => d.length = 64
end Use
/-- A stream under the own key of signer j, or under the layer key of helper h and signer l. The flag picks the stream in K, and kid is that of the sealed form. -/
def ownQuery (kid : Option Bytes) (inK : Bool) (d : Bytes) (j : ℕ) : Query :=
  kid.elim (if inK then "serac/key-k" else "serac/key-p", d ++ le 1 j) fun kid => (if inK then "serac/sealed-key-k" else "serac/sealed-key-p", kid ++ (d ++ le 1 j))
def handQuery (kid : Option Bytes) (inK : Bool) (pool : Bytes) (y : Lot) (h l : ℕ) : Query :=
  kid.elim (if inK then "serac/hand-k" else "serac/hand-p", pool ++ y.label h l) fun kid =>
    (if inK then "serac/sealed-hand-k" else "serac/sealed-hand-p", kid ++ (pool ++ y.label h l))
def Lot.Formed : Lot → Prop | .pool => True | .kit i => i < 2 ^ 16 | .nonce g i => g.length = 64 ∧ i < 2 ^ 16

/-- **Each value comes from its call.** -/
def Called : Prop :=
  (∀ d j k b, underWrap d j (three k) b = xorBytes b (read (Use.wrap d j k).tape 0 b.length)) ∧
  (∀ d j k σ z, underLock d j (three (front k) ++ kBytes k.2.2.2) σ z = (padQ (Use.lock d j k).tape σ z).run' 0) ∧
  (∀ d j ξ b, wrapped d j ξ b = xorBytes b (read (Use.answerWrap d j ξ).tape 0 b.length)) ∧
  (∀ d j ξ, lockOf d j ξ = (padQ (Use.answerLock d j ξ).tape 1 (.replicate 1280 0)).run' 0) ∧
  (∀ sh d s a rest, weighed sh d s a rest = (do
    let top ← (List.range (slots sh.group.profile)).mapM fun i => (topGroups sh s a i).foldlM (fun sum x => (sum + x * ·) <$> nextK (Use.weights d).tape) 0
    let low ← (lowGroups s rest).foldlM (fun sum x => (sum + x * ·) <$> nextF (Use.weights d).tape) 0
    pure (top, low) : Draws _).run' 0) ∧
  (∀ aes P S d slot, secretsOf aes P S d slot =
    secrets aes P.keys (read (Use.release (bytes P.share.group.kid.val) d).tape 0 64) (keepers P.share S) slot) ∧
  (∀ sh d, let q := fun b => ownQuery (sealedKid sh.group) b d sh.me.val
    keyTapes sh d = (prf (bytes sh.own.val) (q false).1 (q false).2, prf (bytes sh.own.val) (q true).1 (q true).2)) ∧
  ∀ kid key pool y h l, let q := fun b => handQuery kid b pool y h l
    handTapes kid key pool y h l = (prf key (q false).1 (q false).2, prf key (q true).1 (q true).2)
/-- **Different uses make different calls.** No use of the oracle meets a call of a trail, and no hand pad meets a stream that uses lists. -/
def Distinct : Prop :=
  (∀ u u' : Use, u.Formed → u'.Formed → u.query = u'.query → u = u') ∧ (∀ (u : Use) (t : Trail), u.query ∉ t.queries) ∧
  (∀ kid b b' d d' j j', j < 256 → j' < 256 → ownQuery kid b d j = ownQuery kid b' d' j' → b = b' ∧ d = d' ∧ j = j') ∧
  (∀ kid b b' pool pool' (y y' : Lot) h h' l l', pool.length = pool'.length → y.Formed → y'.Formed → h < 256 → h' < 256 → l < 256 → l' < 256 →
    handQuery kid b pool y h l = handQuery kid b' pool' y' h' l' → b = b' ∧ pool = pool' ∧ y = y' ∧ h = h' ∧ l = l') ∧
  ∀ kid b pool y h l sh S d n s e i, handQuery kid b pool y h l ∉ uses sh S d n s e i

end Refine.Serac
