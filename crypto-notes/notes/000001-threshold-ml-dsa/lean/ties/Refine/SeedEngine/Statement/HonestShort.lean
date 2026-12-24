import Refine.SeedEngine.Statement.HonestWide
import Refine.SeedEngine.Statement.After
/-! # Honest steps of sections 10 and 11

These claims read no code. They follow values through draws under any name and in further slots, picks, dots, parts, the bundle modulo
p and the Verdict of a check in a run. They are single steps. Forms over q, K and F, terms over K and F, sums of bits, Join, the bundles
of bits and of residues modulo q, a round and the Verdict of a batch are shown on fields alone (Honest.lean). -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

def readF : Reading F := ⟨Vec.fs, fun j => inF (pointQ j), fun s => inF (slotQ s)⟩
def readS : Reading Fs := ⟨Vec.ss, pointS, slotS⟩
def readT : Reading P26 := ⟨Vec.ts, fun j => inP (pointS j), fun s => inP (slotS s)⟩
/-- The vectors y j have the form wrap, and share the values v. -/
def Reading.Holds {R : Type} [CommRing R] (A : Reading R) (wrap : List R → Vec) (c s S d : ℕ) (y : ℕ → Vec) (v : ℕ → R) : Prop :=
  (∀ j ∈ members S, y j = wrap (A.lanes (y j))) ∧ A.Shares c s S d y v

/-- **Drawn points share the sum of the pieces,** under any name and for any choice D of regions. A region in another slot that equals H but for slot, copy and apart
shares there the values of H. No claim shows that the copies in a plan of Full are such regions. A holder that knows a source modulo p holds its values. -/
def DrawShort : Prop := ∀ aes P setup seed k rid (D : ℕ → Prop) (x : ℕ → Mem), Valid P.terms → Agree P.terms setup seed k →
  ∀ w r a (H : Region), let G := region P r.val
    (node P w).op = .Drawn r a → D r.val → G.slot.val < P.terms.slots.val → G = { H with slot := G.slot, copy := G.copy, apart := G.apart } →
    ∀ S < 2 ^ P.terms.n.val,
    let X (i : ℕ) (κ : Bytes) : ℕ := cellAt aes P.terms.long κ H (a.val + i)
    let all {R : Type} [AddCommMonoid R] (g : Bytes → R) := overAll P.terms setup seed rid H g
    let On {R : Type} [CommRing R] (A : Reading R) (wrap : List R → Vec) :=
      A.Holds wrap (node P w).count.val G.slot.val S P.terms.f.val fun j => (drawnOn aes P (k j) rid D (x j)).points w
    match (node P w).ring with
    | .Short => On readS .ten (fun i => all (X i ·)) ∧ ∀ j < P.terms.n.val, Owns H.family j →
        (drawnOn aes P (k j) rid D (x j)).values w = .ten ((List.range (node P w).count.val).map fun i => all (X i ·))
    | .P26 => On readT .p26 fun i => all fun κ => pOf ((List.range 26).map fun c => X (26 * i + c) κ)
    | .Residue => On readQ .q fun i => all (X i ·)
    | .F => On readF .f fun i => all fun κ => fOf ((List.range 11).map fun c => X (11 * i + c) κ)
    | .Bit | .K => On (readE P) .k fun i => all fun κ => pieceK (node P w).ring (longTape aes P.terms.long κ) (2 * H.start.val + a.val) i
    | _ => True
/-- **A pick shares the lanes that the list names,** with zero past the last lane. -/
def PickShares : Prop := ∀ P (x : ℕ → Mem) (V : ℕ → List K) (u : List ℕ) s S d w l p, (node P w).op = .Pick l p →
  (∀ a ∈ l.val, (readE P).Shares (V a.val).length s S d (fun j => (x j).points a.val) ((V a.val).getD · 0)) →
  (∀ j ∈ members S, (x j).publics p.val = .lanes u) →
  (readE P).Holds .k u.length s S d (fun j => (formed P (x j) w j).points w) fun i => (l.val.flatMap fun a => V a.val).getD (u.getD i 0) 0
/-- Lane i of the dot of a place, on the values V of wires. -/
def dotValue {R : Type} [CommRing R] (V : ℕ → List R) (s : Step) (i : ℕ) : R := s.dot.elim 0 fun d =>
  (dotLanes d (V d.left.wire.val) (s.inner.elim (V d.right.wire.val) fun e => dotLanes e (V e.left.wire.val) (V e.right.wire.val))).getD i 0
/-- **A form with its dot, less the mask, is shared** with degree 2f, or 3f at an early place, if its wires share V with degree f. -/
def FormShort : Prop := ∀ P (x : ℕ → Mem) slot S, Plain P → ∀ p < P.steps.val.length, let s := step P p; ∀ f ∈ s.form,
  let Keeps {R : Type} [CommRing R] (A : Reading R) (wrap : List R → Vec) := ∀ V : ℕ → List R,
    (∀ w ∈ s.mask.toList.map (·.val) ++ formWires f ++ dotWires s, (V w).length = (node P w).count.val ∧
      A.Holds wrap (V w).length slot S P.terms.f.val (fun j => (x j).points w) ((V w).getD · 0)) →
    A.Holds wrap s.count.val slot S ((if s.inner.isSome then 3 else 2) * P.terms.f.val) (fun j => masked (x j).points s .none)
      fun i => Words.maskedAt (fun w i => (V w).getD i 0) (fun _ => 0) s i + dotValue V s i
  (s.ring = .Bit → Keeps (readE P) .k) ∧ (s.ring = .Short → Keeps readS .ten) ∧ (s.ring = .P26 → Keeps readT .p26)
/-- **Terms add up to the value,** and further parts add the values in their slots, if the degree lies under the number of senders.
Points of bits lie in E, and their values are bits, which off fields no claim shows of a place. On the plans of Full, Seats gives the bound for the degree of FormShort at a product or a
dot. At a linear form it gives more than f senders, while FormShort names degree 2f. -/
def TermsParts : Prop := ∀ P (x : ℕ → Party) d, Plain P → ∀ p < P.steps.val.length, let s := step P p
  s.kind = .Kept ∨ s.kind = .Open → (∀ j ∈ members s.senders.val, (x j).plan = P ∧ (x j).me = j) → d < (members s.senders.val).card →
  let y (j : ℕ) := masked (x j).mem.points s ((x j).mem.handed p)
  let Adds {R : Type} [CommRing R] (A : Reading R) (wrap : List R → Vec) (point value : R → Prop) := ∀ (v : ℕ → R) (V : ℕ → ℕ → R),
    let On (slot : ℕ) (z : ℕ → Vec) (u : ℕ → R) := A.Holds wrap s.count.val slot s.senders.val d z u ∧ (∀ i, value (u i)) ∧
      ∀ j ∈ members s.senders.val, ∀ a ∈ A.lanes (z j), point a
    On s.slot.val y v → (∀ a ∈ s.parts.val, On (node P a.val).slot.val (fun j => (x j).mem.points a.val) (V a.val)) →
    partSum P x p = wrap ((List.range s.count.val).map fun i => v i + (s.parts.val.map fun a => V a.val i).sum)
  (s.ring = .Bit → Adds (readE P) .k (fun a => ∃ n < 2 ^ deg P, inE (deg P) n = a) fun a => ∃ b, a = bitK b) ∧
  (s.ring = .Residue → Adds readQ .q (fun _ => True) fun _ => True) ∧ (s.ring = .Short → Adds readS .ten (fun _ => True) fun _ => True) ∧
  (s.ring = .P26 → Adds readT .p26 (fun _ => True) fun _ => True)
/-- **A wire in a further slot shares the value there.** The masks and wires of the place are distinct, the further mask shares μ in its
slot, and the reply is v - μ. -/
def AlsoShares : Prop := ∀ P p (x : ℕ → Mem) e z slot S d, let s := step P p
  (s.mask.toList ++ s.out.toList ++ s.also.val.flatMap fun a => [a.1, a.2]).Nodup → ∀ a ∈ s.also.val,
  let Moves {R : Type} [CommRing R] (A : Reading R) (wrap : List R → Vec) := ∀ c (μ v : ℕ → R),
    A.Holds wrap c slot S d (fun j => (x j).points a.1.val) μ → e = wrap ((List.range c).map fun i => v i - μ i) →
    A.Holds wrap c slot S d (fun j => (Party.shows P p (e, z) (x j)).points a.2.val) v
  Moves (readE P) .k ∧ Moves readQ .q ∧ Moves readS .ten
/-- **The bundle modulo p opens to the values.** Let each message start with the bundles of its holder, and let the packed places modulo p
share their values z with degree 2f. Then all points are well formed, the covers vanish, and each place gets its values. -/
def BundleShort : Prop := ∀ P setup seed k r g (x : ℕ → Mem) (M : List Bytes) (z : ℕ → ℕ → Fs), Plain P → Agree P.terms setup seed k →
  1 ≤ r → r ≤ rounds P → M.length = P.terms.n.val → (∀ j < P.terms.n.val, ∃ b, M[j]! = bundles (k j) P (x j) r g ++ b) →
  (∀ p ∈ places P r, let s := step P p; s.packed.isSome → s.ring = .Short →
    readS.Shares s.count.val s.slot.val (preparers P) (2 * P.terms.f.val) (fun j => masked (x j).points s .none) (z p)) →
  (∀ b ∈ M, (shortPoints P r b).isSome) ∧ ∀ i < (places P r).length, let s := step P (places P r)[i]!
    s.packed.isSome → s.ring = .Short → unpacked P r M i = .ten ((List.range s.count.val).map (z (places P r)[i]!))

/-- The blinded sums of check c toward holder v, before their pads. -/
def Online.blindedTo (aes : Cipher) (k : keys.Keys) (x : Online) (c v : ℕ) : List Vec :=
  let C := checkOf x.plan c
  let m := drawnOn aes x.plan k x.names[C.«name».val]! (Among x.plan .RunBlind C.«name».val C.regions.1.val C.regions.2.val) x.mem
  (x.pending.filter (·.check = c)).map fun a => blindSum x.plan m x.me (a.folds x.plan) (Check.tested x.plan (a.folds x.plan) m a.claim) v
/-- All parties judge check c of a run on one digest, their messages M of round r end with these bytes, and the blinded sums toward each
party add up to zero. -/
structure Judging (aes : Cipher) (P : Plan) (k : ℕ → keys.Keys) (r c : ℕ) (x y : ℕ → Online) (M : List Bytes) : Prop where
  plan : Plain P ∧ P.run = true ∧ verdictIn P r = some c
  keys : ∃ setup seed, Agree P.terms setup seed k
  judge : ∃ (g : Bytes) (t : ℕ → Bytes), (∀ j ∈ allTargets P, (x j).plan = P ∧ (x j).me = j ∧ (x j).g = g ∧ (x j).judge aes (k j) c = .ok (t j, y j)) ∧
    ∀ v ∈ ranks P, M[v]!.drop (sentBy P r (holder P v) (places P r)) = t (holder P v)
  zero : ∀ v ∈ allTargets P, ∀ i < (ringsIn P r).length, let zero := Vec.zero (ringsIn P r)[i]! 1
    (allTargets P).foldl (fun sum j => sum.add ((x j).blindedTo aes (k j) c v)[i]!) zero = zero
/-- **A Verdict in a run passes.** The coordinator forms the sums, and each party accepts a reply that ends with them. -/
def RunVerdict : Prop := ∀ aes P k r c x y M, Judging aes P k r c x y M → ∀ v ∈ ranks P, ∃ e, verdictTo P r M v = some e ∧
  ∀ (z : Online) (a : Bytes), z.plan = P → z.kept = (y (holder P v)).kept → (z.judged r (a ++ e)).1 = .ok ()
/-- These premises can be met, by three parties and a check in K. The plan in the proof is made by hand: its claim is empty, the builder
refuses its parties and no party reaches its states. -/
def JudgingMet : Prop := ∀ aes, ∃ P k r c x y M, Judging aes P k r c x y M ∧ (ranks P).length = 3 ∧ ringsIn P r = [.K]

def HonestShort : Prop := DrawShort ∧ PickShares ∧ FormShort ∧ TermsParts ∧ AlsoShares ∧ BundleShort ∧ RunVerdict

end Refine.SeedEngine.Batch
