import Refine.Yedoma.Statement.Rounds
import Rust.YedomaEngine.Funs.Give
/-! # The points that a party gives in a run

What a party gives for each place of a run of specs/yedoma.md, and the forms of the model that these points hold. -/
noncomputable section
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open Refine.SeedEngine (Words64 bit)
open _root_.ExactSeeds (Fp)
open _root_.ExactSeeds.Shares.Engine (tableRow mixed)
open Common (Vec Fq q scale)

/-- What a party holds of an attempt. -/
structure Held where (low : Low) (kept fresh : Part)
instance : Inhabited Held := let n : Near := ⟨0, [], [], [], [], [], []⟩
  let o : Origin := ⟨Array.repeat _ 0#u8, 0, 0#u32, 0#u32⟩
  ⟨⟨⟨o, [], n⟩, ⟨o, .Kept, default, [], [], [], n⟩, ⟨o, .Fresh, default, [], [], [], n⟩⟩⟩
def Held.near (h : Held) : ℕ → Near | 0 => h.low.near | 1 => h.kept.near | _ => h.fresh.near
def Held.Fits (h : Held) (p : Profile) : Prop :=
  h.low.Fits p ∧ h.kept.kind = .Kept ∧ h.kept.Fits p ∧ h.fresh.kind = .Fresh ∧ h.fresh.Fits p
/-- The items at the places of an attempt and of its K, if the pool has these places. -/
def Held.at (pool : pool.Pool) (x : Usize × Usize) : Option Held := do
  let a ← pool.attempts.val[x.1.val]?
  pure ⟨.of a.low, .of (← pool.parts.val[x.2.val]?).item, .of a.fresh⟩

/-! ## Bits -/
/-- Lane i of plane c among m planes, the sum of some lanes, and m planes of n lanes from their bits. -/
def plane (m : ℕ) (l : List U64) (c i : ℕ) : Bool := bit l (64 * (c * (l.length / m)) + i)
def summed (m : ℕ) (l : List U64) (c : ℕ) (lanes : List ℕ) : Bool := lanes.foldr (fun i b => xor (plane m l c i) b) false
def planes (m n : ℕ) (f : ℕ → ℕ → Bool) : List U64 := (List.range m).flatMap fun c => packed (upTo n 64) (f c)
/-- The lanes of A or B in slot j among n, for these entries. -/
def entries (n j : ℕ) (l : List ℕ) : List ℕ := l.map (n * · + j)
/-- The factors and the linear part of Mark. Lane n i + j of a factor serves row i of the rows that are not constant in slot j. -/
def markSide (m : ℕ) (x : Near) (v : List ℕ) (side : ℕ) : List U64 :=
  let n := v.length
  let row (k : ℕ) := if k < 3 * n then (mixed (v[k % n]! : ℕ))[k / n]? else none
  match side with
  | 0 => planes m (3 * n) fun c k => summed m x.high c (entries n (k % n) (row k).toList)
  | 1 => planes m (3 * n) fun c k => summed m x.low c (entries n (k % n)
      ((row k).toList.flatMap fun h => (List.range 32).filter (· ∈ tableRow (v[k % n]! : ℕ) h)))
  | _ => planes m n fun c j => xor (plane m x.lambda c j) (j < n && summed m x.high c (entries n j
      ((List.range 34).filter (tableRow (v[j]! : ℕ) · = Finset.range 32))))

/-! ## Residues -/
section Residues
variable (k : Share) (t : Try) (h : Held) (gate : List ℕ) (slot : ℕ)
/-- The points of y that lie in a slot, with zeros elsewhere. -/
def nonce : Vec 5 Fq := vector q 5 ((if t.facts.long.1 = slot then h.kept.y else .replicate 768 0) ++
  if t.facts.long.2 = slot then h.fresh.y else .replicate 512 0)
/-- The parts of V and of z in a slot. -/
def lowPart : Vec 6 Fq := fun i => -(Fips204.toMat k.group.A).app (nonce t h slot) i + if slot = 0 then
  scale (chal t.c) (vector q 6 (k.long.drop 1280)) i + vector q 6 gate i + (4190208 - vector q 6 t.w1 i) * 16⁻¹ else 0
def releasePart : Vec 5 Fq := nonce t h slot + if slot = 0 then scale (chal t.c) (vector q 5 k.long) else 0
/-- c s₂ on the low part and c s₁ on K and F, modulo p. -/
def shiftPart : ℕ → List ℕ
  | 0 => values (scale (chal t.c) (vector 1021 6 (k.short[slot]!.drop 1280)))
  | 1 => values (scale (chal t.c) (vector 1021 3 k.short[slot]!))
  | _ => values (scale (chal t.c) (vector 1021 2 (k.short[slot]!.drop 768)))
end Residues

variable [X : Engine] (k : Share) (m : ℕ) (s : Script) (held : List Held) (gate : List ℕ)
/-- The points of a wanted vector: planes of bits, or residues. -/
def points : Want → List U64 ⊕ List ℕ
  | .top a r first n => .inl (planes m n fun c i => i < n && plane m held[a]!.low.w1[r]! c (first + i))
  | .mark a part side => .inl (markSide m (held[a]!.near part) s.tries[a]!.parts[part]!.v side)
  | .shifts a part r => .inr (shiftPart k s.tries[a]! r part)
  | .inner a part r => let size := 2 ^ (partShape part).inner
    .inr ((s.tries[a]!.facts.heldIn s.p part r).flatMap fun j => ((held[a]!.near part).b.drop (size * j)).take size)
  | .outer a part r => let rows := (partShape part).rows
    .inr ((List.range rows).flatMap fun i => (s.tries[a]!.facts.heldIn s.p part r).map fun j => (held[a]!.near part).a[rows * j + i]!)
  | .masks a part r => .inr ((s.tries[a]!.facts.heldIn s.p part r).map ((held[a]!.near part).zeta[·]!))
  | .low a r first n => .inr (((values (lowPart k s.tries[a]! held[a]! gate r)).drop first).take n)
  | .band first n => .inr (((s.doubts.drop first).take n).map (gate[·]!))
  | .release a r first n => .inr (((values (releasePart k s.tries[a]! held[a]! r)).drop first).take n)
/-- Gives all that the script wants, in turn. -/
def give : Play.Plays Unit := s.wants.forM fun w => (points k m s held gate w.2).elim (Play.giveBits w.1) (Play.giveResidues w.1)
/-- The share and the items have their shapes, and the gate is there once a check 1 has begun. -/
structure Supplied : Prop where
  share : k.Formed ∧ k.group.profile = s.p ∧ m = s.p.degree
  items : held.length = s.tries.length ∧ (∀ h ∈ held, h.Fits s.p) ∧ (0 < s.begun → Residues q 1536 gate)
  asks : s.Plain ∧ ∀ w ∈ s.wants, w.2.Fair s

/-- **The code follows this step.** -/
def GiveFollows : Prop := Words64 → ∀ [Engine] (k : key.Share) (m : Usize) (c : sign.Script) pool (places : Slice (Usize × Usize))
  (gate : Slice U32) run held, GroupSound k.group → places.val.mapM (Held.at pool) = some held →
    Supplied (.of k) m.val (.of c) held (nats gate.val) →
    Moves (give.give k m c pool places gate run) (give (.of k) m.val (.of c) held (nats gate.val) run) Eq

/-- **No panic.** After a reply, give returns on a run on the last plan. -/
def GiveReturns : Prop := ∀ [Engine] E, Serves E → ∀ k m (s : Script) held gate (x : Seen), s.Good E x.net → Supplied k m s held gate →
  s.p.Fits x.net.terms → x.stage = .ready → x.done = s.done → E.Plays x (give k m s held gate) fun _ r => E.Runs r x

/-- Lane i of m planes as a point, for the images z of the basis. -/
def point {R : Type} [CommRing R] (z : ℕ → R) (m : ℕ) (l : List U64) (i : ℕ) : R := ∑ c ∈ Finset.range m, ((plane m l c i).toNat : R) * z c
/-- The planes of y hold, in slot j among n, these 34 entries of A, these 32 entries of B and this mark. -/
def HoldsTables {R : Type} [CommRing R] (z : ℕ → R) (m : ℕ) (y : Near) (n j : ℕ) (rows columns : ℕ → R) (mark : R) : Prop :=
  (∀ a < 34, rows a = point z m y.high (n * a + j)) ∧ (∀ b < 32, columns b = point z m y.low (n * b + j)) ∧ mark = point z m y.lambda j
open _root_.ExactSeeds Shares in
/-- **These points are the forms of the model** with one slot of the engine, for a hand u that holds the party's points and a view x
that holds the replies. The parts of V and of z add over the slots. Statement/OnSlots.lean has the forms of the model on slots. -/
def GivesForms : Prop := ∀ (Γ : ExactSeeds.Profile) (G : Shares.Engine Γ) (x : G.Seen) (u : G.Hand) (k : Share) (t : Try) (h : Held),
  x.c = chal t.c → h.kept.y.length = 768 →
  ((∀ i, u.wire .long (.kept x.kept i) = vector q 3 h.kept.y i) → (∀ i, u.wire .long (.fresh x.fresh i) = vector q 2 h.fresh.y i) →
    ((∀ i, u.wire .long (.key₁ i) = vector q 5 k.long i) →
      ∀ i, (t.facts.slots.map (releasePart k t h · i)).sum = x.line (Fips204.toMat k.group.A) u .long (.release i)) ∧
    ∀ gate, (∀ i, u.wire .long (.key₂ i) = vector q 6 (k.long.drop 1280) i) → (∀ i, u.wire .long (.gate x.gate i) = vector q 6 gate i) →
      (∀ i, ((x.tops i).val : Fq) = vector q 6 t.w1 i) →
      ∀ i, (t.facts.slots.map (lowPart k t h gate · i)).sum = x.line (Fips204.toMat k.group.A) u .long (.low i)) ∧
  (∀ r, (∀ i, u.wire .short (.key₁ i) = vector 1021 5 k.short[r]! i) →
    (∀ i, u.wire .short (.key₂ i) = vector 1021 6 (k.short[r]!.drop 1280) i) →
    ∀ P a b, P.width * a + b < (partShape (Script.number P)).places →
      ((shiftPart k t r (Script.number P))[P.width * a + b]! : ℕ) = x.shifts u P a b) ∧
  ∀ (z : ℕ → G.E) (m : ℕ) (y : Near) (v : List ℕ) (e : Seat Γ.σ), let (n, j) := (v.length, e.2.val)
    j < n → x.got (.plain .short (.shift e)) = (v[j]! : ℕ) →
    HoldsTables z m y n j (fun a => u.wire .two (.rows (x.owner e.1) e.1 j a)) (fun b => u.wire .two (.columns (x.owner e.1) e.1 j b))
      (u.wire .two (.lam (x.owner e.1) e.1 j)) →
    (∀ i : Fin 3, x.markPair u e i = (point z m (markSide m y v 0) (n * i + j), point z m (markSide m y v 1) (n * i + j))) ∧
      ∀ A, x.line A u .two (.mark e) = point z m (markSide m y v 2) j

open _root_.ExactSeeds Shares in
/-- **Top, Band and ζ are the parts of degree one of the model, and the dots of Fetch and Shift are its products**, in both forms of
Shift. Slot j of the test is entry
i among those in slot r of the engine, and v holds the points of the vectors e, b and l that the party gives and of the kept vector w. -/
def GivesDots : Prop := ∀ [Engine] k m (s : Script) held gate a r,
  (∀ first n T, points k m s held gate (.top a r first n) = .inl T → ∀ (R : Type) [CommRing R] (z : ℕ → R), ∀ i < n,
    point z m T i = point z m held[a]!.low.w1[r]! (first + i)) ∧
  (∀ first n M, points k m s held gate (.band first n) = .inr M → first + n ≤ s.doubts.length → ∀ i < n, M[i]! = gate[s.doubts[first + i]!]!) ∧
  (∀ (Γ : ExactSeeds.Profile) (G : Shares.Engine Γ) (x : G.Seen) (u : G.Hand) A,
    (∀ first n T z p b, points k m s held gate (.top a r first n) = .inl T → ∀ i < n,
      u.wire .two (.top x.name p b) = point z m held[a]!.low.w1[r]! (first + i) → point z m T i = x.line A u .two (.top p b)) ∧
    ∀ first n M, points k m s held gate (.band first n) = .inr M → first + n ≤ s.doubts.length →
      (∀ p, u.wire .long (.gate x.gate p) = vector q 6 gate p) → ∀ i < n, ∀ p ∈ x.doubt, p.val = s.doubts[first + i]! →
        (M[i]! : Fq) = x.line A u .long (.band p)) ∧
  ∀ (Γ : ExactSeeds.Profile) (G : Shares.Engine Γ) (x : G.Seen) (u : G.Hand) (t : Seat Γ.σ) I O Z i,
    let P := t.1
    let (part, j) := (Script.number P, t.2.val)
    let (y, cols) := (held[a]!.near part, (s.tries[a]!.facts.heldIn s.p part r).length)
    y.Fits s.p (partKind part) → (s.tries[a]!.facts.heldIn s.p part r)[i]? = some j → points k m s held gate (.inner a part r) = .inr I →
    points k m s held gate (.outer a part r) = .inr O → points k m s held gate (.masks a part r) = .inr Z → Z[i]! = y.zeta[j]! ∧
    (u.wire .short (.zeta (x.owner P) P j) = (y.zeta[j]! : ℕ) → ∀ A, x.line A u .short (.shift t) = (Z[i]! : ℕ)) ∧
    ∀ (v : Usize → ℕ → Fp) e b l w, (∀ c, v b c = (I[c]! : ℕ)) → (∀ c, v l c = (O[c]! : ℕ)) →
      (∀ c < P.width, u.wire .short (.b (x.owner P) P j c) = (y.b[P.width * j + c]! : ℕ)) →
      (∀ h < P.height, u.wire .short (.a (x.owner P) P j h) = (y.a[P.height * j + h]! : ℕ)) →
      ((∀ h < P.height, ∀ c < P.width, v e (P.width * h + c) = x.shifts u P h c) → ∀ h : Fin P.height,
        dotAt v (Script.plain e P.width) (Script.plain b P.width) ⟨1, P.height, cols, P.width⟩ (P.height * P.width) (cols * P.width)
          (h * cols + i) = x.cross u false .short (.fetch t h)) ∧
      ((∀ h : Fin P.height, v w (h * cols + i) = x.fetched u t h) →
        dotAt v (Script.plain l 0) (Script.plain w 0) ⟨cols, 1, 1, P.height⟩ (P.height * cols) (P.height * cols) i =
          x.cross u false .short (.shift t)) ∧
      ((∀ h < P.height, ∀ c < P.width, v e (P.width * h + c) = x.shifts u P h c) →
        ∑ h ∈ Finset.range P.height, (Script.plain l 0).at v (P.height * cols) cols 0 h i *
          dotAt v (Script.plain e P.width) (Script.plain b P.width) ⟨1, P.height, cols, P.width⟩ (P.height * P.width) (cols * P.width)
            (h * cols + i) = x.cross u true .short (.shift t))

end Refine.Yedoma.Sign
