import ExactSeeds.SlotBatch.Proof.Joined.PointsValue
/-! # What stands behind a batch in the books of a party -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine Rg Wire)
open SlotRuns.Engine (wires)
open Prep.Design (outWire program)

theorem length_mapM {α β : Type} (f : α → Option β) : ∀ (l : List α) (l' : List β), l.mapM f = some l' → l'.length = l.length
  | [], l', e => by simp at e; simp [e]
  | x :: l, l', e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, -, m, hm, rfl⟩ := e
    simp [length_mapM f l m hm]

variable {Γ : Profile} {G : Engine Γ}
theorem request_shape {J : Setup Γ G} {x : J.E.Name} {b : ℕ} {number : J.E.Dg → Option ℕ} {r : BatchReq Γ.N}
    (e : J.request x b number = some r) : ∃ y, J.order x = some y ∧ r.prep = J.preparers y ∧ r.gates = y.r.gates ∧
      r.attempts.length = y.r.attempts.length := by
  simp only [request, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨y, hy, l, hl, rfl⟩ := e
  exact ⟨y, hy, rfl, rfl, length_mapM _ _ _ hl⟩

variable {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {C : Finset G.H} {a : Rho × Mat} {t : Vec 6 Fq}
  {w : (J a.2).Inner (h a.2)} {φ : Flags (J a.2)} {k : Clerk J h a.2} {x : Ideal J h} {i : G.H} {p : (J a.2).Party}

theorem Beside.number (b : Beside C t w.desk k x i p) {n : ℕ} {B : (J a.2).Book} (hB : p.books[n]? = some B) :
    k.number i n = k.names.idxOf B.x := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hB
  have hn' : n < (k.books i).length := b.books.length_eq ▸ hn
  have := (List.forall₂_iff_get.1 b.books).2 n hn hn'
  simp only [Clerk.number, List.getElem?_eq_getElem hn', Option.elim]
  exact congrArg k.names.idxOf this.1

/-- The record, the batch of the ideal game and the order that belong to batch `n` of party `i`. -/
structure Behind (w : (J a.2).Inner (h a.2)) (k : Clerk J h a.2) (x : Ideal J h) (i : G.H) (n : ℕ) (B : (J a.2).Book)
    (R : (J a.2).E.Record) (T : Protocol.Batch Γ.N) (y : (J a.2).D.Order) : Prop where
  record : w.desk.state.1.records B.rid = some R ∧ R.x = B.x
  number : k.number i n = k.names.idxOf R.x
  batch : x.2.batches[k.names.idxOf R.x]? = some T ∧ T.req = onBatch (k.number i) B.req
  parse : (J a.2).X.parse B.x = some R.req
  order : (J a.2).π.get R.req.prog = some y ∧ (J a.2).order B.x = some y ∧ y.Ok ∧ program y = R.req.prog
  shape : B.req.prep = (J a.2).preparers y ∧ B.req.gates = y.r.gates ∧ B.req.attempts.length = y.r.attempts.length

theorem behind (tidy : Tidy w φ) (b : Beside C t w.desk k x i p) {n : ℕ} {B : (J a.2).Book} (hB : p.books[n]? = some B) :
    ∃ R T y, Behind w k x i n B R T y := by
  obtain ⟨-, ⟨R, hR, hx, -⟩, ⟨T, hT, hr⟩, -⟩ := b.record n B hB
  obtain ⟨_, -, e⟩ := b.usable.request n B hB
  obtain ⟨y, hy, shape⟩ := request_shape e
  have parse : (J a.2).X.parse B.x = some R.req := hx ▸ (tidy.named _ _ hR).2.1
  have get : (J a.2).π.get R.req.prog = some y := by simpa only [order, parse, Option.bind_some] using hy
  have hn : k.number i n = k.names.idxOf R.x := hx ▸ b.number hB
  exact ⟨R, T, y, ⟨hR, hx⟩, hn, ⟨hn ▸ hT, hr⟩, parse, ⟨get, hy, (J a.2).π.ok _ _ get⟩, shape⟩

/-- A batch that a party has passed went on under the digest of the pass. -/
theorem went_of_out (tidy : Tidy w φ) (b : Beside C t w.desk k x i p) {n : ℕ} {B : (J a.2).Book} (hB : p.books[n]? = some B)
    {o : (J a.2).E.Result} (ho : B.out = some o) : w.desk.went B.rid = some o.digest := by
  obtain ⟨R, _, y, hR, -, hf, -⟩ := (b.record n B hB).2.2.2.2.1 o ho
  exact ((tidy.first _ _ hR).2 _ _ hf).1

/-- A party holds true points on its sharings of the wires of a batch that gave output. -/
theorem point_true {k' : ℕ} (F : (J a.2).Fits a.2 C k') (tidy : Tidy w φ) (desks : Desks w k x) (b : Beside C t w.desk k x i p)
    (named : ∀ rid B g y, w.desk.state.1.records rid = some B → B.first = some (g, y) → ∀ l c v,
      Wire.batch c v = some (k.names.idxOf B.x) → x.1.named l c v = (J a.2).spread (fun s o => y s o ((J a.2).holder l)) c v)
    (s : Pair) (key : G.Wires) {c : Rg} {v : Wire c} {n : ℕ} (hs : Sure p.books c v) (hn : Wire.batch c v = some n) {m : G.Sl}
    (hm : Holds p.books c v m) :
    Setup.points p.books key c v m = wires (Wire.value a.2 s x.2.values) x.1.named (some i) c (onWire (k.number i) c v) m := by
  have passed : ∃ B o, p.books[n]? = some B ∧ B.out = some o := by
    have gave {P : Part} {z : Name} (g : Gave p.books P z) (e : z.1 = n) : ∃ B o, p.books[n]? = some B ∧ B.out = some o :=
      let ⟨B, hB, o, ho, _⟩ := g; ⟨B, o, e ▸ hB, ho⟩
    cases c <;> cases v <;> simp only [Wire.batch, Option.some.injEq, reduceCtorEq] at hn
    case two.top | long.kept | long.fresh | long.scaled => exact gave hs hn
    case long.gate =>
      obtain ⟨B, hB, ho, -⟩ := hs
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 ho
      exact ⟨B, o, hn ▸ hB, ho⟩
    all_goals exact gave hs.1 hn
  obtain ⟨B, o, hB, ho⟩ := passed
  obtain ⟨R, T, y, z⟩ := behind tidy b hB
  obtain ⟨R', held, pts, hR, hv, hf, hh⟩ := (b.record n B hB).2.2.2.2.1 o ho
  obtain rfl : R' = R := Option.some.inj (hR.symm.trans z.record.1)
  have req : (J a.2).π.reading.req R'.req.prog = y.r := by simp only [Prep.Design.Picker.reading, z.order.1, Option.elim]
  have agree : Agree x.2.values (k.number i n) held y.r.attempts.length := fun j => by
    obtain ⟨h1, h2, h3, h4, -, h6⟩ := (desks.values _ _ _ _ _ hR z.batch.1 hv).1 j
    rw [z.number]
    exact ⟨h1, h2, h3, h4, fun hj => h6 (by rwa [z.batch.2, onBatch, List.length_map, z.shape.2.2])⟩
  obtain ⟨u, hu, hout, hval⟩ := value_true (γ := (J a.2).π.reading.gives R'.req.prog o.shown) (books := p.books) F z.order.2.2.1
    agree (fun P j g => by
      simp only [Prep.Design.Picker.reading, z.order.1, Option.elim] at g
      exact g.1.1)
    (fun P j ⟨B', hB', o', ho', g⟩ => by
      obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
      obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
      simpa only [gives, z.parse, Option.elim] using g)
    (fun j ⟨B', hB', _, g⟩ => by
      obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
      exact z.shape.2.1 ▸ g) s c v hs hn
  obtain ⟨wire, hw⟩ := Option.ne_none_iff_exists'.1 hout
  have kept : y.slots.holds u ((J a.2).slot m) := by
    simp only [Holds, hn] at hm
    obtain ⟨B', hB', o', ho', u', hu', ne⟩ := hm
    obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
    obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
    obtain rfl : u' = u := Option.some.inj (hu'.symm.trans hu)
    by_contra no
    have none : R'.req.prog.out (ring c) (u', (J a.2).slot m) = none := by rw [← z.order.2.2.2, out_eq, if_neg no]
    exact ne (by rw [hh, none]; rfl)
  have out : R'.req.prog.out (ring c) (u, (J a.2).slot m) =
      some ⟨inSlot (G := (J a.2).E) ((J a.2).slot m) wire, some u, ∅⟩ := by
    rw [← z.order.2.2.2, out_eq, if_pos kept, hw]; rfl
  have names (l : G.H) : x.1.named l c (onWire (k.number i) c v) m =
      (J a.2).into c (pts (ring c) (u, (J a.2).slot m) ((J a.2).holder l)) := by
    rw [named _ _ _ _ hR hf l c _ (by rw [batch_on, hn, ← z.number]; rfl)]
    simp only [spread, address_on, hu, Option.elim]
  simp only [Setup.points, hn, hB, Option.bind_some, ho, Option.elim, spread, hu, hh, out, Option.map_some, wires, names, inSlot]
  rw [← hval]
  simp only [valueOf, req]
  exact into_fill F c m _ _ i
end ExactSeeds.SlotBatch.Joined.Proof
