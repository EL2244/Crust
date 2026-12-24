import Refine.SeedEngineFirm.Witness.Plans.Base
import Refine.SeedEngineFirm.Witness.Keys.Crews
import Refine.SeedEngineFirm.Witness.Sheets.Weight
import Refine.SeedEngine.Proof.Fields
import Refine.SeedEngine.Witness.Run
/-! # Four holders and a shadow with a row in K and a star with one point -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Sheets
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most wire one addNode addShown bare addStep addLine told head vec_val word_val opening)
open Full (mapM_cons' mapM_nil' lone)
open Met.Plans Honest Prove Polynomial
open Common (Bytes)

def single (a : K) (b : Lam 17) : Book := { Book.empty with k := ⟨[a], [], [], [0], []⟩, stars := [⟨4, [b], [], []⟩] }
theorem sizes (a b) : (single a b).sizes = [[1, 0, 0], [0, 0, 0], [0, 0, 0], [1, 0, 0], [0, 0, 0], [0, 0, 0]] := by simp [single, Book.empty, Book.sizes]
theorem ok (a b) : (single a b).Ok ∧ (single a b).Closed :=
  ⟨⟨by simp [single, Book.empty, Rows.Ok, cap], by simp [single, Book.empty, Star.Ok, Degree, cap], by rw [sizes]; simp [single, Book.empty, cap]⟩,
    by simp [single, Book.empty, Book.Closed, Rows.Closed, Rows.start]⟩
theorem zero_iff {a b} : (single a b).Zero ↔ a = 0 ∧ b = 0 := by simp [single, Book.empty, Book.Zero, Rows.Zero, Rows.value, Rows.start, Star.value]
theorem adds : (single 1 131071).add (single 1 1) = single 0 0 := by
  have : (131071 : Lam 17) + 1 = 0 := by rw [← SeedEngine.Proof.two_pow_L (n := 17) le_rfl]; norm_num
  simp [single, Book.empty, Book.add, Rows.add, Star.add, this, CharTwo.add_self_eq_zero]
theorem enters (a b s e) : (single a b).enter s e = single a b := by simp [single, Book.empty, Book.enter, Rows.enter]
theorem inner (a b) : (single a b).shortInner = [] ∧ (single a b).inner = ⟨[], [], [], [], [], []⟩ := ⟨rfl, rfl⟩
/-- The point of a holder is minus one, and that of the shadow is one. -/
def page (owner : Option (Bytes × ℕ)) (n : ℕ) : Page := ⟨four, 0, owner, single 1 n, []⟩
theorem room (o n) : (page o n).Room 0 := ⟨valid, by rw [SeedEngineFirm.entries, page, sizes]; simp [single, Book.empty], by simp [page]⟩
theorem sheet (keys : Option keys.Keys) (n : U64) : ∃ a, IsSheet a (page (ownerOf keys) n.val) := by
  let none' {T : Type} : check.prove.Rows T := ⟨vec [], vec [], vec [], vec [], vec []⟩
  refine ⟨⟨four, 0#usize, keys.map fun k => (k.«name», k.me), ⟨⟨vec [k.K.ONE], vec [0#usize], vec [], vec [], vec []⟩, none', none', none', none', none',
    vec [⟨⟨4#usize, 3#u8⟩, vec [n, 0#u64, 0#u64, 0#u64], vec [], vec []⟩], vec [], 0#usize, vec []⟩, vec [], 0#u64⟩,
    ⟨rfl, rfl, by cases keys <;> rfl, by simp [page]⟩, ⟨?_, ?_, ?_⟩, (ok ..).1, (ok ..).2, by simp [page, single, deg4]⟩ <;>
    simp [page, single, Book.empty, IsRows, Field.Are, none', vec_val, fieldK, nats, Prove.IsStar, IsSmall, Degree, lowTerms, Prove.Points, pointsZ, along,
      Finset.sum_range_succ]
theorem lie (t ring n A v) : Lie t ring n A fun _ => v := by
  have {R : Type} [CommRing R] (x : ℕ → R) (l : List R) : SeedEngineFirm.OnCurve x t.f.val n A fun _ => l := fun i _ => ⟨C (l.getD i 0), by simp, by simp⟩
  cases ring <;> exact this _ _
def flat : Shape := ⟨[0, 0, 0, 0, 0, 0, 0], [[], [], [], [], [], []], [0, 3]⟩
theorem shaped (a b) : shapeOf (single a b) = some flat := by simp [shapeOf, Book.blocks, sizes, List.range_succ, flat, show (single a b).shorts = 0 from rfl]
theorem lift_ok {α : Type} (a : α) : (liftM (Except.ok a : Except Abort α) : Tried α) = pure a := rfl
theorem no_bytes {β : Type → Type} {f : ∀ {R : Type} [CommRing R], Check.Checks R → ℕ → β R → List R} {x : Six β}
    (h : f Check.checkK 0 x.k = [] ∧ f Check.checkF 1 x.f = [] ∧ f Check.checkP 2 x.p = [] ∧ f (overTwo 17).toChecks 3 x.a = [] ∧
      f (overTwo 22).toChecks 4 x.b = [] ∧ f Check.checkLarge 5 x.g = []) : bytesOf f x = [] := by
  simp only [bytesOf, inTurn, asList, h]
  simp [encode, Check.checkK, Check.checkF, Check.checkP, Check.checkLarge, fieldL, Vec.ks, Vec.fs, Vec.ts, Vec.ls, Vec.large6s, pack, Bind.bind, Pure.pure, le]
theorem weigh_eq (a b t x) : ∃ c n, (single a b).weigh t 0 x = some (c, n, [(SeedEngineFirm.drawn 17 t 1 32).getD 0 0]) ∧ c.k.xw = [] ∧ c.a.xw = [] := by
  simp [Book.weigh, Book.drawn, Book.more, single, Book.empty, Check.checkK, Check.checkF, Check.checkP, Check.checkLarge, fieldL, manyBelowQ,
    manyBelowP, Large.manyBelowP, Book.ended, Rows.weigh, Rows.start, Star.weigh, Book.zetas]
theorem weighs (a b h x) : ∃ c, weighed (single a b) h x = pure c ∧ c.k.xw = [] ∧ c.a.xw = [] := by
  obtain ⟨c, n, e, z⟩ := weigh_eq a b (coinsAfter h) (sixOf x)
  exact ⟨c, by rw [weighed, e]; rfl, z⟩
theorem ends (x s h f) {c : Six Check.Parts} (e : c.k.xw = [] ∧ c.a.xw = []) : ∃ b, deltas flat x s h f c = pure b := by
  simp [deltas, inTurn, flat, delta, e]
  exact ⟨_, rfl⟩
theorem tail (o n) : ∃ b, tailOf kid [] (page o n) flat [] = pure b := by
  have l : flat.levels = 0 := rfl
  have v : ∃ all, (flat.parts.zip (cutParts flat.parts [])).mapM (fun a => vectorsIn (inputRings.zip a.1) a.2) = some all := by
    simp [Shape.parts, flat, Shape.levels, cutParts, inputRings, accountRings, vectorsIn, decode, unpackS, unpack, unpackRing, Large.unpackP, number, split,
      Option.filter]
  obtain ⟨all, v⟩ := v
  simp only [tailOf, v, show (page o n).book = single 1 n from rfl, enters, l, List.range_zero, List.foldlM_nil, orElse]
  obtain ⟨c, hc, x⟩ := weighs 1 n (List.scanl nextDigest (statementOf kid [] (page o n)) (cutParts flat.parts [])).tail[0]! fun i => .zero accountRings[i]! 1
  simp only [hc, lift_ok, pure_bind]
  exact (ends _ _ _ _ x).elim fun b hb => ⟨_, by rw [hb, pure_bind]⟩
theorem proves (aes) {k : keys.Keys} (m : k.me.val = 0) : ∃ z, (proved aes k kid [] (page (ownerOf (some k)) 131071) (page none 1)).run = some (.ok z) := by
  have s (o) : (shapeOf (page o 131071).book).filter (fun _ => (page o 131071).owner = o ∧ (page o 131071).j = k.me.val ∧ (page none 1).j = (page o 131071).j ∧
      (page none 1).owner = none ∧ (page o 131071).book.shape = (page none 1).book.shape ∧ (page o 131071).named = (page none 1).named ∧
      ([] : Bytes).length ≤ 2 ^ 18) = some flat := by
    simp [page, shaped, m]
    rfl
  obtain ⟨b, hb⟩ := tail none 1
  simp only [proved, s, orElse, lift_ok, pure_bind]
  simp only [page, Nat.cast_ofNat, Nat.cast_one, adds, enters, inner, show flat.levels = 0 from rfl, List.range_zero, List.foldlM_nil] at hb ⊢
  rw [if_neg (by simp [zero_iff]), no_bytes (by simp), show ∀ l, encode 2 .Short (.ten (List.zipWith (· - ·) [] l)) = [] by simp [encode, Vec.ss, pack, le]]
  obtain ⟨c, hc, -⟩ := weighs 0 0 _ _
  rw [hc]
  simp only [pure_bind]
  rw [no_bytes (by simp [flat]), List.append_nil, List.append_nil, hb]
  exact ⟨_, rfl⟩
theorem constants : constantBytes (page none 1).book = values := by
  have c (i) (hi : i < 4) : (coordsZ 4 17 1)[i]! = if i = 0 then 1 else 0 := by
    have := SeedEngine.Proof.coordsZ_along (m := 4) (.inr (.inl rfl)) (n := 17) (by norm_num) (fun i => if i = 0 then 1 else 0) hi
    rw [SeedEngine.Proof.along_const _ (by norm_num), Nat.cast_one] at this
    rw [this]; split <;> rfl
  have k := SeedEngine.Proof.Rings.kBytes_digits (n := 1) (by norm_num)
  rw [SeedEngine.Proof.digits_one] at k
  simp only [constantBytes, page, single, Book.empty, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.append_nil, Nat.cast_one, c 0 (by omega), c 1 (by omega), c 2 (by omega), c 3 (by omega)]
  simp [encode, Check.checkK, Check.checkF, Check.checkP, Check.checkLarge, fieldL, Vec.ks, Vec.fs, Vec.ts, Vec.ls, Vec.large6s, k, values,
    show ∀ w, pack w [] = [] by simp [pack, le]]
theorem units (message) : StarUnits kid [] (page none 1) message := by
  intro s hs c hc
  obtain rfl : flat = s := Option.some.inj ((shaped ..).symm.trans hs)
  obtain ⟨_, _, e, -⟩ := weigh_eq 1 (1 : ℕ) (coinsAfter (nextDigest (statementOf kid [] (page none 1)) [])) ⟨[], [], [], [], [], []⟩
  obtain rfl := Option.some.inj (e.symm.trans (by simpa [flat, partBytes, inputRings, accountRings, ringBytes, page] using hc))
  simpa using good_weight (p := page none 1) rfl rfl constants
theorem sheets : ∃ aes t setup seed k kid case p shadow j z, Lawful aes ∧ Staffed t (everyone t) ∧ OneSetup t setup seed (everyone t) k ∧ j < t.n.val ∧
    Hands t (everyone t) p ∧ (∀ l < t.n.val, (p l).owner = ownerOf (some (k l)) ∧ (p l).j = j ∧ (p l).named = shadow.named ∧
      OnKeys (k l) (p l) ∧ ∃ a, IsSheet a (p l)) ∧ OnKeys (k j) shadow ∧ (∃ a, IsSheet a shadow) ∧ Clear (p j).book shadow.book ∧
    ¬ shadow.book.Zero ∧ shadow.book.stars ≠ [] ∧ (proved aes (k j) kid case (p j) shadow).run = some (.ok z) ∧ StarUnits kid case shadow z.1 := by
  have s : Staffed four (everyone four) := ⟨valid, rfl, rfl, by decide, by decide⟩
  obtain ⟨setup, seed, k, h, -⟩ := Keys.crewsMet.1 four _ s
  have m (l) (hl : l < 4) := h.2 l (by revert l; decide)
  obtain ⟨z, hz⟩ := proves default (m 0 (by omega)).2.2.1
  exact ⟨default, four, setup, seed, k, kid, [], fun l => page (ownerOf (some (k l))) 131071, page none 1, 0, z, Batch.Witness.aligned _, s, h, by decide,
    ⟨fun _ _ => ⟨(ok ..).1, (ok ..).2, fun _ _ => ⟨rfl, rfl, rfl⟩⟩, fun i _ _ _ _ => lie _ _ _ _ ((Honest.cells (single 1 (131071 : ℕ))).getD i (.K, .none)).2⟩,
    fun l hl => ⟨rfl, rfl, rfl, ⟨(m l hl).1, (m l hl).2.1.symm, room ..⟩, sheet _ 131071#u64⟩, ⟨(m 0 (by omega)).1, (m 0 (by omega)).2.1.symm, room ..⟩,
    sheet none 1#u64, ⟨(ok ..).1, (ok ..).2, (ok ..).1, (ok ..).2, ⟨rfl, rfl, rfl⟩, by simp [page, adds, enters, zero_iff]⟩, by simp [page, zero_iff],
    by simp [page, single], hz, units _⟩

end Refine.SeedEngineFirm.Met.Sheets
