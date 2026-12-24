import NistP.Small.Init.Sound
import NistP.Kernel.All
import NistP.Small.Prep.Control
/-! # From what new and prepare give to the answers of the six functions -/
namespace NistP.Small.Init
open Isa NistP.Edge NistP.Edge.Sym NistP.Small.Text NistP.Small.Prep
set_option maxRecDepth 20000
variable {C : Curve} {D : Dump} {X : Format C.p}

/-- The part of Strings that is about strings. -/
structure Plain (C : Curve) (ι : ℕ → List ℕ) (n : ℕ) (d k h x y r s : Bytes) (ok a : ℕ) : Prop where
  scalar : a ∈ [0, 1, 2, 5] → ι 0 = values d ∧ d.length = C.bytes
  nonce : a = 2 → ι 1 = values k ∧ k.length = C.bytes
  digest : a ∈ [2, 3, 4] → ι 2 = values h ∧ h.length = n
  point : a ∈ [1, 3, 4] → (ι 3 = values x ∧ x.length = C.bytes) ∧ ι 4 = values y ∧ y.length = C.bytes
  signature : a ∈ [3, 4] → (ι 5 = values r ∧ r.length = C.bytes) ∧ ι 6 = values s ∧ s.length = C.bytes
  bound : a ∈ [4, 5] → ι 7 = [ok]
  seed : a ∈ [1, 5] → ι 5 = values r ∧ r.length = C.bytes

def strings (D : Dump) (n : ℕ) : List Given := (List.range 8).flatMap fun h => Dump.bytesGiven (9 * h) h (if h = 2 then n else if h = 7 then 1 else D.form.size)
def tables (D : Dump) (a : ℕ) : List Given :=
  (if (tableWords D a).1 = 0 then [] else D.tablesGiven 72 (D.comb 1)) ++ Seam.publicGiven D (fun key => 72 + key * (tableWords D a).2.1) (if a = 3 then 1 else if a = 4 then 2 else 0)
def lower : Given → Given
  | .data k l h => .data k l (h - 100)
  | g => g
def isData : Given → Bool | .data .. => true | _ => false
def laid (D : Dump) : Bool :=
  [0, 1].all (fun i => (D.comb i).shape.count < 50 && (tablesGiven D i).all fun g => isData g && g.below (Seam.words D i) && 400 - 300 * i ≤ g.input && g.input < 500 - 300 * i) &&
  ((D.comb 3).shape.count ≤ 50 && tablesGiven D 3 == tablesGiven D 1 && Seam.words D 3 == Seam.words D 1) &&
  (List.range 6).all fun a => tables D a == (if a ∈ [0, 2, 5] then (tablesGiven D 1).map (shift 72) else []) ++
    (if a ∈ [3, 4] then (tablesGiven D 0).map (lower ∘ shift 72) else []) ++ if a = 4 then (tablesGiven D 0).map (shift (start D 0)) else []

theorem moved {p} {X : Format p} {g : Given} {ι ι' o w a n} {f : Given → Given} (f1 : f = id ∧ ι' g.input = ι g.input ∨ f = lower ∧ ι' (g.input - 100) = ι g.input) (c : isData g) (b : g.below n)
    (e : ∀ j < n, w.getD (a + j) 0 = o.getD j 0) (h : g.Holds X ι o) : (f (shift a g)).Holds X ι' w := by
  cases g <;> first | cases c | skip
  rename_i kind l i
  have : words w (l.map (a + ·)) = words o l := by
    simp only [words, List.map_map, Function.comp_def]
    exact List.map_congr_left fun j hj => e j (by simpa using List.all_eq_true.1 b j hj)
  rcases f1 with ⟨rfl, q⟩ | ⟨rfl, q⟩ <;> simp only [shift, lower, id, Given.Holds, this, Given.input] at h q ⊢ <;> rwa [q]

/-- STATUS: for an entry that `AnswersWith` holds of (function* with `Text.joined_f`), a call whose words hold the combs of G as new or fastp_init made them (u), and for functions 4 and 5 the tables of a key or peer that was prepared from x and y (v; a peer with the seed in r), gives Answer. -/
theorem chained_answer (c : laid D) {Y P a n head known u v ι d k h x y r s ok m args w} (ha : a < 6) (A : AnswersWith Y C D X P a n) (mk : Made C X D head known u)
    (pr : 4 ≤ a → Prepared C X D (3 * (a - 4)) x y (r.take 32) v ∧ v.getD (Seam.words D (3 * (a - 4)) + 17) 0 ≠ 0 ∧ ∀ j < Seam.words D (3 * (a - 4)), w.getD (start D (3 * (a - 4)) + j) 0 = v.getD j 0)
    (g1 : a ∈ [0, 2] → ∀ j < Seam.words D 1, w.getD (72 + j) 0 = u.getD (head.length + up (Seam.words D 0) + j) 0) (g0 : a ∈ [3, 4] → ∀ j < Seam.words D 0, w.getD (72 + j) 0 = u.getD (head.length + j) 0)
    (St : Plain C ι (min n D.form.size) d k h x y r s ok a) (gs : ∀ g ∈ strings D (min n D.form.size), g.Holds (Seam.flat X D.form.limbs) ι w)
    (ld : P.Loaded m) (I : Sym.Ins m (Text.entry D a n).objs (Text.entry D a n).params args w) (pw : ((Text.entry D a n).params.zip args).Pairwise (PairOk (Text.entry D a n))) :
    ∃ o out, Edge.Call P Y (Text.entry D a n).name args m ((Text.entry D a n).Gives m args o) ∧
      Shows X (o.getLastD 0 :: o.dropLast) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s ok a out := by
  simp only [laid, Bool.and_eq_true, List.all_eq_true, List.forall_mem_cons, decide_eq_true_eq, beq_iff_eq, List.mem_range] at c
  obtain ⟨⟨⟨⟨n0, c0⟩, ⟨n1, c1⟩, -⟩, ⟨n3, t3⟩, w3⟩, c⟩ := c
  obtain ⟨-, -, ⟨ιG, pG, tG⟩, ιS, pS, tS⟩ := mk
  obtain ⟨Q, ιK, pK⟩ : ∃ Q ιK, 4 ≤ a → Names C x y Q ∧ (if 3 * (a - 4) = 0 then HasPublic C D.consts ιK 400 Q else HasComb D.consts 3 ιK Q ∧ ιK 12 = [factorFor true (r.take 32)]) ∧ ∀ g ∈ tablesGiven D (3 * (a - 4)), g.Holds (Seam.flat X D.form.limbs) ιK v := by
    by_cases q : 4 ≤ a
    · obtain ⟨p1, p2, -⟩ := pr q
      unfold Prepared at p1
      split at p1
      · obtain ⟨-, -, -, -, Q, ιK, z⟩ := p1; exact ⟨Q, ιK, fun _ => z⟩
      · exact absurd p1.2.1 p2
    · exact ⟨C.G, ι, fun z => absurd z q⟩
  let ι' (i : ℕ) := if i < 100 then ι i else if a = 5 then ιK i else if i < 300 then ιS i else if i < 400 then ιG (i + 100) else ιK i
  have comb {κ} {P : C.Point} (e : ∀ i, 100 ≤ i → i < 200 → ι' i = κ i) : HasComb D.consts 1 κ P → HasComb D.consts 1 ι' P := fun ⟨F, t, f1, f2, f3, f4⟩ =>
    ⟨F, t, f1, f2, fun m hm => by have : m < 50 := hm.trans_le (le_trans (by unfold SmallBase.Shape.starts; split <;> simp [Dump.consts]) n1); rw [e _ (by omega) (by omega), e _ (by omega) (by omega)]; exact f3 m hm, f4⟩
  have pub {κ b} {P : C.Point} (hb : 100 ≤ b) (e : ∀ i < 100, ι' (b + i) = κ (400 + i)) : HasPublic C D.consts κ 400 P → HasPublic C D.consts ι' b P := fun ⟨t, f1, f2⟩ => ⟨t, f1, fun m hm => by
    have : m < 50 := hm.trans_le n0
    have := f2 m hm
    simp only at this ⊢
    rw [show 100 + 2 * m + (b - 100) = b + 2 * m by omega, show 101 + 2 * m + (b - 100) = b + (2 * m + 1) by omega, e _ (by omega), e _ (by omega)]
    exact ⟨(congrArg κ (by omega)).trans this.1, (congrArg κ (by omega)).trans this.2⟩⟩
  have peer (q : a = 5) : HasComb D.consts 3 (Small.laid [(12, [factorFor true r])] ι') Q := by
    subst q
    obtain ⟨⟨F, t, f1, f2, f3, f4⟩, e⟩ : HasComb D.consts 3 ιK Q ∧ ιK 12 = [factorFor true (r.take 32)] := (pK (by decide)).2.1
    refine ⟨F, t, f1, f2, fun m hm => ?_, (show [factorFor true r] = _ by simp only [factorFor, List.take_take, Nat.min_self] at e ⊢; exact e.symm).trans f4⟩
    simp only [Small.laid, List.lookup, show ∀ j, (100 + j == 12) = false from fun j => by simp; omega, show ∀ j, (101 + j == 12) = false from fun j => by simp; omega, Option.getD_none, ι',
      if_neg (show ¬ 100 + 2 * m < 100 by omega), if_neg (show ¬ 101 + 2 * m < 100 by omega), if_true]
    exact f3 m hm
  have dr (l : List W) (a b) : (l.drop a).getD b 0 = l.getD (a + b) 0 := by simp
  refine A ι' d k h x y r s ok ⟨St.scalar, St.nonce, St.digest, St.point, St.signature, St.bound,
    fun q => comb (fun i h1 h2 => by simp only [ι']; rw [if_neg (by omega), if_neg (by simp at q; omega), if_pos (by omega)]) pS,
    fun q => pub (by decide) (fun i hi => by simp only [ι']; rw [if_neg (by omega), if_neg (by simp at q; omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega) pG,
    fun q _ => ⟨Q, (pK (by omega)).1, pub (by decide) (fun i hi => by simp only [ι']; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]) (by simpa [q] using (pK (by omega)).2.1)⟩,
    fun q _ => ⟨Q, (pK (by omega)).1, peer q⟩, St.seed⟩ m args w ld I pw fun g hg => ?_
  rw [show givenOver D a (min n D.form.size) = strings D (min n D.form.size) ++ tables D a from List.append_assoc .., c a ha] at hg
  simp only [List.mem_append] at hg
  rcases hg with hg | (hg | hg) | hg
  · have := gs g hg
    simp only [strings, Dump.bytesGiven, List.mem_flatMap, List.mem_map, List.mem_range] at hg
    obtain ⟨i, hi, j, -, rfl⟩ := hg
    simpa only [Given.Holds, ι', if_pos (show i < 100 by omega)] using this
  all_goals split at hg <;> [skip; cases hg]
  all_goals rename_i q; obtain ⟨g, hm, rfl⟩ := List.mem_map.1 hg
  · obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := c1 g hm
    by_cases z : a = 5
    · subst z
      exact moved (f := id) (.inl ⟨rfl, by simp only [ι']; rw [if_neg (by omega), if_pos trivial]⟩) b1 b2 (fun j hj => (pr (by decide)).2.2 j (w3 ▸ hj)) ((pK (by decide)).2.2 g (t3 ▸ hm))
    · exact moved (f := id) (.inl ⟨rfl, by simp only [ι']; rw [if_neg (by omega), if_neg z, if_pos (by omega)]⟩) b1 b2 (fun j hj => (g1 (by simp at q ⊢; omega) j hj).trans (dr ..).symm) (tS g hm)
  · obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := c0 g hm
    exact moved (f := lower) (.inr ⟨rfl, by simp only [ι']; rw [if_neg (by omega), if_neg (by simp at q; omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega⟩) b1 b2
      (fun j hj => (g0 q j hj).trans (dr ..).symm) (tG g hm)
  · obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := c0 g hm
    subst q
    exact moved (f := id) (.inl ⟨rfl, by simp only [ι']; rw [if_neg (by omega), if_neg (by decide), if_neg (by omega), if_neg (by omega)]⟩) b1 b2 (pr (by decide)).2.2 ((pK (by decide)).2.2 g hm)

theorem fields_eq {f g : ℕ → List ℕ} : ∀ {n w}, Fields w ((List.range n).map fun j => (8, f j)) → Fields w ((List.range n).map fun j => (8, g j)) → ∀ j < n, f j = g j := by
  intro n
  induction n generalizing f g with
  | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro w a b j hj
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Fields] at a b
    cases j with
    | zero => exact a.1.trans b.1.symm
    | succ j => exact ih (f := fun j => f (j + 1)) (g := fun j => g (j + 1)) a.2 b.2 j (by omega)

theorem same_seed {v w : List W} {n ι} {r sd : Bytes} (lr : 32 ≤ r.length) (ls : sd.length = 32) (e : ∀ j < 4, w.getD (45 + j) 0 = v.getD (n + j) 0) {size} (hs : 32 ≤ size)
    (a : ∀ g ∈ Dump.bytesGiven 45 5 size, g.Holds (Seam.flat X D.form.limbs) ι w) (i5 : ι 5 = values r) (b : ∀ g ∈ Dump.bytesGiven n 5 32, g.Holds X (fun _ => values sd) v) : r.take 32 = sd := by
  simp only [Dump.bytesGiven, List.forall_mem_map, List.mem_range, Given.Holds, i5] at a b
  refine List.ext_getElem (by simp [ls]; omega) fun j h1 h2 => ?_
  have hj : j < 32 := ls ▸ h2
  have a := a (j / 8) (by unfold cellsOf; omega)
  have b := b (j / 8) (by unfold cellsOf; omega)
  rw [e _ (by omega), show min 8 (size - 8 * (j / 8)) = 8 by omega] at a
  rw [show min 8 (32 - 8 * (j / 8)) = 8 by omega] at b
  have q := fields_eq a b (j % 8) (Nat.mod_lt _ (by decide))
  simp only [show 8 * (j / 8) + j % 8 = j by omega, values, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem (show j < r.length by omega), Option.map_some, Option.getD_some,
    List.cons.injEq, and_true] at q
  rw [List.getElem_take]; exact UInt8.toNat_inj.1 q

/-- STATUS: the same, where a peer was prepared with any seed and the call finds the four words that prepare kept in place of r. -/
theorem chained_kept (c : laid D) {Y P a n head known u v ι d k h x y r s sd ok m args w} (ha : a < 6) (A : AnswersWith Y C D X P a n) (mk : Made C X D head known u) (ls : sd.length = 32) (hs : 32 ≤ C.bytes ∧ D.form.size = C.bytes)
    (pr : 4 ≤ a → Prepared C X D (3 * (a - 4)) x y sd v ∧ v.getD (Seam.words D (3 * (a - 4)) + 17) 0 ≠ 0 ∧ (∀ j < Seam.words D (3 * (a - 4)), w.getD (start D (3 * (a - 4)) + j) 0 = v.getD j 0) ∧
      (a = 5 → ∀ j < 4, w.getD (45 + j) 0 = v.getD (Seam.words D 3 + j) 0))
    (g1 : a ∈ [0, 2] → ∀ j < Seam.words D 1, w.getD (72 + j) 0 = u.getD (head.length + up (Seam.words D 0) + j) 0) (g0 : a ∈ [3, 4] → ∀ j < Seam.words D 0, w.getD (72 + j) 0 = u.getD (head.length + j) 0)
    (St : Plain C ι (min n D.form.size) d k h x y r s ok a) (gs : ∀ g ∈ strings D (min n D.form.size), g.Holds (Seam.flat X D.form.limbs) ι w)
    (ld : P.Loaded m) (I : Sym.Ins m (Text.entry D a n).objs (Text.entry D a n).params args w) (pw : ((Text.entry D a n).params.zip args).Pairwise (PairOk (Text.entry D a n))) :
    ∃ o out, Edge.Call P Y (Text.entry D a n).name args m ((Text.entry D a n).Gives m args o) ∧
      Shows X (o.getLastD 0 :: o.dropLast) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s ok a out := by
  refine chained_answer c ha A mk (fun q => ⟨?_, (pr q).2.1, (pr q).2.2.1⟩) g1 g0 St gs ld I pw
  obtain ⟨p1, p2, -, p4⟩ := pr q
  obtain rfl | rfl : a = 4 ∨ a = 5 := by omega
  · simpa [Prepared] using p1
  · have e := St.seed (by decide)
    have : r.take 32 = sd := by
      have p := p1
      unfold Prepared at p
      split at p
      · exact same_seed (X := X) (D := D) (by omega) ls (p4 rfl) (size := D.form.size) (by omega) (fun g hg => gs g (List.mem_flatMap.2 ⟨5, by decide, hg⟩)) e.1 (p.2.2.2.1 (by decide))
      · exact absurd p.2.1 p2
    rwa [this]

/-- STATUS: the premise on the dump holds for the eleven fields in assembly, whatever the constants. -/
theorem all_laid : ∀ D ∈ dumps, ∀ k, laid { D with constants := k } = true :=
  fun D h _ => List.all_eq_true.1 (show List.all _ laid by kernel_decide) D h

end NistP.Small.Init
