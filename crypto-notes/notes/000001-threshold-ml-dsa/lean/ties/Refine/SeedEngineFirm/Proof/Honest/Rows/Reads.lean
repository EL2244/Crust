import Refine.SeedEngineFirm.Proof.Honest.Rows.Terms
import Refine.SeedEngineFirm.Proof.Honest.Track.Base
/-! # Each vector of a message reads back -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing)
open Vectors (IsBundle Pointed)
variable {R : Type} [CommRing R] {aes : Cipher} {k : keys.Keys} {P : Plan} {x : Mem} {hd : ℕ → Vec} {l : Load} {j r p c m : ℕ} {ring : Ring} {views : List Bytes}

theorem cut_flat {L : List Load} {f : Load → Bytes} (h : ∀ a ∈ L, (f a).length = if a.senders.testBit j then a.bytes else 0) (rest : Bytes) (i : ℕ) :
    (L.flatMap f ++ rest).drop (loadAt L i j) = (L.drop i).flatMap f ++ rest := by
  have : ((L.take i).flatMap f).length = loadAt L i j := by
    have : ∀ a ∈ L.take i, _ := fun a ha => h a (List.mem_of_mem_take ha)
    unfold loadAt
    generalize L.take i = K at this
    induction K with
    | nil => rfl
    | cons a K ih =>
      rw [List.flatMap_cons, List.length_append, this a (by simp), ih fun b hb => this b (by simp [hb]), List.filter_cons]
      split <;> simp
  conv_lhs => rw [← List.take_append_drop i L, List.flatMap_append, List.append_assoc, List.take_append_drop, List.drop_left' this]
/-- The rings of checks in a run. -/
def Told (ring : Ring) : Prop := ring = .K ∨ ring = .F ∨ ring = .P26 ∨ ∃ n, ring = .L n ∧ 1 ≤ n.val ∧ n.val ≤ 22
theorem told_test (F : FirmOk P) {z} (h : IsRing P z) : Told (testAt P z.1 z.2).ring := by
  have := Track.rules F (h.test F)
  rcases (h.test F).rules with q | q | q | ⟨-, q⟩ <;> rw [q.ring] at this ⊢
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr ⟨_, rfl, this.2.1, this.1.trans_le F.rings.1⟩))]
theorem Told.free (h : Told ring) : Pair.Free ring ∧ ring ≠ .Residue ∧ ring ≠ .Short := by
  rcases h with rfl | rfl | rfl | ⟨n, rfl, a, b⟩ <;> simp [Pair.Free, ShortRing, *]
  omega
theorem Told.whole (h : Told ring) : IsWholeRing ring := by rcases h with rfl | rfl | rfl | ⟨n, rfl, -⟩ <;> simp [IsWholeRing]
theorem Told.word (h : Told ring) (u : Vec) : (narrowed ring (wholeOf m ring c u)).Has ring c := by
  rcases h with rfl | rfl | rfl | ⟨n, rfl, -⟩
  exacts [⟨rfl, by simp [narrowed, wholeOf, Vec.ks]⟩, ⟨rfl, by simp [narrowed, wholeOf, wholeF, Vec.fs]⟩, ⟨rfl, by simp [narrowed, wholeOf, pList, Vec.ts]⟩,
    two_has _ (by simp [wholeOf, Vec.ls])]
theorem Told.scale {t : keys.Terms} (h : Told ring) (v : Valid t) {U} (hU : U < 2 ^ t.n.val) (hj : U.testBit j) (u : Vec) :
    weighedWord t ring c U j u = (narrowed ring (wholeOf (degreeOf t) ring c u)).scale (weightsAt t U j 0) := by
  rcases h with rfl | rfl | rfl | ⟨n, rfl, a, b⟩
  iterate 3 rfl
  have hm := (degree_of v).1
  have lt {l} (hl : U.testBit l) : l < t.n.val := by
    by_contra c
    simp [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt c)))] at hl
  have e : down (show n.val ≤ 32 by omega) (weightZ t 32 U j 0) = weightZ t n.val U j 0 := by
    rw [weightZ, map_weight _ (y := pointZ (degreeOf t) n.val) (fun l => by rw [pointZ, digits_map, down_zeta hm a, pointZ]) _ _ _ fun l hl =>
      Wide.apartZ v (by omega) (lt hj) (lt (Finset.mem_filter.1 (Finset.mem_of_mem_erase hl)).2) (Finset.ne_of_mem_erase hl).symm]
    simp [weightZ, slotZ]
  simp only [weighedWord, narrowed, wholeOf, Vec.scale, Vec.ls, List.map_map]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp, ← down_eq (show n.val ≤ 32 by omega), map_mul]
  exact congrArg (· * _) e
theorem aft_has {t : Test} (h : Told t.ring) {τ l σ} (e : Aft P t x τ l = some σ) (y : Mem) : (σ.values P t y l j).Has t.ring (2 * blocks t l - 2) ∧
    (∀ s, (σ.left P y s).Has t.ring 1) ∧ ∀ g w, (σ.total P t y j g w).Has t.ring 1 := by
  unfold Aft at e
  rcases h with q | q | q | ⟨n, q, -⟩ <;> rw [q] at e ⊢ <;> obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.1 e
  iterate 3 exact ⟨⟨rfl, (List.length_map _).trans List.length_range⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  exact ⟨two_has _ ((List.length_map _).trans List.length_range), fun _ => two_has _ rfl, fun _ _ => two_has _ rfl⟩
theorem Handing.has (F : FirmOk P) {v} (h : Handing P x views j p v) : v.Has (step P p).ring (cnt P p) ∧ Told (step P p).ring := by
  obtain ⟨c, i, l, σ, T, h⟩ := h
  have o := told_test F T.1
  have I := T.1.test F
  obtain ⟨a1, a2, -⟩ := aft_has (j := j) o T.2.2.2.2.2 x
  rcases h with ⟨b, rfl, rfl⟩ | ⟨a, ha, rfl, -, rfl⟩
  · obtain ⟨⟨-, -, e1, e2⟩, -⟩ := (I.levels l ((Safe.test_facts I).2.1 ▸ b)).1
    rw [cnt, e1, e2]; exact ⟨a1, o⟩
  · obtain ⟨⟨-, -, e1, e2⟩, -⟩ := (I.lasts a ha).1
    rw [cnt, e1, e2]; exact ⟨a2 _, o⟩
theorem has_cancel {a T : Vec} (h : a.Has ring c) (h' : T.Has ring c) : a.add (T.add a).neg = T.neg := by
  cases ring <;> obtain ⟨e1, l1⟩ := h <;> obtain ⟨e2, l2⟩ := h' <;> rw [e1, e2] <;> simp only [Vec.add, Vec.neg, map_readAt_self] <;>
    exact congrArg _ (List.ext_getElem (by simp [l1, l2]) fun _ _ _ => by simp)
theorem pointed_run (F : FirmOk P) (run : P.run = true) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) (n : ¬ IsWholeRing l.ring) :
    Pointed (deg P) l ∧ ∀ n, l.ring = .Z n → n.val = 17 ∧ l.Packed := by
  have hm : 0 < deg P := by have := F.toFramed.deg_bounds; omega
  rcases load_run F run h1 h2 hl with ⟨s, most, B, ⟨ne, -⟩, -⟩ | ⟨p, hp, pk, a1, -, -, a3, h⟩
  · obtain ⟨a, b⟩ := B.room hm
    refine ⟨⟨B.ring, a.trans_lt B.full.2, ?_⟩, fun n e => ⟨?_, _, B.carry⟩⟩
    · rw [B.bytes]; split <;> simp_all
    · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ ne
      exact (((online_of F run).places _ (B.places u hu).1).2 n ((B.places u hu).2.1.trans e)).2.1
  have lt := ((F.mem_places h1 h2).1 hp).1
  have nz (n) : (step P p).ring ≠ .Z n := fun e => by simpa [pk] using (((online_of F run).places p lt).2 n e).1
  have lane : LaneRing (step P p).ring := by
    have := (F.places _ (step_mem lt)).1
    rw [a1] at n
    generalize (step P p).ring = q at *
    cases q <;> simp_all [FirmRing, PlainRing, ShortRing, IsWholeRing, LaneRing]
  have c := (F.steps p lt).2.2.1
  have u := (Vectors.upto_le (a := (step P p).count.val) hm).2
  rw [← a1] at lane nz a3 h
  refine ⟨⟨.inl lane, by rcases lane with e | e | e <;> simp only [a3, e, wordCount] <;> omega, ?_⟩, fun n e => absurd e (nz n)⟩
  rcases h with ⟨b, -, -, q⟩ | ⟨-, -, -, q⟩
  · rw [q, a3, a1, ((online_of F run).bare p b).2.2.1]; simp [wordCount]
  · rw [q, a3]
    rcases lane with e | e | e <;> simp [e, wordCount, ringBytes, Nat.mul_comm]
/-- The weighted word of a vector that is not whole. -/
def wordPart (P : Plan) (l : Load) (j : ℕ) (w : ℕ → Vec) : Vec := l.word.elim (.zero l.ring l.count) fun n =>
  narrowed l.ring (if l.Plain then (w n).scale (factorOf P l j 0) else w n)
theorem words_at {i a} (h1 : 1 ≤ r) (hi : i < (loads P r).length) (e : (loads P r)[i]!.word = some a) : (wordsAt aes k P views j r)[a]! =
    wordOf aes k (wordLabel views[0]! r views[r - 1]!) (preparers P) (asks P r) a j ∧
      (asks P r)[a]! = askFor (loads P r)[i]!.ring (loads P r)[i]!.count (loads P r)[i]!.slots := by
  obtain ⟨a1, a2⟩ := Message.worded_at h1 hi e
  have lt : a < (asks P r).length := by simp [asks]; omega
  exact ⟨by simp [wordsAt, lt, a1], by rw [← a2, bang lt, bang a1]; exact List.getElem_append_left a1⟩
section
variable (W : Words64) (F : FirmOk P) (run : P.run = true) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {i : ℕ} (hi : i < (loads P r).length) (el : (loads P r)[i]! = l)
  (sd : l.senders.testBit j) (kt : k.terms = P.terms) {w : ℕ → Vec} (hw : w = fun n => wordOf aes k (wordLabel views[0]! r views[r - 1]!) (preparers P) (asks P r) n j)
include W F run h1 h2 hi el sd kt hw
/-- A vector of points is the term plus the word. -/
theorem flat_reads (A : Point (deg P) l.ring R) (n : ¬ IsWholeRing l.ring) (f : ∀ a ∈ l.places P, (step P a.1).form.isSome) {T : ℕ → R} (hT : A.At l.count (termAll P x.points l j) T) (mem : ∀ i, T i ∈ A.S) :
    ∃ V, A.At l.count (wordPart P l j w) V ∧ let b := vecOf P x.points hd j (wordsAt aes k P views j r) l
      b.length = l.bytes ∧ ∃ v, takeBundle (deg P) l b = some v ∧ A.At l.count v fun i => T i + V i := by
  have hl : l ∈ loads P r := el ▸ bang_mem hi
  obtain ⟨pt, z⟩ := pointed_run F run h1 h2 hl n
  have word {a} (e : l.word = some a) := words_at (aes := aes) (k := k) (views := views) (j := j) h1 hi (el ▸ e)
  have fact {a} (e : l.word = some a) := A.word aes k (wordLabel views[0]! r views[r - 1]!) (preparers P) (asks P r) a j l.count l.slots (by rw [kt]; rfl)
    (el ▸ (word e).2) (by have := pt.count; rw [umax W]; rw [cap_eq] at this; omega)
  suffices ∃ V v, A.At l.count (wordPart P l j w) V ∧ (∀ i < l.count, V i ∈ A.S) ∧ (A.At l.count v fun i => T i + V i) ∧
      vecOf P x.points hd j (wordsAt aes k P views j r) l = putPoints (deg P) l.ring v by
    obtain ⟨V, v, a, b, c, e⟩ := this
    obtain ⟨q1, q2⟩ := A.round l pt rfl v _ c fun i hi => add_mem (mem i) (b i hi)
    exact ⟨V, a, e ▸ q2, v, e ▸ q1, c⟩
  subst hw
  unfold termAll at hT
  unfold vecOf wordPart hiddenOf
  rw [if_pos sd]
  rcases load_run F run h1 h2 hl with ⟨s, most, B, -, q⟩ | ⟨p, hp, pk, a1, a2, -, a3, ⟨b, c, q, -⟩ | ⟨-, c, q, -⟩⟩
  · obtain ⟨a, q⟩ := Option.isSome_iff_exists.1 q
    obtain ⟨⟨V, v1, v2⟩, v3⟩ := fact q
    have np : ¬ l.Plain := fun ⟨_, e⟩ => nomatch B.carry.symm.trans e
    simp only [B.carry, q, Option.elim, np, if_false, (word q).1] at hT ⊢
    exact ⟨V, _, v1, v2, v3 _ hT.has ▸ hT.add v1, rfl⟩
  · simp only [c, q, Option.elim] at hT ⊢
    exact ⟨_, _, Lane.at_zero, fun _ _ => zero_mem _, hT.congr fun _ _ => (add_zero _).symm, rfl⟩
  obtain ⟨a, q⟩ := Option.isSome_iff_exists.1 q
  obtain ⟨⟨V, v1, v2⟩, -⟩ := fact q
  have np : ¬ l.Packed := fun ⟨_, e⟩ => nomatch c.symm.trans e
  have nz := A.narrow fun n e => np (z n e).2
  simp only [c, q, Option.elim, show l.Plain from ⟨_, c⟩, if_true, (word q).1, nz, factorOf, np, if_false] at hT v1 ⊢
  refine ⟨_, _, v1.scale _, fun i hi => mul_mem (A.weight_mem rfl ..) (v2 i hi), hT.add (v1.scale _), ?_⟩
  split
  · rfl
  · rename_i nb
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (f (p, _, _) (by rw [Load.places, c]; exact List.mem_singleton_self _))
    have m : masked x.points (step P p) (hd p) = masked x.points (step P p) .none := by simp only [masked, hf, Option.elim]
    rcases pt.ring with (e | e | e) | ⟨n, e, -⟩
    exacts [absurd e nb, by simp only [partOf, termOf, c, term, further, ← a1, e, m, reduceCtorEq, if_false]; rfl,
      by simp only [partOf, termOf, c, term, further, ← a1, e, m, reduceCtorEq, if_false]; rfl, absurd (z n e).2 np]
omit W kt in
/-- A vector of whole values is the weighted value less the mask, plus the word. -/
theorem whole_reads (T : Typed P x.points) (n : IsWholeRing l.ring) (t : ∀ a ∈ l.places P, (∀ u ∈ wiresOf (step P a.1), (x.points u).There) ∧
    ((step P a.1).form = none → Handing P x views j a.1 (hd a.1))) : ∃ p a, l.places P = [(p, (step P p).slot.val, 0)] ∧ l.word = some a ∧
      Handing P x views j p (hd p) ∧ let b := vecOf P x.points hd j (wordsAt aes k P views j r) l
      let u := weighedWord P.terms l.ring (cnt P p) l.senders j (w a)
      let y := (masked x.points (step P p) (hd p)).scale (weightsAt P.terms (step P p).senders.val j (step P p).slot.val)
      b.length = l.bytes ∧ decode l.ring (cnt P p) b = some (y.add u) ∧ u.Has l.ring (cnt P p) ∧ y.Has l.ring (cnt P p) := by
  have hl : l ∈ loads P r := el ▸ bang_mem hi
  have O := online_of F run
  rcases load_run F run h1 h2 hl with ⟨s, most, B, -⟩ | ⟨p, hp, pk, a1, a2, -, a3, ⟨b, -⟩ | ⟨-, c, q, by'⟩⟩
  · rcases B.ring with (e | e | e) | ⟨_, e, -⟩ <;> simp [e, IsWholeRing] at n
  · simp [a1, (O.bare p b).2.2.1, IsWholeRing] at n
  obtain ⟨a, q⟩ := Option.isSome_iff_exists.1 q
  have lt := ((F.mem_places h1 h2).1 hp).1
  have ⟨_, _, _, _, _, _, sub, _, _, _, pa, _, ma, _⟩ := F.steps p lt
  have nf : (step P p).form = none := Option.eq_none_iff_forall_not_mem.2 fun f hf => ((O.places p lt).1.2.2.1 f hf).2 (by
    have := (F.places _ (step_mem lt)).1
    rw [a1] at n
    generalize (step P p).ring = q at *
    cases q <;> simp_all [FirmRing, PlainRing, ShortRing, IsWholeRing, WholeRing, Full.Whole])
  have pl : l.places P = [(p, (step P p).slot.val, 0)] := by rw [Load.places, c]
  obtain ⟨t1, t2⟩ := t _ (pl ▸ List.mem_singleton_self _)
  obtain ⟨v1, o⟩ := (t2 nf).has F
  rw [← a1] at v1 o
  have U : l.senders < 2 ^ P.terms.n.val := a2 ▸ sub ▸ Nat.and_lt_two_pow _ (Nat.right_le_or.trans_lt F.parties.1 |> fun _ => Nat.left_le_or.trans_lt F.parties.1)
  have y : ((masked x.points (step P p) (hd p)).scale (weightsAt P.terms (step P p).senders.val j (step P p).slot.val)).Has l.ring (cnt P p) := by
    refine .scale ?_ _
    simp only [masked, nf, Option.elim_none]
    cases e : (step P p).mask with
    | none => exact v1
    | some u => exact v1.add (a1 ▸ T.has F (ma u e).1 (t1 _ (by simp [wiresOf, nats, e])) fun n z => by simp [a1, z, IsWholeRing] at *).neg
  have np : (step P p).parts.val = [] := List.eq_nil_iff_forall_not_mem.2 fun u hu => by simpa [nf] using (pa.2 u hu).2.2.1
  have nb : l.ring ≠ .Bit := fun e => by simp [e, IsWholeRing] at n
  have e : vecOf P x.points hd j (wordsAt aes k P views j r) l = encode (deg P) l.ring (((masked x.points (step P p) (hd p)).scale
      (weightsAt P.terms (step P p).senders.val j (step P p).slot.val)).add (weighedWord P.terms l.ring (cnt P p) l.senders j (w a))) := by
    simp only [vecOf, sd, if_true, c, nb, if_false, q, Option.elim, partOf, np, List.foldl_nil, term, ← a1, hw, o.scale F.terms U sd,
      (words_at (aes := aes) (k := k) (views := views) (j := j) h1 hi (el ▸ q)).1]
    rcases o with e | e | e | ⟨_, e, -⟩ <;> rw [e] <;> rfl
  have u : (weighedWord P.terms l.ring (cnt P p) l.senders j (w a)).Has l.ring (cnt P p) := o.scale F.terms U sd _ ▸ (o.word _).scale _
  obtain ⟨r1, r2⟩ := free_round F.toFramed.degree o.free.1 (y.add u)
  exact ⟨p, a, pl, q, t2 nf, by rw [e, r2, by', ← a1, if_neg nb]; rfl, e ▸ r1, u, y⟩
end

end Refine.SeedEngineFirm.Honest.Rows
