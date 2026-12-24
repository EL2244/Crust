import Refine.FrazilRobust.Statement.Sums
import Refine.FrazilRobust.Proof.List.Keeps
import Refine.FrazilRobust.Witness.Met
import Refine.Frazil.Proof.Honest.Coins
import Refine.Frazil.Witness.Honest
/-! # The terms of honest signers add up -/
noncomputable section
namespace Refine.FrazilRobust.Adding
open Aeneas Aeneas.Std Rust frazil_robust Refine.Frazil Classical Polynomial
open Refine.SeedEngine hiding Fp Six inSix pointP sixBytes sixCoeffs
open Refine.SeedEngine.Large (P Fp Six inSix pointP sixBytes sixCoeffs)
open frazil.key (Group)
open seed_engine.keys (Keys)
open Common (Bytes)
open Refine.Frazil.Honest hiding Team
open Refine.FrazilRobust.Proof.Lists
open Refine.Frazil.Proof.Lists (pure_ok)

/-! ## Pads -/
theorem padded_at {h : holder.Holder} {o : Opened} {kind i : ℕ} {x y : Both} (e : o.padded h kind i x = some y) (hx : if OverP kind then x.k = [] else x.p = []) (n : ℕ) :
    let w l := (drawnAs (o.pads h kind i l) kind (x.k.length + x.p.length)).getD default
    (n < x.k.length → y.k[n]! = x.k[n]! + ((o.others h).map fun l => signed (decide (h.keys.me.val < l)) (w l).k[n]!).sum) ∧
    (n < x.p.length → y.p[n]! = x.p[n]! + ((o.others h).map fun l => signed (decide (h.keys.me.val < l)) (w l).p[n]!).sum) := by
  unfold Opened.padded at e
  generalize o.others h = L at e
  induction L generalizing x with
  | nil => cases e; simp
  | cons a L ih =>
    rw [List.foldlM_cons] at e
    obtain ⟨z, u, v⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨w, s, rfl⟩ := Option.map_eq_some_iff.1 u
    have len := drawnAs_length s
    have lk : (List.zipWith (· + ·) x.k w.k).length = x.k.length := by split at hx <;> simp_all
    have lp : (List.zipWith (fun a₁ b => if h.keys.me.val < a then a₁ + b else a₁ - b) x.p w.p).length = x.p.length := by split at hx <;> simp_all
    obtain ⟨a1, a2⟩ := ih (by split <;> simp_all) v
    dsimp only at a1 a2
    rw [lk, lp] at a1 a2
    refine ⟨fun c => ?_, fun c => ?_⟩
    · have c' : n < w.k.length := by rw [List.length_zipWith] at lk; omega
      rw [a1 c, List.map_cons, List.sum_cons]
      dsimp only
      rw [s, Option.getD_some, signed_K, getElem!_pos _ n (lk ▸ c), List.getElem_zipWith, getElem!_pos x.k n c,
        getElem!_pos w.k n c', add_assoc]
    · have c' : n < w.p.length := by rw [List.length_zipWith] at lp; omega
      rw [a2 c, List.map_cons, List.sum_cons]
      dsimp only
      rw [s, Option.getD_some, getElem!_pos _ n (lp ▸ c), List.getElem_zipWith, getElem!_pos x.p n c,
        getElem!_pos w.p n c', ← add_assoc]
      congr 1
      by_cases q : h.keys.me.val < a <;> simp [signed, q, sub_eq_add_neg]

theorem seed_held {all : Keys} {k : ℕ → Keys} (h : Dealt all k) {j a : ℕ} (hj : j < all.terms.n.val) (ha : a < (k j).sets.val.length) :
    (keyList (k j).seeds)[a]! = (keyList all.seeds)[(nats all.sets.val).idxOf (nats (k j).sets.val)[a]!]! := by
  obtain ⟨fit, -, -, -, sub⟩ := h.held j hj
  have h1 : a < (nats (k j).sets.val).length := by simpa [nats] using ha
  have h2 : a < (keyList (k j).seeds).length := by simpa [keyList, fit.seeds] using ha
  have m : ((nats (k j).sets.val)[a], (keyList (k j).seeds)[a]) ∈ (nats all.sets.val).zip (keyList all.seeds) :=
    sub (by rw [← List.getElem_zip (h := by simp only [List.length_zip]; omega)]; exact List.getElem_mem _)
  obtain ⟨b, hb, e⟩ := List.getElem_of_mem m
  rw [List.getElem_zip, Prod.mk.injEq] at e
  simp only [List.length_zip, lt_min_iff] at hb
  rw [getElem!_pos (nats (k j).sets.val) a h1, ← e.1, List.Nodup.idxOf_getElem (h.sets ▸ sets_nodup ..), getElem!_pos (keyList (k j).seeds) a h2,
    getElem!_pos (keyList all.seeds) b hb.2, e.2]
theorem missing {all : Keys} {k : ℕ → Keys} (h : Dealt all k) (kid : Bytes) {j B : ℕ} (hj : j < all.terms.n.val) (hB : B.testBit j) :
    SeedEngineFirm.overMissing (k j) kid B (fun _ => 1) = ∑ U ∈ (sets all.terms.n.val all.terms.f.val 0).toFinset.filter (· &&& B = 0),
      SeedEngineFirm.keyPiece (bytes all.«name».val) kid (keyList all.seeds)[(nats all.sets.val).idxOf U]! U B := by
  obtain ⟨fit, t, nm, me, -⟩ := h.held j hj
  have e : (nats (k j).sets.val).toFinset.filter (· &&& B = 0) = (sets all.terms.n.val all.terms.f.val 0).toFinset.filter (· &&& B = 0) := by
    ext U
    simp only [fit.sets, t, me, Finset.mem_filter, List.mem_toFinset, mem_sets, avoid, Nat.and_zero]
    refine ⟨by tauto, fun c => ⟨⟨c.1.1, c.1.2.1, ?_⟩, c.2⟩⟩
    have := congrArg (Nat.testBit · j) c.2
    simpa [hB] using this
  rw [← e, ← sum_places (fit.sets ▸ sets_nodup ..) _ fun U =>
    SeedEngineFirm.keyPiece (bytes all.«name».val) kid (keyList all.seeds)[(nats all.sets.val).idxOf U]! U B, SeedEngineFirm.overMissing, nats_length]
  exact Finset.sum_congr rfl fun a ha => by rw [one_mul, nm, seed_held h hj (Finset.mem_range.1 (Finset.mem_filter.1 ha).1)]

variable {g : Group} {all : Keys} {y : Tale} {h : ℕ → holder.Holder} {o : ℕ → Opened} (T : Team g all y h o)
include T
theorem n_eq : all.terms.n.val = g.profile.n.val := by rw [T.row.2.1]
theorem lt {j : ℕ} (hj : j ∈ members y.signers) : j < all.terms.n.val := n_eq T ▸ member_lt T.signers.2 hj
theorem me {j : ℕ} (hj : j ∈ members y.signers) : (h j).keys.me.val = j := (T.keys.held j (lt T hj)).2.2.2.1
theorem terms {j : ℕ} (hj : j ∈ members y.signers) : (h j).keys.terms = all.terms := (T.keys.held j (lt T hj)).2.1
theorem sub : members y.signers ⊆ members (2 ^ all.terms.n.val - 1) := fun j hj => by
  have := lt T hj
  rw [SeedEngine.Proof.mem_members, Nat.testBit_two_pow_sub_one]
  exact ⟨(SeedEngine.Proof.mem_members.1 hj).1, by simpa using this⟩
theorem value {R : Type} [CommRing R] {π : ℕ → R} {z b : R} {e : ℕ} {x v} (hx : Honest.Apart π b g.profile.n.val) (he : e ≤ 2 * g.profile.f.val)
    (hy : Shares π z e y.signers x v) : ∑ j ∈ members y.signers, weight π z y.signers j * x j = v :=
  hy.interp hx T.signers.2 (by
    have := T.signers.1; have := T.row.1.sizes.2.1
    rw [← Frazil.Proof.rising_toFinset, List.toFinset_card_of_nodup (Frazil.Proof.rising_nodup _)]; unfold card at *; omega)
theorem layer_symm {j l : ℕ} (hj : j ∈ members y.signers) (hl : l ∈ members y.signers) : Opened.layer (h j) l = Opened.layer (h l) j := by
  by_cases c : j = l
  · rw [c]
  have a := lt T hj; have b := lt T hl
  have bit {j l : ℕ} (c : j ≠ l) : (2 ^ j + 2 ^ l).testBit j := by
    rcases Nat.lt_or_gt_of_ne c with q | q
    · rw [add_comm, Nat.testBit_two_pow_add_gt q, Nat.testBit_two_pow_self]
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_two_pow_of_ne q.ne]; rfl
  simp only [Opened.layer, layersOf, SeedEngineFirm.byPair, terms T hj, terms T hl, me T hj, me T hl, (T.own j hj).1, (T.own l hl).1, a, b, List.length_map,
    List.length_range, getElem!_pos, List.getElem_map, List.getElem_range, Nat.testBit_two_pow_sub_one, decide_true, ne_eq, c, Ne.symm c,
    not_false_eq_true, and_self, if_true, SeedEngineFirm.setKey]
  rw [missing T.keys _ a (bit c), missing T.keys _ b (bit (Ne.symm c)), add_comm (2 ^ l)]
/-- The pads drop out of the sums. -/
theorem sums {o' : ℕ → Opened} (ho : ∀ j ∈ members y.signers, (o' j).tale = y) {kind i a b : ℕ} {x z : ℕ → Both}
    (e : ∀ j ∈ members y.signers, (o' j).padded (h j) kind i (x j) = some (z j) ∧ (x j).k.length = a ∧ (x j).p.length = b)
    (hx : if OverP kind then a = 0 else b = 0) (n : ℕ) : let S := members y.signers
    (n < a → ∑ j ∈ S, (z j).k[n]! = ∑ j ∈ S, (x j).k[n]!) ∧ (n < b → ∑ j ∈ S, (z j).p[n]! = ∑ j ∈ S, (x j).p[n]!) := by
  let w j l := (drawnAs (padsOf (Opened.layer (h j) l) (bytes g.kid.val) y.d kind i j l) kind (a + b)).getD default
  have sym (j) (hj : j ∈ members y.signers) (l) (hl : l ∈ members y.signers) : w j l = w l j := by
    simp only [w, padsOf, layer_symm T hj hl, min_comm j l, max_comm j l]
  have at' (j) (hj : j ∈ members y.signers) := padded_at (e j hj).1 (by
    obtain ⟨-, u, v⟩ := e j hj
    split <;> rename_i q <;> simp only [q, if_true, if_false] at hx <;> exact List.eq_nil_of_length_eq_zero (by omega)) n
  have oth (j) (hj : j ∈ members y.signers) : (o' j).others (h j) = (rising y.signers).filter (· ≠ j) := by
    rw [Opened.others, ho j hj, me T hj, (Frazil.Proof.rising_nodup _).erase_eq_filter]
    exact List.filter_congr fun x _ => by by_cases q : x = j <;> simp [q]
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [← add_zero (∑ j ∈ _, (x j).k[n]!), ← cancel y.signers (fun j l => (w j l).k[n]!) fun j hj l hl => by rw [sym j hj l hl], ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(at' j hj).1 ((e j hj).2.1 ▸ c), oth j hj]
    simp only [Opened.pads, (e j hj).2.1, (e j hj).2.2, ho j hj, me T hj, (T.own j hj).1, w]
  · rw [← add_zero (∑ j ∈ _, (x j).p[n]!), ← cancel y.signers (fun j l => (w j l).p[n]!) fun j hj l hl => by rw [sym j hj l hl], ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(at' j hj).2 ((e j hj).2.2 ▸ c), oth j hj]
    simp only [Opened.pads, (e j hj).2.1, (e j hj).2.2, ho j hj, me T hj, (T.own j hj).1, w]

/-! ## Shared values -/
variable (aes : Cipher)
theorem sharesK (b block owner : ℕ) {slot : ℕ} (hs : slot < g.profile.slots.val) :
    Shares (pointE (deg g.profile)) (slotK g.profile slot) g.profile.f.val y.signers (fun j => wishK aes (h j).keys y.sources (b, block, slot, owner))
      (y.wholeK aes all b block owner) := by
  unfold wishK Tale.wholeK onSource
  rcases y.sources[b]? with _ | s
  · exact Shares.const ..
  have := (form_shares aes (digest "frazil/pieces" (bytes s.rid.val)) (kAt aes all.terms.long block) owner T.keys
    (n_eq T ▸ apartE T.row.1.tabled hs)).subset (sub T)
  rw [T.row.2.2.1] at this
  refine this.congr (fun j hj => ?_) (by simp only [Option.elim_some]; rw [Source.ownK, pieceK_eq, ofBatch])
  simp only [Option.elim_some]
  rw [Source.pointK, Source.overK, unsigned (T.keys.held j (lt T hj)).1, pieceK_eq, Source.deg, ofBatch]
  simp only [terms T hj, T.row.2.deg, T.row.2.slot]
theorem sharesSix (b block slot owner : ℕ) :
    Shares (inSix <| pointP ·) 0 g.profile.f.val y.signers (fun j => wishSix aes (h j).keys y.sources (b, block, slot, owner)) (y.wholeSix aes all b block owner) := by
  unfold wishSix Tale.wholeSix onSource
  rcases y.sources[b]? with _ | s
  · exact Shares.const ..
  have := (form_shares aes (digest "frazil/pieces" (bytes s.rid.val)) (sixAt aes all.terms.long block) owner T.keys
    (n_eq T ▸ apartSix T.row.1.tabled)).subset (sub T)
  rw [T.row.2.2.1] at this
  refine this.congr (fun j hj => ?_) (by simp only [Option.elim_some]; rw [Source.ownSix, pieceSix_eq, ofBatch])
  simp only [Option.elim_some]
  rw [Source.pointSix, Source.overSix, unsigned (T.keys.held j (lt T hj)).1, pieceSix_eq, ofBatch]
  simp only [terms T hj]
theorem ownK (b block : ℕ) {l : ℕ} (hl : l ∈ members y.signers) :
    onSource aes (h l).keys y.sources b (·.ownK block (2 ^ l)) = y.wholeK aes all b block (2 ^ l) := by
  unfold Tale.wholeK onSource
  rcases y.sources[b]? with _ | s
  · simp only [Option.elim_none]
  simp only [Option.elim_some]
  rw [Source.ownK, Source.ownK, pieceK_eq, pieceK_eq, ofBatch, ofBatch]
  simp only [terms T hl]
  exact total_own aes _ (kAt aes all.terms.long block) T.keys (lt T hl)
theorem ownSix (b block : ℕ) {l : ℕ} (hl : l ∈ members y.signers) :
    onSource aes (h l).keys y.sources b (·.ownSix block (2 ^ l)) = y.wholeSix aes all b block (2 ^ l) := by
  unfold Tale.wholeSix onSource
  rcases y.sources[b]? with _ | s
  · simp only [Option.elim_none]
  simp only [Option.elim_some]
  rw [Source.ownSix, Source.ownSix, pieceSix_eq, pieceSix_eq, ofBatch, ofBatch]
  simp only [terms T hl]
  exact total_own aes _ (sixAt aes all.terms.long block) T.keys (lt T hl)
omit aes in
theorem weightK_eq {j : ℕ} (hj : j ∈ members y.signers) {o' : Opened} (e : o'.tale = y) (slot : ℕ) :
    o'.weightK (h j) slot = weight (pointE (deg g.profile)) (slotK g.profile slot) y.signers j := by
  simp only [Opened.weightK, e, me T hj, terms T hj, T.row.2.deg, T.row.2.slot]
omit aes in
theorem weightSix {j : ℕ} (hj : j ∈ members y.signers) : inSix ((o j).weightP (h j)) = weight (inSix <| pointP ·) 0 y.signers j := by
  let φ : Fp →+* Six := AdjoinRoot.of (X ^ 6 - C 31 : Fp[X])
  simp only [Opened.weightP, (T.own j hj).2, me T hj, weight]
  refine (map_prod φ _ _).trans (Finset.prod_congr rfl fun l hl => ?_)
  obtain ⟨ne, hl⟩ := Finset.mem_erase.1 hl
  obtain ⟨u, hu⟩ := (apartP T.row.1.tabled j (n_eq T ▸ lt T hj)).2 l (n_eq T ▸ lt T hl) ne
  rw [map_mul, map_sub, map_zero, show inSix (pointP j) - inSix (pointP l) = φ (pointP j - pointP l) from (map_sub φ _ _).symm, ← hu, Ring.inverse_unit]
  exact congrArg _ (Ring.inverse_unit (Units.map φ.toMonoidHom u)).symm
omit T

theorem coinSums : CoinSums := by
  intro aes g all y h o z T S κ key
  have s0 : 0 < g.profile.slots.val := by have := T.row.1.numbers; omega
  have ap := apartE T.row.1.tabled s0
  have sh (block owner : ℕ) := sharesK T aes y.coin.1 block owner s0
  refine ⟨fun μ coin l n e => ?_, fun e => ?_⟩
  · have e' (j) (hj : j ∈ S) := Option.map_eq_some_iff.1 (e j hj)
    choose! x hx using e'
    refine ⟨fun j hj => by rw [← (hx j hj).2]; exact ⟨rfl, by simp only [Opened.show', me T hj, ownK T aes _ _ hj]; rfl⟩, fun j => (x j).k, fun j hj => ?_, fun c hc => ?_⟩
    · obtain ⟨l1, l2⟩ := padded_length (hx j hj).1 (by simp [OverP])
      rw [← (hx j hj).2]
      exact ⟨by simp [Opened.show', Both.bytes, List.eq_nil_of_length_eq_zero l2], l1⟩
    · rw [(sums T (a := 2) (b := 0) (fun _ _ => rfl) (fun j hj => ⟨(hx j hj).1, rfl, rfl⟩) (by simp [OverP]) c).1 hc]
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (value T ap (by omega) (sh (coinAt y.coin.2 + 2 * c) 0))
      have wk (o' : Opened) (q : o'.tale = y) := weightK_eq T hj q 0
      interval_cases c <;> exact (congrArg _ (wk _ rfl)).trans (mul_comm _ _)
  · intro gap
    have e' (j) (hj : j ∈ S) := (e j hj).2
    simp only [Opened.coinKeys, tmap_eq, tbind_ok, pure_ok, drawn_ok] at e'
    choose! x hx using e'
    refine ⟨fun j => (x j).k, fun j hj => ?_, fun r l hl => ?_⟩
    · obtain ⟨l1, l2⟩ := padded_length (hx j hj).1 (by simp [OverP])
      rw [(hx j hj).2]
      exact ⟨by simp [Opened.show', Both.bytes, List.eq_nil_of_length_eq_zero l2], by simpa [(T.own j hj).1] using l1⟩
    · have hr : r < g.profile.t.val := by rw [← T.signers.1]; exact (List.getElem?_eq_some_iff.1 hl).1
      rw [(sums T (a := g.profile.t.val) (b := 0) (fun j hj => (T.own j hj).2) (fun j hj => ⟨(hx j hj).1, by simp [(T.own j hj).1], rfl⟩) (by simp [OverP]) r).1 hr]
      have sg (c : ℕ) := (sh (coinAt y.coin.2 + 2 * c) 0).add (Shares.const _ _ _ _ (kOf ((y.shown.drop (32 * c)).take 32)))
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (value T ap (by omega) (((sh (coinKeyAt y.coin.2 l + 2 * 0) (2 ^ l)).mono (Nat.le_add_left _ _)).add
        (((sh (coinKeyAt y.coin.2 l + 2 * 1) 0).mul (sg 0)).add ((sh (coinKeyAt y.coin.2 l + 2 * 2) 0).mul (sg 1)))))
      have gt (c : ℕ) (hc : c < 3) := gates_get (y.kappa aes (h j).keys 0) (y.kappa aes (h j).keys 1) (fun l => (List.range 3).map fun n =>
        y.ofCoin aes (h j).keys (coinKeyAt y.coin.2 l + 2 * n) (if n = 0 then 2 ^ l else 0)) (by simp) _ r c hc l hl
      have g0 := gt 0 (by omega); have g1 := gt 1 (by omega); have g2 := gt 2 (by omega)
      rw [getElem!_pos _ r (by simpa [(T.own j hj).1] using hr), List.getElem_map, List.getElem_range, weightK_eq T hj (T.own j hj).2, (e j hj).1, (T.own j hj).2,
        mul_comm]
      simp only [List.getD_eq_getElem?_getD, Tale.gates, show 3 + 3 * r = 2 + 3 * r + 1 by omega, show 4 + 3 * r = 2 + 3 * r + 2 by omega]
      rw [show 2 + 3 * r = 2 + 3 * r + 0 from rfl, g0, g1, g2]
      rfl

theorem numberSums : NumberSums := by
  intro aes g all y h o z v a T S f shared
  let φ : Fp →+* Six := AdjoinRoot.of (X ^ 6 - C 31 : Fp[X])
  have ap := apartSix T.row.1.tabled
  have up {i} (s : shared i) : Shares (inSix <| pointP ·) 0 f y.signers (fun j => inSix (((o j).numbers[i]! : ℕ) : Fp)) (inSix (v i)) := by
    have := Shares.map φ s; rwa [map_zero] at this
  refine ⟨fun c hs e => ?_, fun hs e => ?_⟩
  · have one (j) (hj : j ∈ S) : ∃ t : List Both, (z j).2 = pack 49 ((t.flatMap (·.p)).map fun x => (sixCoeffs x)[0]!) ∧ List.Forall₂ (fun n x =>
        (o j).padded (h j) 4 n ⟨[], [inSix ((o j).weightP (h j) * ((o j).numbers[n]! : ℕ))]⟩ = some x) (List.range' a c) t := by
      have e := e j hj
      simp only [Opened.masks, tbind_ok, pure_ok] at e
      obtain ⟨t, et, q⟩ := e
      refine ⟨t, by rw [q], ?_⟩
      clear q
      generalize List.range' a c = L at et
      induction L generalizing t with
      | nil => cases pure_ok.1 et; exact .nil
      | cons n L ih =>
        simp only [List.mapM_cons, tbind_ok, pure_ok, drawn_ok] at et
        obtain ⟨u, eu, w, ew, rfl⟩ := et
        exact .cons eu (ih _ ew)
    choose! t ht using one
    have len (j) (hj : j ∈ S) : (t j).length = c := by simpa using (ht j hj).2.length_eq.symm
    have each (j) (hj : j ∈ S) (n) (hn : n < c) : (o j).padded (h j) 4 (a + n) ⟨[], [inSix ((o j).weightP (h j) * ((o j).numbers[a + n]! : ℕ))]⟩ = some (t j)[n]! := by
      have := (List.forall₂_iff_get.1 (ht j hj).2).2 n (by simpa using hn) (len j hj ▸ hn)
      simpa [getElem!_pos (t j) n (len j hj ▸ hn)] using this
    have flat (j) (hj : j ∈ S) : (t j).flatMap (·.p) = (t j).map (·.p[0]!) := by
      rw [List.map_eq_flatMap]
      refine List.flatMap_congr fun x hx => ?_
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
      have := (padded_length (each j hj n (len j hj ▸ hn)) (by simp [OverP])).2
      rw [getElem!_pos (t j) n hn] at this
      obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 this
      simp [hu]
    refine ⟨fun j => (t j).map (·.p[0]!), fun j hj => ⟨by rw [(ht j hj).1, flat j hj], by simp [len j hj]⟩, fun n hn => ?_⟩
    have := (sums T (a := 0) (b := 1) (z := fun j => (t j)[n]!) (fun j hj => (T.own j hj).2) (fun j hj => ⟨each j hj n hn, rfl, rfl⟩) (by simp [OverP]) 0).2 one_pos
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (this.trans (Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (value T ap (by omega) (up (hs n hn)))))
    · simp [getElem!_pos, len j hj, hn]
    · rw [← weightSix T hj]; exact map_mul φ _ _
  · intro G key blind
    have e' (j) (hj : j ∈ S) := (e j hj).2
    simp only [Opened.keepers, tbind_ok, pure_ok, drawn_ok] at e'
    choose! x hx using e'
    have mem {l} (hl : l ∈ G) : l ∈ S := mem_iff.1 (List.mem_of_mem_take hl)
    refine ⟨fun l hl => ?_, fun j => (x j).p, fun j hj => ?_, fun r l hl => ?_⟩
    · rw [(hx l (mem hl)).2]
      simp only [(T.own l (mem hl)).1, (T.own l (mem hl)).2, me T (mem hl), (e l (mem hl)).1, ownSix T aes _ _ (mem hl)]
      exact if_pos hl
    · obtain ⟨l1, l2⟩ := padded_length (hx j hj).1 (by simp [OverP])
      rw [(hx j hj).2]
      exact ⟨by simp [Both.bytes, List.eq_nil_of_length_eq_zero l1, (T.own j hj).2, me T hj, (e j hj).1],
        by simpa [(T.own j hj).1, (T.own j hj).2, G, f] using l2⟩
    · have hr : r < G.length := (List.getElem?_eq_some_iff.1 hl).1
      have el : G[r] = l := (List.getElem?_eq_some_iff.1 hl).2
      rw [(sums T (kind := 2) (i := a) (a := 0) (b := G.length) (fun j hj => (T.own j hj).2)
        (fun j hj => ⟨(e j hj).1 ▸ (hx j hj).1, rfl, by simp [(T.own j hj).1, (T.own j hj).2, G, f]⟩) (by simp [OverP]) r).2 hr]
      have sm := Shares.list_sum (List.range' a (y.numbers.length - a)) fun i hi => (sharesSix T aes y.seats[i]!.kit.1 (keeperBlindAt y.seats[i]!.kit.2 l) 0 0).mul
        ((up (hs i (List.mem_range'_1.1 hi).1 (by have := List.mem_range'_1.1 hi; omega))).sub (Shares.const _ _ _ _ (inSix (y.numbers[i]! : ℕ))))
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) ((value T ap (by omega)
        (((sharesSix T aes y.seats[a]!.kit.1 (keeperKeyAt y.seats[a]!.kit.2 l) 0 (2 ^ l)).mono (Nat.le_add_left _ _)).add sm)).trans ?_)
      · simp only [(T.own j hj).1, (T.own j hj).2]
        rw [getElem!_pos _ r (by rw [List.length_map]; exact hr), List.getElem_map, weightSix T hj, mul_comm]
        simp only [Tale.keeperKey, Tale.keeperBlind, show ∀ a b : Fp, inSix (a - b) = inSix a - inSix b from map_sub φ]
        rw [show (List.take (g.profile.f.val + 1) (rising y.signers))[r] = l from el]
      · simp only [key, blind, show ∀ a b : Fp, inSix (a - b) = inSix a - inSix b from map_sub φ]

theorem bodySums : BodySums := by
  intro aes g all y h o m z kit b i T S p seed hs hb e
  let term j : List K := (rising y.signers).map fun l =>
    (y.seed aes (h j).keys i l 0 + inE (deg p) (nats (kit j).bits.val)[y.cell p i]! * y.seed aes (h j).keys i l 1) * (o j).weightK (h j) (y.slot i)
  have e' (j) (hj : j ∈ S) : ∃ (w : List ℕ) (x : Both), (o j).padded (h j) 3 i ⟨term j, []⟩ = some x ∧
      z j = ({ o j with chain := chainRejected (o j).chain (kBytes (seed j 0)), bodies := (o j).bodies ++ [⟨(o j).chain, kBytes (seed j 0 + seed j 1), x.k, w, [], false⟩] },
        tagOf y.d i j 0 (kBytes (seed j 0)) ++ tagOf y.d i j 1 (kBytes (seed j 0 + seed j 1)) ++
          wrapped y.d i (o j).chain (x.bytes ++ locked y.d i j (kBytes (seed j 0 + seed j 1)) (pack 23 (Opened.bundled p j w)))) := by
    obtain ⟨e1, e2, e3⟩ := e j hj
    simp only [Opened.body, tbind_ok, pure_ok, drawn_ok, must_ok, e1, (T.own j hj).1, (T.own j hj).2, me T hj, ownK T aes _ _ hj] at e3
    obtain ⟨a, -, k, hk, x, hx, q⟩ := e3
    rw [hk] at e2
    have e2 : k.1.1 = kit j := Option.some.inj e2
    rw [e2] at hx
    exact ⟨_, x, hx, by rw [q]; simp only [seed, p, (T.own j hj).2]; rfl⟩
  choose! w x hx using e'
  have len (j) (hj : j ∈ S) := padded_length (hx j hj).1 (by simp [OverP])
  have tl : (rising y.signers).length = p.t.val := T.signers.1
  refine ⟨fun j => ⟨(o j).chain, kBytes (seed j 0 + seed j 1), (x j).k, w j, [], false⟩, fun j hj => ?_, fun r l hl => ?_⟩
  · rw [(hx j hj).2]
    exact ⟨rfl, rfl, by simpa [term, tl] using (len j hj).1, rfl, by simp [Both.bytes, List.eq_nil_of_length_eq_zero (len j hj).2]⟩
  · have hr : r < (rising y.signers).length := (List.getElem?_eq_some_iff.1 hl).1
    have el : (rising y.signers)[r] = l := (List.getElem?_eq_some_iff.1 hl).2
    have := (sums T (a := (rising y.signers).length) (b := 0) (fun j hj => (T.own j hj).2) (fun j hj => ⟨(hx j hj).1, by simp [term], rfl⟩) (by simp [OverP]) r).1 hr
    have sh (n : ℕ) := sharesK T aes y.seats[i]!.kit.1 (seedAt y.seats[i]!.kit.2 l + 2 * n) (2 ^ l) hs
    refine this.trans (Eq.trans (Finset.sum_congr rfl fun j hj => ?_)
      (value T (apartE T.row.1.tabled hs) (two_mul _).ge (((sh 0).mono (Nat.le_add_left _ _)).add (hb.mul (sh 1)))))
    simp only [term]
    rw [getElem!_pos _ r (by simpa using hr), List.getElem_map, weightK_eq T hj (T.own j hj).2, el, mul_comm]
    rfl

theorem teamMet : TeamMet := by
  intro W p hp
  obtain ⟨x, -, row⟩ := Proof.holder_met W p hp
  obtain ⟨all, k, dealt, terms⟩ := Frazil.Witness.dealt_met _ (Proof.valid_met hp (Array.repeat 64#usize 0#u8))
  have sz := hp.numbers
  have lt : 2 ^ p.t.val - 1 < 2 ^ p.n.val := (Nat.sub_lt (Nat.two_pow_pos _) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨x.share.group, all, .empty (2 ^ p.t.val - 1), fun j => { x with keys := k j },
    fun _ => ⟨([], 0), [], false, 0, .empty (2 ^ p.t.val - 1), [], [], [], [], [], [], [], none, 0⟩,
    ⟨⟨row ▸ hp, by rw [terms, row]; exact ⟨rfl, rfl, rfl⟩⟩, dealt, ⟨?_, row ▸ lt⟩, fun _ _ => ⟨rfl, rfl⟩⟩, row⟩
  have := Frazil.Proof.rising_everyone (p := { p with n := p.t }) (by show p.t.val ≤ 32; omega)
  rw [row, card, show (Tale.empty (2 ^ p.t.val - 1)).signers = everyone { p with n := p.t } from rfl, this, List.length_range]

theorem summed_holds : Summed := ⟨coinSums, numberSums, bodySums, teamMet⟩

end Refine.FrazilRobust.Adding
