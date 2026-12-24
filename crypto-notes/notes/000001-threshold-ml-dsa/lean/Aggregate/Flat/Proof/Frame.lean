import Aggregate.Decoder.Proof.Decode
import Aggregate.Flat.Proof.Run
import Aggregate.Outer.Proof.Built
import Aggregate.Outer.Proof.Named
open Aggregate.Iop.Fields Aggregate.Iop.MessageClaim

/-! # The flat check in the game of chained rounds and Merkle trees -/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Reader
open Aggregate.Iop.Fields (K E2 E4)
open Common (Bytes)
open Fips204 (real)

theorem front_sound (hR : RingSound) (hL : LinkSound) (hB : BooleanSound) : FrontSound := by
  intro P T hP hn
  by_cases h : ∃ j < P.s, ¬ P.Ring j (slotOf P.n T j)
  · refine Doomed.bind (fun o ho => Doomed.bind (fun l hl => hB P l T hP fun a => hl a.1)
      (hL P o _ hP (by_contra fun a => ho fun b => (a b).elim) fun a => ho fun _ => a)) (hR P _ hP h)
  · refine Doomed.bind (fun o _ => Doomed.bind (fun l _ => hB P l T hP fun a => hn fun j hj =>
      ⟨(a.2 j hj).1, (a.2 j hj).2, by_contra fun b => h ⟨j, hj, b⟩⟩) (doomed_of_false _ _)) (doomed_of_false _ _)

/-! ## The rules of the game -/

/-- The rounds of each system take their steps, and keep a false claim false. -/
def Suite.Sound (Z : Suite) : Prop := ∀ x ∈ Z.systems, ∀ l m, Follows (Z.front x.1 x.2 l m) (Z.steps x.2) ∧
  ∀ W, ¬ Z.holds x.1 x.2 l m W →
    Doomed κ (fun o => ∑ y ∈ range (2 ^ (kind x.2).mu), o.2 y * algebraMap K E2 (W y) = o.1) (Z.front x.1 x.2 l m)

variable {Z : Suite} {R c : ℕ}
theorem reading_ok (hZ : Z.Numbers R c) (hS : Z.Sound) {b y} (hm : (b, y) ∈ Z.systems) :
    (Z.reading b y).Ok 5 Fields.cm (kind y) (1 / 2 ^ 142) := by
  obtain ⟨⟨-, q1, -⟩, ⟨p1, -⟩, -⟩ := hZ.2 _ hm
  refine ⟨fun x hx => by rw [List.eq_of_mem_replicate hx]; exact ⟨by positivity, le_rfl⟩, fun l m => ?_⟩
  obtain ⟨fo, hd⟩ := hS _ hm l m
  have ro := follows_rounds fo
  obtain ⟨a, -, c⟩ := open_read E2 e2 5 1280 102 Reader.cm (kind y) _ _ fo (fit_levels e2 _ _ p1).1 (fit_of _ q1)
  have len : (Z.reading b y).fl.length = rounds (Z.steps y) := List.length_replicate
  exact ⟨a, c, len ▸ ro, fun lv _ W _ hw => (Each.doomedBy_bridge _ _ _ (1 / 2 ^ 142) _ []).1 (hd W hw) ro⟩

theorem rules (hZ : Z.Numbers R c) (hS : Z.Sound) : Rules Z.game (nums R) := by
  have hU := word_uniform Nw e2 e4 0 0
  have one := fun (b : Cls) y (hy : Z.systems.lookup b.val = some y) =>
    have hm := mem_of_lookup hy
    have hr : (Z.game.V b).rounds ≤ R := rounds_V hZ hy ▸ (hZ.2 _ hm).1.2.2.1
    And.intro hr (joint_rb (wordSorts Nw) _ K E2 (Z.reading b y) 5 Fields.cm (kind y) (1 / 2 ^ 142) (cut [])
      (by have := (hZ.2 _ hm).2.1.2.1; intro e; simp [kind] at e; simp [e] at this)
      ((hZ.2 _ hm).2.1.2.2.1.trans (by norm_num)) (by norm_num) (by rw [fintypeCard_E2]; exact (hZ.2 _ hm).2.2.2)
      cm_injOn_rows (reading_ok hZ hS hm)
      (le_trans (show _ ≤ R by rw [game_V hy] at hr; exact hr) (hZ.1.trans (by norm_num))))
  have none' : ∀ b : Cls, Z.systems.lookup b.val = none →
      Z.game.V b = idle (((Z.reading b (0, 0, [])).reading 5 Fields.cm (kind (0, 0, []))).V (cut [])) := fun b h => by
    simp only [Suite.game, h, Option.elim_none]
  refine ⟨hU.1, hU.2.1, hU.2.2, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩ <;>
    rcases hk : Z.systems.lookup b.val with _ | y
  · rw [none' b hk]
    exact ⟨fun _ => trivial, fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ h => h⟩
  · rw [game_V hk]
    exact have h := (one b y hk).2.1; ⟨h.init, h.step, h.final⟩
  · rw [none' b hk]
    exact fun _ _ _ _ h => h.elim
  · rw [game_V hk]
    exact (one b y hk).2.2.1
  · rw [none' b hk]
    intro i
    simp [idle]
  · rw [game_V hk]
    exact (one b y hk).2.2.2.2.1
  · rw [none' b hk]
    exact fun i hi => absurd hi (Nat.not_lt_zero _)
  · rw [game_V hk]
    exact (one b y hk).2.2.2.1
  · rw [none' b hk]
    exact Nat.zero_le _
  · exact (one b y hk).1
  · rw [none' b hk]
    simp [idle, Verifier.Placed]
  · rw [game_V hk]
    exact le_trans (one b y hk).2.2.2.2.2.1 (Nat.cast_le.2 (hZ.2 _ (mem_of_lookup hk)).2.1.2.2.2.2.1)

theorem spends_known (fr ss gs) (kd : Kind) (cols bits : ℕ) :
    Spends 1 (afterKnown fr ss gs kd cols bits) (1 + (gs.length + levelCost 1 kd.mu kd.levels)) :=
  (spends_recv _).bind0 fun _ _ => (spends_recv _).bind0 fun _ _ => (spends_draws _ _).bind fun _ _ =>
    (spends_need _).bind0 fun _ _ => (spends_recv _).bind0 fun _ _ => (spends_walk _ _ _).bind fun _ _ =>
      (spends_levels 1 cols _ _ _ _ _ _).bind (k' := 0) fun _ _ t => spends_need _ t

theorem run_costs (hZ : Z.Numbers R c) (b fr s known π) : (Z.run b fr s known π).Costs (wt 1) (fun _ => True) c := by
  unfold Suite.run
  cases hy : Z.systems.lookup b.val with
  | none => trivial
  | some y =>
    simp only [Option.elim_some]
    split_ifs
    · exact (Calls.Costs.last (fun _ => trivial) (spends_known _ _ _ _ _ _ _)).mono
        (hZ.2 _ (mem_of_lookup hy)).1.2.2.2 fun _ h => h
    · trivial

theorem radius : ∀ x ∈ systems, ∀ l ∈ x.2.2.2.head?, Decode.Fits (x.2.1 + 13) l ∧
    Decode.Serves (x.2.1 + 13) l 95 counts := by
  simp only [Decode.Fits, Decode.Serves, Decode.Priced]
  decide +kernel

/-- If the check accepts and the game is not lost, the extractor finds the slots of a witness. -/
theorem found_holds (hZ : Z.Numbers R c) (hS : Z.Sound) {Z' : Suite} (z1 : Z'.systems = Z.systems)
    (z2 : Z'.game.flat = Z.game.flat)
    (hD : ∀ x ∈ Z.systems, ∃ x' ∈ systems, x'.2.1 = x.2.1 ∧ x'.2.2.2 = x.2.2.2) {L D : Log} {l : Words Nw} {id : Val} (hid : L (.keys l) = some id)
    {chk : Val → Calls (Option Tx)} {b fr s rest π T} (hc : chk id = Z.run b fr s (List.ofFn (cv id) ++ rest) π)
    (ha : (chk id).Ends L (some T)) (hN : rest.length + 13 ≤ Nw) {H : ℕ × ℕ × List Lv → (ℕ → K) → Prop}
    (hP : ∀ y, Z.systems.lookup b.val = some y → (s + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6) ≤ 64 ∧ ∀ tail,
      let m := cut (List.ofFn (cv id) ++ rest ++ tail)
      (Z.front b y l m = fr y ∧ Z.slots b m = s) ∧ Z.holds b y l m = H y ∧ Z'.holds b y l m = H y)
    (hE : ¬ Z.game.Err L D) :
    ∃ y W, Z.systems.lookup b.val = some y ∧ H y W ∧ Z'.found L D l chk = slotOf y.1 W := by
  have hon := Outer.on_of_ends ha
  rw [hc, Suite.run] at ha
  cases hy : Z.systems.lookup b.val with
  | none => rw [hy] at ha; cases ha
  | some y =>
    simp only [hy, Option.elim_some] at ha
    split_ifs at ha with hx
    swap
    · cases ha
    obtain ⟨r, h', e⟩ := Calls.ends_bind.1 ha
    obtain ⟨⟨_, T⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 (show r.map Prod.snd = some T from e)
    obtain ⟨c64, hP⟩ := hP y hy
    obtain ⟨ch, hch, rfl, ⟨tail, hm⟩, hA⟩ := run_sound hZ hy hid hN c64 (fun t => (hP t).1)
      ((hP []).1.1 ▸ (hS _ (mem_of_lookup hy) l _).1) h'
    have hf : (Z.game.V ch.cls).wit l ch.start.msg
        ((Z.game.V ch.cls).ext l ch.start.msg ((Z.game.flat D ch.start).words 1)) := by
      have : (Z.game.V ch.cls).Finds l (Z.game.flat D ch.start) := not_not.1 fun hf => hE ⟨_, hA, hf⟩
      generalize hw : Z.game.flat D ch.start = w at this ⊢
      rw [show ch.start.msg = w.msg from hw ▸ rfl]
      rw [game_V hy] at this ⊢
      exact this
    rw [game_V hy] at hf
    obtain ⟨W, hW, -⟩ := hf
    change (if h : _ then _ else none) = some W at hW
    split at hW
    swap
    · cases hW
    rename_i h'
    obtain ⟨W', ⟨lv, hl, hLam⟩, hwit⟩ := h'
    have hl' : y.2.2.head? = some lv := hl
    obtain ⟨x', hx', e1, e2⟩ := hD _ (mem_of_lookup hy)
    obtain ⟨c1, c2⟩ := radius x' hx' lv (e2 ▸ hl')
    rw [show x'.2.1 = y.1 from e1] at c1 c2
    have e : Z.holds ch.cls y l ch.start.msg = H y := by rw [hm]; exact (hP tail).2.1
    have e' : Z'.holds ch.cls y l ch.start.msg = Z.holds ch.cls y l ch.start.msg := by
      rw [e, hm]; exact (hP tail).2.2
    have := Decode.decode_ok c2 c1 (ok := Z.holds ch.cls y l ch.start.msg) ⟨W', hLam, hwit⟩
    refine ⟨y, _, rfl, congrFun e _ ▸ this, ?_⟩
    have hg : (fun c => (L c).getD 0) = Outer.fillZero L := rfl
    simp only [Suite.found, hg, hid, Option.getD_some, hon, Option.bind_some, Option.mem_def.1 hch, Option.elim_some, z1, z2,
      e', hy, hl']
    rfl

/-! ## The first message gives the statement back -/

theorem length_words (b : Bytes) : (wordsOf b).length = (b.length + 7) / 8 := by
  rw [wordsOf, List.length_map, chunks8_length _ _ rfl]
theorem flat_slice {α β : Type} {f : α → List β} {c : ℕ} : ∀ {l : List α}, (∀ a ∈ l, (f a).length = c) →
    ∀ {i} (hi : i < l.length), ((l.flatMap f).drop (c * i)).take c = f l[i]
  | a :: l, h, 0, _ => by simp [← h a List.mem_cons_self]
  | a :: l, h, i + 1, hi => by
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, ← h a List.mem_cons_self, List.drop_left,
      h a List.mem_cons_self]
    exact flat_slice (fun b hb => h b (List.mem_cons_of_mem _ hb)) (Nat.lt_of_succ_lt_succ hi)
theorem flat_len {α β : Type} {f : α → List β} {c : ℕ} {l : List α} (h : ∀ a ∈ l, (f a).length = c) :
    (l.flatMap f).length = c * l.length := by
  rw [List.length_flatMap, List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
theorem testBit_sum (p : ℕ → Prop) [DecidablePred p] : ∀ n, (∑ b ∈ range n, if p b then 2 ^ b else 0) < 2 ^ n ∧
    ∀ i, (∑ b ∈ range n, if p b then 2 ^ b else 0 : ℕ).testBit i = decide (i < n ∧ p i)
  | 0 => by simp
  | n + 1 => by
    obtain ⟨h1, h2⟩ := testBit_sum p n
    rw [sum_range_succ]
    refine ⟨by split_ifs <;> omega, fun i => ?_⟩
    by_cases hp : p n
    · rw [if_pos hp, add_comm, ← mul_one (2 ^ n), Nat.testBit_two_pow_mul_add _ h1, h2]
      rcases lt_trichotomy i n with c | rfl | c
      · simp [c, c.le, Nat.lt_succ_iff]
      · simp [hp]
      · rw [if_neg c.not_gt, Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]; simp; omega
    · rw [if_neg hp, add_zero, h2]
      rcases eq_or_ne i n with rfl | c
      · simp [hp]
      · simp only [decide_eq_decide]; constructor <;> exact fun h => ⟨by omega, h.2⟩

variable {x : Claim}
theorem index_nth {j : ℕ} (hj : j < #x.signers) : Nat.nth (· ∈ x.signers) j = x.index j ∧ x.index j ∈ x.signers := by
  have hf : (setOf (· ∈ x.signers)).Finite := x.signers.finite_toSet
  have e : hf.toFinset = x.signers := Finset.ext fun a => hf.mem_toFinset
  refine ⟨(Nat.nth_eq_getD_sort hf j).trans (congrArg (fun s : Finset ℕ => (s.sort (· ≤ ·)).getD j 0) e), ?_⟩
  rw [Claim.index, List.getD_eq_getElem _ _ (by simpa using hj)]
  exact (mem_sort _).1 (List.getElem_mem _)
theorem index_rank {i : ℕ} (hi : i ∈ x.signers) : x.rank i < #x.signers ∧ x.index (x.rank i) = i := by
  unfold Claim.rank
  have lt : #{i' ∈ x.signers | i' < i} < #x.signers := card_lt_card (filter_ssubset.2 ⟨i, hi, by simp⟩)
  refine ⟨lt, (index_nth lt).1.symm.trans ?_⟩
  rw [show #{i' ∈ x.signers | i' < i} = Nat.count (· ∈ x.signers) i by
    rw [Nat.count_eq_card_filter_range]; congr 1; ext; simp [and_comm]]
  exact Nat.nth_count hi
theorem rank_index {j : ℕ} (hj : j < #x.signers) : x.rank (x.index j) = j := by
  rw [← (index_nth hj).1, show x.rank _ = Nat.count (· ∈ x.signers) (Nat.nth (· ∈ x.signers) j) by
    rw [Claim.rank, Nat.count_eq_card_filter_range]; congr 1; ext; simp [and_comm]]
  exact Nat.count_nth fun hf => by rwa [show hf.toFinset = x.signers from Finset.ext fun a => hf.mem_toFinset]
theorem mu_length (i : ℕ) : (x.mu i).length = 8 := by
  rw [Claim.mu, length_words, show (real.h _ 64).length = 64 from by simp [Fips204.Xof.h]]

/-- The words after the hash of the keys. -/
def Claim.rest (x : Claim) : List Word :=
  .ofNat _ x.keys.length :: (List.range ((x.keys.length + 63) / 64)).map (fun a =>
    .ofNat _ (∑ b ∈ range 64, if 64 * a + b ∈ x.signers then 2 ^ b else 0)) ++
    .ofNat _ #x.signers :: (List.range #x.signers).flatMap fun j => x.mu (x.index j)
theorem known_eq (id) : x.known id = List.ofFn (cv id) ++ x.rest := by simp [Claim.known, Claim.rest]
theorem count_le (hx : x.Sized) : #x.signers ≤ x.keys.length := (card_le_card hx.2.2.1).trans_eq (card_range _)
theorem rest_length : x.rest.length = 2 + (x.keys.length + 63) / 64 + 8 * #x.signers := by
  simp only [Claim.rest, List.length_append, List.length_cons, List.length_map, List.length_range,
    flat_len fun j _ => mu_length (x := x) (x.index j)]
  omega

theorem pub_congr {y s key key' mu mu'} (h : ∀ j < s, key j = key' j) (h' : ∀ j < s, mu j = mu' j) :
    pub y s key mu = pub y s key' mu' := by
  rw [pub, pub, Pub.mk.injEq]
  refine ⟨rfl, rfl, rfl, funext fun j => ?_, funext fun j => funext fun k => funext fun i => ?_, funext fun j => ?_⟩
  · exact ite_congr rfl (fun hj => by rw [h j hj]) fun _ => rfl
  · exact ite_congr rfl (fun hj => by rw [h j hj]) fun _ => rfl
  · exact ite_congr rfl (h' j) fun _ => rfl

theorem read_known (hx : x.Sized) (id) (tail : List Word) : let m := cut (List.ofFn (cv id) ++ x.rest ++ tail)
    (m.at 8).val = x.keys.length ∧ countOf m = #x.signers ∧ (∀ j < #x.signers, keyOf x.words m j = x.key (x.index j)) ∧
      ∀ y, pubOf y x.words m = x.data y := by
  dsimp only
  have h1 := hx.1
  have h2 := count_le hx
  generalize hm : cut (List.ofFn (cv id) ++ x.rest ++ tail) = m
  let nk := x.keys.length
  have at' : ∀ i < x.rest.length, m.at (8 + i) = x.rest.getD i 0 := fun i hi => by
    rw [rest_length] at hi
    rw [← hm, cut_at _ (by unfold Nw; omega), List.getD_append _ _ _ _ (by rw [List.length_append, rest_length]; simp; omega),
      List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
  have a0 : (m.at 8).val = nk := by
    rw [at' 0 (by rw [rest_length]; omega)]; exact Nat.mod_eq_of_lt (by omega)
  have a1 : ∀ i < nk, (m.at (9 + i / 64)).val.testBit (i % 64) = decide (i ∈ x.signers) := fun i hi => by
    rw [show 9 + i / 64 = 8 + (i / 64 + 1) by omega, at' _ (by rw [rest_length]; omega), Claim.rest, List.cons_append,
      List.getD_cons_succ, List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_map, List.getElem_range, Fin.val_ofNat, Nat.mod_eq_of_lt (testBit_sum _ 64).1, (testBit_sum _ 64).2,
      Nat.div_add_mod]
    simp [Nat.mod_lt]
  have a2 : (m.at (9 + (nk + 63) / 64)).val = #x.signers := by
    rw [show 9 + (nk + 63) / 64 = 8 + ((nk + 63) / 64 + 1) by omega, at' _ (by rw [rest_length]; omega), Claim.rest,
      List.cons_append, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by simp [nk])]
    simp only [List.length_map, List.length_range, nk, Nat.sub_self, List.getD_cons_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have a3 : ∀ j < #x.signers, ∀ i : Fin 8, m.at (9 + (nk + 63) / 64 + 1 + 8 * j + i) = (x.mu (x.index j)).getD i 0 := by
    intro j hj i
    have := i.2
    have s := flat_slice (fun j (_ : j ∈ List.range #x.signers) => mu_length (x := x) (x.index j)) (i := j) (by simpa using hj)
    rw [List.getElem_range] at s
    rw [show 9 + (nk + 63) / 64 + 1 + 8 * j + i = 8 + (((nk + 63) / 64 + (8 * j + i + 1)) + 1) by omega,
      at' _ (by rw [rest_length]; omega), Claim.rest, List.cons_append, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by simp [nk]), ← s]
    simp only [List.length_map, List.length_range, nk, Nat.add_sub_cancel_left, List.getD_cons_succ,
      List.getD_eq_getElem?_getD, List.getElem?_take_of_lt this, List.getElem?_drop, List.getElem?_cons_succ]
  have idx : (fun i => i < nk ∧ (m.at (9 + i / 64)).val.testBit (i % 64) = true) = (· ∈ x.signers) := funext fun i =>
    propext ⟨fun h => by simpa [a1 i h.1] using h.2, fun h =>
      have := mem_range.1 (hx.2.2.1 h); ⟨this, by simpa [a1 i this] using h⟩⟩
  have keys : ∀ i < nk, keyAt x.words i = x.key i := fun i hi => by
    have hl : ∀ pk ∈ x.keys, (wordsOf pk).length = 244 := fun pk h => by rw [length_words, (hx.2.2.2 pk h).1]
    have e : (x.words.1.drop (244 * i)).take 244 = wordsOf (x.key i) := by
      rw [Claim.words, cut_whole (by rw [flat_len hl]; unfold Nw; omega), flat_slice hl hi, Claim.key,
        List.getD_eq_getElem _ _ hi]
    have len : (x.key i).length = 1952 := (hx.2.2.2 _ (by
      rw [Claim.key, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)).1
    have ex : ∃ pk : Bytes, pk.length = 1952 ∧ wordsOf pk = (x.words.1.drop (244 * i)).take 244 := ⟨_, len, e.symm⟩
    rw [keyAt, dif_pos ex]
    exact chunks8_inj 1952 _ _ ex.choose_spec.1 len
      (List.map_injective_iff.2 (fun _ _ => BitVec.eq_of_toFin_eq) (ex.choose_spec.2.trans e))
  have cnt : countOf m = #x.signers := by rw [countOf, a0, a2]
  have key : ∀ j < #x.signers, keyOf x.words m j = x.key (x.index j) := fun j hj => by
    rw [keyOf, a0, idx, (index_nth hj).1, keys _ (mem_range.1 (hx.2.2.1 (index_nth hj).2))]
  refine ⟨a0, cnt, key, fun y => ?_⟩
  rw [pubOf, cnt, a0]
  exact pub_congr key fun j hj => funext (a3 j hj)

/-- Slots that fill at most all columns. -/
theorem cols_le {n s : ℕ} (hn : n ∈ [6, 8, 10]) (hs : s ≤ 2 ^ n) : (s + 2 ^ (n - 6) - 1) / 2 ^ (n - 6) ≤ 64 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl <;> omega

/-- The slot of a signer gives a valid signature. -/
theorem valid_of (hM : Meaning) (hx : x.Sized) {y W} (hw : (x.data y).Holds W) {i} (hi : i ∈ x.signers) :
    ∃ b, Fips204.verifyInternal Fips204.ml65 real b (x.key i) (x.message i) (signatureOf real (x.key i) (x.message i)
      (.of fun c g => .of fun u => Decode.digit (Decode.blk (slotOf y.1 W (x.rank i))) (g + 6 * c) u)) = some true := by
  obtain ⟨r1, r2⟩ := index_rank hi
  obtain ⟨w1, w2, w3⟩ := hw _ r1
  have hk := hx.2.2.2 (x.key i) (by
    rw [Claim.key, List.getD_eq_getElem _ _ (mem_range.1 (hx.2.2.1 hi))]; exact List.getElem_mem _)
  have := hM y _ _ _ _ (x.message i) _ r1 (by rw [r2]; exact hk.1) (by rw [r2]; exact hk.2)
    (fun k => by rw [r2]; rfl) w1 w2 w3
  rwa [r2] at this

/-! ## The bound with no digest -/

theorem plain_sound (hS : Shaped) (hF : FrontSound) : plain.Sound := fun y _ l m => by
  refine ⟨?_, fun W (hw : ¬ (pubOf y.2 l m).Holds W) => ?_⟩
  · show Follows (check (pubOf y.2 l m).Ok (pubOf y.2 l m).front) (pubOf y.2 l m).steps
    by_cases h : (pubOf y.2 l m).Ok
    · rw [check, if_pos h]; exact (hS _ h).2.2.2.1
    · rw [check, if_neg h]; trivial
  · rw [show (kind y.2).mu = (pubOf y.2 l m).n + 13 from rfl]
    exact doomed_check.2 fun ok => hF (pubOf y.2 l m) W ok hw

theorem pub_ok (hx : x.Sized) {y} (hy : systems.lookup x.byte.val = some y) : (x.data y).Ok ∧ y.1 ∈ [6, 8, 10] := by
  have h1 := (count_le hx).trans hx.1
  have : ∀ z ∈ systems, ((z.2.1, z.2.2.1) ∈ [(6, 5), (8, 6), (10, 7), (10, 6)] ∧ z.2.1 ∈ [6, 8, 10]) ∧
    ∀ n ∈ [6, 8, 10], ∀ c ∈ [0, 1], z.1 = (224 + n + c) % 256 → z.2.1 = n := by decide
  obtain ⟨a, e⟩ := this _ (mem_of_lookup hy)
  replace e := e (if #x.signers ≤ 64 then 6 else if #x.signers ≤ 256 then 8 else 10)
    (by split_ifs <;> simp) x.small.toNat (by cases x.small <;> simp) rfl
  refine ⟨⟨a.1, card_pos.2 hx.2.1, ?_⟩, a.2⟩
  show #x.signers ≤ 2 ^ y.1
  rw [show y.1 = _ from e]
  split_ifs <;> omega

theorem fails (hS : Shaped) (hF : FrontSound) (hM : Meaning) :
    core.plain.Fails 2046 fun R D => plain.game.Err R D ∨ plain.game.system.sys.ST D := by
  refine ⟨fun x π => ⟨by simp, fun id => Aggregate.calls_bind (b := 0) (f := fun a => .ret (a ≠ none))
    (Outer.calls_prog (P := fun _ => True) (k := 2045) (by
      unfold verify; split_ifs; exacts [run_costs plain_numbers _ _ _ _ _, trivial])) fun _ => trivial⟩,
    fun x π R D ⟨id, hid, hacc⟩ _ hno => .inl (by_contra fun hE => hno fun i hi => ?_)⟩
  obtain ⟨a, ha, hb⟩ := Outer.ends_bind (p := Outer.prog (verify x π id)) (f := fun a => .ret (a ≠ none)) hacc
  obtain ⟨T, rfl⟩ := Option.ne_none_iff_exists'.1 (of_eq_true hb)
  replace ha := Outer.ends_prog ha
  have hx : x.Sized := by_contra fun hx => by rw [verify, if_neg hx] at ha; cases ha
  have h1 := hx.1
  have h2 := count_le hx
  obtain ⟨y, W, -, hw, e⟩ := found_holds plain_numbers (plain_sound hS hF) rfl rfl (fun x h => ⟨x, h, rfl, rfl⟩) hid (chk := verify x π) (b := x.byte)
    (fr := fun y => (x.data y).front) (s := #x.signers) (rest := x.rest) (π := π)
    (by rw [verify, if_pos hx, known_eq]) ha (by rw [rest_length]; unfold Nw; omega) (H := fun y => (x.data y).Holds)
    (fun y hy => ⟨cols_le (pub_ok hx hy).2 (pub_ok hx hy).1.2.2, fun tail => by
      obtain ⟨-, c, -, d⟩ := read_known hx id tail
      exact ⟨⟨by simp only [plain, d, check, if_pos (pub_ok hx hy).1], c⟩, by simp only [plain, d, and_self]⟩⟩) hE
  show ∃ b, Fips204.verifyInternal _ _ b _ _ (extract R D x π i) = _
  rw [extract, e]
  exact valid_of hM hx hw hi

instance : Fintype (Cell (Outer.Named Srt (Fin 8 → Word))) := @Fintype.ofFinite _ (finite_cells _)

theorem bounds (hS : Shaped) (hF : FrontSound) (hM : Meaning) : compiled.Bounds (nums 356) 2048 :=
  Outer.Proof.compileNamed Srt _ plain.game _ _ core _ cv 2046 (rules plain_numbers (plain_sound hS hF)) (nums_ok 356) (fails hS hF hM)

end Aggregate.Flat
