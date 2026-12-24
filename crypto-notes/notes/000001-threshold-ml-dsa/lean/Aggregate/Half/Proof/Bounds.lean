import Aggregate.Flat.Proof.Digest.Meaning
import Aggregate.Flat3.Proof.Frame
import Aggregate.Half.Proof.Expand
import Aggregate.Half.Proof.Sound
open Aggregate.Flat.DigestRing Aggregate.Flat3 Aggregate.Half.Proof Aggregate.Iop.Decoder Aggregate.Iop.Fields Aggregate.Iop.WordReading

/-! # The half aggregate: the check in the game, and the theorems -/

set_option exponentiation.threshold 600
noncomputable section
namespace Aggregate.Half
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Outer Digest.Family
open Aggregate.Flat hiding holds_under fit under_stmt digest_faithful extraction_faithful Shown Decoded radius systems verify extract core system Extracts error quantumError byDigest byExtraction mem_of_lookup fit_of
open Aggregate.Flat3 (Sys Srt Val Log Yields Spends Bare cv nine five count nums error quantumError FollowsQ)
open Aggregate.Iop.Fields (K E4)
open Aggregate.Reader (Nw cut cut_whole wordsOf)
open Common (Bytes)
open Aggregate.Form
open Fips204 (real)

/-! ## Numbers -/

abbrev grindsOf (y : Flat3.Sys) : List ℕ :=
  (dataOf y 0 0 (fun _ => []) (fun _ => []) (fun _ => []) []).grinds nine five ++ openGrinds y
theorem shapes : ∀ x ∈ systems, let ss := before x.2 ++ openSteps x.2; let p := trees x.2 0
    single (ss.map shape) = true ∧ ((ss.map shape).all fun x => x.2 ≤ if x.1 then 8192 else 208) = true ∧
      WordReading.rounds ss ≤ 400 ∧ (grindsOf x.2).length + p.cost 0 ≤ 4093 ∧ 1 ≤ p.trees ∧ p.trees ≤ 241 ∧
      (∀ i < p.trees, p.depth i ≤ 32 ∧ p.round i < WordReading.rounds ss ∧ (∀ j < p.trees, p.round i = p.round j → i = j) ∧
        p.width i ≤ 1024) ∧ ((List.range p.trees).map fun i => 2 ^ (p.depth i + 1) - 1).sum ≤ 2 ^ 26 ∧
      (x.2.n, x.2.r) ∈ [(6, 5), (8, 6), (10, 7)] ∧ x.2.spare ∈ [0, 10] := by
  decide +kernel
theorem mem_of_lookup {b : ℕ} {y} (h : systems.lookup b = some y) : (b, y) ∈ systems := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
  rw [e]; simp

variable [Shake] {b : ℕ} {y : Flat3.Sys} {T : Table}
theorem slots_eq (hm : (b, y) ∈ systems) (s key t w ct) : (dataOf y T s key t w ct).slots = s + y.spare := by
  have h := (shapes _ hm).2.2.2.2.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h <;> simp [Digested.slots, dataOf, digestOf, Flat.pub, h]
theorem plan_small (hm : (b, y) ∈ systems) {s : ℕ} (hs : s + y.spare ≤ 2 ^ y.n) : (trees y s).Small := by
  obtain ⟨-, -, -, -, -, h1, h2, -, h3, -⟩ := shapes _ hm
  refine ⟨h1, fun i hi => ⟨(h2 i hi).1, ?_⟩⟩
  rcases Nat.eq_zero_or_pos i with rfl | h
  · have : 2 ^ y.n ≤ 2 ^ 10 := Nat.pow_le_pow_right two_pos (by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h3; omega)
    have : 2 ^ y.lo ≤ 2 ^ y.n := Nat.pow_le_pow_right two_pos (lines _ hm).2.2.2.2.2
    have := Nat.div_le_self (s + y.spare + 2 ^ y.lo - 1) (2 ^ y.lo)
    show 7 * ((s + y.spare + 2 ^ y.lo - 1) / 2 ^ y.lo) ≤ 262144
    omega
  · have e : (trees y s).width i = (trees y 0).width i := by simp [trees, plan, h.ne']
    exact e ▸ (h2 i hi).2.2.2.trans (by unfold Nw; omega)
theorem follows_whole (hm : (b, y) ∈ systems) {s key t w ct} (ok : (dataOf y T s key t w ct).Ok) :
    FollowsQ (whole y (dataOf y T s key t w ct)) (before y ++ openSteps y) :=
  Flat3.fq_after (follows_opening hm _) (follows_front nine five ok y)
theorem keeps_whole {s key t w ct} (ok : (dataOf y T s key t w ct).Ok) :
    (trees y s).Keeps (whole y (dataOf y T s key t w ct)) 0 1 0 :=
  Flat3.keeps_then (follows_front nine five ok y) fun c => (Nat.zero_add _).symm ▸ keeps_opening y s _ c

theorem reader_ok (hm : (b, y) ∈ systems) : (reader T y).Ok (1 / 2 ^ 203) 400 (2 ^ 26) := by
  obtain ⟨-, q1, q2, -, q3, q4, q5, q6, -⟩ := shapes _ hm
  refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, ⟨q3, q4⟩, ⟨one_le_two, fun i hi => ⟨fun e => Nat.lt_one_iff.2 ((q5 i hi).2.2.1 0 q3 e),
      fun e => by rw [Nat.lt_one_iff.1 e]; rfl⟩⟩,
    fun i hi => ⟨(q5 i hi).1, (q5 i hi).2.1, fun j hj e => .inl ((q5 i hi).2.2.1 j hj e)⟩, ⟨q2, by norm_num⟩, q6,
    Flat3.fit_of _ q1, fun l m => ?_, fun l m => ?_, fun l m ws f hw hn => ?_⟩ <;> simp only [reader] <;> split_ifs with ok
  · exact follows_whole hm ok
  · cases (before y ++ openSteps y) <;> trivial
  · exact keeps_whole ok
  · trivial
  · exact sound _ hm _ (Flat3.tabOf (f 1)) ws ok rfl (slots_eq hm _ _ _ _ _) (fun x t => by rw [hw 0 one_pos]; rfl) hn
  · trivial

/-! ## The first message gives the statement back -/

variable {x : Shown}
/-- The words of signer j before the digest. -/
abbrev shownWords (x : Shown) (j : ℕ) : List Word := wordsOf (x.tilde (x.index j)) ++ wordsOf (x.w₁ (x.index j))
theorem rep_length (i) : (wordsOf (x.rep i)).length = 8 := by simp [length_words, Shown.rep, Fips204.Xof.h]
theorem tilde_length (i) : (x.tilde i).length = 48 := by simp [Shown.tilde, Fips204.Xof.h]
theorem bytes_at {m : Words Nw} {a n} {v : Bytes} (hl : v.length = 8 * n) (h : (m.1.drop a).take n = wordsOf v) :
    bytesAt m a n = v := by
  have ex : ∃ b : Bytes, b.length = 8 * n ∧ wordsOf b = (m.1.drop a).take n := ⟨v, hl, h.symm⟩
  rw [bytesAt, dif_pos ex]
  exact MessageClaim.chunks8_inj _ _ _ ex.choose_spec.1 hl
    (List.map_injective_iff.2 (fun _ _ => BitVec.eq_of_toFin_eq) (ex.choose_spec.2.trans h))
theorem shown_length (hw : ∀ i ∈ x.signers, (x.w₁ i).length = 768) :
    ∀ j ∈ List.range #x.signers, (shownWords x j).length = 102 := fun j hj => by
  rw [List.length_append, length_words, length_words, tilde_length, hw _ (index_nth (List.mem_range.1 hj)).2]
theorem known_length (hw : ∀ i ∈ x.signers, (x.w₁ i).length = 768) (id) :
    (x.known id).length = 10 + (x.keys.length + 63) / 64 + 110 * #x.signers + x.ct.length := by
  simp only [Shown.known, List.length_append, List.length_cons, List.length_map, List.length_range, List.length_ofFn,
    flat_len (shown_length hw), flat_len fun j (_ : j ∈ List.range #x.signers) => rep_length (x := x) (x.index j)]
  omega

theorem read_known (hx : x.Sized) (hct : x.ct.length = y.digestWords) (hw : ∀ i ∈ x.signers, (x.w₁ i).length = 768) (id)
    {tail : List Word} (ht : tail.length = 10) : let m := cut (x.known id ++ tail)
    dataAt y T x.words m = dataOf y T #x.signers (fun j => x.key (x.index j)) (fun j => x.tilde (x.index j))
      (fun j => x.w₁ (x.index j)) x.ct ∧ ∀ j : Fin 8, m.at (2 + ((m.at 0).val + 63) / 64 + j) = cv id j := by
  have h1 := hx.1
  have h2 := count_le hx
  have h3 : x.ct.length ≤ 5248 := by rw [hct, Sys.digestWords]; split <;> omega
  intro m
  have whole : m.1 = x.known id ++ tail := cut_whole (by rw [List.length_append, known_length hw]; unfold Nw; omega)
  clear_value m
  let nk := x.keys.length
  let mus := (List.range #x.signers).flatMap fun j => wordsOf (x.rep (x.index j))
  let ws := (List.range #x.signers).flatMap (shownWords x)
  have lm : mus.length = 8 * #x.signers := by
    rw [flat_len fun j _ => rep_length (x := x) (x.index j), List.length_range]
  have lw : ws.length = 102 * #x.signers := by rw [flat_len (shown_length hw), List.length_range]
  have a0 : (m.at 0).val = nk := by
    rw [Words.at, whole]; exact Nat.mod_eq_of_lt (show nk < _ by omega)
  have a1 : ∀ i < nk, (m.at (1 + i / 64)).val.testBit (i % 64) = decide (i ∈ x.signers) := fun i hi => by
    rw [Words.at, whole, Shown.known, List.append_assoc, List.cons_append, Nat.add_comm 1, List.getD_cons_succ,
      List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_map, List.getElem_range, Fin.val_ofNat, Nat.mod_eq_of_lt (testBit_sum _ 64).1, (testBit_sum _ 64).2,
      Nat.div_add_mod]
    simp [Nat.mod_lt]
  have past : m.1.drop (1 + (nk + 63) / 64) =
      .ofNat _ #x.signers :: (List.ofFn (cv id) ++ (mus ++ (ws ++ x.ct))) ++ tail := by
    rw [whole, Shown.known, List.append_assoc]
    exact List.drop_left' (by simp [nk]; omega)
  have at' : ∀ i, m.at (1 + (nk + 63) / 64 + i) =
      (.ofNat _ #x.signers :: (List.ofFn (cv id) ++ (mus ++ (ws ++ x.ct))) ++ tail).getD i 0 := fun i => by
    rw [← past, Words.at, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have a2 : (m.at (1 + (nk + 63) / 64)).val = #x.signers := by
    rw [← Nat.add_zero (1 + _), at']; exact Nat.mod_eq_of_lt (by omega)
  have rest : m.1.drop (10 + (nk + 63) / 64 + 8 * #x.signers) = ws ++ (x.ct ++ tail) := by
    rw [show 10 + (nk + 63) / 64 + 8 * #x.signers = 1 + (nk + 63) / 64 + (8 + 8 * #x.signers + 1) by omega, ← List.drop_drop,
      past, List.cons_append, List.drop_succ_cons, ← List.append_assoc (List.ofFn _), List.append_assoc, List.append_assoc ws]
    exact List.drop_left' (by simp [lm]; omega)
  have one : ∀ j < #x.signers, ∃ more, m.1.drop (10 + (nk + 63) / 64 + 8 * #x.signers + 102 * j) = shownWords x j ++ more :=
    fun j hj => by
    have s := flat_slice (shown_length hw) (i := j) (by simpa using hj)
    rw [List.getElem_range] at s
    refine ⟨(ws.drop (102 * j)).drop 102 ++ (x.ct ++ tail), ?_⟩
    rw [← List.drop_drop, rest, List.drop_append_of_le_length (by omega), ← s, ← List.append_assoc _ _ (x.ct ++ tail),
      List.take_append_drop]
  have idx : (fun i => i < nk ∧ (m.at (1 + i / 64)).val.testBit (i % 64) = true) = (· ∈ x.signers) := funext fun i =>
    propext ⟨fun h => by simpa [a1 i h.1] using h.2, fun h =>
      have := mem_range.1 (hx.2.2.1 h); ⟨this, by simpa [a1 i this] using h⟩⟩
  refine ⟨?_, fun j => ?_⟩
  · have a4 : (m.1.drop (10 + (nk + 63) / 64 + 8 * #x.signers + 102 * #x.signers)).take y.digestWords = x.ct := by
      rw [← List.drop_drop, rest, List.drop_left' lw, ← hct, List.take_left]
    have l6 (j) : (wordsOf (x.tilde (x.index j))).length = 6 := by rw [length_words, tilde_length]
    unfold dataAt count
    simp only [a0, a2, idx, a4]
    rw [dataOf, dataOf, digestOf_congr (fun j hj => by
      rw [(index_nth hj).1, Flat3.key_at (x := x.toShown) hx (mem_range.1 (hx.2.2.1 (index_nth hj).2))]) fun _ _ => rfl,
      Data.mk.injEq]
    refine ⟨rfl, funext₂ fun j u => ite_congr rfl (fun hj => ?_) fun _ => rfl, funext fun j => ite_congr rfl (fun hj => ?_) fun _ => rfl⟩
    all_goals obtain ⟨more, e⟩ := one j hj
    · rw [bytes_at (tilde_length _) (by rw [e, List.append_assoc, List.take_left' (l6 j)])]
    · have l := hw _ (index_nth hj).2
      rw [bytes_at l (by rw [← List.drop_drop, e, List.append_assoc, List.drop_left' (l6 j),
        List.take_left' (by rw [length_words, l])])]
  · have := j.2
    rw [a0, show 2 + (nk + 63) / 64 + j = 1 + (nk + 63) / 64 + (j + 1) by omega, at', List.cons_append,
      List.getD_cons_succ, List.append_assoc, List.getD_append _ _ _ _ (by simp)]
    simp [-List.ofFn_succ]

theorem byte_facts (hx : x.Sized) (hy : systems.lookup x.byte.val = some y) :
    #x.signers + y.spare ≤ 2 ^ y.n ∧ x.rounded = decide (y.spare ≠ 0) := by
  have h := (count_le hx).trans hx.1
  unfold Shown.byte Flat3.byte at hy
  split_ifs at hy <;> obtain rfl := Option.some.inj hy <;> simp [Flat.Shown.rounded] <;> omega
theorem data_ok (hx : x.Sized) (hy : systems.lookup x.byte.val = some y) (key t w ct) :
    (dataOf y T #x.signers key t w ct).Ok :=
  ⟨(shapes _ (mem_of_lookup hy)).2.2.2.2.2.2.2.2.1, card_pos.2 hx.2.1,
    (slots_eq (mem_of_lookup hy) _ _ _ _ _).trans_le (byte_facts hx hy).1⟩

/-! ## The meaning of a witness -/

theorem seg_range (L) (m u : ℕ) : 0 ≤ seg L m u ∧ seg L m u ≤ 524287 + place m 19 := by
  have h (e) := plane_bit L (20 * m + e) u
  refine ⟨sum_nonneg fun e _ => mul_nonneg (Int.natCast_nonneg _) (by rcases h e with h | h <;> omega), ?_⟩
  refine (sum_le_sum (g := fun e => (place m e : ℤ)) fun e _ => by rcases h e with h | h <;> simp [h]).trans ?_
  rw [sum_range_succ, sum_congr rfl (g := fun e => (2 : ℤ) ^ e) fun e he => by simp [place, mem_range.1 he]]
  exact add_le_add_left (by decide) _
theorem vector_digits (z) (m : Fin 5) (u : Fin 256) : vector (digitsOf (Decode.blk (low z))) m u = seg (Decode.blk z) m u - 524091 :=
  congrArg (· - 524091) (sum_congr rfl fun e he => by
    have := mem_range.1 he
    have := m.2
    rw [bitOf_digits _ (by omega) u.2, planeAt, if_pos (by omega), plane_low _ u.2, if_pos (by omega)])

theorem expandAt_shake : expandAt Shake.X = Built.expand :=
  (expandAt_G _).trans ((congrArg (fun G => expandAt ⟨fun _ _ => 0, G⟩) Shake.expands).trans (expandAt_G real).symm)
theorem holds_of (hx : x.Sized) (hr : x.rounded = decide (y.spare ≠ 0))
    (hw : ∀ i ∈ x.signers, (x.w₁ i).length = 768 ∧ (challenge (x.tilde i)).isSome) {z : ℕ → ℕ → BitVec 64}
    (h : (dataOf y T #x.signers (fun j => x.key (x.index j)) (fun j => x.tilde (x.index j))
      (fun j => x.w₁ (x.index j)) x.ct).Witness z) : x.Holds T fun i => digitsOf (Decode.blk (low (z (x.rank i)))) := by
  refine ⟨?_, fun i hi => ?_⟩
  · obtain ⟨o1, o2⟩ := digestMeaning.2 _ _ (fun j => T (addr (x.key (x.index j)))) x.value
      (fun h j hj t => by simp [dataOf, digestOf, show j < #x.signers from hj])
      (fun h v => by fin_cases h <;> simp [dataOf, digestOf, Flat.Shown.value, Flat.half, hr]) h.2
    refine ⟨fun i hi => o1 _ (mem_range.2 (index_rank hi).1), fun t g u a ha => ?_⟩
    obtain ⟨τ, t1, t2⟩ := o2 t g u a ha
    refine ⟨τ, t1, t2.trans (congrFun (congrFun (congrFun (Eq.symm ?_) t) g) u)⟩
    exact sum_nbij' x.rank x.index (fun i hi => mem_range.2 (index_rank hi).1)
      (fun j hj => (index_nth (mem_range.1 hj)).2) (fun i hi => (index_rank hi).2)
      (fun j hj => rank_index (mem_range.1 hj)) fun i hi => by simp only [(index_rank hi).2]; rfl
  · obtain ⟨r1, r2⟩ := index_rank hi
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hw i hi).2
    have ring := h.1 _ r1
    refine ⟨(hx.2.2.2 _ (by
      rw [Flat.Claim.key, List.getD_eq_getElem _ _ (mem_range.1 (hx.2.2.1 hi))]; exact List.getElem_mem _)).1,
      (hw i hi).1, fun m u => ?_, c, hc, fun k u => seg (Decode.blk (z (x.rank i))) (5 + k) u - 523777, fun k u => ?_,
      fun k a => ?_⟩
    · have := seg_range (Decode.blk (z (x.rank i))) m u
      rw [place, if_neg (by norm_num), if_pos m.2] at this
      rw [vector_digits, abs_lt]; omega
    · have := seg_range (Decode.blk (z (x.rank i))) (5 + k) u
      rw [place, if_neg (by norm_num), if_neg (by omega)] at this
      beta_reduce
      rw [abs_le]; omega
    · have := ring k a
      simp only [dataOf, digestOf, Flat.pub, if_pos r1, r2, hc, Option.elim_some] at this
      rw [expandAt_shake]
      refine Eq.trans ?_ this
      refine congrArg₂ (· - ·) (sum_congr rfl fun m _ => congrArg _ ((Flat.transform_form ..).trans
        ((sum_congr rfl fun u hu => ?_).trans (Flat.transform_form ..).symm))) rfl
      beta_reduce
      rw [dif_pos (mem_range.1 hu), vector_digits]

/-! ## The bound at each table -/

theorem verify_calls (π id) : (verify T x π id).Calls (fun _ => true) 4093 := by
  unfold verify
  cases hy : systems.lookup x.byte.val with
  | none => trivial
  | some y =>
    simp only [Option.elim_some]
    split_ifs with hx
    swap
    · trivial
    obtain ⟨-, -, -, h1, h2, -⟩ := shapes _ (mem_of_lookup hy)
    refine Aggregate.calls_bind (b := 0) (f := fun a => .ret (a ≠ none)) ?_ fun _ => trivial
    have : Spends (run y (dataOf y T #x.signers (fun j => x.key (x.index j)) (fun j => x.tilde (x.index j))
        (fun j => x.w₁ (x.index j)) x.ct)) 4093 :=
      ((Flat3.spends_recv _).bind0 fun _ _ => (Flat3.spends_play (keeps_whole (data_ok hx.1 hy _ _ _ _)) h2).bind (k' := 0)
        fun _ _ t => Flat3.spends_need _ t).mono h1 fun _ h => h
    exact (this _).calls

theorem run_accepted (hx : x.Sized) (hct : x.ct.length = y.digestWords) (hw : ∀ i ∈ x.signers, (x.w₁ i).length = 768)
    (hy : systems.lookup x.byte.val = some y) {D : Log} {id : Val} (hid : D (.keys x.words) = some id) {π T'}
    (h : Yields D (run y (dataOf y T #x.signers (fun j => x.key (x.index j)) (fun j => x.tilde (x.index j))
      (fun j => x.w₁ (x.index j)) x.ct)) ⟨⟨x.byte, none, 0, x.known id⟩, π, fun _ _ => none, fun _ => none⟩ () T') :
    (π.take 10).length = 10 ∧ ∃ ch : Chain Srt, ch.cls = x.byte ∧ ch.start = .first x.byte (cut (x.known id ++ π.take 10)) ∧
      (gameAt T).Accepted D ⟨ch, cut T'.link.msg, x.words, T'.rows, T'.nodes⟩ := by
  have hm := mem_of_lookup hy
  have ok := data_ok (T := T) hx hy (fun j => x.key (x.index j)) (fun j => x.tilde (x.index j)) (fun j => x.w₁ (x.index j)) x.ct
  have hf := follows_whole hm ok
  have hK := keeps_whole ok
  set H := dataOf y T #x.signers (fun j => x.key (x.index j)) (fun j => x.tilde (x.index j)) (fun j => x.w₁ (x.index j)) x.ct
    with hH
  obtain ⟨q0, q1, -, -, q3, -⟩ := shapes _ hm
  have sm : (trees y H.s).Small := plan_small hm (byte_facts hx hy).1
  rw [run] at h
  obtain ⟨w, t1, h1, h⟩ := Flat3.yields_bind.1 h
  obtain ⟨_, t2, h2, h⟩ := Flat3.yields_bind.1 h
  obtain ⟨-, rfl⟩ := Flat3.yields_need.1 h
  obtain ⟨l1, e1, r1, n1, rfl, -⟩ := Flat3.yields_recv h1
  refine ⟨l1, ?_⟩
  have z : (Flat3.hist D t1.link).length = 0 := by rw [e1]; rfl
  have hb : ∀ tree, Bare t1 tree := fun _ => ⟨fun _ => by rw [r1], fun _ _ => by rw [n1]⟩
  have hs : Single ((before y ++ openSteps y) ++ []) := by rw [List.append_nil]; exact single_of _ q0
  obtain ⟨C, μ, k, ef⟩ : ∃ C μ k, whole y H = .chal C μ k := ⟨_, _, _, rfl⟩
  obtain ⟨gs, eg⟩ : ∃ gs, H.grinds nine five ++ openGrinds y = 0 :: gs := ⟨_, rfl⟩
  obtain ⟨a2, g4, s4, p4⟩ := Flat3.play_sound (T := T') (k := fun a => .done (some a)) (rest := []) sm (fun _ _ _ h => h)
    (by rw [readQ_done]; exact Flat3.ok_done) hf (Flat3.fit_of _ q1) hs
    (.inl (by rw [ef] at hf; obtain ⟨d, _, e, -⟩ := Flat3.fq_chal hf; rw [e]; trivial)) (by rw [z]; exact hK) q3 (fun _ _ _ => hb _) h2
  rw [Flat3.andThen_done, List.append_nil] at a2
  obtain ⟨y0, a0⟩ := Flat3.play_first (D := D) (T := T') (k := fun a => .done (some a)) (rest := []) sm (fun _ _ _ h => h)
    (by rw [readQ_done]; exact Flat3.ok_done) (ef ▸ hf) (Flat3.fit_of _ q1) hs (by rw [z, ← ef]; exact hK) q3 (fun _ _ _ => hb _)
    (by rw [← ef, ← eg]; exact h2)
  rw [z] at a0
  rw [e1] at a0 a2 g4
  obtain ⟨d1, d2⟩ := read_known (T := T) hx hct hw id l1
  rw [← hH] at d1
  have h1' := hx.1
  have h2' := count_le hx
  have h3' : x.ct.length ≤ 5248 := by rw [hct, Sys.digestWords]; split <;> omega
  have lw : (x.known id ++ π.take 10).length = (x.known id).length + 10 := by rw [List.length_append, l1]
  have pl : (reader T y).plan (cut (x.known id ++ π.take 10)) = trees y H.s :=
    congrArg (trees y) (show (dataAt y T x.words _).s = _ by rw [d1])
  refine Flat3.accepted (c := reader T y) (v := 0) (by rw [hy]; rfl) (reader_ok hm) hid
    (by rw [lw, known_length hw]; unfold Nw; omega) d2 a0
    (by simp only [reader, d1, if_pos ok]; exact a2) g4
    (by rw [pl]; exact fun tree e => (hb tree).same (s4 tree fun i _ hi => e i hi)) ?_
  rw [pl]
  refine fun i hi => (p4 i (Nat.zero_le _) hi).imp_right fun ⟨rt, c1, c2, c3⟩ => ⟨rt, c1, fun e j => ?_, c3⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.1 e
  have : j.val < 6 := j.2
  rw [c2 one_pos, if_pos (by rfl), Reader.cut_at _ (by rw [lw, known_length hw]; unfold Nw; show _ - 6 + _ < _; omega), lw,
    List.getD_append_right _ _ _ _ (by show _ ≤ _ - 6 + _; omega)]
  exact congrArg (List.getD _ · 0) (by show _ = _ - 6 + _ - _; omega)

theorem Proof.decoded : Decoded := by
  simp only [Decoded, Decode.Serves, Decode.Priced]
  decide +kernel

theorem decodes : ∀ x ∈ systems, let mu := x.2.n + 10; let l := level x.2
    mu - l.k = (group x.2).logMsg ∧ l.k ≤ mu ∧ l.k ≤ 2 ^ (mu - l.k) ∧ mu - l.k + l.rate ≤ 27 ∧
      rowsOf mu l * degOf mu l < (l.A - 1) ^ 2 ∧ l.A - 1 ≤ rowsOf mu l := by
  decide +kernel
/-- A table near the word is in the decoder's list. -/
theorem near_lam (hm : (b, y) ∈ systems) {s : ℕ} (hs : s + y.spare ≤ 2 ^ y.n) {f a : Tab K} (ha : a ∈ near y s f) :
    (fun i => a (i / 2 ^ (group y).logMsg) (i % 2 ^ (group y).logMsg)) ∈
      Candidates cm (y.n + 10) (level y) fun r c => if c ∈ listed y s then f r (stored c) else 0 := by
  obtain ⟨e0, e1, -⟩ := decodes _ hm
  have := Decode.near_lam (listed_sub hm hs) ha
  rwa [show (group y).kappa + (group y).logMsg = y.n + 10 from ((Nat.sub_eq_iff_eq_add' e1).1 e0).symm] at this
theorem slot_flat (a : Tab K) : (slot y fun c k => a ((c * 2 ^ (group y).logMsg + k) / 2 ^ (group y).logMsg)
    ((c * 2 ^ (group y).logMsg + k) % 2 ^ (group y).logMsg)) = slot y a :=
  funext₂ fun j i => ite_congr rfl (fun hi => congrArg (fun x => BitVec.ofNat 64 (wordNat Fields.β x))
    (Decode.flat_at a rfl (Nat.mod_lt i (by norm_num) : i % 128 < 2 ^ 7) _ j)) fun _ => rfl

theorem flat_at (S S' : Shake) (T T' : Table) : (@gameAt S T).flat = (@gameAt S' T').flat := Flat3.flat_game fun b => by
  have : ∀ (S : Shake) (T : Table) (y : Flat3.Sys), ((@reader S T y).plan, (@reader S T y).kd, (@reader S T y).other) =
      (fun m => trees y (count m), fun m : Words Nw => 2 + ((m.at 0).val + 63) / 64, 0) :=
    fun _ _ _ => by simp only [reader]
  cases systems.lookup b.val <;> simp only [Option.map_some, Option.map_none, this]
theorem holds_under {T T' : Table} (h : Under T (T', x.toShown)) {d} (hx : x.Holds T d) : x.Holds T' d := by
  refine ⟨⟨hx.1.1, fun t g u a ha => ?_⟩, hx.2⟩
  have e : ∑ i ∈ x.signers, T' (addr (x.key i)) * red flatRing (d i) = ∑ i ∈ x.signers, T (addr (x.key i)) * red flatRing (d i) :=
    sum_congr rfl fun i hi => congrArg (· * _) (h i hi)
  obtain ⟨τ, h1, h2⟩ := hx.1.2 t g u a ha
  exact ⟨τ, h1, h2.trans (congrFun (congrFun (congrFun e.symm t) g) u)⟩

/-- The check on the statements with the table T. -/
abbrev coreAt (T : Table) : Check Srt (Table × Shown) :=
  { core with rel := fun y w => Under T (y.1, y.2.toShown) → core.rel y w }
theorem fails (T : Table) :
    (coreAt T).plain.Fails 4094 fun R D => (gameAt T).Err R D ∨ (gameAt T).system.sys.ST D := by
  refine ⟨fun x π => ⟨by simp, fun id => verify_calls π id⟩, fun x π R D ⟨id, hid, hacc⟩ _ hno => .inl ?_⟩
  obtain ⟨T₁, x⟩ := x
  obtain ⟨hT, hno⟩ := Classical.not_imp.1 hno
  have dT (y t w) : dataOf y T₁ #x.signers (fun j => x.key (x.index j)) t w x.ct =
      dataOf y T #x.signers (fun j => x.key (x.index j)) t w x.ct := by rw [dataOf, dataOf, digest_under hT]
  replace hacc : Ends R (verify T₁ x π id) True := hacc
  rw [show verify T₁ x π id = verify T x π id by simp only [verify, dT]] at hacc
  unfold verify at hacc
  cases hy : systems.lookup x.byte.val with
  | none => rw [hy] at hacc; exact (of_eq_true hacc).elim
  | some y =>
    simp only [hy, Option.elim_some] at hacc
    split_ifs at hacc with hx
    swap
    · exact (of_eq_true hacc).elim
    obtain ⟨a, ha, hb⟩ := Flat3.ends_bind'.1 hacc
    obtain ⟨⟨_, T'⟩, rfl⟩ := Option.ne_none_iff_exists'.1 (of_eq_true hb)
    have hw := fun i hi => (hx.2.2.2 i hi).1
    obtain ⟨l1, ch, hc, hs, hA⟩ := run_accepted hx.1 hx.2.2.1 hw hy hid ha
    refine ⟨_, hA, fun hf => hno ?_⟩
    set m := cut (x.known id ++ π.take 10)
    have hm := mem_of_lookup hy
    obtain ⟨a, ha, h⟩ : ∃ a ∈ near y (count m) fun r c => Fields.word
        ((((gameAt T).flat D (.first x.byte m)).words 1 (leaf r)).at c), (dataAt y T x.words m).Witness (slot y a) := by
      have : ((gameAt T).V ch.cls).Finds x.words ((gameAt T).flat D ch.start) := hf
      rw [hc, hs] at this
      generalize hw : (gameAt T).flat D _ = w at this ⊢
      rw [gameAt, Flat3.game_some (c := reader T y) (by rw [hy]; rfl)] at this
      rw [show m = w.msg from hw ▸ rfl]
      exact this
    have d1 := (read_known (T := T) hx.1 hx.2.2.1 hw id l1).1
    have hc : count m = #x.signers := (show count m = (dataAt y T x.words m).s from rfl).trans (congrArg (·.s) d1)
    obtain ⟨-, e1, e2, e3, e4, e5⟩ := decodes _ hm
    have got := Decode.decode_ok (Proof.decoded _ hm) ⟨e1, e2, e3, e4, e5⟩ (ok := (fun W => (dataAt y T x.words m).Witness
      (slot y fun c k => W (c * 2 ^ (group y).logMsg + k))))
      ⟨_, near_lam hm (hc ▸ (byte_facts hx.1 hy).1) ha, by rw [slot_flat]; exact h⟩
    show x.Holds T₁ (extract R D (T₁, x) π)
    unfold extract
    simp only [show R (.keys x.words) = some id from hid, Option.getD_some, Option.elim_some, hy, flat_at _ _ T₁ T, dT]
    rw [d1, hc] at got
    exact holds_under hT (holds_of hx.1 (byte_facts hx.1 hy).2 hx.2.2.2 got)

theorem Proof.extracts : Extracts := fun T => by
  have h : ((coreAt T).named (·.2.hashes) cv).Bounds Flat3.nums 4096 := Proof.compileNamed Srt _ (gameAt T) _ _ (coreAt T) _ cv 4094
    (Flat3.rules (by positivity) fun b c hc => by
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hc
      exact reader_ok (mem_of_lookup hy))
    ⟨by simp [Flat3.numsOf], by simp [Flat3.numsOf],
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by decide)),
      le_rfl⟩ (fails T)
  refine ⟨fun n P hP => (h.1 n P hP).trans (le_of_eq (by simp [Flat3.error, Flat3.numsOf, show Flat3.Frame.hw = 6 from rfl]; ring)), ?_⟩
  intro i g a e ha he
  obtain rfl : i = inferInstanceAs (Fintype (Option (Fin 8 → Word) × Cell (Named Srt (Fin 8 → Word)))) := Subsingleton.elim _ _
  intro W _ K P ψ q d n hP hψ
  refine (@h.2 g a e ha he W _ K P ψ q d n hP hψ).trans (le_of_eq ?_)
  simp [Flat3.quantumError, Flat3.numsOf, div_eq_mul_inv]

/-! ## The two schemes -/

theorem first_spec {i} (hi : i ∈ x.signers) : let j := x.first (x.key i, x.message i)
    j ∈ x.signers ∧ x.key j = x.key i ∧ x.message j = x.message i :=
  have := Nat.sInf_mem (s := {j | j ∈ x.signers ∧ (x.key j, x.message j) = (x.key i, x.message i)}) ⟨i, hi, rfl⟩
  ⟨this.1, Prod.mk.inj this.2⟩
theorem digest_faithful (b) : (byDigest b).Faithful := by
  intro X s lists (x : Shown) w e ⟨h1, inj, long⟩ hr he
  obtain ⟨T, hT⟩ : ∃ T : Table, T = Streams.matrices Ring.source X := ⟨_, rfl⟩
  replace hr : x.Holds (x.cut T) w := by rw [hT]; exact hr
  obtain ⟨⟨ho, ho'⟩, hv⟩ := holds_under (T' := T) (T := x.cut T) (fun i hi => (under_cut T x.toShown i hi).symm) hr
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  replace hj := (mem_sort _).1 hj
  let idx : Addr → ℕ := Function.invFunOn (fun i => addr (x.key i)) x.signers
  have hidx : ∀ i ∈ x.signers, idx (addr (x.key i)) = i := fun i hi => inj.leftInvOn_invFunOn hi
  have hf : x.first (x.key j, x.message j) = j := inj (first_spec hj).1 hj (congrArg addr (first_spec hj).2.1)
  refine ⟨mem_image_of_mem _ hj, card_image_le.trans h1, fun α => (w (idx α), x.w₁ (x.first (x.key j, x.message j))),
    ⟨⟨fun α hα => long α (mem_places.2 (mem_image.1 hα)), fun α hα => ?_, ?_⟩, fun _ _ => rfl⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hα
    show InRange flatRing (w (idx (addr (x.key i))))
    rw [hidx i hi]; exact ho i hi
  · have e : ∑ α ∈ x.signers.image fun i => addr (x.key i), T α * red flatRing (w (idx α)) =
        ∑ i ∈ x.signers, T (addr (x.key i)) * red flatRing (w i) :=
      (sum_image inj).trans (sum_congr rfl fun i hi => by rw [hidx i hi])
    intro t g u a ha
    obtain ⟨τ, h1, h2⟩ := ho' t g u a ha
    exact ⟨τ, h1, hT ▸ h2.trans (congrFun (congrFun (congrFun e.symm t) g) u)⟩
  · show Relaxed _ _ (x.w₁ (x.first (x.key j, x.message j))) (vector (w (idx (addr (x.key j)))))
    rw [hidx j hj, hf]
    exact hv j hj
theorem extraction_faithful (b T) : (byExtraction b T).Faithful := by
  intro _ s lists (x : Shown) w e _ (hr : x.Holds T w) he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  obtain ⟨h1, h2, h3⟩ := first_spec ((mem_sort _).1 hi)
  refine ⟨mem_singleton_self _, le_rfl, fun _ => _, rfl, ?_⟩
  have h := hr.2 _ h1
  rw [h2, h3] at h
  exact h
theorem binds : tagged.Binds (Streams.narrow Ring.source) := fun K T α s d X h1 h2 h3 h4 h5 =>
  Prod.ext (tails.1 K T α s d.1 (fun α => (X α).1) h1 h2 h3 h4 h5.1) (h5.2 α h3).symm

theorem fit (b) : FormOk (byDigest b) addr (1 / 2 ^ 276) :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, ⟨_, binds, tails.2⟩, digest_faithful b⟩
theorem under_stmt {b} (T) (y : Table × Shown) (h : ∃ o, y = (byDigest b).stmt T () o) :
    Under (Streams.matrices Ring.source T) (y.1, y.2.toShown) := by
  obtain ⟨_, e⟩ := h; rw [e]; exact under_cut _ _
theorem under_all (T) (y : Table × Shown) (h : ∃ x, y = (T, x)) : Under T (y.1, y.2.toShown) := by
  obtain ⟨x, rfl⟩ := h; exact fun _ _ => rfl

theorem Proof.classical : Bounds := fun b => (fit b).classically carried.2.2.1 (extraction_faithful b)
  (fun T _ => on_mono (under_stmt T) (extracts _).1) fun T _ _ => on_mono (under_all T) (extracts T).1

attribute [local irreducible] Ring.source in
theorem digest_local (b) : Lazy.Local (F := byDigest b) fun x : Shown => x.places := by
  intro T T' (x : Shown) h
  refine ⟨fun _ => Prod.ext (funext fun α => ite_congr rfl (fun a => matrices_congr (h α a)) fun _ => rfl) rfl,
    fun _ => and_congr_right' (and_congr_right' (forall₂_congr fun α a => by rw [h α a])), fun K w e _ => ?_⟩
  refine congrArg (fun G => (x.w₁ (x.first e), vector (decode flatRing K G x.value)))
    (sum_congr rfl fun β hβ => matrices_congr (h β ?_))
  exact mem_places.2 (mem_image.1 hβ)
attribute [local irreducible] Ring.source in
theorem Proof.onDemand : OnDemand := fun b => (fit b).lazily (P := planted) carried.2.2.2.1 (digest_local b) carried.2.2.2.2
  fun T _ => on_mono (under_stmt T) (extracts _).1

theorem Proof.quantum : QuantumBounds := fun b i g a e ha he =>
  have h := fun T => @(extracts T).2 i g a e ha he
  (fit b).quantumly carried.2.2.1 (extraction_faithful b) (fun T _ => on_mono' (under_stmt T) (h _))
    fun T _ _ => on_mono' (under_all T) (h T)

end Aggregate.Half
