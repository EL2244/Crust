import Refine.Nunatak.Proof.Signer.OpenProof
import Refine.Nunatak.Proof.Dealer.Forms
import Refine.Nunatak.Proof.Dealer.Sides
import Refine.Nunatak.Proof.Dealer.Tags
/-! # The digests and tags of the dealer's part, and round 0 -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open _root_.Nunatak.Adder (Bit bit Slot carryAt)

/-- The tags decode in the bytes z: 256 key tags, then two vector tags in each of n attempts. -/
def TagsFit (n : ℕ) (z : Bytes) : Prop := z.length = 6912 + 86 * n ∧ (∀ k < 256, (residuesAt 24 9 z (27 * k)).isSome) ∧
  ∀ t < n, (residuesAt 24 9 z (6912 + 86 * t + 32)).isSome ∧ (residuesAt 24 9 z (6912 + 86 * t + 59)).isSome
theorem decode_some (y : Slice U8) (a : Usize) (h : a.val + 27 ≤ y.val.length) :
    nunatak.tags.decode y a ⦃ r => r.isSome = (residuesAt 24 9 (bytes y.val) a.val).isSome ⦄ :=
  WP.spec_mono (Refine.Nunatak.decode_spec y a h) fun r e => by
    cases r <;> cases h : residuesAt 24 9 (bytes y.val) a.val <;> simp_all
theorem check_tags_spec (y : Slice U8) (n : Usize) (few : n.val ≤ 64) : nunatak.engine.check_tags y n ⦃ r =>
    r = if TagsFit n.val (bytes y.val) then .Ok () else .Err .Malformed ⦄ := by
  have tb : nunatak.tags.TAG_BYTES = ok 27#usize := by
    obtain ⟨r, e, v⟩ := WP.spec_imp_exists tag_len
    rw [e]; congr 1; scalar_tac
  have kt : nunatak.tags.KEY_TAGS = 256#usize := by unfold nunatak.tags.KEY_TAGS; rfl
  have fb : nunatak.tags.FIELD_BYTES = 32#usize := by unfold nunatak.tags.FIELD_BYTES; rfl
  have att : nunatak.engine.ATTEMPT_TAGS = ok 86#usize := by
    obtain ⟨r, e, v⟩ := WP.spec_imp_exists attempt_len
    rw [e]; congr 1; scalar_tac
  unfold nunatak.engine.check_tags
  simp only [tb, att, kt, bind_tc_ok]
  step as ⟨keys, hk⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  split
  · rename_i z
    exact (WP.spec_ok _).2 (if_neg fun w => by have := w.1; simp only [bytes, List.length_map] at this; scalar_tac).symm
  rename_i z
  have len : y.val.length = 6912 + 86 * n.val := by scalar_tac
  have first : nunatak.engine.check_tags_loop0 ⟨0#usize, 256#usize⟩ y true ⦃ b =>
      (b = true ↔ ∀ k < 256, (residuesAt 24 9 (bytes y.val) (27 * k)).isSome) ⦄ := by
    unfold nunatak.engine.check_tags_loop0
    refine range_loop (fun x : _ × _ => nunatak.engine.check_tags_loop0.body y x.1 x.2) 256
      (fun m b => b = true ↔ ∀ k < m, (residuesAt 24 9 (bytes y.val) (27 * k)).isSome) _ _ _ rfl (by simp) (by simp) ?_ ?_
    · intro m it it' b lt e h
      simp only [nunatak.engine.check_tags_loop0.body, e, tb, bind_tc_ok]
      step as ⟨a, ha⟩
      step with decode_some y a (by omega) as ⟨o, ho⟩
      refine ⟨_, rfl, ?_⟩
      rw [Nat.forall_lt_succ_right, ← h, Bool.and_eq_true, show 27 * m.val = a.val by omega, ← ho]
    · intro it b e h
      simp only [nunatak.engine.check_tags_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  step with first as ⟨all, hall⟩
  have second : nunatak.engine.check_tags_loop1 ⟨0#usize, n⟩ y keys 86#usize all ⦃ b => (b = true ↔ all = true ∧ ∀ t < n.val,
      (residuesAt 24 9 (bytes y.val) (6912 + 86 * t + 32)).isSome ∧ (residuesAt 24 9 (bytes y.val) (6912 + 86 * t + 59)).isSome) ⦄ := by
    unfold nunatak.engine.check_tags_loop1
    refine range_loop (fun x : _ × _ => nunatak.engine.check_tags_loop1.body y keys 86#usize x.1 x.2) n.val
      (fun m b => b = true ↔ all = true ∧ ∀ t < m, (residuesAt 24 9 (bytes y.val) (6912 + 86 * t + 32)).isSome ∧
        (residuesAt 24 9 (bytes y.val) (6912 + 86 * t + 59)).isSome) _ _ _ rfl (by simp) (by simp) ?_ ?_
    · intro m it it' b lt e h
      simp only [nunatak.engine.check_tags_loop1.body, e, tb, fb, bind_tc_ok]
      step as ⟨a₀, h₀⟩
      step as ⟨a₁, h₁⟩
      step as ⟨a, ha⟩
      step with decode_some y a (by omega) as ⟨o, ho⟩
      step as ⟨a', ha'⟩
      step with decode_some y a' (by omega) as ⟨o', ho'⟩
      refine ⟨_, rfl, ?_⟩
      rw [Nat.forall_lt_succ_right, ← and_assoc, ← h, Bool.and_eq_true, Bool.and_eq_true, and_assoc,
        show 6912 + 86 * m.val + 32 = a.val by omega, show 6912 + 86 * m.val + 59 = a'.val by omega, ← ho, ← ho']
    · intro it b e h
      simp only [nunatak.engine.check_tags_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  step with second as ⟨all', hall'⟩
  have fit : TagsFit n.val (bytes y.val) ↔ all' = true := by
    rw [hall', hall]; exact ⟨fun w => w.2, fun w => ⟨by simpa [bytes] using len, w⟩⟩
  split
  · exact (WP.spec_ok _).2 (if_pos (fit.2 ‹_›)).symm
  · exact (WP.spec_ok _).2 (if_neg fun w => ‹¬ _› (fit.1 w)).symm
theorem sum_bits (w n : ℕ) : ∑ i ∈ Finset.range n, w / 2 ^ i % 2 * 2 ^ i = w % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.mul_comm]
theorem decodeTag_words (y : Bytes) (a : ℕ) : (decodeTag (wordsAt y a)).isSome = (residuesAt 24 9 y a).isSome := by
  have v (r : Fin 9) : ∑ i : Fin 24, (wordsAt y a r i).val * 2 ^ i.val = bitsAt 24 y a r := by
    rw [bitsAt, ← sum_bits, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wordsAt, bitsFrom, show 8 * (a + 3 * r.val) + i.val = 8 * a + (24 * r.val + i.val) by omega, ← bitIn_drop, ← bit_number,
      bit_val, Nat.div_div_eq_div_mul, ← pow_add]
  have w (r : Fin 9) : (decodeQ (wordsAt y a r)).isSome ↔ bitsAt 24 y a r < q := by
    simp only [decodeQ, v]; split <;> simp [*]
  unfold decodeTag residuesAt
  by_cases h : ∀ i < 9, bitsAt 24 y a i < q
  · rw [if_pos h, dif_pos fun j => (w j).2 (h j j.2), Option.isSome_some, Option.isSome_some]
  · have n : ¬ ∀ j, (decodeQ (wordsAt y a j)).isSome := fun z => h fun i hi => (w ⟨i, hi⟩).1 (z ⟨i, hi⟩)
    rw [if_neg h, dif_neg n]
theorem residuesAt_drop (y : Bytes) (a b : ℕ) : residuesAt 24 9 (y.drop a) b = residuesAt 24 9 y (a + b) := by
  have e : bitsAt 24 (y.drop a) b = bitsAt 24 y (a + b) := by funext i; simp only [bitsAt, List.drop_drop]
  unfold residuesAt; rw [e]
/-- The tags at the end of a part decode exactly when the crate's test passes. -/
theorem tail_fits {n : ℕ} (few : n ≤ 64) (y : Bytes) (a : ℕ) (len : y.length = a + 7136 + 86 * n) :
    ((∀ k, (decodeTag ((tailOf n y a).2.2.1 k)).isSome) ∧ ∀ t, (decodeAttempt ((tailOf n y a).2.2.2 t)).isSome) ↔
      TagsFit n (y.drop (a + 224)) := by
  have two (w : AttemptWords etaMac) : (decodeAttempt w).isSome ↔ (decodeTag w.1).isSome ∧ (decodeTag w.2.1).isSome := by
    unfold decodeAttempt; cases decodeTag w.1 <;> cases decodeTag w.2.1 <;> simp
  have zero : (decodeTag 0).isSome := by simp [decodeTag, decodeQ, q]
  simp only [TagsFit, residuesAt_drop, ← decodeTag_words, two, tailOf, List.length_drop]
  refine ⟨fun h => ⟨by omega, fun k hk => h.1 ⟨k, hk⟩, fun t ht => ?_⟩, fun h => ⟨fun k => h.2.1 k k.2, fun t => ?_⟩⟩
  · have := h.2 ⟨t, by simp only [Engine.cap]; omega⟩
    rw [if_pos ht] at this
    simpa only [show a + 224 + (6912 + 86 * t + 32) = a + 7136 + 86 * t + 32 by omega,
      show a + 224 + (6912 + 86 * t + 59) = a + 7136 + 86 * t + 59 by omega] using this
  · split
    · simpa only [show a + 224 + (6912 + 86 * t.val + 32) = a + 7136 + 86 * t.val + 32 by omega,
        show a + 224 + (6912 + 86 * t.val + 59) = a + 7136 + 86 * t.val + 59 by omega] using h.2.2 t ‹_›
    · exact ⟨zero, zero⟩
theorem tail_tags (n : ℕ) (y : Bytes) (a : ℕ) :
    (tailOf n (List.replicate 224 0 ++ y.drop (a + 224)) 0).2.2 = (tailOf n y a).2.2 := by
  rw [tailOf_eq, tailOf_eq]
  refine Agree.tags fun m _ => ?_
  rw [bitIn_append_right List.length_replicate, bitIn_drop]
theorem clone_bytes (v : alloc.vec.Vec U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v := by
  obtain ⟨s', e, h⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]

variable [nunatak.Ext]
theorem chain_of_spec {k sid s seed r p g} (K : Keyed k sid s seed) (G : Digests p s g) (h : IsPlan r p) (ok : p.Ok)
    (y : Slice U8) (sizes : Slice Usize) (hz : nats sizes.val = (List.range 5).map (32 * Check.count (dealerSlots p) ·)) :
    nunatak.engine.chain_of k sid r y sizes ⦃ o => if y.val.length < dealtLen p + levelsLen p then o = .Err .Malformed else
      ∃ (d : alloc.vec.Vec U8) (e : Usize), o = .Ok (⟨d⟩, e) ∧ e.val = dealtLen p + levelsLen p ∧ let z := twoOf p (bytes y.val)
        bytes d.val = (g (.digest (seed s).salt s (.dealt z.1)) ::
          List.ofFn fun i => g (.digest (seed s).salt s (.level i (z.2.1 i)))).flatMap b64Bytes ⦄ := by
  have zl : sizes.val.length = 5 := by simpa [nats] using congrArg List.length hz
  have size (i : ℕ) (hi : i < sizes.val.length) : sizes.val[i].val = 32 * Check.count (dealerSlots p) i := by
    have := congrArg (·[i]?) hz
    simpa only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range (show i < 5 by omega),
      Option.map_some, Option.some.injEq] using this
  have cap (i : ℕ) (hi : i ≤ 5) := offset_le (dealerSlots_le ok) hi
  obtain ⟨f₁, -, f₂, -⟩ := id ok
  simp only [Engine.cap] at f₁ f₂
  have al := h.lengths.2
  have fr := h.fresh
  have room : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have dl : dealtLen p = 5600 * p.fresh + 6144 * p.attempts.length := by simp [dealtLen, sideLen, Side.n, Side.b, Side.coords]; omega
  have ll : levelsLen p = 32 * Check.offset (dealerSlots p) 5 := by rw [levelsLen, offset_five]
  unfold nunatak.engine.chain_of
  have w₁ := words_spec .nonce; have w₂ := words_spec .commit
  simp only [decide_true, if_true, reduceCtorEq, decide_false, Bool.false_eq_true, if_false] at w₁ w₂
  step with w₁ as ⟨a₁, h₁⟩
  replace h₁ : a₁.val = 20 := h₁
  step as ⟨a₂, h₂⟩
  step with Refine.Nunatak.dealt_bytes_spec .Nonce a₂ (by rw [h₁] at h₂; omega) as ⟨a₃, h₃⟩
  step with w₂ as ⟨a₄, h₄⟩
  replace h₄ : a₄.val = 24 := h₄
  step as ⟨a₅, h₅⟩
  step with Refine.Nunatak.dealt_bytes_spec .Commit a₅ (by scalar_tac) as ⟨a₆, h₆⟩
  replace h₃ : a₃.val = 8 * 35 * a₂.val := h₃
  replace h₆ : a₆.val = 8 * 32 * a₅.val := h₆
  step as ⟨dealt, hd⟩
  have hd' : dealt.val = dealtLen p := by rw [dl]; scalar_tac
  have sum : nunatak.engine.chain_of_loop0 ⟨0#usize, sizes.len⟩ sizes dealt ⦃ e => e.val = dealtLen p + levelsLen p ⦄ := by
    unfold nunatak.engine.chain_of_loop0
    refine range_loop (fun x : _ × _ => nunatak.engine.chain_of_loop0.body sizes x.1 x.2) 5
      (fun m e => e.val = dealtLen p + 32 * Check.offset (dealerSlots p) m) _ _ _ zl (by simp) (by simp [hd', Check.offset]) ?_ ?_
    · intro m it it' e lt nx he
      have := cap (m.val + 1) lt
      simp only [nunatak.engine.chain_of_loop0.body, nx, bind_tc_ok]
      step as ⟨b, hb⟩
      have hb' : b.val = 32 * Check.count (dealerSlots p) m.val := by rw [hb, size]
      simp only [Check.offset] at this
      step as ⟨e', he'⟩
      exact ⟨_, rfl, by rw [he', he, hb', Check.offset]; omega⟩
    · intro it e nx he
      simp only [nunatak.engine.chain_of_loop0.body, nx, bind_tc_ok]
      exact ⟨_, rfl, ll ▸ he⟩
  step with sum as ⟨e, he⟩
  split
  · exact (WP.spec_ok _).2 (by rw [if_pos (by scalar_tac)])
  rename_i long
  have long : dealtLen p + levelsLen p ≤ y.val.length := by scalar_tac
  step as ⟨u, hu, hu'⟩
  have ul : u.val.length = dealtLen p := by rw [hu]; simp [List.slice]; omega
  step with chain_new_spec K G ok u ul as ⟨c₀, hc₀⟩
  have ub : dealtOf p (bytes u.val) = (twoOf p (bytes y.val)).1 := Agree.dealt fun n hn => by
    rw [hu, show bytes (List.slice 0 dealt.val y.val) = (bytes y.val).take dealt.val by simp [bytes, List.slice, List.map_take],
      bitIn_take (by omega)]
  rw [ub] at hc₀
  let lv (i : Fin 5) := g (.digest (seed s).salt s (.level i ((twoOf p (bytes y.val)).2.1 i)))
  have chain : nunatak.engine.chain_of_loop1 ⟨0#usize, sizes.len⟩ y sizes c₀ dealt ⦃ c => Chained c (seed s).salt s
      (g (.digest (seed s).salt s (.dealt (twoOf p (bytes y.val)).1)) :: List.ofFn lv) ⦄ := by
    unfold nunatak.engine.chain_of_loop1
    refine range_loop (fun x : _ × _ × _ => nunatak.engine.chain_of_loop1.body y sizes x.1 x.2.1 x.2.2) 5
      (fun m x => x.2.val = dealtLen p + 32 * Check.offset (dealerSlots p) m ∧ Chained x.1 (seed s).salt s
        (g (.digest (seed s).salt s (.dealt (twoOf p (bytes y.val)).1)) :: (List.ofFn lv).take m)) _ _ _ zl (by simp)
      ⟨by simp [hd', Check.offset], hc₀⟩ ?_ ?_
    · rintro m it it' ⟨c, a⟩ lt nx ⟨ha, hc⟩
      have up := offset_succ_le (dealerSlots p) lt
      have small := count_le (dealerSlots_le ok) lt
      have := cap 5 le_rfl
      dsimp only at ha hc
      simp only [nunatak.engine.chain_of_loop1.body, nx, bind_tc_ok]
      step as ⟨b, hb⟩
      have hb' : b.val = 32 * Check.count (dealerSlots p) m.val := by rw [hb, size]
      rw [← offset_five] at up
      step as ⟨a', ha'⟩
      step as ⟨w, hw, hw'⟩
      have wl : w.val.length = 32 * Check.count (dealerSlots p) m.val := by rw [hw]; simp [List.slice]; omega
      step with chain_add_spec hc G ⟨m.val, lt⟩ (by simp; omega) w wl (by omega) as ⟨c', hc'⟩
      step as ⟨b', hb''⟩
      step as ⟨a'', ha''⟩
      refine ⟨_, rfl, by show a''.val = _; rw [ha'', hb'', size, ha, Check.offset]; omega, ?_⟩
      have lvl : levelOf (Check.count (dealerSlots p) m.val) (bytes w.val) 0 = (twoOf p (bytes y.val)).2.1 ⟨m.val, lt⟩ :=
        Agree.level fun n hn => by
          rw [hw, show bytes (List.slice a.val a'.val y.val) = ((bytes y.val).drop a.val).take (a'.val - a.val) by
            simp [bytes, List.slice, List.map_take, List.map_drop], bitIn_take (by omega), bitIn_drop, ha]
          simp
      rw [ofFn_take lv m.val lt, ← List.cons_append]
      rw [lvl] at hc'
      exact hc'
    · rintro it ⟨c, a⟩ nx ⟨-, hc⟩
      simp only [nunatak.engine.chain_of_loop1.body, nx, bind_tc_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hc⟩
  step with chain as ⟨c, hc⟩
  rw [clone_bytes, bind_tc_ok]
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  exact (WP.spec_ok _).2 ((if_neg (by omega)).mpr ⟨_, e, rfl, he, hc.digests⟩)

end Refine.Nunatak.Engine.Exchange
