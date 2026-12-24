import Refine.GraupelKeygen.Witness.Run
import Refine.GraupelKeygen.Proof.LateBase
import Refine.Graupel.Proof.Start
/-! # The same run on the code -/
noncomputable section
namespace Refine.GraupelKeygen.Witness
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ count digit)
open Refine.GraupelFhe (Limbs)

theorem exists_bytes {y : Bytes} (h : y.length < 2 ^ 32) : ∃ v : alloc.vec.Vec U8, bytes v.val = y :=
  let ⟨v, _, hv⟩ := spec_imp_exists (vec_spec y (small_fits h)); ⟨v, hv⟩
theorem exists_zeros (ty) {n : ℕ} (h : n < 2 ^ 32) : ∃ v : alloc.vec.Vec (UScalar ty), nats v.val = List.replicate n 0 :=
  let ⟨v, _, hv⟩ := spec_imp_exists (zeros_spec ty h); ⟨v, hv⟩
theorem exists_elts {n : ℕ} (h : n < 2 ^ 32) : ∃ v : alloc.vec.Vec moulin_core.field.F3, Elts v.val (0 : Fin n → F) := by
  refine ⟨.from (List.replicate n (Array.repeat 3#usize 0#u64)) (small_fits (by rwa [List.length_replicate])), ?_⟩
  rw [Elts, alloc.vec.Vec.from_val, show List.ofFn (0 : Fin n → F) = List.replicate n 0 from List.ofFn_const ..]
  refine List.forall₂_of_length_eq_of_get (by simp) fun _ _ _ => ?_
  simp only [List.get_eq_getElem, List.getElem_replicate, Elt, map_zero]
  exact below_zero (by simp [nats])
theorem exists_rows' (n w : ℕ) (h : n * w < 2 ^ 32) (hn : n < 2 ^ 32) (hw : w < 2 ^ 32) (first : Bool) :
    ∃ R, Stores R first (⟨0, 0, 0, 0⟩ : RowsOf n w) := by
  obtain ⟨a, ha⟩ := exists_zeros .U64 h
  obtain ⟨b, hb⟩ := exists_elts hn
  obtain ⟨c, hc⟩ := exists_elts h
  exact ⟨⟨.ofNatCore w (by have := small_fits hw; scalar_tac), if first then 1#u64 else 0#u64, a, b, a, c⟩, by simp, by cases first <;> rfl,
    below_zero ha, hb, below_zero ha, hc⟩
theorem exists_wide {n : ℕ} (h : n < 2 ^ 32) {f : ℕ → ℤ} (hf : ∀ k, f k = 0) : ∃ v : alloc.vec.Vec I128, ints v.val = upTo n f := by
  refine ⟨.from (List.replicate n 0#i128) (small_fits (by rwa [List.length_replicate])), ?_⟩
  rw [alloc.vec.Vec.from_val, show f = fun _ => 0 from funext hf, upTo_const, ints, List.map_replicate]
  rfl
theorem exists_masks : ∃ m, MasksAre m high := by
  obtain ⟨a, ha⟩ := exists_wide (n := At.bits) (by norm_num) fun k => (masks_high k 0).1
  obtain ⟨b, hb⟩ := exists_wide (n := 128) (by norm_num) fun k => (masks_high k 0).2.1
  obtain ⟨c, hc⟩ := exists_wide (n := 28672) (by norm_num) fun k => (masks_high k 0).2.2.1
  obtain ⟨d, hd⟩ := exists_wide (n := 512) (by norm_num) fun k => (masks_high k 0).2.2.2.1
  obtain ⟨e, he⟩ := exists_wide (n := 512) (by norm_num) fun k => (masks_high k 0).2.2.2.2.1
  obtain ⟨f, hf⟩ := exists_wide (n := 4364) (by norm_num) fun k => (masks_high (ofDigit k).2 (ofDigit k).1).2.2.2.2.2
  exact ⟨⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩, ⟨e⟩, ⟨f⟩⟩, ha, hb, hc, hd, he, hf⟩

/-- The state of party j that has sent round 23. -/
theorem exists_first (w : Wide) {j : ℕ} (h3 : j < 3) : ∃ s st, LateIs loud s st ∧ Calm j 23 st := by
  letI := opens
  let ch : Chan := ⟨first 3, j, fun _ => noughts 32, noughts 64, noughts 64, true, none, 1, none⟩
  obtain ⟨S, -, hS⟩ := spec_imp_exists (words_spec .U8 [1, 2, 3] (small_fits (by decide)) (by decide))
  obtain ⟨K, hK⟩ := exists_bytes (y := noughts 96) (by simp)
  obtain ⟨Z, hZ⟩ := exists_bytes (y := noughts 64) (by simp)
  obtain ⟨long, hl⟩ := exists_rows' 1 256974 (by norm_num) (by norm_num) (by norm_num) (decide (j = 0))
  obtain ⟨small, hs⟩ := exists_rows' 16 3 (by norm_num) (by norm_num) (by norm_num) (decide (j = 0))
  obtain ⟨a, ha⟩ := exists_bytes (y := key 0) (by rw [key_length]; norm_num)
  obtain ⟨b, hb⟩ := exists_bytes (y := key 1) (by rw [key_length]; norm_num)
  obtain ⟨c, hc⟩ := exists_bytes (y := key 2) (by rw [key_length]; norm_num)
  obtain ⟨μ, hμ⟩ := exists_masks
  obtain ⟨J, hJ⟩ : ∃ J : Usize, J.val = j := ⟨.ofNatCore j (by have := small_fits (show j < 2 ^ 32 by omega); scalar_tac), by simp⟩
  have hch : ChannelIs ⟨⟨.KeyGen, S, 0#usize⟩, J, true, empty _, empty _, none, K, 1#u16, none, none, .new _⟩ ch :=
    ⟨by simp [partiesOf, hS, ch, first, List.range'], ⟨by simp [ch, first], by simp [ch, first], fun _ => rfl⟩, hJ, bytes_empty _, bytes_empty _,
      rfl, rfl, rfl, nofun, rfl, fun _ => nofun, fun _ => ⟨List.mem_range.2 h3, by
        have := congrArg List.length hK; rwa [bytes_length, List.length_replicate] at this, fun k hk => by
        have : k < 3 := List.mem_range.1 (List.mem_of_mem_erase hk)
        show noughts 32 = ((bytes (alloc.vec.Vec.val K)).drop _).take 32
        rw [hK, piece_zero (by omega)]⟩⟩
  obtain ⟨r, -, s, m, -, -, st, e, h⟩ := spec_imp_exists (begin_spec (lawful_loud w) ⟨_, ⟨Z, Z, Z, Z, Z⟩, (long, small), if j < 2 then some μ else none⟩
    ⟨ch, ⟨[], none, fun _ => some (noughts 64)⟩, bare, if j < 2 then some high else none⟩ ⟨2#u8, 0#u64, .from [a, b, c] (small_fits (by simp))⟩ trio
    ⟨empty _⟩ hch rfl rfl rfl ⟨nofun, hZ, hZ, hZ, fun _ _ hy => by rw [← Option.some.inj hy, List.length_replicate]⟩ ⟨hl, hs⟩
    (by dsimp only; split; exacts [.some hμ, .none]) (by show _ ↔ j < 2; dsimp only; split <;> simp [*])
    ⟨rfl, rfl, by simp [owned, ha, hb, hc, trio]⟩ trio_valid)
  obtain rfl := Option.some.inj e
  exact ⟨s, _, h, h3, rfl, rfl, rfl, rfl, by simp [Late.sendValues, Late.send], fun _ => rfl, rfl, fun _ => rfl, rfl, fun _ _ => rfl,
    fun _ _ => ⟨rfl, fun _ _ hf hl => (unlisted hf hl).elim⟩, fun a => by omega, fun a => by omega⟩

variable (rounds : ∀ X, @Rounds X) (w : Wide)
include rounds w
theorem call {s st y z} (h : LateIs loud s st) (hy : y.length < 2 ^ 32) (e : st.step mute loud y = .ok z) : ∃ (Y : Slice U8) (o : _) (m : _),
    @late.Late.impl.round opens s Y = ok (.Ok (o, m)) ∧ MoveIs m z.1 ∧ Option.Rel (LateIs loud) o z.2 := by
  obtain ⟨v, hv⟩ := exists_bytes hy
  obtain ⟨r, hr, hg⟩ := spec_imp_exists (rounds opens loud (lawful_loud w) s st v.deref h)
  rw [show bytes v.deref.val = y by simpa using hv, show @calls opens.toMoulinUnaided = mute from rfl, e] at hg
  rcases r with ⟨o, m⟩ | a
  · exact ⟨_, o, m, hr, hg⟩
  · exact hg.elim
theorem next {s st Q} (h : LateIs loud s st) (hq : Leads st Q) : ∃ (Y : Slice U8) (s' : _) (m : _) (st' : _),
    @late.Late.impl.round opens s Y = ok (.Ok (some s', m)) ∧ LateIs loud s' st' ∧ Q st' := by
  obtain ⟨y, hy, z, e, t, ht, q⟩ := hq
  obtain ⟨Y, o, m, hr, -, ho⟩ := call rounds w h hy e
  rw [ht] at ho
  cases ho with
  | some ho => exact ⟨Y, _, m, t, hr, ho, q⟩
omit rounds w in
theorem party_call [Ext] {E} (I : moulin_mpc.engine.Engine E) (c) {p : party.Party E} {s y o m} (he : p.early = none) (hs : p.late = some s)
    (hr : late.Late.impl.round s y = ok (.Ok (o, m))) : ∃ p', party.Party.round I p c y = ok (.Ok m, p') ∧ p'.early = none ∧ p'.late = o := by
  unfold party.Party.round party.Party.step
  simp only [Std.lift, bind_tc_ok, Refine.Graupel.held_eq, core.mem.replace, core.option.Option.take, he, hs, core.option.Option.ok_or, branch_ok,
    Std.uncurry_apply_pair, hr]
  exact ⟨_, rfl, rfl, rfl⟩
theorem takes {j E} (I : moulin_mpc.engine.Engine E) (c) : ∀ n r, r + n = 31 → 23 ≤ r → ∀ (p : party.Party E) s st, p.early = none → p.late = some s →
    LateIs loud s st → Calm j r st → ∃ ys : List (Slice U8), ys.length = n ∧ @Takes opens E I c
      (fun p => ∃ y z p', @party.Party.round opens E I p c y = ok (.Ok (.Store z), p')) p ys
  | 0, r, e, _, p, s, st, he, hs, h, hc => by
    obtain rfl : r = 31 := e
    obtain ⟨y, hy, z, e⟩ := calm31 hc
    obtain ⟨Y, o, m, hr, hm, -⟩ := call rounds w h hy e
    obtain ⟨p', hp, -⟩ := @party_call opens E I c p s Y o m he hs hr
    cases m with
    | Store x => exact ⟨[], rfl, Y, x, p', hp⟩
    | _ => exact hm.elim
  | n + 1, r, e, lo, p, s, st, he, hs, h, hc => by
    have hq : Leads st (Calm j (r + 1)) := by
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 := by omega
      exacts [calm23 hc, calm24 hc, calm25 hc, calm26 hc, calm27 hc, calm28 hc, calm29 hc, calm30 hc]
    obtain ⟨Y, s', m, st', hr, h', hc'⟩ := next rounds w h hq
    obtain ⟨p', hp, he', hs'⟩ := @party_call opens E I c p s Y _ m he hs hr
    obtain ⟨ys, hl, ht⟩ := takes I c n (r + 1) (by omega) (by omega) p' s' st' he' hs' h' hc'
    exact ⟨Y :: ys, by rw [List.length_cons, hl], m, p', hp, ht⟩
omit w
theorem reaches_of : Reaches := fun w => by
  refine ⟨opens, loud, lawful_loud w, fun _ _ _ => rfl, fun _ _ _ => rfl,
    ⟨noughts 64, [], trio, encode (trio.task loud), [], fun ε ω => ?_⟩, fun E I c j hj => ?_⟩
  · have m : loud.pub (noughts 64) ∈ trio.keys := List.mem_cons_self
    have i : trio.keys.idxOf (loud.pub (noughts 64)) < 3 := List.idxOf_lt_length_of_mem m
    have v : trio.Valid loud := trio_valid
    have free {com n} : ¬ Taken [] com n := nofun
    simp only [Stage.start, test_pos (And.intro v m), test_pos free, true_and, check_pos trivial, ok_bind, engine_ok, Coins.nonce, due, begin, pure_bind]
    rw [check_pos (by simpa [nonces, senders, plain, Committee.channel, Parties.places, first, show trio.N = 3 from rfl] using i)]
    exact ⟨_, rfl⟩
  · obtain ⟨s, st, h, hc⟩ := exists_first w hj
    obtain ⟨ys, hl, ht⟩ := takes rounds w I c 8 23 rfl le_rfl ⟨s.committee, s.lasting, none, none, some s⟩ s st rfl rfl h hc
    exact ⟨_, s, st, ys, rfl, rfl, h, hc.round, by rw [hc.com]; rfl, by rw [hc.com]; rfl, hc.place, hl, ht⟩
end Refine.GraupelKeygen.Witness
