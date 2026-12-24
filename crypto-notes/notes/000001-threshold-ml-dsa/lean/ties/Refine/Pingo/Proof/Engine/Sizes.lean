import Refine.Pingo.Proof.Engine.Holds
import Refine.Pingo.Proof.Engine.Encode
import Refine.Pingo.Proof.Hash
import Refine.Pingo.Proof.Steps.Facts
/-! # Sizes, pads and the chain -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Refine.Pingo.Rig (sentIn maskedPlaces width shown batch)
open Engine.Setting (last replies claim toward shownCoins points keep padOf pair group)
variable {Γ : Family} {R : Rig Γ} {L : R.G.Lay} {p : Parts} {n : ℕ} (c : Ctx R L p n)
theorem bytes_xor (a b : List U8) : bytes (List.zipWith (· ^^^ ·) a b) = List.zipWith (· ^^^ ·) (bytes a) (bytes b) := by
  simp only [bytes, List.map_zipWith, List.zipWith_map]
  congr; funext x y; exact Fin.ext (by
    show (x ^^^ y).val = (x.val ^^^ y.val) % 256
    rw [UScalar.val_xor, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.hBounds y.hBounds)])
theorem wipe_any {Z : Type} (i : zeroize.Zeroize Z) (h : ∀ x, ∃ y, i.zeroize x = ok y) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize i v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := Mldsa.each_returns i.zeroize (fun x => by obtain ⟨y, e⟩ := h x; simp [e]) v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]
theorem wipe_bytes (v : alloc.vec.Vec U8) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  wipe_any _ (fun _ => ⟨_, rfl⟩) v
include c

theorem Ctx.len : L.atts.length = n := by have := congrArg List.length c.lays.2.1; simpa [c.count] using this
theorem Ctx.most : n ≤ 2 ^ 16 := by rw [← c.len]; simpa using L.nodup.length_le_card
theorem Ctx.atts : L.atts = (List.range n).map (Fin.ofNat _) := by
  have h := c.lays.2.1
  rw [← c.count] at h
  rw [← h, List.map_map]
  exact (List.map_id' _).symm.trans (List.map_congr_left fun a _ => Fin.ext (Nat.mod_eq_of_lt a.2).symm)
theorem Ctx.count_eq : Engine.Setting.count L = batch Γ n := by
  simp [Engine.Setting.count, Engine.Setting.pairs, Rig.batch, List.length_flatMap, c.len]
omit c in
theorem Ctx.ofGroup (l x) (U) : R.ofGroup L l x (group L U) = R.K.ofSet l x U := by
  have h : ∃ V, group L V = group L U := ⟨U, rfl⟩
  rw [Rig.ofGroup, dif_pos h]
  have := Finset.map_injective _ h.choose_spec
  rw [← Finset.compl_eq_univ_sdiff, ← Finset.compl_eq_univ_sdiff, compl_inj_iff] at this
  rw [Subtype.ext this]
omit c in
theorem Ctx.ofTwo (l x) (q) : R.ofTwo L l x (pair L R.K.j q) = R.K.ofPair l x q := by
  have h : ∃ u, pair L R.K.j u = pair L R.K.j q := ⟨q, rfl⟩
  rw [Rig.ofTwo, dif_pos h]
  have e := h.choose_spec
  generalize h.choose = u at e
  have a : L.S u ∈ pair L R.K.j q := e ▸ by simp [pair]
  have b : L.S q ∈ pair L R.K.j u := e ▸ by simp [pair]
  simp only [pair, Finset.mem_insert, Finset.mem_singleton, L.S.injective.eq_iff] at a b
  rcases a with rfl | rfl
  · rcases b with rfl | rfl <;> rfl
  · rfl
/-- Three levels at least, and the sizes that the check asks. -/
theorem Ctx.plan : 3 ≤ Engine.levels (batch Γ n) ∧ Engine.levels (batch Γ n) ≤ 10 ∧ batch Γ n < 2 ^ 30 ∧ ∀ i < Engine.levels (batch Γ n),
    (2 ≤ Engine.blocks (batch Γ n) (i + 1) ∧ Engine.blocks (batch Γ n) (i + 1) ≤ 8) ∧ Engine.span (batch Γ n) (i + 1) ≤ Engine.size (batch Γ n) i ∧
    Engine.size (batch Γ n) i ≤ Engine.blocks (batch Γ n) (i + 1) * Engine.span (batch Γ n) (i + 1) := by
  obtain ⟨h1, h2, -⟩ := counts c.parts.row
  have := c.most; have := c.pos
  have lo : 64 < batch Γ n := by unfold Rig.batch; nlinarith
  have hi : batch Γ n < 2 ^ 30 := by unfold Rig.batch; nlinarith
  generalize batch Γ n = N at *
  have l3 : 3 ≤ Engine.levels N := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by omega)
  have l10 : Engine.levels N ≤ 10 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
  refine ⟨l3, l10, hi, fun i h => ?_⟩
  have up : N ≤ 8 ^ Engine.levels N := Nat.le_pow_clog (by norm_num) N
  have dn : 8 ^ (Engine.levels N - 1) < N := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  rcases i with _ | i
  · simp only [Engine.blocks, Engine.span, Engine.size, zero_add, if_true]
    have e : 8 ^ Engine.levels N = 8 * 8 ^ (Engine.levels N - 1) := by rw [← pow_succ']; congr 1; omega
    have p : 0 < 8 ^ (Engine.levels N - 1) := by positivity
    generalize 8 ^ (Engine.levels N - 1) = s at *
    refine ⟨⟨(Nat.le_div_iff_mul_le p).2 (by omega), Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p).2 (by omega))⟩, dn.le, ?_⟩
    have := Nat.div_add_mod (N + s - 1) s; have := Nat.mod_lt (N + s - 1) p
    rw [mul_comm]; omega
  · simp only [Engine.blocks, Engine.span, Engine.size, Nat.add_eq_right, Nat.succ_ne_zero, if_false]
    have e : 8 ^ (Engine.levels N - (i + 1)) = 8 * 8 ^ (Engine.levels N - (i + 1 + 1)) := by rw [← pow_succ']; congr 1; omega
    omega
variable {ℓ : Layout} (hl : ℓ.blocks.val = R.K.blocks ∧ ℓ.attempts.val = R.K.size)
include hl
theorem count_spec : Layout.count ℓ ⦃ x => x.val = n ⦄ := by
  have := c.most; have := c.count; have big := @usize_big
  unfold Layout.count
  have : ℓ.blocks.val * ℓ.attempts.val = n := by rw [hl.1, hl.2, c.count]
  step as ⟨x, hx⟩
  omega
theorem levels_spec : engine.levels p.d.row ℓ ⦃ r => nats r.val = (List.range (Engine.levels (batch Γ n))).map fun i => Engine.blocks (batch Γ n) (i + 1) ⦄ := by
  obtain ⟨h1, h2, -⟩ := counts c.parts.row
  have := c.most; have := c.pos; have big := @usize_big; have hi := c.plan.2.2.1
  unfold engine.levels
  step with products_spec c.parts.row as ⟨a, ha⟩
  step with count_spec c hl as ⟨b, hb⟩
  unfold Rig.batch at hi ⊢
  have : a.val * b.val + 1 < 2 ^ 30 := by rw [ha, hb]; exact hi
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have e : y.val = (Rig.circuit Γ).products.length * n + 1 := by rw [hy, hx, ha, hb]
  exact e ▸ plan_spec y (by rw [e]; nlinarith) (e ▸ hi)
theorem message_bits_spec (r : Usize) (h : 1 ≤ r.val) : engine.message_bits p.d.row ℓ r ⦃ x => x.val = width Γ n r.val ∧ x.val < 2 ^ 30 ⦄ := by
  obtain ⟨-, -, h3, -⟩ := counts c.parts.row
  obtain ⟨-, l10, -, hp⟩ := c.plan
  have := c.most; have big := @usize_big
  have R25 : circuit.ROUNDS.val = 25 := by simp [circuit.ROUNDS]
  unfold engine.message_bits Rig.width
  step with levels_spec c hl as ⟨v, hv⟩
  have vl : v.val.length = Engine.levels (batch Γ n) := by simpa using congrArg List.length hv
  split
  · have r25 : r.val ≤ 25 := by scalar_tac
    step with outputs_spec c.parts.row r ⟨h, r25⟩ as ⟨a, ha⟩
    step with count_spec c hl as ⟨b, hb⟩
    have : (sentIn Γ r.val).length ≤ 2 ^ 10 := (List.length_filter_le ..).trans h3
    have : a.val * b.val ≤ 2 ^ 10 * 2 ^ 16 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨x, hx⟩
    rw [if_pos r25, ← ha, ← hb]; omega
  · have r25 : ¬ r.val ≤ 25 := by scalar_tac
    rw [if_neg r25]
    step as ⟨a, ha⟩
    split
    · have rl : r.val ≤ 25 + Engine.levels (batch Γ n) := by scalar_tac
      step as ⟨b, hb⟩
      step as ⟨k, hk⟩
      step as ⟨x, hx⟩
      have ex : x.val = Engine.blocks (batch Γ n) (k.val + 1) := by
        have : (nats v.val)[k.val]! = _ := congrArg (·[k.val]!) hv
        rwa [range_get _ _ _ (by omega), nats, getElem!_pos _ _ (by simp; omega), List.getElem_map, ← hx] at this
      have := (hp k.val (by omega)).1
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨w, hw⟩
      rw [if_pos rl, Rig.shown, show r.val - 25 = k.val + 1 by omega]; omega
    · have rl : ¬ r.val ≤ 25 + Engine.levels (batch Γ n) := by scalar_tac
      rw [if_neg rl]; simp
omit hl
omit c in
theorem namedE (l : String) (h : l ∈ ["pingo/coin-pad", "pingo/coin-verdict", "pingo/coin-chain", "pingo/coin-draw", "pingo/coin-blind"]) :
    Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
omit c in
theorem multiple_spec (x : Usize) : core.num.Usize.is_multiple_of x 8#usize ⦃ b => b = true ↔ x.val % 8 = 0 ⦄ := by
  simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of]
theorem Ctx.last_eq : last L = 25 + Engine.levels (batch Γ n) + 1 := by rw [Engine.Setting.last, c.count_eq]; rfl
/-- Adding the kept part of a string changes the bits of a message by exclusive or. -/
theorem Ctx.encode_add (r : ℕ) (hr : r ≤ last L) (a : R.G.Msg) (s : Bytes) (hs : s.length = (width Γ n r + 7) / 8) (i : ℕ) (hi : i < width Γ n r) :
    (number (R.encode n r (a + keep L r (R.decode n r s)))).testBit i = ((number (R.encode n r a)).testBit i ^^ (number s).testBit i) := by
  by_cases h : r ≤ 25
  · have w : width Γ n r = (sentIn Γ r).length * n := by rw [Rig.width, if_pos h]
    have hj : i / n < (sentIn Γ r).length := (Nat.div_lt_iff_lt_mul c.pos).2 (w ▸ hi)
    have hk := Nat.mod_lt i c.pos
    have hm := c.most
    rw [← Nat.div_add_mod' i n, encode_bit R h _ _ _ hj hk, encode_bit R h _ _ _ hj hk]
    have m1 : (Rig.circuit Γ).round (sentIn Γ r)[i / n] = r := by simpa using (List.mem_filter.1 (List.getElem_mem hj)).2
    have m2 : Fin.ofNat _ (i % n) ∈ L.atts := by rw [c.atts]; exact List.mem_map_of_mem (List.mem_range.2 hk)
    have e : (a + keep L r (R.decode n r s)).1 (sentIn Γ r)[i / n] (.ofNat _ (i % n)) =
        a.1 (sentIn Γ r)[i / n] (.ofNat _ (i % n)) + ((number s).testBit (i / n * n + i % n)).toNat := by
      simp only [Prod.fst_add, Pi.add_apply, keep]
      rw [if_pos ⟨m1, m2⟩]
      show _ + (((number s).testBit ((sentIn Γ r).idxOf _ * n + (i % n % 2 ^ 16))).toNat : Bit) = _
      rw [(sentIn_nodup r).idxOf_getElem, Nat.mod_eq_of_lt (by omega : i % n < 2 ^ 16)]
    rw [e]
    generalize a.1 _ _ = x
    generalize (number s).testBit _ = y
    revert x y; decide
  · obtain ⟨w, hw⟩ := width_dvd (Γ := Γ) (n := n) h
    have hk : i / 256 < width Γ n r / 256 := by omega
    have ht := Nat.mod_lt i (show 0 < 256 by norm_num)
    rw [← Nat.div_add_mod i 256, encode_elt R h _ _ _ hk ht, encode_elt R h _ _ _ hk ht, ← chunk_bit _ _ _ ht]
    have ll := c.last_eq
    have k14 : i / 256 < 14 ∧ ((Engine.Setting.IsLevel L r ∧ i / 256 < 2 * Engine.blocks (Engine.Setting.count L) (r - 25) - 2) ∨ (r = last L ∧ i / 256 = 0)) := by
      rw [Rig.width, if_neg h] at hk
      split at hk
      · have := (c.plan.2.2.2 (r - 26) (by omega)).1
        rw [show r - 26 + 1 = r - 25 by omega] at this
        rw [Nat.mul_div_cancel_left _ (by norm_num), Rig.shown] at hk
        exact ⟨by omega, .inl ⟨⟨by show 25 < r; omega, by omega⟩, c.count_eq ▸ hk⟩⟩
      · exact ⟨by omega, .inr ⟨by omega, by omega⟩⟩
    have e : Engine.entry (a + keep L r (R.decode n r s)).2 (i / 256) = Engine.entry a.2 (i / 256) + R.τ.get ((s.drop (32 * (i / 256))).take 32) := by
      simp only [Engine.entry, dif_pos k14.1]
      simp only [Prod.snd_add, Pi.add_apply, keep]
      exact congrArg _ (if_pos (k14.2.imp id fun h => ⟨h.1, Fin.ext h.2⟩))
    have bl : ((s.drop (32 * (i / 256))).take 32).length = 32 := by simp; omega
    rw [e, put_add _ _ _ bl, testBit_xor (by rw [put_length, bl])]
theorem pad_spec {t l} (h : Named t l) (x m : Slice U8) : Parts.pad p t x m ⦃ r => bytes r.val =
    ((List.finRange _).filter (· ≠ R.K.j)).foldl (fun y q => List.zipWith (· ^^^ ·) y (read (R.K.ofPair l (bytes x.val) q) 0 m.length)) (bytes m.val) ⦄ := by
  have hs := get_of_map c.parts.set; have hq := get_of_map c.parts.pairs
  have hN := (row_facts c.parts.row).2.2.2.2
  have pl (q : Place Γ) : R.K.party q < 25 := (R.K.S q).2.trans_le hN
  have inner (y : Slice U8) (z : alloc.vec.Vec U8) (hz : z.length = y.length) :
      Parts.pad_loop0_loop0 ⟨0#usize, z.len⟩ y z ⦃ r => r.val = List.zipWith (· ^^^ ·) y.val z.val ⦄ := by
    unfold Parts.pad_loop0_loop0
    refine index_loop _ (fun k (r : Slice U8) => r.val = List.zipWith (· ^^^ ·) (y.val.take k) z.val ++ y.val.drop k) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' r hi e h
      have hi : i.val < y.val.length := by simpa [hz] using hi
      have hi' : i.val < z.val.length := by simpa [hz] using hi
      have l1 : (List.zipWith (· ^^^ ·) (y.val.take i.val) z.val).length = i.val := by simp; omega
      have rl : r.val.length = y.val.length := by rw [h, List.length_append, l1]; simp; omega
      simp only [Parts.pad_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨s, hs⟩
      refine ⟨_, rfl, ?_⟩
      have : b = y.val[i.val] := by rw [hb]; simp only [h]; rw [List.getElem_append_right l1.le]; simp [l1]
      rw [hs, Slice.set_val_eq, this, ha, h, List.set_append_right _ _ l1.le, l1, Nat.sub_self, List.drop_eq_getElem_cons hi, List.set_cons_zero,
        List.take_succ_eq_append_getElem hi]
      refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
      simp only [List.getElem_append, List.getElem_zipWith, List.length_zipWith, List.length_take, List.length_append, List.getElem_take,
        List.length_cons, List.length_nil, List.getElem_cons, List.getElem_drop]
      split_ifs <;> first | rfl | omega | (congr 2; omega) | (congr 1; omega)
    · intro it it' r e h
      simp only [Parts.pad_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [hz] using h⟩
  unfold Parts.pad
  step as ⟨z, hz⟩
  have zl : z.length = m.length := by simp [hz]
  have sl : p.set.len.val = Γ.row.T := by simpa using hs.1
  have outer : Parts.pad_loop0 ⟨0#usize, p.set.len⟩ p.set p.place p.pairs t x m z ⦃ r _ => bytes r.val =
      ((List.finRange _).filter (· ≠ R.K.j)).foldl (fun y q => List.zipWith (· ^^^ ·) y (read (R.K.ofPair l (bytes x.val) q) 0 m.length)) (bytes m.val) ⦄ := by
    unfold Parts.pad_loop0
    refine index_loop _ (fun k (s : Slice U8 × alloc.vec.Vec U8) => s.1.length = m.length ∧ s.2.length = m.length ∧ bytes s.1.val =
      (((List.finRange _).take k).filter (· ≠ R.K.j)).foldl (fun y q => List.zipWith (· ^^^ ·) y (read (R.K.ofPair l (bytes x.val) q) 0 m.length))
        (bytes m.val)) _ _ _ _ (by simp) ⟨rfl, zl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨y, w⟩ hi e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      have hi : i.val < Γ.row.T := sl ▸ hi
      have tk : (List.finRange Γ.row.T).take (i.val + 1) = (List.finRange _).take i.val ++ [⟨i.val, hi⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hi)]; simp
      simp only [Parts.pad_loop0.body, e, bind_tc_ok, lift, uncurry_apply_pair]
      have jl := R.K.j.2; have pj := c.parts.place
      split
      · have ne : (⟨i.val, hi⟩ : Place Γ) ≠ R.K.j := fun h => by have := congrArg Fin.val h; scalar_tac
        have := hs.1; have := hq.1; have := pl R.K.j; have := pl ⟨i.val, hi⟩
        step as ⟨a, ha⟩
        have ea : a.val = R.K.party R.K.j := by rw [ha, ← hs.2 R.K.j (by omega)]; simp [pj]
        step as ⟨a', ha'⟩
        step as ⟨b, hb⟩
        have eb : b.val = R.K.party ⟨i.val, hi⟩ := by rw [hb, ← hs.2 ⟨i.val, hi⟩ (by omega)]
        step as ⟨b', hb'⟩
        step as ⟨k, hk⟩
        have s (k) (hk : k < 25) : 1 <<< k % U64.size = 2 ^ k := by
          rw [Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right (by norm_num) (show k < 64 by omega)).trans_eq (by simp [U64.size, U64.numBits]))
        have g : (a' ||| b').val = word {R.K.S R.K.j, R.K.S ⟨i.val, hi⟩} := by
          rw [UScalar.val_or, ha', hb', ea, eb, s _ ‹_›, s _ ‹_›, word, Finset.sum_pair fun h => ne (R.K.S.injective h).symm]
          have ne : R.K.party R.K.j ≠ R.K.party ⟨i.val, hi⟩ := fun h => ne (R.K.S.injective (Fin.ext h)).symm
          have o {a b : ℕ} (l : b < a) : 2 ^ a ||| 2 ^ b = 2 ^ a + 2 ^ b := by
            simpa using (Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) l) 1).symm
          rcases Nat.lt_or_gt_of_ne ne with l | l
          · rw [Nat.or_comm, Nat.add_comm]; exact o l
          · exact o l
        step with Pingo.one_spec h k (a' ||| b') x as ⟨f, hf⟩
        rw [g, hk, hq.2 ⟨i.val, hi⟩ (by omega)] at hf
        simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
        step as ⟨f', u, u1, u2, u3⟩
        have ul : u.val.length = m.length := u1.trans h2
        step with inner y ⟨u⟩ (by simpa [h1] using ul) as ⟨r, hr⟩
        refine ⟨_, rfl, by simp [hr, h1, ul], by simpa using ul, ?_⟩
        rw [tk, List.filter_append, List.filter_cons_of_pos (by simpa using ne), List.filter_nil, List.foldl_append, ← h3, hr]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [Signer.ofPair, ← show w.val.length = m.length from h2, ← show _ = read _ 0 w.val.length from u2]
        exact bytes_xor _ _
      · have eq : (⟨i.val, hi⟩ : Place Γ) = R.K.j := Fin.ext (by scalar_tac)
        exact (spec_ok _).2 ⟨_, rfl, h1, h2, by rw [tk, List.filter_append, List.filter_cons_of_neg (by simp [eq]), List.filter_nil, List.append_nil]; exact h3⟩
    · rintro it it' ⟨y, w⟩ e ⟨-, -, h3⟩
      simp only [Parts.pad_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [sl])] at h3⟩
  step with outer as ⟨r, _, hr⟩
  step with wipe_bytes as ⟨_⟩
  exact hr
/-- hide adds the pads of the round to an encoded message. -/
theorem hide_spec {e v} (h : Frame R p n e v) (hv : v.len < last L) (m : alloc.vec.Vec U8) (a : R.G.Msg) (hm : bytes m.val = R.encode n (v.len + 1) a) :
    Engine.hide e p m ⦃ r => bytes r.val = R.encode n (v.len + 1) (a + ∑ q ∈ Finset.univ.erase R.K.j, padOf L v (R.table L) R.K.j q) ⦄ := by
  have l10 := c.plan.2.1; have ll := c.last_eq; have big := @usize_big
  have top : v.len + 1 < R.G.circ.depth + R.G.top + 2 := by
    have card : n ≤ @Fintype.card R.G.Att R.G.att := c.len ▸ L.nodup.length_le_card
    have : Engine.levels (batch Γ n) ≤ R.G.top := by
      unfold Engine.Setting.top Engine.levels Rig.batch
      refine Nat.clog_mono_right 8 ?_
      generalize @Fintype.card R.G.Att R.G.att = N at card ⊢
      exact Nat.succ_le_succ (Nat.mul_le_mul_left _ card)
    show _ < 25 + _ + 2; omega
  have ml : m.val.length = (width Γ n (v.len + 1) + 7) / 8 := by rw [← encode_length R a, ← hm]; simp
  have key : ∀ (l : List (Place Γ)) (y : Bytes) (a : R.G.Msg), y.length = m.val.length →
      (∀ i < width Γ n (v.len + 1), (number y).testBit i = (number (R.encode n (v.len + 1) a)).testBit i) →
      let z := l.foldl (fun y q => List.zipWith (· ^^^ ·) y (read (R.K.ofPair "pingo/coin-pad" (two (v.len + 1) ++ List.ofFn v.now) q) 0 m.val.length)) y
      z.length = m.val.length ∧ ∀ i < width Γ n (v.len + 1), (number z).testBit i =
        (number (R.encode n (v.len + 1) (a + (l.map (padOf L v (R.table L) R.K.j)).sum))).testBit i := by
    intro l
    induction l with
    | nil => intro y a h1 h2; exact ⟨h1, by simpa using h2⟩
    | cons q l ih =>
      intro y a h1 h2
      have rl : (read (R.K.ofPair "pingo/coin-pad" (two (v.len + 1) ++ List.ofFn v.now) q) 0 m.val.length).length = m.val.length := by simp [Mldsa.read]
      rw [List.map_cons, List.sum_cons, ← add_assoc]
      refine ih _ _ (by rw [List.length_zipWith, h1, rl, min_self]) fun i hi => ?_
      have e : padOf L v (R.table L) R.K.j q = keep L (v.len + 1) (R.decode n (v.len + 1)
          (read (R.K.ofPair "pingo/coin-pad" (two (v.len + 1) ++ List.ofFn v.now) q) 0 m.val.length)) := by
        rw [padOf, Engine.entry, dif_pos top, ml]
        simp only [Rig.table, Ctx.ofTwo, c.len]
      rw [e, c.encode_add _ hv _ _ (rl.trans ml) i hi, testBit_xor (h1.trans rl.symm), h2 i hi]
  have k := key ((List.finRange _).filter (· ≠ R.K.j)) (bytes m.val) a (by simp) (by rw [hm]; exact fun _ _ => rfl)
  rw [← List.sum_toFinset _ ((List.nodup_finRange _).filter _), show ((List.finRange _).filter (· ≠ R.K.j)).toFinset = Finset.univ.erase R.K.j by
    ext; simp] at k
  generalize a + _ = a' at k ⊢
  unfold Engine.hide Engine.holds Engine.view
  simp only [bind_tc_ok, if_true, lift]
  step as ⟨x, hx⟩
  step as ⟨x1, hx1⟩
  step as ⟨x2, hx2⟩
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair, bind_assoc_eq]
  step with pad_spec c (namedE "pingo/coin-pad" (by simp)) as ⟨y, hy⟩
  have ex : bytes (alloc.vec.Vec.deref x2).val = two (v.len + 1) ++ List.ofFn v.now := by
    rw [← h.round, ← hx, ← h.digest, ← bytes_append]; simp [hx2, hx1]
  rw [ex] at hy
  obtain ⟨k1, k2⟩ : (bytes y.val).length = m.val.length ∧ ∀ i < width Γ n (v.len + 1), (number (bytes y.val)).testBit i = _ := hy ▸ k
  have yl : y.val.length = m.val.length := by simpa using k1
  step with message_bits_spec c h.layout e.round (by rw [h.round]; omega) as ⟨w, hw, hw'⟩
  rw [h.round] at hw
  step with multiple_spec w as ⟨b, hb⟩
  split
  · have := hb.1 ‹_›
    simp only [bind_tc_ok, ct.open_slice, spec_ok]
    exact bytes_ext (by rw [encode_length]; exact k1.trans ml) fun i hi => k2 i (by simp at hi; omega)
  · have : w.val % 8 ≠ 0 := fun e => ‹¬ _› (hb.2 e)
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have e1 : i1.val = 2 ^ i.val := by
      rw [hi1, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right (by norm_num) (show i.val < 8 by omega)).trans_eq (by simp [U8.size, U8.numBits]))
    have := Nat.two_pow_pos i.val
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have i3l : i3.val < y.val.length := by omega
    step with alloc.vec.Vec.index_mut_usize_spec (⟨y⟩ : alloc.vec.Vec U8) i3 i3l as ⟨ub, hu, hback⟩
    obtain ⟨u, back⟩ := ub
    dsimp only at hu hback
    simp only [uncurry_apply_pair, ct.open_slice, bind_tc_ok, spec_ok, hback]
    refine bytes_ext (by rw [encode_length]; simp; omega) fun j hj => ?_
    have hj : j < 8 * ((width Γ n (v.len + 1) + 7) / 8) := by simp at hj; omega
    have g : (number (bytes (y.val.set i3.val (u &&& i2)))).testBit j = ((number (bytes y.val)).testBit j && decide (j < w.val)) := by
      simp only [testBit_number, bytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set]
      rw [List.getElem?_eq_getElem (show j / 8 < y.val.length by omega)]
      split
      · rename_i q
        simp only [Option.map_some, Option.getD_some, Rust.byte, UScalar.val_and, hi2, e1, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hu, ← q]
        congr 1; simp; omega
      · simp; omega
    refine Eq.trans (by simpa using g) ?_
    by_cases q : j < w.val
    · simp [q, k2 j (hw ▸ q)]
    · simp [q, encode_past R a' j (by omega) hj]
omit c
theorem fits_spec (b : Slice U8) (w : Usize) (h : w.val < 2 ^ 30) :
    engine.fits b w ⦃ r => (r = true ↔ b.length = (w.val + 7) / 8 ∧ number (bytes b.val) < 2 ^ w.val) ⦄ := by
  have top (i) (hi : 8 * b.val.length ≤ i) : (number (bytes b.val)).testBit i = false := by
    rw [testBit_number, List.getD_eq_default _ _ (by simp; omega)]; simp
  unfold engine.fits
  dsimp only
  step as ⟨k, hk⟩
  split
  · have bl : b.val.length = (w.val + 7) / 8 := by scalar_tac
    step with multiple_spec w as ⟨m, hm⟩
    split
    · have := hm.1 ‹_›
      simp only [spec_ok, true_iff]
      exact ⟨bl, Nat.lt_pow_two_of_testBit _ fun i hi => top i (by omega)⟩
    · have : w.val % 8 ≠ 0 := fun e => ‹¬ _› (hm.2 e)
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      have bit (t) (ht : t < 8) : (number (bytes b.val)).testBit (8 * i2.val + t) = i3.val.testBit t := by
        rw [testBit_number, show (8 * i2.val + t) / 8 = i2.val by omega, show (8 * i2.val + t) % 8 = t by omega,
          List.getD_eq_getElem _ _ (by simp; omega)]
        simp [bytes, h3, Rust.byte]
      have lt : i3.val < 2 ^ 8 := i3.hBounds
      rw [decide_eq_true_iff, show i5 = 0#u8 ↔ i5.val = 0 from ⟨fun e => by simp [e], fun e => by scalar_tac⟩, h5, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
      refine ⟨fun q => ⟨bl, Nat.lt_pow_two_of_testBit _ fun i hi => ?_⟩, fun q => Nat.lt_pow_two_of_testBit _ fun t ht => ?_⟩
      · by_cases g : 8 * b.val.length ≤ i
        · exact top i g
        · rw [show i = 8 * i2.val + i % 8 by omega, bit _ (by omega)]
          exact Nat.testBit_lt_two_pow (q.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      · by_cases g : t < 8
        · rw [← bit t g]; exact Nat.testBit_lt_two_pow (q.2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
        · exact Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · have : b.val.length ≠ (w.val + 7) / 8 := by scalar_tac
    simp [this]
theorem masked_spec (s : Slice (alloc.vec.Vec U64)) (m : Usize) (e : Fin 13 → ℕ → Bit) (h : s.length = 13 ∧ ∀ l : Fin 13, ∀ v ∈ s.val[l.val]?,
    IsBits (wide m.val) m.val v.val (e l)) : engine.masked s m ⦃ r => nats r.val = (List.range m.val).map fun k => (Engine.number fun l => e l k).val ⦄ := by
  have big := @usize_big
  let x (k l : ℕ) : ℕ := if h : l < 13 then (e ⟨l, h⟩ k).val else 0
  have x2 (k l) : x k l < 2 := by simp only [x]; split; exacts [ZMod.val_lt _, by norm_num]
  have lt (k w) : ∑ l ∈ range w, x k l * 2 ^ l < 2 ^ w :=
    Nat.lt_pow_two_of_testBit _ fun i hi => by rw [testBit_sum _ (x2 k)]; simp; omega
  have sl : s.val.length = 13 := h.1
  have inner (l : Usize) (hl : l.val < 13) (o : alloc.vec.Vec U16) (ho : o.val.length = m.val ∧ ∀ k < m.val, (o.val[k]!).val = ∑ j ∈ range l.val, x k j * 2 ^ j) :
      engine.masked_loop0_loop0 ⟨0#usize, m⟩ s o l ⦃ r => r.val.length = m.val ∧ ∀ k < m.val, (r.val[k]!).val = ∑ j ∈ range (l.val + 1), x k j * 2 ^ j ⦄ := by
    unfold engine.masked_loop0_loop0
    refine index_loop _ (fun i (r : alloc.vec.Vec U16) => r.val.length = m.val ∧ ∀ k < m.val, (r.val[k]!).val =
      ∑ j ∈ range (if k < i then l.val + 1 else l.val), x k j * 2 ^ j) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
    · rintro i it it' r hi en ⟨r1, r2⟩
      simp only [engine.masked_loop0_loop0.body, en, bind_tc_ok, lift, uncurry_apply_pair]
      step as ⟨v, hv⟩
      obtain ⟨b1, b2⟩ := h.2 ⟨l.val, hl⟩ v (by rw [hv]; exact List.getElem?_eq_getElem _)
      step as ⟨a, ha⟩
      have : a.val < v.val.length := by rw [b1, wide]; omega
      step as ⟨w, hw⟩
      step as ⟨c, hc⟩
      step as ⟨w', hw'⟩
      have eb : (UScalar.cast .U16 w' &&& 1#u16).val = x i.val l.val := by
        have := b2 i.val hi
        rw [getElem!_pos _ _ (by omega)] at this
        simp only [x, dif_pos hl, ← this]
        rw [UScalar.val_and, UScalar.cast_val_eq, hw', hw, hc]
        simp only [ha, show (1#u16).val = 1 from rfl, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
        rw [Nat.mod_mod_of_dvd _ (by simp)]
        rcases Nat.mod_two_eq_zero_or_one ((v.val[i.val / 64]).val / 2 ^ (i.val % 64)) with q | q <;> simp [q] <;> rfl
      step as ⟨sh, hsh⟩
      have esh : sh.val = x i.val l.val * 2 ^ l.val := by
        rw [hsh, eb, Nat.shiftLeft_eq]
        have : 2 ^ l.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := x2 i.val l.val
        exact Nat.mod_eq_of_lt (by simp only [U16.size, U16.numBits, UScalarTy.numBits]; nlinarith)
      step as ⟨u, back, hu, hback⟩
      refine ⟨_, rfl, by simp [hback, r1], fun k hk => ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq]
      by_cases q : k = i.val
      · subst q
        have := r2 _ hk
        rw [if_neg (lt_irrefl _), getElem!_pos _ _ (by omega), ← hu] at this
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, UScalar.val_or, if_pos (Nat.lt_succ_self _), Finset.sum_range_succ, this, esh,
          Nat.or_comm, mul_comm, ← Nat.two_pow_add_eq_or_of_lt (lt _ _), add_comm, mul_comm]
      · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (Ne.symm q), ← getElem!_pos, r2 k hk]
        rw [show (if k < i.val + 1 then l.val + 1 else l.val) = if k < i.val then l.val + 1 else l.val by split_ifs <;> first | rfl | omega]
    · rintro it it' r en ⟨r1, r2⟩
      simp only [engine.masked_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, r1, fun k hk => by rw [r2 k hk, if_pos hk]⟩
  unfold engine.masked engine.masked_loop0
  step as ⟨z, hz⟩
  have S : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
  refine index_loop _ (fun l (r : alloc.vec.Vec U16) => r.val.length = m.val ∧ ∀ k < m.val, (r.val[k]!).val = ∑ j ∈ range l, x k j * 2 ^ j)
    _ _ _ _ (by simp) ⟨by simp [hz], fun k hk => by rw [hz, getElem!_pos _ _ (by simpa using hk)]; simp⟩ ?_ ?_
  · intro l it it' r hl en hr
    simp only [engine.masked_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    step with inner l (S ▸ hl) r hr as ⟨r', h1, h2⟩
    exact ⟨_, rfl, h1, h2⟩
  · rintro it it' r en ⟨r1, r2⟩
    simp only [engine.masked_loop0.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [nats, r1]) fun k h1 h2 => ?_⟩
    have hk : k < m.val := by simpa using h2
    have := r2 k hk
    rw [getElem!_pos _ _ (by omega), S] at this
    simp only [nats, List.getElem_map, List.getElem_range, this]
    have c : Engine.number (fun l => e l k) = ((∑ j ∈ range 13, x k j * 2 ^ j : ℕ) : Coin.Score) := by
      rw [Engine.number, Finset.sum_range]; push_cast
      exact Finset.sum_congr rfl fun l _ => by simp [x, mul_comm]
    rw [c, ZMod.val_natCast_of_lt (lt k 13)]
theorem advance_spec (hw : Words64) (e : Engine) (rule) (x : Slice U8) (hx : x.length < 2 ^ 32) (hr : e.round.val < 2 ^ 16) :
    Engine.advance e rule x ⦃ s e' => let f := stream cshake "pingo/coin-chain" [two e.round.val, bytes e.g.val, bytes x.val]
      Gives s f 64 ∧ ∃ g k, e' = { e with g := g, round := k } ∧ bytes g.val = read f 0 64 ∧ k.val = e.round.val + 1 ⦄ := by
  have big := @usize_big
  unfold Engine.advance Engine.holds engine.chain
  simp only [bind_tc_ok, if_true]
  step as ⟨s, hs, _⟩
  have es : s.val = x.val := by rw [hs]; simp
  step as ⟨a, ha⟩
  step as ⟨s1, h1⟩
  step as ⟨s2, h2⟩
  step as ⟨s3, h3⟩
  have e3 : s3.val = [s1, s2, s] := by rw [h3]; simp
  step with (laws hw).xof _ _ (namedE "pingo/coin-chain" (by simp)) s3 (by
    rw [e3]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl)
    · simp [h1]
    · simp [h2]
    · simp only [Slice.length, es] at *; omega) as ⟨d, hd⟩
  rw [e3, show parts [s1, s2, s] = [two e.round.val, bytes e.g.val, bytes x.val] by simp [parts, h1, h2, es, ← ha]] at hd
  step as ⟨tb, ht, hb⟩
  obtain ⟨t, back⟩ := tb
  dsimp only at ht hb
  simp only [uncurry_apply_pair, bind_assoc_eq]
  have l3 : t.val.length = 64 := by rw [ht]; simp
  step with Mldsa.squeeze_spec d t hd as ⟨sy, g1, g2, g3⟩
  obtain ⟨s', y⟩ := sy
  dsimp only at g1 g2 g3
  simp only [uncurry_apply_pair, bind_tc_ok]
  rw [l3] at g1 g2 g3
  step as ⟨k, hk⟩
  exact ⟨g3, _, _, rfl, by rw [hb, back_val _ _ g1, g2], hk⟩
theorem element_of_spec (τ : Tower) {s f i} (h : Gives s f i) : engine.element s ⦃ x _ => extVal τ x = τ.get (read f i 32) ⦄ := by
  unfold engine.element
  dsimp only
  step as ⟨t, back, ht, hb⟩
  have l3 : t.val.length = 32 := by rw [ht]; simp
  step with Mldsa.squeeze_spec s t h as ⟨s', y, h1, h2, h3⟩
  rw [l3] at h1 h2
  simp only [lift, bind_tc_ok]
  step with decode_spec τ as ⟨x, hx⟩
  rw [hx, Array.val_to_slice, hb, back_val _ _ h1, h2, List.take_of_length_le (by simp [Mldsa.read])]

end Refine.Pingo.Eng
