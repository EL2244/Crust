import Refine.RimeEarned.Proof.Session.Middle.Live
import Refine.RimeEarned.Proof.Session.Seated
import Refine.RimeEarned.Proof.Respond
/-! # Reveal -/
noncomputable section
namespace Refine.RimeEarned.Middle
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : process.Process} {p : Process}

theorem reveal_spec (C : Laws φ) (hy : IsProcess y p) (account) {u d} (gid) (ctx msg b : Slice U8) (hu : IsRefined False u d)
    (hf : Fit p d.owner) (hb : b.length < 2 ^ 31) : session.Refined.reveal u y account gid ctx msg b ⦃ (Ends IsRevealed u ·
      (d.reveal φ p (bytes account.val) (bytes gid.val) (bytes ctx.val) (bytes msg.val) (bytes b.val)).1) ⦄ := by
  unfold session.Refined.reveal Refined.reveal
  refine runs_spec u account _ hu.owner.2.2.2.1 ?_
  have big := usize_big
  have lb : b.val.length < 2 ^ 31 := hb
  unfold session.reveal_step
  refine spec_bind (name_fits_spec hy hu.owner step_vals.2.2.2.1 b) fun r hr => ?_
  rcases gives_cases hr with ⟨e, rfl, h1⟩ | ⟨sx, a, rfl, h1, hs⟩
  · simp only [try_err, bind_tc_ok, residual, spec_ok, h1]; rfl
  obtain ⟨eρ, -, seat, -⟩ := of_fits hy hf h1
  replace eρ := eρ.symm
  have hρ := hs.group.row
  have Z := hρ.sizes
  have ⟨k1, k2⟩ := Z.K
  have eK := hρ.k
  simp only [try_ok, bind_tc_ok, h1, head_val, Resp.still_ok hs, seated_ok hs hu.set hu.mirror eρ.symm seat]
  step as ⟨i, hi⟩
  rw [eK] at hi
  have bi : i.val ≤ 43 := by rw [hi, bitsLen]; omega
  step as ⟨sums_at, hsa⟩
  show _ ⦃ r => Gives _ r (need (73 + bitsLen a.g.ρ.K ≤ (bytes b.val).length) .malformed >>= _) ⦄
  split
  · next h => rw [need_neg (by simp only [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  next h =>
  have l1 : sums_at.val ≤ b.val.length := by scalar_tac
  have e73 : sums_at.val = (73#usize).val + bitsLen a.g.ρ.K := by simp; omega
  rw [need_pos (by simp only [bytes_length]; omega)]
  refine spec_bind (slice_range b _ sums_at _ e73 l1) fun s1 ⟨e1, _⟩ => ?_
  refine spec_bind (take_bits_spec s1 _) fun r hr => ?_
  rw [e1, Basics.bytes_part, eK] at hr
  show _ ⦃ r => Gives _ r (must .malformed (takeBits a.g.ρ.K (part (bytes b.val) 73 (bitsLen a.g.ρ.K))) >>= _) ⦄
  rcases gives_cases hr with ⟨e, rfl, h2⟩ | ⟨live, L, rfl, h2, rfl⟩
  · simp only [try_err, bind_tc_ok, residual, spec_ok]; erw [h2]; rfl
  erw [h2]
  have ll : live.val.length = a.g.ρ.K := (takeBits_length (of_must h2)).1
  simp only [try_ok, bind_tc_ok]
  refine spec_bind (fine_len_spec hρ) fun len hlen => ?_
  step as ⟨n, hn⟩
  rw [deref_val] at hn
  have cn : n.val ≤ 129 := by have := List.count_le_length (a := true) (l := live.val); omega
  have bn : len.val * n.val ≤ 256 * 129 := Nat.mul_le_mul (hlen ▸ Z.len.2) cn
  step as ⟨i4, h4⟩
  step as ⟨ctx_at, hc⟩
  have ec : ctx_at.val = 73 + bitsLen a.g.ρ.K + a.g.ρ.lenB * live.val.count true := by rw [hc, hsa, h4, hi, hlen, hn]
  show _ ⦃ r => Gives _ r (need (73 + bitsLen a.g.ρ.K + a.g.ρ.lenB * live.val.count true + 1 + num (bytes b.val)
    (73 + bitsLen a.g.ρ.K + a.g.ρ.lenB * live.val.count true) 1 ≤ (bytes b.val).length) .malformed >>= _) ⦄
  rw [← ec]
  split
  · next h => rw [need_neg (by simp only [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  next h =>
  have l2 : ctx_at.val < b.val.length := by scalar_tac
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  refine spec_bind (Basics.slice_index b ctx_at l2) fun i9 h9 => ?_
  simp only [lift, bind_tc_ok]
  generalize h10 : core.convert.num.FromUsizeU8.from i9 = i10
  have h10 := h10.symm
  have e10 : i10.val = num (bytes b.val) ctx_at.val 1 := by rw [num_one _ _ l2, ← h9, h10]; simp
  have b10 : i10.val < 256 := by rw [h10]; have := i9.hBounds; simpa using this
  clear h10
  split
  · next h => rw [need_neg (by simp only [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  next h =>
  have l3 : ctx_at.val + 1 + i10.val ≤ b.val.length := by scalar_tac
  rw [need_pos (by simp only [bytes_length]; omega)]
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have es : ctx_at.val = sums_at.val + a.g.ρ.lenB * live.val.count true := by omega
  refine spec_bind (slice_range b sums_at ctx_at _ es l2.le) fun s5 ⟨e5, l5⟩ => ?_
  obtain ⟨q1, q2, q3⟩ := hu.kept
  rw [eρ] at q1 q2 q3
  refine spec_bind (keep_live_spec hρ _ _ s5 (N := u.d.nonces.val) (k := d.kept) (fun j => enlivened a.g.ρ (d.kept j) (part (bytes b.val)
    (73 + bitsLen a.g.ρ.K + a.g.ρ.lenB * (live.val.take j).count true) a.g.ρ.lenB)) q1 (by simpa using ll) q2
    (by rw [deref_val]; exact l5) (fun j o ho v hv => ?_) fun j hj lv => ?_) fun ⟨r3, s6⟩ ⟨g1, g2, g3⟩ => ?_
  · obtain ⟨p1, rfl⟩ := List.getElem?_eq_some_iff.1 ho
    obtain ⟨p2, rfl⟩ := List.getElem?_eq_some_iff.1 hv
    exact q3 j p1 p2
  · rw [deref_val] at lv ⊢
    have cs := count_take_succ live.val j (by omega)
    have cl := count_take_le live.val (j + 1)
    rw [lv, if_pos rfl] at cs
    rw [e5, Basics.bytes_part, part_part _ _ _ _ _ (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)), hsa, hi]
  rw [deref_val] at g1 g3
  simp only [uncurry_apply_pair]
  show _ ⦃ r => Gives _ r (List.mapM (fun j => enlivened a.g.ρ (d.kept j) (part (bytes b.val)
    (73 + bitsLen a.g.ρ.K + a.g.ρ.lenB * (live.val.take j).count true) a.g.ρ.lenB)) _ >>= _) ⦄
  rcases gives_cases g1 with ⟨e, rfl, h3⟩ | ⟨⟨⟩, z, rfl, h3, -⟩
  · simp only [try_err, bind_tc_ok, residual, spec_ok]; rw [h3]; rfl
  rw [h3]
  simp only [try_ok, bind_tc_ok]
  step as ⟨i11, h11⟩
  refine spec_bind (Basics.slice_index b ctx_at l2) fun i12 h12 => ?_
  have e12 : (core.convert.num.FromUsizeU8.from i12).val = i10.val := by rw [e10, num_one _ _ l2, ← h12]; simp
  step as ⟨msg_at, hm⟩
  show _ ⦃ r => Gives _ r (need (bytes gid.val = d.owner.gid ∧
    part (bytes b.val) (ctx_at.val + 1) (num (bytes b.val) ctx_at.val 1) = bytes ctx.val ∧
    (bytes b.val).drop (ctx_at.val + 1 + num (bytes b.val) ctx_at.val 1) = bytes msg.val) .refused >>= _) ⦄
  rw [array_ne, bind_tc_ok, ← hu.owner.2.2.1, ← same_array]
  split
  · next h => rw [need_neg fun e => of_decide_eq_true h e.1]; exact (spec_ok _).2 rfl
  next t0 =>
  have t0 : gid = u.d.name.gid := not_not.1 fun e => t0 (decide_eq_true e)
  step as ⟨i14, h14⟩
  refine spec_bind (slice_range b i14 msg_at i10.val (by omega) (by omega)) fun s7 ⟨e7, l7⟩ => ?_
  rw [← e10, ← Basics.bytes_part, ← bytes_drop, bytes_inj, bytes_inj, ← h14, ← e7, show i14.val + i10.val = msg_at.val by omega]
  step as ⟨b1, hb1⟩
  split
  swap
  · next h => rw [need_neg fun e => h (hb1.2 e.2.1)]; exact (spec_ok _).2 rfl
  next t1 =>
  refine spec_bind (slice_from b msg_at (by omega)) fun s8 e8 => ?_
  step as ⟨b2, hb2⟩
  rw [← e8]
  split
  swap
  · next h => rw [need_neg fun e => h (hb2.2 e.2.2)]; exact (spec_ok _).2 rfl
  next t2 =>
  rw [need_pos ⟨t0, hb1.1 t1, hb2.1 t2⟩]
  have lc : ctx.length = i10.val := by show ctx.val.length = _; rw [← hb1.1 t1, l7]
  have lm : msg.length = b.val.length - msg_at.val := by show msg.val.length = _; rw [← hb2.1 t2, e8, List.length_drop]
  refine spec_bind (message_hash_spec C hs.group ctx msg (by omega) (by omega)) fun mu hmu => ?_
  refine spec_bind (slice_range b _ sums_at _ e73 l1) fun s9 ⟨e9, l9⟩ => ?_
  refine spec_bind (slice_range b sums_at ctx_at _ es l2.le) fun s10 ⟨e11, l10⟩ => ?_
  refine spec_bind (view3_spec C hρ u.vw mu s9 s10 (by show s9.val.length + s10.val.length ≤ _; omega)) fun vw hvw => ?_
  rw [hu.vw, hmu, e9, e11, Basics.bytes_part, Basics.bytes_part, show sums_at.val = 73 + bitsLen a.g.ρ.K by omega] at hvw
  have hq : a.g.ρ.Quorum u.set.val ∧ a.i ∈ a.g.ρ.members u.set.val := by rw [hu.set.1, ← eρ, ← seat]; exact hu.set.2
  refine spec_bind (tag_len_spec hρ) fun t ht => ?_
  have tt : t.val * sx.g.row.t.val ≤ 32 * 17 :=
    Nat.mul_le_mul (by rw [ht, Row.tagLen]; split <;> omega) (hρ.t ▸ Z.T.2)
  refine spec_bind (Usize.mul_spec (by omega)) fun i18 h18 => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (put_tags_spec C hs u.set hq vw _ (by simp [alloc.vec.Vec.with_capacity])) fun tags htags => ?_
  replace htags : bytes tags.val = a.tags φ u.set.val (bytes vw.val) := htags
  have lt : tags.val.length ≤ 32 * 16 := by rw [← bytes_length, htags]; exact Resp.tags_length hs u.set hq _
  have l96 : view.SEED.val ≤ (Array.to_slice u.d.seeds).val.length := by rw [seed_val]; simp
  refine spec_bind (slice_from _ _ l96) fun _ _ => ?_
  step
  refine spec_bind (Usize.add_spec (by rw [seed_val, vec_len_val]; omega)) fun i19 h19 => ?_
  refine spec_bind (bare_reply C b i19 lb.le (by rw [h19, seed_val, vec_len_val]; omega)) fun o0 ⟨o1, o2⟩ => ?_
  refine spec_bind (slice_from _ _ l96) fun s12 e13 => ?_
  have l12 : s12.val.length ≤ 96 := by rw [e13]; simp
  refine spec_bind (extend_spec o0 s12 (by omega)) fun out ho => ?_
  refine spec_bind (extend_spec out _ (by rw [ho, List.length_append, deref_val]; omega)) fun out1 ho1 => ?_
  refine (spec_ok _).2 ⟨⟨⟨hu.owner, hu.tk, hu.seeds, hu.list, hu.base, ⟨by rw [eρ]; exact g2, by rw [eρ]; exact q2, fun j p1 p2 => ?_⟩,
    hu.set, hu.mirror, hvw, hu.formed⟩, hmu⟩, ?_⟩
  · rw [eρ]
    exact g3 j _ (List.getElem?_eq_getElem p1) _ (List.getElem?_eq_getElem p2)
  · show bytes out1.val = _ ++ d.seeds.drop 48 ++ _
    rw [ho1, bytes_append, deref_val, htags, hvw, ho, bytes_append, o1, e13, seed_val, bytes_drop, ← hu.seeds, hu.set.1, Array.val_to_slice]; rfl
end Refine.RimeEarned.Middle
