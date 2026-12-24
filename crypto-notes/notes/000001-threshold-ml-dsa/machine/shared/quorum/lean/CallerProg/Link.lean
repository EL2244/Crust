import CallerProg.Parts
import CallerProg.Fill
/-! The entries of the link: frame, answer and nonce. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

/-- The head of the frame on the sheet. -/
theorem head_eq {x : Args} {pub : Vec} (hx : x.pub = pub.toList) : x.entry = rd pub 336 ∧ (x.at fHead).getD 1 0 = rd pub 337 ∧
    x.n = num (slice pub 354 4).toList ∧ x.m = num (slice pub 358 4).toList ∧ cut (x.at fHead) 2 16 = (slice pub 338 16).toList := by
  simp only [Args.entry, Args.n, Args.m, Args.at, fHead, hx]
  rw [getD_cut (by decide), getD_cut (by decide), cut_cut (by decide), cut_cut (by decide), cut_cut (by decide), getD_toList, getD_toList, cut_toList, cut_toList,
    cut_toList]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem at_eq {x : Args} {pub : Vec} (hx : x.pub = pub.toList) (f : Nat × Nat) : x.at f = (slice pub f.1 f.2).toList := by rw [Args.at, hx, cut_toList]
theorem byte_eq {x : Args} {pub : Vec} (hx : x.pub = pub.toList) (o : Nat) : x.byte o = rd pub o := by rw [Args.byte, hx, getD_toList]
theorem c_order.spec (n m : Nat) (pub : Vec) (x : Args) (hx : x.pub = pub.toList) (hn : x.n = n) (hm : x.m = m) (hs : pub.size = SHEET) (bp : Bnd pub 256) :
    c_order.Does O [n, m] [pub] fun r _ => r = order x ∧ r ≤ 7 := by
  obtain ⟨e1, -, -, -, e2⟩ := head_eq hx
  obtain ⟨s, k⟩ : ∃ s, s = bit (slice pub 368 16 = slice pub 338 16) := ⟨_, rfl⟩
  have k' : slice pub 368 16 = slice pub 338 16 ↔ s = 1 := by rw [k, bit_eq_one]
  simp only [order, e1, e2, hn, hm, at_eq hx (368, 16), byte_eq hx, fLive, fTag, List.mem_cons, List.not_mem_nil, or_false, Ne, ← vec_eq, k']
  sheet at hs
  vc_start
  vc
  all_goals
    try replace h_c_same := h_c_same.trans ((bcongr Iff.rfl).trans k.symm)
    clear k k' e1 e2
    refine ⟨?_, by decide⟩
    repeat' split
    all_goals omega
theorem c_frame.answers : Answers c_frame (Test.shows .frame) (Test.reply .frame) := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  show c_frame.Gives _ _ (Said pub [[bit (inp.toList = frameTag (args pub inp msg priv coins))]] (frame (args pub inp msg priv coins)))
  generalize hx : args pub inp msg priv coins = x
  have hp : x.pub = pub.toList := hx ▸ rfl
  obtain ⟨-, e1, e2, e3, -⟩ := head_eq hp
  have e4 : SHEET = SHEET := rfl
  conv at e4 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  have F : Framed x ↔ pub.size = SHEET ∧ priv.size = 64 ∧ inp.size = 64 ∧ rd pub 337 < 8 ∧ msg.size = x.n + x.m ∧ x.n ≤ 2 ^ 25 ∧ x.m ≤ 2 ^ 24 + 64 ∧
      (num (slice pub 56 8).toList = 0 → msg.size = 0) := by
    rw [Framed, e1, at_eq hp, ← List.length_eq_zero_iff, ← hx]; rfl
  have no : ¬ (Framed x ∧ x.inp = frameTag x) → frame x = none := fun h => by rw [frame, guard_neg h]; rfl
  vc_start
  vc
  rotate_right
  · have := four h_c_num.2; have := four h_c_num_0.2; omega
  · exact Said.no (shown := []) List.nil_prefix (no fun h => by have := F.1 h.1; omega) (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
  · exact Said.no (shown := []) List.nil_prefix (no fun h => by have := F.1 h.1; omega) (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
  · exact Said.no (shown := []) List.nil_prefix (no fun h => by have := F.1 h.1; omega) (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
  all_goals
    have d : a'.toList = digest (x.at fHead ++ x.msg) := by rw [h_c_sponge.1, ← digest_eq, at_eq hp, ← hx]; rfl
    have T : t.toList = frameTag x := by
      rw [h_c_hmac.1, frameTag, ← d, mark, at_eq hp, at_eq hp, hp, take_toList, show x.priv = priv.toList from hx ▸ rfl]
      refine congrArg _ ((all_take (by simp only [size_splice, size_zeros]; rfl)).trans ?_)
      rw [take_put (by omega) (by simp), take_put (by omega) (by simp), take_put (by omega) (by simp), take_put (by omega) (by simp)]
      rfl
    have S : c_same_r = bit (inp.toList = frameTag x) := h_c_same.trans (bit_congr (by rw [← T, vec_eq, eq_comm]))
  · exact Said.no (shown := [[c_same_r]]) (S ▸ List.prefix_rfl) (no fun h => bit_eq_zero.1 (S ▸ hc) (hx ▸ h.2)) (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
  have f : Framed x := F.2 (by omega)
  refine Said.yes (shown := [[c_same_r]]) (S ▸ List.prefix_rfl) (by rw [frame, guard_pos ⟨f, hx ▸ Classical.not_not.1 fun y => hc (S.trans (bit_neg (hx ▸ y)))⟩]; rfl) ?_
  rw [toList_first (n := 64) (by simp), slice_splice_same sz_a' (by simp), d, h_c_order.1]; rfl
theorem c_answer.answers : Answers c_answer (Test.shows .answer) (Test.reply .answer) := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  show c_answer.Gives _ _ (Said pub ((answer (args pub inp msg priv coins)).elim [] fun r => [r.1.drop 65]) (answer (args pub inp msg priv coins)))
  have e4 : SHEET = SHEET := rfl
  conv at e4 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  vc_start
  vc
  · refine Said.no (shown := []) List.nil_prefix ?_ (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
    rw [answer, guard_neg (by simp only [length_toList']; omega)]; rfl
  have c : a'.toList = sha3 ((slice pub 192 64).toList ++ inp.toList.take 64 ++ digest (inp.toList.drop 64 ++ msg.toList)) := by
    rw [h_c_sha3.1, all_take (a := splice _ 64 y') (n := 128) (by simp), take_put (by omega) (by simp), take_put (by omega) (by simp),
      show y'.toList = digest _ from h_c_sponge.1.trans (digest_eq _).symm, take_toList (a := inp), drop_toList, show inp.size - 64 = 5 by omega, List.take_zero, List.nil_append,
      List.append_assoc]
  have T : t.toList = hmac priv.toList (1 :: (slice pub 256 73).toList ++ a'.toList) := by
    rw [h_c_hmac.1, all_take (a := splice _ 74 a') (n := 138) (by simp), take_put (by omega) (by simp), take_put (by omega) (by simp),
      take_wr_succ (i := 0) (by simp), List.take_zero, List.nil_append, List.singleton_append]
  have e : answer (args pub inp msg priv coins) = some (1 :: a'.toList ++ t.toList, []) := by
    rw [answer, guard_pos (by simp only [length_toList']; omega), T, c, at_eq rfl, at_eq rfl]; rfl
  refine Said.yes (shown := [t.toList]) ?_ e ?_
  · rw [e, Option.elim_some, List.drop_left' (by simp [sz_a'])]; exact List.prefix_rfl
  · rw [toList_first (n := 64 + 64) (by simp), toList_slice_add, slice_splice_out (by omega),
      slice_splice_same sz_a' (by simp), slice_splice_same sz_t (by simp)]; rfl
theorem c_nonce.answers : Answers c_nonce (Test.shows .nonce) (Test.reply .nonce) := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  show c_nonce.Gives _ _ (Said pub ((nonce (args pub inp msg priv coins)).elim [] fun r => [r.1.drop 1]) (nonce (args pub inp msg priv coins)))
  vc_start
  vc
  · refine Said.no (shown := []) List.nil_prefix ?_ (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
    rw [nonce, guard_neg (by simp only [length_toList']; omega)]; rfl
  have e : nonce (args pub inp msg priv coins) = some (1 :: (slice t 0 32).toList, []) := by
    rw [nonce, guard_pos (by simp only [length_toList']; omega), ← take_toList, h_c_hmac.1, all_take (a := splice _ 17 coins) (n := 17 + 64) (by simp),
      take_splice_all (by simp) sz_x', ← Nat.zero_add 17, take_splice_all (by simp) sz_x'_0]; rfl
  refine Said.yes (shown := [(slice t 0 32).toList]) (by rw [e]; exact List.prefix_rfl) e ?_
  rw [toList_first (n := 32) (by simp), slice_splice_same (size_slice (by omega)) (by simp)]; rfl
end Threshold.CCode
