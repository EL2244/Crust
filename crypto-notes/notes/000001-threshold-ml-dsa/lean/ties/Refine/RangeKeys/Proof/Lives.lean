import Refine.RangeKeys.Proof.Quiet
import Refine.RangeKeys.Proof.Game.Run
/-! # One party runs from Hello to a share of a response -/
noncomputable section
namespace Refine.RangeKeys.Witness
open Common Rust Spec Code Bridge Classical
open Refine.Nilas (label first)
open Refine.Nilas.Witness (firstRow)

/-! ## Zeros -/

theorem first_zero (n : ℕ) : first (fun _ => 0) n = zeros n := by rw [first, List.ofFn_const]; rfl
theorem dig_quiet (s : String) (x : Bytes) : dig quiet s x = zeros 64 := first_zero 64
theorem short_quiet (s : String) (x : Bytes) : short quiet s x = zeros 32 := first_zero 32
theorem vals_quiet (s : String) (x : Bytes) (h n : ℕ) : vals quiet s x h n = .replicate n 0 := by
  rw [vals, show quiet.values (label s) x h = fun _ => 0 from rfl, List.map_const', List.length_range]
theorem take_zeros {n m : ℕ} (h : m ≤ n) : (zeros n).take m = zeros m := by rw [zeros, List.take_replicate, min_eq_left h]; rfl
theorem drop_zeros (n a : ℕ) : (zeros n).drop a = zeros (n - a) := List.drop_replicate
theorem cut_zeros {n a m : ℕ} (h : a + m ≤ n) : cut (zeros n) a m = zeros m := by rw [cut, drop_zeros, take_zeros (by omega)]
theorem cut_past {p : Bytes} {k : ℕ} (hp : p.length = k) (y : Bytes) (a m : ℕ) : cut (p ++ y) (k + a) m = cut y a m := by
  rw [cut, cut, ← List.drop_drop, List.drop_left' hp]
theorem zeros_add (a b : ℕ) : zeros a ++ zeros b = zeros (a + b) := List.replicate_append_replicate
theorem number_past (m : ℕ) (y : Bytes) : number (zeros m ++ y) = 256 ^ m * number y := by
  induction m with
  | zero => simp [zeros]
  | succ m ih =>
    rw [show zeros (m + 1) ++ y = 0 :: (zeros m ++ y) from rfl, number_cons, ih, pow_succ]; simp; ring
theorem number_zero (m : ℕ) : number (zeros m) = 0 := by simpa [number] using number_past m []
theorem fit_zeros (n : ℕ) : SeedsFit (zeros n) := fun j hj => by
  rw [zeros_len] at hj; rw [cut_zeros (by omega), number_zero]; decide
theorem unpack_zeros (n : ℕ) : unpack (zeros (packedLen n)) n = .ok (.replicate n 0) := by
  have f : ∀ i, Refine.Nilas.field 23 (zeros (packedLen n)) i = 0 := fun i => by simp [Refine.Nilas.field, number_zero]
  rw [unpack, if_pos ⟨zeros_len _, fun i _ => by rw [f]; decide, by rw [number_zero]; positivity⟩]
  simp only [f, Nat.cast_zero, List.map_const', List.length_range]
theorem rep_get (n k : ℕ) : (List.replicate n (0 : Fq))[k]! = 0 := by
  by_cases c : k < n
  · simp [c]
  · rw [getElem!_neg _ k (by simpa using c)]; rfl
theorem verify_ok {s : ℕ} {k m σ : Bytes} (h : σ.length ≤ 4627) : quiet.verify s k m σ = true := decide_eq_true h
theorem sign_quiet (id : Identity) (s : String) (m r : Bytes) : id.sign quiet s m r = .ok (zeros 4627) := rfl
theorem once_quiet (s : Bytes) : oneTime quiet s = .ok ⟨87, zeros 2592, [0]⟩ := rfl

/-! ## The group -/

def grp : Group := ⟨87, ⟨2, 4, 0, .replicate 4 (zeros 2592)⟩, zeros 64, firstRow, 0⟩
def one : Shape := ⟨1, 0, 0⟩
theorem grp_ok : grp.Ok := by
  have : firstRow.cap.val = 4640 := first_is.2.2.2.2.2.2.2.2.1
  refine ⟨⟨by decide, by decide, by decide, by decide, List.length_replicate⟩, le_rfl, rfl, .inr rfl, fun k hk => ?_, zeros_len _,
    first_is.1, by show firstRow.cap.val ≤ _; omega⟩
  rw [List.eq_of_mem_replicate hk]; exact zeros_len _
theorem one_fits : one.Fits grp := by
  have : firstRow.cap.val = 4640 := first_is.2.2.2.2.2.2.2.2.1
  exact ⟨le_rfl, by show 1 ≤ firstRow.cap.val; omega, by decide, by decide⟩
theorem grp_b : grp.b = 9 := first_is.2.2.2.2.2.2.1
theorem grp_budget : grp.row.budget.val = 227400 := first_is.2.2.2.2.2.2.2.1
theorem on_ok {s : Session} (h : s.group = grp.mark) : s.on grp = .ok () := if_pos h
/-- What the steps need of a session: the group, the shape, and that parties 2 and 3 are heard. -/
def Heard' (s : Session) : Prop := s.group = grp.mark ∧ s.shape = one ∧ s.links.me = 1 ∧ s.links.heard[1]! = true ∧ s.links.heard[2]! = true
theorem hold_ok {s : Session} (h : Heard' s) (d : Bytes) : s.links.hold quiet grp d (zeros 128) = .ok () := by
  rw [Links.hold, if_neg (not_not.2 (show (zeros 128).length = 32 * grp.n from zeros_len _)), if_pos]
  have c : ∀ j, j = 1 ∨ j = 2 → s.links.Counts quiet d (zeros 128) j := fun j hj => by
    rcases hj with rfl | rfl
    · exact ⟨by rw [h.2.2.1]; decide, h.2.2.2.1, (cut_zeros (by norm_num)).trans (short_quiet ..).symm⟩
    · exact ⟨by rw [h.2.2.1]; decide, h.2.2.2.2, (cut_zeros (by norm_num)).trans (short_quiet ..).symm⟩
  have := Finset.card_le_card (s := {1, 2}) (t := (Finset.range grp.n).filter (s.links.Counts quiet d (zeros 128))) fun j hj => by
    have hj : j = 1 ∨ j = 2 := by simpa using hj
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by show j < 4; omega), c j hj⟩
  exact le_trans (show grp.quorum ≤ 1 + ({1, 2} : Finset ℕ).card by decide) (Nat.add_le_add_left this 1)

/-! ## Rounds 1 to 3 -/

def self' : Identity := ⟨87, zeros 2592, []⟩
theorem hello_ok : hello quiet grp 1 [] [] = .ok (⟨grp.mark, 1, zeros 64, zeros 32⟩, zeros 64) := by
  rw [hello, if_neg (by decide)]
  simp only [once_quiet, short_quiet, keyDig, dig_quiet]; rfl
theorem join_ok : ∃ y r, Greeted.join quiet grp ⟨grp.mark, 1, zeros 64, zeros 32⟩ self' one ⟨0, 0, []⟩ (zeros 256) [] [] [] = .ok (y, r) ∧
    y.group = grp.mark ∧ y.me = 1 ∧ y.shape = one ∧ y.lives = zeros 256 := by
  rw [Greeted.join]
  dsimp only
  rw [if_neg (not_not.2 rfl), if_neg (not_not.2 (show grp.key 1 = self'.pub from rfl)),
    if_neg (not_or.2 ⟨not_not.2 (show (zeros 256).length = 64 * grp.n from zeros_len _), not_not.2 one_fits⟩),
    if_neg (not_not.2 (show grp.Allows ⟨0, 0, []⟩ from ⟨le_rfl, le_rfl, Nat.zero_le _⟩)),
    if_neg (not_not.2 (show cut (zeros 256) (64 * (1 - 1)) 64 = zeros 64 from cut_zeros (by norm_num))), sign_quiet]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
theorem deal_ok {y : Joined} (h : y.group = grp.mark ∧ y.me = 1 ∧ y.shape = one ∧ y.lives = zeros 256) :
    ∃ z r, y.deal quiet grp ([0, 1, 1, 0] ++ zeros 12902) [] [] [] = .ok (z, r) ∧ z.session.group = grp.mark ∧
      z.session.shape = one ∧ z.session.links.me = 1 ∧ z.once[1]! = zeros 64 ∧ z.once[2]! = zeros 64 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have P : others grp y.me ([0, 1, 1, 0] ++ zeros 12902) = [2, 3] := by rw [h2]; rfl
  have ad : y.admit quiet grp ([0, 1, 1, 0] ++ zeros 12902) = .ok [2, 3] := by
    have len : ([0, 1, 1, 0] ++ zeros 12902 : Bytes).length = 12906 := by rw [List.length_append, zeros_len]; rfl
    have fl : grp.Flagged ([0, 1, 1, 0] ++ zeros 12902) := ⟨by rw [len]; decide, fun l hl => by
      have hl : l < 4 := hl
      interval_cases l <;> exact Nat.le_of_lt_succ (by decide)⟩
    have jo : ∀ j < 2, JoinedBy quiet grp y.sid y.me [2, 3][j]! (cut ([0, 1, 1, 0] ++ zeros 12902) (grp.n + cardLen grp * j) (cardLen grp)) :=
      fun j hj => by
        rw [cut_past (k := grp.n) rfl, show cardLen grp = 6451 from rfl, cut_zeros (by omega), h2]
        refine ⟨(cut_zeros (by norm_num)).trans (dig_quiet ..).symm, verify_ok ?_⟩
        rw [drop_zeros, zeros_len]; show 6451 - (64 * 4 + 1568) ≤ 4627; norm_num
    unfold Joined.admit
    generalize others grp y.me _ = Q at P
    subst P
    exact (if_neg (not_not.2 h1)).trans ((if_neg (not_not.2 fl)).trans ((if_neg (by decide)).trans
      ((if_neg (not_not.2 len)).trans (if_pos jo))))
  have se : ∀ parts coins, ∃ keys, sealAll quiet grp [2, 3] parts coins = .ok keys := fun parts coins =>
    ⟨_, if_pos fun l hl => by rw [sealFor, if_pos hl]; rfl⟩
  obtain ⟨keys, hk⟩ := se (([0, 1, 1, 0] ++ zeros 12902).drop grp.n) (first (quiet.g (label "range-keys/dealer") ([] ++ [] ++ y.sid)) (32 * grp.n))
  simp only [Joined.deal, ad, dealing, hk, once_quiet, sign_quiet, bind, Except.bind, pure, Except.pure]
  refine ⟨_, _, rfl, h1, h3, h2, ?_, ?_⟩ <;> simp only [Joined.close, h4] <;> exact cut_zeros (by norm_num)

/-! ## Round 4 -/

theorem blend_zero {rows : List Vals} (h : ∀ j k : ℕ, (rows[j]!)[k]! = 0) (w : Vals) (a n : ℕ) : blend rows w a n = .replicate n 0 := by
  simp only [blend, h, mul_zero, Finset.sum_const_zero, List.map_const', List.length_range]
theorem receive_ok (g : Group) (sh : Shape) (sid : Bytes) (i l : ℕ) (secret : Bytes) : receive quiet g sh sid i l (zeros g.headerLen)
    (zeros (parcelLen g sh i l)) secret = .ok (.replicate (sh.values g) 0) := by
  have cl : claimed g i l (zeros g.headerLen) = .ok (.replicate 8 0) := by
    rw [claimed, drop_zeros, show g.headerLen - (128 + 64 * g.n) = packedLen (8 * (g.f + 1)) from Nat.add_sub_cancel_left .., unpack_zeros]
    refine congrArg Except.ok (blend_zero (fun j k => ?_) ..)
    by_cases c : j < g.f + 1
    · rw [range_map_get _ c, cut, List.drop_replicate, List.take_replicate, rep_get]
    · rw [getElem!_neg _ j (by simpa using c)]; rfl
  have sc : ∀ w, scores (.replicate (sh.values g) 0) (sh.lots g) (testWeights quiet g sh sid i w) = .replicate 8 0 := fun w => by
    simp only [scores, score, testWeights, vals_quiet, rep_get, zero_mul, Finset.sum_const_zero, add_zero, List.map_const', List.length_range]
  rw [receive, cl]
  by_cases c : g.Streams i l
  · simp only [bind, Except.bind, if_pos c, pure, Except.pure, stream, vals_quiet, sc, if_true]
  · simp only [bind, Except.bind, if_neg c, parcelLen, drop_zeros, Nat.add_sub_cancel_left, unpack_zeros, Functor.map, Except.map, stream,
      vals_quiet, addVals, List.zipWith_replicate, min_self, add_zero, sc, if_true]
theorem verdict_ok (g : Group) (z : Dealt) {i : ℕ} (hm : z.session.links.me - 1 < g.n) (h3 : z.once[i - 1]! = zeros 64) :
    z.verdict quiet g i (zeros (shownLen g z.session.shape i z.session.links.me)) =
      .good (.replicate (z.session.shape.values g) 0) (zeros 32) (zeros (64 * z.session.shape.lots g)) (zeros 64) := by
  have hl : 128 + 64 * g.n ≤ g.headerLen := Nat.le_add_right ..
  simp only [Dealt.verdict, h3, shownLen, drop_zeros, Nat.add_sub_cancel_left]
  rw [take_zeros (by omega), cut_zeros (by omega), cut_zeros (by omega), receive_ok, if_neg (not_not.2 ?_), tagKey, short_quiet,
    headerDig, dig_quiet]
  refine ⟨(take_zeros (by omega)).trans (dig_quiet ..).symm, (cut_zeros (by omega)).trans (dig_quiet ..).symm,
    (dig_quiet ..).symm, verify_ok ?_⟩
  rw [drop_zeros, zeros_len]
/-- The holdings after round 4: points and digests of dealers 2 and 3. -/
def Holds' (h : Holdings) : Prop := h.points[1]! ≠ [] ∧ h.points[2]! ≠ [] ∧ h.digests[1]! = zeros 128 ∧ h.digests[2]! = zeros 128
theorem check_ok {z : Dealt} (h : z.session.group = grp.mark ∧ z.session.shape = one ∧ z.session.links.me = 1 ∧ z.once[1]! = zeros 64 ∧
    z.once[2]! = zeros 64) : ∃ req x r, z.check quiet grp req = .ok (x, r) ∧ Heard' x.session ∧ Holds' x.held := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  let A := shownLen grp one 2 1; let B := shownLen grp one 3 1
  let req : Bytes := [0, 1, 1, 0] ++ zeros (A + B)
  have f1 : ¬ z.Flags req 1 := fun c => c.1 h3.symm
  have f2 : z.Flags req 2 := ⟨by rw [h3]; decide, rfl⟩
  have f3 : z.Flags req 3 := ⟨by rw [h3]; decide, rfl⟩
  have f4 : ¬ z.Flags req 4 := fun c => absurd (show (0 : Fin 256) = 1 from c.2) (by decide)
  have p2 : z.place grp req 2 = grp.n + 0 := by simp only [Dealt.place, Finset.sum_Ico_succ_top, Finset.Ico_self, Finset.sum_empty, if_neg f1, le_refl]
  have nx : ∀ i, 1 ≤ i → z.place grp req (i + 1) = z.place grp req i + if z.Flags req i then shownLen grp one i 1 else 0 := fun i hi => by
    simp only [Dealt.place, Finset.sum_Ico_succ_top hi, add_assoc, h2, h3]
  have p3 : z.place grp req 3 = grp.n + A := by rw [nx 2 (by omega), p2, if_pos f2, Nat.add_zero]
  have p5 : z.place grp req (grp.n + 1) = req.length := by
    rw [show grp.n + 1 = 3 + 1 + 1 from rfl, nx 4 (by omega), nx 3 (by omega), p3, if_pos f3, if_neg f4, List.length_append, zeros_len]
    show 4 + A + B + 0 = 4 + (A + B); omega
  have vo : ∀ i, z.once[i - 1]! = zeros 64 → z.verdict quiet grp i (zeros (shownLen grp one i 1)) =
      .good (.replicate (one.values grp) 0) (zeros 32) (zeros 128) (zeros 64) := fun i hi => by
    have := verdict_ok grp z (by rw [h3]; decide) hi
    rwa [h2, h3] at this
  have v2 : z.verdicts quiet grp req 2 = .good (.replicate (one.values grp) 0) (zeros 32) (zeros 128) (zeros 64) := by
    rw [Dealt.verdicts, if_pos f2, p2, h2, h3, cut_past (k := grp.n) rfl, cut_zeros (by omega), vo 2 h4]
  have v3 : z.verdicts quiet grp req 3 = .good (.replicate (one.values grp) 0) (zeros 32) (zeros 128) (zeros 64) := by
    rw [Dealt.verdicts, if_pos f3, p3, h2, h3, cut_past (k := grp.n) rfl, cut_zeros le_rfl, vo 3 h5]
  have fl : grp.Flagged req := ⟨by rw [List.length_append]; exact Nat.le_add_right 4 _, fun l hl => by
    have hl : l < 4 := hl
    interval_cases l <;> exact Nat.le_of_lt_succ (by decide)⟩
  have ne : (List.replicate (one.values grp) (0 : Fq)) ≠ [] := fun e => absurd (congrArg List.length e) (by
    rw [List.length_replicate]; exact Nat.succ_ne_zero _)
  refine ⟨req, _, _, by rw [Dealt.check, on_ok h1]; exact if_neg (not_or.2 ⟨not_not.2 fl, not_not.2 p5⟩), ⟨h1, h2, h3, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Dealt.settle, withGood_get (g := grp) _ _ _ (show 1 < grp.n by decide), withGood_get (g := grp) _ _ _ (show 2 < grp.n by decide),
      v2, v3, Nat.reduceAdd] <;> exact ne

/-! ## Rounds 5 to 9 -/

theorem echoDeal_ok {x : Checked} (h : Heard' x.session) (hh : Holds' x.held) :
    ∃ y r, x.echo quiet grp (zeros 32 ++ [2, 3]) = .ok (y, r) ∧ y.session = x.session ∧ y.held = x.held ∧ y.counted = [2, 3] := by
  have S : numbers ((zeros 32 ++ [2, 3]).drop 32) = [2, 3] := by rw [List.drop_left' (zeros_len _)]; rfl
  have ris : grp.Rising [2, 3] := ⟨by decide, by decide⟩
  simp only [Checked.echo, on_ok h.1, S, bind, Except.bind]
  rw [if_neg (by rw [List.length_append, zeros_len]; omega), if_neg (not_or.2 ⟨by decide, not_or.2 ⟨not_not.2 ris, ?_⟩⟩)]
  · exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  · rintro ⟨i, hi, e⟩
    rcases (by simpa using hi : i = 2 ∨ i = 3) with rfl | rfl
    · exact hh.1 e
    · exact hh.2.1 e
theorem spares_ok {x : DealEchoed} (h : Heard' x.session) : ∃ r, x.spares quiet grp (zeros 128) = .ok (x, r) :=
  ⟨_, by rw [DealEchoed.spares, on_ok h.1, hold_ok h]; rfl⟩
def planBytes : Bytes := zeros 4416 ++ ([2, 3, 2, 2, 3] ++ zeros 32)
theorem plan_ok : readPlan grp one [2, 3] planBytes = .ok ⟨[2, 3], [2, 3], bodyOf planBytes, zeros 32⟩ := by
  have p : planBytes[4416 + (grp.f + 1)]!.val = 2 := by
    rw [planBytes, append_get!, zeros_len, if_neg (by omega), Nat.add_sub_cancel_left]; rfl
  have K : numbers (cut planBytes 4416 (grp.f + 1)) = [2, 3] := by
    rw [planBytes, ← Nat.add_zero 4416, cut_past (zeros_len _)]; rfl
  have P : numbers (cut planBytes (4416 + (grp.f + 1) + 1) 2) = [2, 3] := by
    rw [planBytes, Nat.add_assoc, cut_past (zeros_len _)]; rfl
  have D : planBytes.drop (4416 + (grp.f + 1) + 1 + 2) = zeros 32 := by
    rw [planBytes, Nat.add_assoc, Nat.add_assoc, ← List.drop_drop, List.drop_left' (zeros_len _)]; rfl
  have len : planBytes.length = 4416 + (grp.f + 1) + 1 + 2 + 32 * one.usable grp 2 := by
    rw [planBytes, List.length_append, List.length_append, zeros_len, zeros_len]; rfl
  have fld : ∀ i < 1536, Refine.Nilas.field 23 planBytes i < q := fun i hi => by
    have e : ∀ m k N : ℕ, 8 * m = 23 * (k + 1) + 23 * i → 256 ^ m * N / 2 ^ (23 * i) % 2 ^ 23 = 0 := fun m k N e => by
      rw [show 256 = 2 ^ 8 from rfl, ← pow_mul, e, pow_add, mul_right_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mul_succ,
        pow_add, mul_right_comm, Nat.mul_mod_left]
    rw [Refine.Nilas.field, planBytes, number_past, e 4416 (1535 - i) _ (by omega)]; decide
  have ris : grp.Rising [2, 3] := ⟨by decide, by decide⟩
  simp only [readPlan, p, K, P, D]
  rw [if_neg (not_or.2 ⟨not_not.2 len, not_not.2 fld⟩), if_pos ⟨ris, by decide, fun _ h => h, fun _ h => h⟩]
theorem echoPlan_ok {x : DealEchoed} (h : Heard' x.session) (hc : x.counted = [2, 3]) : ∃ y r, x.echo quiet grp planBytes = .ok (y, r) ∧
    y.earlier = x ∧ y.plan = ⟨[2, 3], [2, 3], bodyOf planBytes, zeros 32⟩ :=
  ⟨_, _, by rw [DealEchoed.echo, on_ok h.1, h.2.1, hc, plan_ok]; rfl, rfl, rfl⟩
/-- The one nonce before a request. -/
def Fresh' (ns : List Nonce) : Prop := ∃ e, ns = [e] ∧ e.stage = .Fresh ∧ e.digests = zeros 64 ∧ e.mark = zeros 32
theorem openKey_ok {x : PlanEchoed} (h : Heard' x.earlier.session) (hh : Holds' x.earlier.held)
    (hp : x.plan = ⟨[2, 3], [2, 3], bodyOf planBytes, zeros 32⟩) : ∃ y r, x.open quiet grp (zeros 128) = .ok (y, r) ∧
      y.session = x.earlier.session ∧ y.plan.makers = [2, 3] ∧ y.digests = zeros 128 ∧ Fresh' y.nonces := by
  refine ⟨_, _, by rw [PlanEchoed.open]; dsimp only; rw [on_ok h.1, hold_ok h]; rfl, rfl, by rw [hp], ?_, ?_⟩
  · have k : ∀ i, (sort quiet grp one x.earlier.deal i).key = 0 := fun i => Nat.mod_one _
    simp only [hp, h.2.1, Holdings.gather, List.map_cons, List.map_nil, k, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons,
      List.flatMap_nil, Nat.add_one_sub_one, hh.2.2.1, hh.2.2.2, List.append_nil]
    rw [cut_zeros (by norm_num), zeros_add]
  · simp only [hp, h.2.1]
    exact ⟨_, rfl, rfl, dig_quiet .., cut_zeros le_rfl⟩
theorem vouch_ok {x : KeyOpened} (h : Heard' x.session) (hm : x.plan.makers = [2, 3]) (hd : x.digests = zeros 128) :
    ∃ y r, x.vouch quiet grp self' (zeros 102) [] = .ok (y, r) ∧ y.session = x.session ∧ y.nonces = x.nonces ∧ y.ledger = 0 := by
  have k : ∃ t, openKey quiet x.session.sid x.plan.makers x.lots x.digests (zeros 102) x.plan.sum = .ok t := by
    rw [openKey, hm, hd]
    refine ⟨_, (if_neg (not_not.2 (zeros_len _))).trans (if_pos ⟨fit_zeros _, fun j hj => ?_⟩)⟩
    have hj : j < 2 := hj
    rw [cut_zeros (by omega)]; exact (List.ofFn_const 64 0).symm
  obtain ⟨t, ht⟩ := k
  have key : ¬ grp.key x.session.links.me ≠ self'.pub := by rw [h.2.2.1]; exact not_not.2 rfl
  exact ⟨_, _, by rw [KeyOpened.vouch, on_ok h.1, if_neg key, ht]; rfl, rfl, rfl, rfl⟩

/-! ## Signing -/

theorem index_zeros {n : ℕ} (h : 4 ≤ n) (y : Bytes) : index (zeros n ++ y) = .ok 0 := by
  rw [index, if_neg (by rw [List.length_append, zeros_len]; omega), List.take_append_of_le_length (by rw [zeros_len]; omega),
    take_zeros h, number_zero]
theorem request_ok {x : Signer} (h : Heard' x.session) (hn : Fresh' x.nonces) : ∃ y r, echo quiet grp (zeros 1732) 0 [] [] x = (.ok r, y) ∧
    y.session = x.session ∧ y.ledger = x.ledger ∧ ∃ e, y.nonces = [e] ∧ e.stage = .Echoed ∧ e.digests = zeros 64 := by
  obtain ⟨e, e1, e2, e3, e4⟩ := hn
  have ix : index (zeros 1732) = .ok 0 := by simpa using index_zeros (n := 1732) (by norm_num) []
  simp only [echo, on_ok h.1, ix, bind, Except.bind, zeros_len, grp_b, e1, short_quiet, List.getElem!_cons_zero, e4, e2, ne_eq,
    not_true_eq_false, List.length_cons, List.length_nil, false_or, if_false, if_true, pure, Except.pure, Nat.reduceMul, Nat.reduceAdd,
    Nat.zero_add, Nat.not_ofNat_le_one, Nat.not_lt_zero, nonpos_iff_eq_zero, one_ne_zero]
  refine ⟨_, _, rfl, rfl, rfl, ?_⟩
  rw [Signer.put, e1]; exact ⟨_, rfl, rfl, e3⟩
theorem open_ok {x : Signer} (h : Heard' x.session) {e} (hn : x.nonces = [e] ∧ e.stage = .Echoed ∧ e.digests = zeros 64) :
    ∃ y r, «open» quiet grp (zeros 4 ++ zeros 128) x = (.ok r, y) ∧ y.session = x.session ∧ y.ledger = x.ledger ∧
      ∃ e, y.nonces = [e] ∧ e.stage = .Held ∧ e.digests = zeros 64 := by
  have hd : hold quiet grp 0 (zeros 128) x = (.ok (), x.put 0 { e with stage := .Held }) := by
    simp only [hold, Signer.stage, hn.1, List.length_cons, List.getElem!_cons_zero, hn.2.1, Nat.zero_lt_succ, if_true, hold_ok h]
  rw [open_eq, on_ok h.1, index_zeros le_rfl]
  simp only [List.drop_left' (zeros_len 4), hd]
  refine ⟨_, _, rfl, rfl, rfl, ?_⟩
  rw [Signer.put, hn.1]; exact ⟨_, rfl, rfl, hn.2.2⟩
theorem answer_ok {x : Signer} (h : Heard' x.session) (hl : x.ledger = 0) {e} (hn : x.nonces = [e] ∧ e.stage = .Held ∧ e.digests = zeros 64) :
    ∃ y r, answer quiet grp (zeros 4 ++ (1 :: zeros 102)) x = (.ok r, y) ∧ r ≠ [] := by
  have b4 : (zeros 4 ++ (1 :: zeros 102))[4]! = 1 := rfl
  have len : (zeros 4 ++ (1 :: zeros 102)).length = 5 + 51 * (grp.f + 1) := by
    rw [List.length_append, List.length_cons, zeros_len, zeros_len]; rfl
  have ops : cut (zeros 4 ++ (1 :: zeros 102)) 5 (5 + 51 * (grp.f + 1) - 5) = zeros 102 :=
    (cut_past (p := zeros 4 ++ [1]) (k := 5) rfl (zeros 102) 0 102).trans (cut_zeros le_rfl)
  have hd : ∀ tags, hold quiet grp 0 tags x = (.ok (), x) := fun tags => by
    simp only [hold, Signer.stage, hn.1, List.length_cons, List.getElem!_cons_zero, hn.2.1, Nat.zero_lt_succ, if_true]
  have ch : ∃ z, charge quiet grp 0 (zeros 102) x = (.ok (), z) ∧ z.nonces[0]!.share.length = 5 * 256 := by
    unfold charge
    dsimp only
    rw [if_neg (not_not.2 ⟨fit_zeros _, by rw [dig_quiet, hn.1]; exact hn.2.2.symm⟩), if_neg (not_not.2 fun j => ?_)]
    · refine ⟨_, rfl, ?_⟩
      simp only [put_get x (show 0 < x.nonces.length by rw [hn.1]; exact Nat.zero_lt_one), if_true, List.length_ofFn]
    · rw [hl, grp_budget, Pi.zero_apply, Nat.zero_add]
      have : ∀ o, ShortLived.charge (sampleInBall o) j ≤ 227400 * 2 ^ 32 := fun o =>
        (ShortLived.charge_le (ShortLived.light_ball o) j).trans (Nat.mul_le_mul_right _ (by norm_num : 2402 ≤ 227400))
      simp only [challenge]
      generalize quiet.h _ = o
      exact this o
  obtain ⟨z, e1, e2⟩ := ch
  rw [answer_eq, on_ok h.1, index_zeros le_rfl]
  simp only [b4, hd, ops]
  rw [if_neg (not_or.2 ⟨fun c => c.1 len, by decide⟩), if_pos (by rw [hn.1]; exact hn.2.1), e1]
  refine ⟨z, _, by dsimp only; rw [if_neg (not_not.2 rfl), if_neg (by simp [Signer.unknown])], fun c => ?_⟩
  have := congrArg List.length c
  rw [pack_length, e2] at this
  exact absurd this (by decide)

end Refine.RangeKeys.Witness
