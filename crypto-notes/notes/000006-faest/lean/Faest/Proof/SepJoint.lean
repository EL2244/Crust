import Faest.Proof.SepPrpTight
import Faest.Proof.IdealGuess
/-! With a joint budget, a search for the trapdoor that ends early leaves calls for guessing keys. -/
namespace Faest.Sep.Perm
open Prog hiding pure bind
open Ctx Ideal
variable {C : Ctx} {a : Nat}

abbrev used (C : Ctx) (a : Nat) : (Full C a PrpSig).Q → Bool := Sum.elim Sum.isRight fun _ => true

def search : List (Trap C a) → Prog (Full C a PrpSig) (Option (Trap C a))
  | [] => .pure none
  | s :: l => (brkAsk ⟨s, 0, 0, 0, 0⟩).bind fun z => if z.isSome then .pure (some s) else search l

theorem search_uses (l : List (Trap C a)) : (search l).AtMost (used C a) l.length := by
  induction l with
  | nil => trivial
  | cons s l ih =>
    refine ((atMost_ask (S := Full C a PrpSig) _).bind (m := l.length) fun z => ?_).mono (by simp; omega)
    split
    · trivial
    · exact ih

theorem search_lift (E : C.Ciph) (s : Trap C a) (c : Block → Block) (l : List (Trap C a)) :
    ((search l).lift fun q => (.pure (world (S := PrpSig) E (brkE a E s) c q) : Prog Sig.empty _)) =
      .pure (if s ∈ l then some s else none) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show Prog.lift _ (if (brkE a E s ⟨x, 0, 0, 0, 0⟩).isSome then _ else _) = _
    by_cases h : x = s
    · subst h; rw [ite_eq_left (by simp [brkE, brk]), ite_eq_left (List.mem_cons_self ..)]; rfl
    · rw [brkE_ne h, ite_eq_right (by simp), ih]
      simp [Ne.symm h]

def finish (s : Trap C a) (l : List C.Key) : Prog (Full C a PrpSig) Bool :=
  ((Calls.leafB C 0 0 0).lift (S := Calls.Blk _) fun q =>
    ask (S := Full C a PrpSig) (.inl (.inl (ivAdd 0 q.2.1 q.2.2)))).bind fun o =>
  (brkAsk ⟨s, 0, 0, 0, o.2⟩).bind fun z => (ask (S := Full C a PrpSig) (.inl (.inl (0 : Block)))).bind fun y =>
  (mapList (fun k => ask (S := Full C a PrpSig) (.inr ⟨true, k, 0⟩)) l).bind fun ys =>
    .pure (z.join.isSome || decide (y ∈ ys))

theorem finish_uses (s : Trap C a) (l) : (finish s l).AtMost (used C a) (1 + l.length) := by
  have h := atMost_mapList (p := used C a) (f := fun k => ask (S := Full C a PrpSig) (.inr ⟨true, k, 0⟩)) (l := l) (n := 1)
    fun _ _ => atMost_ask (S := Full C a PrpSig) _
  rw [Nat.mul_one] at h
  refine AtMost.bind0 (atMost_lift_zero (fun _ => atMost_ask (S := Full C a PrpSig) _) _) fun o =>
    AtMost.bind (atMost_ask (S := Full C a PrpSig) _) fun z => AtMost.bind0 (atMost_ask (S := Full C a PrpSig) _) fun y =>
      h.map _

def Opens (a : Nat) (E : C.Ciph) (y : C.Com) : Prop := ∃ r, C.weak a r = true ∧ ((C.withE E).leafCommit 0 0 0 r).2 = y
def Acc (a : Nat) (l : List C.Key) (E : C.Ciph) (c : Block → Block) : Prop :=
  Opens a E (com C c) ∨ c 0 ∈ l.map (E.enc · 0)

theorem ev_finish (E : C.Ciph) (s : Trap C a) (c : Block → Block) (l) :
    ev (world (S := PrpSig) E (brkE a E s) c) (finish s l) (fun b => ind (b = true)) = ind (Acc a l E c) := by
  have h := Calls.ev_leafB (S := Sig.empty) C ⟨fun _ => c, fun _ => c⟩ 0 0 0 0
  unfold Calls.ev at h
  unfold ev finish
  rw [lift_bind, lift_lift]
  refine (congrArg (fun p => (Prog.bind p _).expect _) h).trans ?_
  rw [pure_bind']
  simp only [lift_bind, lift_map (g := fun q => (.pure (world (S := PrpSig) E (brkE a E s) c q) : Prog Sig.empty _))
    (f := fun k => ask (S := Full C a PrpSig) (.inr ⟨true, k, 0⟩)) (h := fun k => E.enc k 0) fun _ => rfl]
  show ind (((brkE a E s ⟨s, 0, 0, 0, com C c⟩).join.isSome || decide (c 0 ∈ l.map (E.enc · 0))) = true) = _
  have al : (C.withE E).aligned 0 = true := by simp [aligned]
  simp only [brkE, brk, ite_true, al, Option.join_some, List.find?_isSome, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, decide_eq_true_eq]
  exact ind_congr (or_congr ⟨fun ⟨r, _, h⟩ => ⟨r, h⟩, fun ⟨r, h⟩ => ⟨r, mem_blocks r, h⟩⟩ Iff.rfl)

def guesser (l1 l2 : List (Trap C a)) (k1 k2 : List C.Key) : C.RAdv (C.BrkSig a) PrpSig Bool :=
  (search l1).bind fun
    | some s => finish s k1
    | none => (search l2).bind fun o => finish (o.getD 0) k2

theorem ev_guesser {l1 l2 : List (Trap C a)} (k1 k2) (E : C.Ciph) {s : Trap C a} (h : s ∈ l1 ++ l2) (c) :
    ev (world (S := PrpSig) E (brkE a E s) c) (guesser l1 l2 k1 k2) (fun b => ind (b = true)) =
      ind (Acc a (if s ∈ l1 then k1 else k2) E c) := by
  unfold ev guesser
  rw [lift_bind, search_lift, pure_bind']
  by_cases h1 : s ∈ l1
  · simp only [ite_eq_left h1]; exact ev_finish ..
  · have h2 := (List.mem_append.1 h).resolve_left h1
    simp only [ite_eq_right h1]
    rw [lift_bind, search_lift, pure_bind', ite_eq_left h2]; exact ev_finish ..

theorem avg_mem {n : Nat} {l : List (BitVec n)} (hl : l.Nodup) : avg (fun k => ind (k ∈ l)) = (l.length : Rat) / 2 ^ n := by
  have : ∀ k : BitVec n, ind (k ∈ l) = lsum l fun a => ind (a = k) := fun k => (lsum_ind_eq_of_nodup hl k).symm
  simp only [this]
  rw [avg_lsum, lsum_congr (g := fun _ => 1 / 2 ^ n) fun a _ => by
    rw [avg_congr fun k => ind_congr eq_comm, avg_ind_eq, card_bitVec, Rat.natCast_pow]; rfl, lsum_const]
  grind

theorem opens_le (hw : Window C) (y : C.Com) :
    icm (fun E => ind (Opens a E y)) ≤ 2 / 2 ^ C.P.lam := by
  refine Rat.le_trans (expect_mono _ (g := fun E => lsum Enum.elems fun r : C.Key =>
    ind (((C.withE E).leafCommit 0 0 0 r).2 = y)) fun E => ?_) ?_
  · exact Rat.le_trans (ind_mono fun ⟨r, h⟩ => ⟨r, Enum.complete r, h.2⟩) (ind_exists_le _ _)
  refine Rat.le_trans (Prp.le_of_eq' (expect_lsum _ _ fun E (r : C.Key) => ind (((C.withE E).leafCommit 0 0 0 r).2 = y))) ?_
  refine Rat.le_trans (lsum_le_length_mul (c := 2 / 2 ^ (2 * C.P.lam)) fun r _ => ?_) ?_
  · have := (hw [] r 0 0 0 y WF.nil fun _ h => nomatch h).2 (Nat.zero_le _)
    rwa [cexp_nil] at this
  · have h : (Enum.elems : List C.Key).length = 2 ^ C.P.lam := card_bitVec _
    rw [h, Rat.natCast_pow, show ((2 : Nat) : Rat) = 2 from rfl, Nat.two_mul, Swap.pow_add']
    have p' : (2 : Rat) ^ C.P.lam ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
    generalize (2 : Rat) ^ C.P.lam = z at *
    exact Prp.le_of_eq' (by grind)

/-- Acceptance with an independent permutation. -/
noncomputable def noise (a : Nat) (l : List C.Key) : Rat :=
  icm fun E : C.Ciph => icm fun F : Cipher 0 128 => ind (Acc a l E (F.enc 0))

theorem noise_le (hw : Window C) (l : List C.Key) :
    noise a l ≤ 2 / 2 ^ C.P.lam + l.length / 2 ^ 128 := by
  refine Rat.le_trans (expect_mono _ fun E => expect_mono _ fun F => ind_or_le _ _) ?_
  simp only [expect_add]
  refine Rat.le_trans (Rat.add_le_add_right.2 ?_) (Rat.add_le_add_left.2 (expect_le _ fun E => ?_))
  · rw [expect_comm]; exact expect_le _ fun F => opens_le hw _
  · have h := Guess.indep (k := (0 : BitVec 0)) (0 : Block) [] List.not_mem_nil WF.nil (fun _ h => nomatch h)
      fun y _ => ind (y ∈ l.map (E.enc · 0))
    rw [cexp_nil, cexp_const WF.nil] at h
    refine Rat.le_trans (Prp.le_of_eq' h) ?_
    have := avg_ind_le_length (p := (· ∈ l.map (E.enc · (0 : Block)))) _ fun _ h => h
    rwa [card_bitVec, Rat.natCast_pow, List.length_map] at this

theorem true_eq (ha : a < C.P.lam) {l : List C.Key} (hl : l.Nodup) (hk : ∀ k ∈ l, C.weak a k = false) :
    icm (fun E : C.Ciph => avg fun k => ind (Acc a l E (E.enc k))) =
      noise a l + (1 - noise a l) * (1 / 2 ^ a + l.length / 2 ^ C.P.lam) := by
  rw [icm, expect_avg_comm, ← avg_weak (Nat.le_of_lt ha), ← avg_mem hl, ← avg_add, ← avg_mul_left,
    ← avg_const (α := C.Key) (noise a l), ← avg_add]
  simp only [avg_const]
  refine avg_congr fun k => ?_
  by_cases h : C.weak a k = true ∨ k ∈ l
  · have e : ind (C.weak a k = true) + ind (k ∈ l) = 1 := by
      by_cases h' : k ∈ l
      · rw [ind_true h', ind_false (by simp [hk k h'])]; grind
      · rw [ind_false h', ind_true (h.resolve_right h')]; grind
    rw [e, show (fun E : C.Ciph => ind (Acc a l E (E.enc k))) = fun _ => 1 from funext fun E => ind_true
      (h.imp (fun h => ⟨k, h, by simp only [com, leafCommit, prg]; split <;> rfl⟩) fun h => List.mem_map.2 ⟨k, h, rfl⟩),
      expect_const]
    grind
  · rw [ind_false fun x => h (.inl x), ind_false fun x => h (.inr x), Rat.add_zero, Rat.mul_zero, Rat.add_zero]
    refine (icm_put k fun E => ind (Acc a l E (E.enc k))).symm.trans
      (congrArg icm (funext fun E => congrArg icm (funext fun F => ind_congr ?_)))
    have ne (r) (hr : r ≠ k) : (put E k F).enc r = E.enc r := ite_eq_right hr
    rw [show (put E k F).enc k = F.enc 0 from ite_eq_left rfl]
    refine or_congr (exists_congr fun r => and_congr_right fun hr => ?_) ?_
    · have := ne r fun e => h (.inl (e ▸ hr))
      simp only [leafCommit, prg, this, leafHash]
    · rw [List.map_congr_left fun r hr => congrFun (ne r fun e => h (.inr (e ▸ hr))) 0]

def odd (C : Ctx) (n : Nat) : List C.Key := (List.range n).map fun j => .ofNat _ (2 * j + 1)

theorem odd_ok (ha : 1 ≤ a) {n} (hn : 2 * n ≤ 2 ^ C.P.lam) : (odd C n).Nodup ∧ ∀ k ∈ odd C n, C.weak a k = false := by
  refine ⟨List.pairwise_map.2 (List.nodup_range.imp_of_mem fun {x y} hx hy ne e => ne ?one), fun k hk => ?two⟩
  case one =>
    have := List.mem_range.1 hx; have := List.mem_range.1 hy
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  case two =>
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
    have := List.mem_range.1 hj
    rw [weak, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 * j + 1 < _ by omega), beq_eq_false_iff_ne]
    intro h
    have := Nat.dvd_trans (Nat.pow_dvd_pow 2 ha) (Nat.dvd_of_mod_eq_zero h)
    omega

theorem numbers {q1 q2 H x z : Rat} (hx : 0 < x) (hH : 128 ≤ H) (e : z = x * (2 * H)) (h1 : q1 ≤ 1 / 100) (h2 : q2 ≤ 1 / 100) :
    2.2 / x ≤ (1 - q2) * (1 / x + (2 * H - 1) / z) +
      1 / 2 * ((1 - q1) * (1 / x + (3 * H - 1) / z) - (1 - q2) * (1 / x + (2 * H - 1) / z)) := by
  have i : 0 < x⁻¹ := Rat.inv_pos.2 hx
  have j : 0 < H⁻¹ := Rat.inv_pos.2 (by grind)
  have k : H * H⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have j' : H⁻¹ ≤ 1 / 128 := by have := Rat.mul_le_mul_of_nonneg_right hH (Rat.le_of_lt j); grind
  have e1 : 1 / x + (3 * H - 1) / z = (5 / 2 - H⁻¹ / 2) * x⁻¹ := by subst e; grind
  have e2 : 1 / x + (2 * H - 1) / z = (2 - H⁻¹ / 2) * x⁻¹ := by subst e; grind
  rw [e1, e2, Rat.div_def 2.2]
  generalize H⁻¹ = u at *
  have a1 := Rat.mul_nonneg (a := 1 / 100 - q1) (b := 5 / 2 - u / 2) (by grind) (by grind)
  have a2 := Rat.mul_nonneg (a := 1 / 100 - q2) (b := 2 - u / 2) (by grind) (by grind)
  have := Rat.mul_le_mul_of_nonneg_right (show (2.2 : Rat) ≤ ((1 - q1) * (5 / 2 - u / 2) + (1 - q2) * (2 - u / 2)) / 2 by
    have : (2.2 : Rat) = 11 / 5 := by decide +kernel
    grind) (Rat.le_of_lt i)
  grind

theorem _root_.Faest.Sep.brkJointBudget_of (hW : ∀ C, Good C → Window C) : BrkJointBudget :=
  forBrk_of fun _ C a hg a1 ha a8 a9 a120 => by
  have hw := hW _ hg
  have hl := hg.params.lam_ge
  obtain ⟨H, hH, h7, h119⟩ : ∃ H, 2 ^ (C.P.lam - a) = 2 * H ∧ 2 ^ 7 ≤ H ∧ H ≤ 2 ^ 119 :=
    ⟨2 ^ (C.P.lam - a - 1), by rw [← Nat.pow_succ']; congr 1; omega, Nat.pow_le_pow_right (by decide) (by omega),
      Nat.pow_le_pow_right (by decide) (by omega)⟩
  have big : 2 ^ 128 ≤ 2 ^ C.P.lam := Nat.pow_le_pow_right (by decide) hl
  have len : (allBits (C.P.lam - a)).length = 2 * H := by simp [allBits, hH]
  have ol (n) : (odd C n).length = n := by simp [odd]
  refine ⟨guesser ((allBits _).take H) ((allBits _).drop H) (odd C (3 * H - 1)) (odd C (2 * H - 1)), ?_, ?_⟩
  · refine ((search_uses _).bind (m := 3 * H) fun o => ?_).mono (by rw [List.length_take, len, hH]; omega)
    cases o with
    | some s => exact (finish_uses ..).mono (by rw [ol]; omega)
    | none => exact ((search_uses _).bind fun _ => finish_uses ..).mono (by rw [ol, List.length_drop, len]; omega)
  rw [prpReal_eq, prpIdeal_eq']
  have mem (s : Trap C a) : s ∈ (allBits _).take H ++ (allBits _).drop H := by
    rw [List.take_append_drop]; exact mem_blocks s
  simp only [ev_guesser _ _ _ (mem _)]
  rw [icm, icm, expect_avg_comm, expect_avg_comm, ← Guess.avg_sub]
  have g (n) (hn : n ≤ 3 * H) := true_eq ha (odd_ok (C := C) a1 (n := n) (by omega)).1 (odd_ok a1 (by omega)).2
  have q (n) (hn : n ≤ 3 * H) : noise a (odd C n) ≤ 1 / 100 := by
    refine Rat.le_trans (noise_le hw _) ?_
    have x : ((odd C n).length : Rat) / 2 ^ 128 ≤ ((3 * 2 ^ 119 : Nat) : Rat) / 2 ^ 128 :=
      div_le_div_right' (by decide +kernel) (Rat.natCast_le_natCast.2 (by rw [ol]; omega))
    have y : ((2 : Rat) ^ C.P.lam)⁻¹ ≤ ((2 : Rat) ^ 128)⁻¹ := inv_anti (by decide +kernel) (by exact_mod_cast big)
    have z : 2 * ((2 : Rat) ^ 128)⁻¹ + ((3 * 2 ^ 119 : Nat) : Rat) / 2 ^ 128 ≤ 1 / 100 := by decide +kernel
    rw [Rat.div_def 2]; grind
  let G (n : Nat) := (1 - noise a (odd C n)) * (1 / 2 ^ a + (n : Rat) / 2 ^ C.P.lam)
  rw [avg_congr (g := fun s => G (2 * H - 1) + ind (s ∈ (allBits _).take H) * (G (3 * H - 1) - G (2 * H - 1))) fun s => ?_,
    avg_add, avg_const, avg_mul_right, avg_mem ((allBits_nodup _).sublist (List.take_sublist ..)), List.length_take, len,
    Nat.min_eq_left (by omega)]
  · have c : (2 : Rat) ^ (C.P.lam - a) = 2 * H := by exact_mod_cast hH
    have H0 : (128 : Rat) ≤ H := by exact_mod_cast h7
    have e : (2 : Rat) ^ C.P.lam = 2 ^ a * (2 * H) := by rw [← c, ← Swap.pow_add']; congr 1; omega
    have n1 : ((3 * H - 1 : Nat) : Rat) = 3 * H - 1 := by
      have : ((3 * H - 1 + 1 : Nat) : Rat) = (3 * H : Nat) := by congr 1; omega
      push_cast at this; grind
    have n2 : ((2 * H - 1 : Nat) : Rat) = 2 * H - 1 := by
      have : ((2 * H - 1 + 1 : Nat) : Rat) = (2 * H : Nat) := by congr 1; omega
      push_cast at this; grind
    rw [c, show (H : Rat) / (2 * H) = 1 / 2 by grind]
    simp only [G, n1, n2]
    exact numbers (Rat.pow_pos (by decide)) H0 e (q _ (by omega)) (q _ (by omega))
  · have g1 := g (3 * H - 1) (by omega)
    have g2 := g (2 * H - 1) (by omega)
    rw [ol] at g1 g2
    simp only [icm, noise] at g1 g2
    by_cases h : s ∈ (allBits _).take H
    · simp only [ite_eq_left h, ind_true h, G, icm, noise]; grind
    · simp only [ite_eq_right h, ind_false h, G, icm, noise]; grind

end Faest.Sep.Perm
