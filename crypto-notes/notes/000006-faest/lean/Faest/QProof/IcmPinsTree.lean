import Faest.QProof.IcmPins
import Faest.Proof.Sanity
import Faest.Proof.SanityAdm
/-! Guessing the root of one tree. -/
namespace Faest.QI.Pins
open Prog hiding pure bind
open Ideal Guess
variable {κ j : Nat}

theorem gainW (hj : j ≤ 128) (x : Block) {l : List (BitVec κ)} (hl : l.Nodup) :
    (l.length : Rat) / 2 ^ κ * (1 - l.length / 2 ^ j) ≤
      icm (fun E : Cipher κ 128 => avg fun k => ind ((E.enc k x).setWidth j ∈ (l.map (E.enc · x)).map (·.setWidth j))) -
      icm fun E : Cipher κ 128 => avg fun y : BitVec j => ind (y ∈ (l.map (E.enc · x)).map (·.setWidth j)) := by
  rw [← cexp_nil, ← cexp_nil, cexp_avg]
  have hq : cexp [] (fun E : Cipher κ 128 => avg fun y : BitVec j => ind (y ∈ (l.map (E.enc · x)).map (·.setWidth j))) ≤
      l.length / 2 ^ j := cexp_le WF.nil fun E _ _ => by
    have := avg_ind_le_length (p := (· ∈ (l.map (E.enc · x)).map (·.setWidth j))) _ fun _ h => h
    rwa [card_bitVec, Rat.natCast_pow, List.length_map, List.length_map] at this
  have h1 (k) (hk : k ∉ l) := indep x l hk WF.nil (fun _ h => nomatch h)
    fun y ys => ind (y.setWidth j ∈ ys.map (·.setWidth j))
  simp only [fun ys : List (BitVec j) => Reg.setWidth hj fun b => ind (b ∈ ys)] at h1
  generalize cexp [] (fun E : Cipher κ 128 => avg fun y : BitVec j =>
    ind (y ∈ (l.map (E.enc · x)).map (·.setWidth j))) = q at *
  have h2 : avg (fun k => ind (k ∈ l)) = (l.length : Rat) / 2 ^ κ := by
    have : ∀ k : BitVec κ, ind (k ∈ l) = lsum l fun a => ind (a = k) := fun k => (lsum_ind_eq_of_nodup hl k).symm
    simp only [this]
    rw [avg_lsum, lsum_congr (g := fun _ => 1 / 2 ^ κ) fun a _ => by
      rw [avg_congr fun k => ind_congr eq_comm, avg_ind_eq, card_bitVec, Rat.natCast_pow]; rfl, lsum_const]
    grind
  rw [avg_congr (g := fun k => q + (1 - q) * ind (k ∈ l)) fun k => ?_, avg_add, avg_const, avg_mul_left, h2]
  · have := Rat.mul_le_mul_of_nonneg_left hq (c := l.length / 2 ^ κ) (h2 ▸ avg_nonneg fun _ => ind_nonneg _)
    grind
  · by_cases hk : k ∈ l
    · rw [cexp_congr (g := fun _ => 1) fun E _ _ => ind_true (List.mem_map.2 ⟨_, List.mem_map.2 ⟨k, hk, rfl⟩, rfl⟩),
        cexp_const WF.nil, ind_true hk]
      grind
    · rw [h1 k hk, ind_false hk]; grind

variable (C : Ctx)

def spot (a : C.Ans) : Block := Ctx.ivAdd (a.setWidth 128) (2 ^ 31 - 1) 0

def rootAdv (l : List C.Key) : C.Adv C.TreeSig Bool :=
  (ask (S := C.TreeSig.cipher C.P.lam 128) (.inl (.tree 0 0))).bind fun o =>
    (ask (S := C.TreeSig.cipher C.P.lam 128) (.inl (.ro ⟨.H4, C.zH4 o.ivpre 0⟩))).bind fun a =>
      (tries C (spot C a) l).bind fun ys => .pure (decide (o.uhi ∈ ys.map (·.setWidth _)))

theorem given_rootAdv (l E) (O : (q : Ctx.TreeQ C) → Prog C.O (C.TreeSig.R q)) :
    ((rootAdv C l).given E).lift O = (O (.tree 0 0)).bind fun o => (O (.ro ⟨.H4, C.zH4 o.ivpre 0⟩)).bind fun a =>
      .pure (decide (o.uhi ∈ (l.map (E.enc · (spot C a))).map (·.setWidth _))) := by
  simp only [rootAdv, Ideal.given_bind, tries_given]; rfl

theorem prg_short (h0 : 0 < j) (hj : j ≤ 128) (k iv t) : C.prg k iv t j = (C.E k (Ctx.ivAdd iv t 0)).setWidth j := by
  unfold Ctx.prg Ctx.joinBlocks
  rw [show (j + 127) / 128 = 1 by omega]
  apply BitVec.eq_of_toNat_eq
  show (0 ^^^ (C.E k (Ctx.ivAdd iv t 0)).toNat <<< (128 * 0)) % _ = _
  simp

variable {C}

def seen (H : Fn C.P.M) (l : List C.Key) (E : C.Ciph) (u : Block) : List (BitVec (10 * C.P.w)) :=
  (l.map (E.enc · (spot C (H ⟨.H4, C.zH4 u 0⟩)))).map (·.setWidth _)

theorem run_root (H l E) (O : (q : Ctx.TreeQ C) → Prog C.O (C.TreeSig.R q)) (h : ∀ q, O (.ro q) = ask (S := C.O) q) :
    ((((rootAdv C l).classical : C.QAdv C.TreeSig 1 Bool).given E).lift O).run H (qinit 1) b2r =
      (O (.tree 0 0)).ev H fun o => ind (o.uhi ∈ seen H l E o.ivpre) := by
  rw [cl_given, QProg.lift_ofProg, run_ofProg, given_rootAdv, show qnorm (qinit 1) = 1 by decide +kernel, Rat.mul_one]
  simp only [ev_bind, h, ev_pure, b2r_eq, decide_eq_true_eq]
  rfl

theorem real_root (h0 : 0 < 10 * C.P.w) (hj : 10 * C.P.w ≤ 128) (H : Fn C.P.M) (E : C.Ciph)
    (f : Block → BitVec (10 * C.P.w) → Rat) :
    (C.treeRealE E (.tree 0 0)).ev H (fun o => f o.ivpre o.uhi) = avg fun u => avg fun k =>
      f u ((E.enc k (spot C (H ⟨.H4, C.zH4 u 0⟩))).setWidth _) := by
  simp only [Ctx.treeRealE, Ctx.treeReal, bind_eq, pure_eq, ev_bind, ev_bits, ev_pure]
  refine avg_congr fun u => avg_congr fun k => ?_
  erw [Ctx.ev_hash, ev_const, prg_short _ h0 hj]
  rfl

theorem ideal_root (H : Fn C.P.M) (f : Block → BitVec (10 * C.P.w) → Rat) :
    (C.treeIdeal (.tree 0 0)).ev H (fun o => f o.ivpre o.uhi) = avg fun u => avg fun y => f u y := by
  simp only [Ctx.treeIdeal, bind_eq, pure_eq, ev_bind, ev_bits, ev_pure, ev_const]

theorem qTreeGuessing : QTreeGuessing := fun s T b p hp => by
  have h0 : 0 < 10 * (faest s T b).P.w := by show 0 < 10 * s.params.w; cases s <;> decide
  have hj : 10 * (faest s T b).P.w ≤ 128 := by show 10 * s.params.w ≤ _; cases s <;> decide
  have nw : (faest s T b).isWideTree (.tree 0 0) = false := by
    rw [Ctx.isWideTree_eq s.paramsOK, show BitVec.setWidth _ 0 = 0 from BitVec.setWidth_zero .., admissible_zero]; rfl
  generalize faest s T b = C at hp h0 hj nw
  obtain ⟨l, hl, rfl⟩ : ∃ l : List C.Key, l.Nodup ∧ l.length = p :=
    ⟨(Enum.elems : List C.Key).take p, Enum.nodup.sublist (List.take_sublist _ _), by
      rw [List.length_take]; exact Nat.min_eq_left (by rw [← card_bitVec] at hp; exact hp)⟩
  have t0 (P : Ctx.TreeQ C → Bool) (x) : (tries C (S := C.TreeSig) x l).Asks P 0 :=
    atMost_mapList (S := C.TreeSig.cipher C.P.lam 128) (p := Sum.elim P fun _ => false) (n := 0) (l := l)
      (f := fun k => ask (S := C.TreeSig.cipher C.P.lam 128) (.inr ⟨true, k, x⟩)) fun k _ => atMost_ask _
  have t1 (x) : (tries C (S := C.TreeSig) x l).Calls l.length := by
    have := atMost_mapList (S := C.TreeSig.cipher C.P.lam 128) (p := Sum.isRight) (n := 1) (l := l)
      (f := fun k => ask (S := C.TreeSig.cipher C.P.lam 128) (.inr ⟨true, k, x⟩)) fun k _ => atMost_ask _
    rwa [Nat.mul_one] at this
  have X := qCipherExtends _ _ _ C.P.M 1 _ (rootAdv C l)
  have r H E := (run_root H l E (C.treeRealE E) fun _ => rfl).trans
    (real_root h0 hj H E fun u y => ind (y ∈ seen H l E u))
  have i H E := (run_root H l E C.treeIdeal fun _ => rfl).trans (ideal_root H fun u y => ind (y ∈ seen H l E u))
  refine ⟨(rootAdv C l).classical, (X.2.1 _).2 fun o a => (t1 _).map _,
    (X.2.2 _ _).2 ⟨Nat.le_refl _, fun o a => (t0 _ _).map _⟩, (X.2.2 _ _).2 ?_, ?_, fun h1 E hE => ?_⟩
  · refine atMost_query.2 ⟨fun h => ?_, fun o => ?_⟩
    · exact absurd (nw.symm.trans h) (by decide)
    · simp only [Nat.zero_sub, ite_self]; exact fun a => (t0 _ _).map _
  · obtain ⟨N, hN⟩ := expect_large (idealCipher C.P.lam 128) fun E =>
      (((rootAdv C l).classical : C.QAdv C.TreeSig 1 Bool).given E).lift (C.treeRealE E)
    obtain ⟨N', hN'⟩ := expect_large (idealCipher C.P.lam 128) fun E =>
      (((rootAdv C l).classical : C.QAdv C.TreeSig 1 Bool).given E).lift C.treeIdeal
    obtain ⟨L, _, hL⟩ := exists_covers (N + N')
    unfold Ctx.qicmProb icm
    rw [hN L (hL.mono (by omega)), hN' L (hL.mono (by omega)), E0, E0, ← Es_sub]
    refine Rat.le_trans (Std.le_of_eq (Es_of_free (free_const (fun _ => True) _) (fun _ _ => trivial) _).symm)
      (Es_mono fun H => ?_)
    simp only [r, i, expect_avg_comm (β := Block)]
    rw [← avg_sub]
    exact le_avg fun u => gainW hj _ hl
  · obtain ⟨k0, rfl⟩ := List.length_eq_one_iff.1 h1
    refine ⟨prob_const fun H => ?_, prob_const fun H => ?_⟩
    · rw [r, avg_congr fun a => avg_congr fun k => ind_true (by rw [hE k k0]; exact List.mem_singleton.2 rfl)]
      simp only [avg_const]
    · rw [i]
      simp only [seen, List.map_cons, List.map_nil, List.mem_singleton, avg_ind_eq, card_bitVec, avg_const, Rat.natCast_pow]
      rfl

end Faest.QI.Pins
