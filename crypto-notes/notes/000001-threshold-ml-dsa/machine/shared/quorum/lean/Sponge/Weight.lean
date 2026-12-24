import Sponge.Tree
import Sponge.Law
import Sponge.WeightA
/-! The chance of a history, on both sides. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under under_bind under_ret under_fail under_coin under_ask under_map)

variable {next : Rule} {New : Test} {fit : XQ → Prop} {T : List (St × St)}
theorem Fits.agrees {O : XQ → Y} (h0 : (Sim.start T).asked = []) : ∀ {h : His}, Fits next New T O h →
    ∀ c ∈ (replay next T h).asked, byteAt O c.1 = c.2
  | [], _ => by rw [replay, h0]; exact nofun
  | (.inl _, .inl _) :: h, f => Fits.agrees (h := h) h0 f.2
  | (.inr _, .inr _) :: _, f => f.2.2.1
  | (.inl _, .inr _) :: _, f => f.elim
  | (.inr _, .inl _) :: _, f => f.elim
theorem Fits.right {O : XQ → Y} : ∀ {h : His}, Fits next New T O h → ¬Wrong h
  | [], _ => fun ⟨_, _, m⟩ => nomatch m
  | (.inl _, .inl _) :: _, f => fun ⟨p, y, m⟩ => (List.mem_cons.1 m).elim nofun fun m => Fits.right f.2 ⟨p, y, m⟩
  | (.inr _, .inr _) :: _, f => fun ⟨p, y, m⟩ => (List.mem_cons.1 m).elim nofun fun m => Fits.right f.2.2.2 ⟨p, y, m⟩
  | (.inl _, .inr _) :: _, f => f.elim
  | (.inr _, .inl _) :: _, f => f.elim
theorem replay_length (next : Rule) (T : List (St × St)) : ∀ h : His, T.length ≤ (replay next T h).pairs.length
  | [] => Nat.le_refl _
  | (.inr p, .inr a) :: h => Nat.le_trans (replay_length next T h) (add_length next _ p a)
  | (.inl _, _) :: h => replay_length next T h
  | (.inr _, .inl _) :: h => replay_length next T h
theorem along_cons (O : XQ → Y) (q a) (h : His) (g : Sim → Rat) :
    (under O (along (both' next New) (.start T) ((q, a) :: h))).E g = (under O (along (both' next New) (.start T) h)).E fun t =>
      (under O (both' next New t q)).E fun r => if r.1 = a then g r.2 else 0 := by
  rw [along, under_bind]
  refine E_congr _ fun t => ?_
  rw [under_bind]
  refine E_congr _ fun r => ?_
  split
  · exact under_ret ..
  · exact under_fail ..
theorem wrong_zero (O : XQ → Y) (t : Sim) (p : PQ) (y : Y) (g : Sim → Rat) :
    (under O (both' next New t (.inr p))).E (fun r => if r.1 = .inl y then g r.2 else 0) = 0 := by
  rw [both', under_bind]
  refine (E_congr _ fun r => ?_).trans (E_zero _)
  split
  · rw [under_ret, if_neg nofun]
  · exact under_fail ..

/-- Under O: the state is that of the history, and each new pair costs the bytes that it does not take from the oracles. -/
theorem along_le (hT : (Sim.start T).asked = []) (O : XQ → Y) (h : His) (g : Sim → Rat) (hg : ∀ s, 0 ≤ g s) :
    (under O (along (both' next New) (.start T) h)).E g * 256 ^ (200 * ((replay next T h).pairs.length - T.length)) ≤
      if Fits next New T O h then 256 ^ (replay next T h).asked.length * g (replay next T h) else 0 := by
  induction h generalizing g with
  | nil =>
    rw [along, under_ret, if_pos (show Fits next New T O [] from trivial), replay, hT]
    show _ * 256 ^ (200 * (T.length - T.length)) ≤ _
    rw [Nat.sub_self, Nat.mul_zero, List.length_nil, Rat.mul_comm]
  | cons e h ih =>
    obtain ⟨q, a⟩ := e
    have nn : ∀ t, 0 ≤ (under O (both' next New t q)).E fun r => if r.1 = a then g r.2 else 0 := fun t => E_nonneg _ fun r => by
      split
      · exact hg _
      · exact Rat.le_refl
    have k := ih _ nn
    rw [along_cons]
    match q, a, k with
    | .inl p, .inl y, k =>
      refine Rat.le_trans k (le_of_eq' ?_)
      have u : Fits next New T O ((.inl p, .inl y) :: h) ↔ O p = y ∧ Fits next New T O h := Iff.rfl
      rw [both', under_ask, under_ret]
      by_cases f : Fits next New T O h
      · by_cases z : O p = y
        · rw [if_pos f, if_pos (congrArg _ z), if_pos (u.2 ⟨z, f⟩)]; rfl
        · rw [if_pos f, if_neg fun w => z (Sum.inl.inj w), if_neg fun w => z (u.1 w).1, Rat.mul_zero]
      · rw [if_neg f, if_neg fun w => f (u.1 w).2]
    | .inl p, .inr y, k =>
      refine Rat.le_trans k (le_of_eq' ?_)
      rw [both', under_ask, under_ret, if_neg (show ¬Fits next New T O ((.inl p, .inr y) :: h) from id),
        if_neg (show ¬Sum.inl (O p) = Sum.inr y from nofun), Rat.mul_zero, ite_self]
    | .inr p, .inl y, k =>
      refine Rat.le_trans k (le_of_eq' ?_)
      rw [wrong_zero, if_neg (show ¬Fits next New T O ((.inr p, .inl y) :: h) from id), Rat.mul_zero, ite_self]
    | .inr p, .inr a, k =>
      have l1 := replay_length next T h
      have l2 := add_length next (replay next T h) p a
      have u : Fits next New T O ((.inr p, .inr a) :: h) ↔ (replay next T h).Ok next New O p a ∧ Fits next New T O h :=
        ⟨fun w => ⟨⟨w.1, w.2.1, w.2.2.1⟩, w.2.2.2⟩, fun w => ⟨w.1.1, w.1.2.1, w.1.2.2, w.2⟩⟩
      rw [show replay next T ((.inr p, .inr a) :: h) = (replay next T h).add next p a from rfl, show 200 * (((replay next T h).add next p a).pairs.length - T.length) = 200 * ((replay next T h).pairs.length - T.length) +
        200 * (((replay next T h).add next p a).pairs.length - (replay next T h).pairs.length) by omega, pow_add', ← Rat.mul_assoc]
      refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right k (pow_pos' _)) ?_
      by_cases f : Fits next New T O h
      · rw [if_pos f, Rat.mul_comm (256 ^ _)]
        refine Rat.le_trans (step_le hg (f.agrees hT) p a) (le_of_eq' ?_)
        by_cases z : (replay next T h).Ok next New O p a
        · rw [if_pos z, if_pos (u.2 ⟨z, f⟩)]
        · rw [if_neg z, if_neg fun w => z (u.1 w).1]
      · rw [if_neg f, if_neg fun w => f (u.1 w).2, Rat.zero_mul]

theorem le_of_mul_le {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  have := Rat.mul_le_mul_of_nonneg_right h (inv_nonneg' (Rat.le_of_lt hc))
  rwa [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ (fun e => by rw [e] at hc; exact absurd hc (by decide)), Rat.mul_one,
    Rat.mul_one] at this
theorem pow_pos'' (n : Nat) : (0 : Rat) < 256 ^ n := Rat.pow_pos (by decide)
theorem beh_le (hT : Sound next New fit T) (h : His) (hc : Complete fit h ∨ Wrong h) : beh (sysJ next New T) h ≤ beh (sysR T) h := by
  have e : beh (sysJ next New T) h = ((along (both' next New) (.start T) h).run (lazy (MM.univ Y)) []).E fun _ => 1 := beh_wrap ..
  have one : ∀ _ : Sim, (0 : Rat) ≤ 1 := fun _ => by decide
  generalize hn : 200 * ((replay next T h).pairs.length - T.length) = n
  have P := pow_pos'' n
  have key : ∀ C : List (XQ × Fin 256), (C.map (·.1)).Nodup → ∀ κ : Rat, 0 ≤ κ →
      (∀ O, Fits next New T O h → (∀ c ∈ C, byteAt O c.1 = c.2) ∧ 256 ^ (replay next T h).asked.length ≤ κ) →
      beh (sysJ next New T) h * 256 ^ n * 256 ^ C.length ≤ κ := fun C hC κ hκ hO => by
    have := lazy_bytes C hC (along (both' next New) (.start T) h) (fun _ => 256 ^ n) hκ fun O => by
      have k := along_le (next := next) (New := New) hT.start O h (fun _ => 1) one
      rw [hn, ← E_mul_right, Rat.one_mul, Rat.mul_one] at k
      refine Rat.le_trans k ?_
      by_cases f : Fits next New T O h
      · rw [if_pos f, if_pos (hO O f).1]; exact (hO O f).2
      · rw [if_neg f]
        split
        · exact hκ
        · exact Rat.le_refl
    rwa [e, ← E_mul_right, Rat.one_mul]
  by_cases ex : ∃ O, Fits next New T O h
  · obtain ⟨O, f⟩ := ex
    have i := hT.table O h f
    have a := key _ i.2.2.2 _ (pow_pos' _) fun O f => ⟨f.agrees hT.start, Rat.le_refl⟩
    have a' : beh (sysJ next New T) h * 256 ^ n ≤ 1 := le_of_mul_le (pow_pos'' _) (by rwa [Rat.one_mul])
    have b := perms_ge i.2.2.1 i.1 i.2.1
    rw [hn] at b
    refine Rat.le_trans (le_of_mul_le P (Rat.le_trans a' b)) ?_
    rw [beh_real]
    refine E_mono _ fun π => ?_
    dsimp only
    by_cases z : Holds (replay next T h).pairs π
    · rw [decide_eq_true z, decide_eq_true (hT.real O h π f (hc.resolve_right f.right) z)]
    · rw [decide_eq_false z]; exact ind_nonneg _
  · have a := key [] List.nodup_nil 0 Rat.le_refl fun O f => absurd ⟨O, f⟩ ex
    rw [List.length_nil, Rat.pow_zero, Rat.mul_one, ← Rat.zero_mul (256 ^ n)] at a
    exact Rat.le_trans (le_of_mul_le P a) (beh_nonneg ..)
end Threshold.Sponge
