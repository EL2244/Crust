import Ml87.Glaze.Groups.Proof.Pool.SimDefs
import Ml87.Glaze.Centred.Game.Proof.Premises.Blocks
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimAnswerSums` for keys on small groups.
/-! # What a ready seat knows of its pool -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ ν} {t : Right Γ ν}

theorem sum_signed {α : Type} [AddCommGroup α] (S : Finset (Party Γ.ρ)) (f : Party Γ.ρ → Party Γ.ρ → α) :
    ∑ i ∈ S, signed S i (fun l => f (min i l) (max i l)) = 0 := by
  have e (i) (hi : i ∈ S) : signed S i (fun l => f (min i l) (max i l)) =
      ∑ l ∈ S, (if i < l then f i l else 0) - ∑ l ∈ S, if l < i then f l i else 0 := by
    rw [← sum_sub_distrib, signed, ← add_sum_erase _ _ hi]
    simp only [lt_self_iff_false, if_false, sub_self, zero_add]
    refine sum_congr rfl fun l hl => ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase hl) with h | h
    · simp [h, h.le, h.not_gt]
    · simp [h, h.le, h.not_gt]
  rw [sum_congr rfl e, sum_sub_distrib, sum_comm, sub_self]
theorem onSet_eq {α : Type} {S : Finset (Party Γ.ρ)} {f g : Party Γ.ρ → α} (h : onSet S f = onSet S g) {l} (hl : l ∈ S) : f l = g l := by
  simpa [onSet, hl] using congrFun h l
theorem onSet_congr {α : Type} {S : Finset (Party Γ.ρ)} {f g : Party Γ.ρ → α} (h : ∀ l ∈ S, f l = g l) : onSet S f = onSet S g :=
  funext fun l => by unfold onSet; split_ifs with e <;> [rw [h l e]; rfl]
section
variable (B : Order Γ) {b n : ℕ}
theorem num_lt (hb : b < B.blocks) (hn : n < B.K) : B.number b n < B.size :=
  (Nat.add_lt_add_left hn _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb)
theorem num_div (hn : n < B.K) : B.number b n / B.K = b := by
  rw [Order.number, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hn), Nat.div_eq_of_lt hn, Nat.zero_add]
theorem num_mod (hn : n < B.K) : B.number b n % B.K = n := by rw [Order.number, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hn]
theorem quartet_lt (hn : n < B.size) : n / 4 < B.quartets := by unfold Order.quartets; omega
end
theorem linkOf_add (lam : Columns) (x y : Quartet) : linkOf lam (x + y).1 (x + y).2 = linkOf lam x.1 x.2 + linkOf lam y.1 y.2 := by
  simp only [linkOf, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, sum_add_distrib]; abel
theorem linkOf_sub (lam : Columns) (x y : Quartet) : linkOf lam (x - y).1 (x - y).2 = linkOf lam x.1 x.2 - linkOf lam y.1 y.2 :=
  eq_sub_of_add_eq (by rw [← linkOf_add, sub_add_cancel])
theorem linkOf_sum (lam : Columns) (S : Finset (Party Γ.ρ)) (x : Party Γ.ρ → Quartet) :
    linkOf lam (∑ l ∈ S, x l).1 (∑ l ∈ S, x l).2 = ∑ l ∈ S, linkOf lam (x l).1 (x l).2 := by
  induction S using Finset.induction_on with
  | empty => simp [linkOf]
  | insert a S h ih => rw [sum_insert h, sum_insert h, linkOf_add, ih]

/-- What a seat knows of its pool once the list is complete. -/
structure Ready (C : Finset (Party Γ.ρ)) (s : Left Γ ν) (id : Sid) (p : Seat Γ) (c : Late Γ) (L : Party Γ.ρ → Listed) : Prop where
  coins : s.coin.coins id = some c
  set : c.set = p.set
  order : c.order = p.order.bare
  list : s.up.lists id = some L
  lines : ∀ l ∈ p.set, L l = p.lines l
  tag : s.toss.tags id = some p.seed
  tossed : s.toss.tossed p.seed = some id
  sized : s.toss.order id = p.order
  seats : ∀ l ∈ p.set \ C, ∃ p', s.up.seats l id = some p' ∧ p'.own = p.lines l ∧ p'.order = p.order ∧ p'.set = p.set ∧ 2 ≤ p'.step
variable {i : Party Γ.ρ} {id : Sid} {p : Seat Γ} {c : Late Γ}
theorem Seats.set_eq (h : Seats C s) (hp : s.up.seats i id = some p) (hc : s.coin.coins id = some c) : c.set = p.set := by
  obtain ⟨c', hc', e, -⟩ := (h.sat i id p hp).coins
  exact Option.mem_unique hc hc' ▸ e
/-- A seat that has linked, on a list that all honest members hold. -/
theorem Seats.listedOf (h : Seats C s) (hp : s.up.seats i id = some p) (three : 3 ≤ p.step)
    (all : ∀ l ∈ p.set \ C, ∃ p' ∈ s.up.seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) : ∃ c L, Ready C s id p c L := by
  have S := h.sat i id p hp
  obtain ⟨-, opened, ⟨tr, htr, seed⟩, -⟩ := S.linked three
  obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.1 fun e => let ⟨l, hl, no⟩ := h.secrets.stuck i id p hp e all; no _ (opened l hl)
  obtain ⟨tag, ht⟩ := Option.ne_none_iff_exists'.1 fun e => by cases hL.symm.trans ((h.lists id).1.2 e)
  obtain ⟨c, hc, held, -, tags⟩ := (h.lists id).2 L hL
  obtain ⟨tossed, -, sd, hsd, tr', htr', seed'⟩ := tags tag ht
  obtain ⟨c', hc', set, order, -⟩ := S.coins
  obtain rfl := Option.mem_unique hc hc'
  obtain rfl := Option.mem_unique htr htr'
  rw [set] at held hsd seed'
  obtain ⟨p', hp', -, eq, sized⟩ := held i (mem_sdiff.2 ⟨S.honest.2.1, S.honest.1⟩)
  obtain rfl := Option.mem_unique hp hp'
  rw [← eq, order, onSet_congr (g := p.secrets) fun l hl => h.secrets.unique _ _ _ _ (hsd l hl) (onSet_eq eq hl ▸ opened l hl)] at seed'
  obtain rfl : tag = p.seed := Option.some.inj (seed'.symm.trans seed)
  refine ⟨c, L, hc, set, order, hL, fun l hl => (onSet_eq eq hl).symm, ht, tossed, sized, fun l hl => ?_⟩
  obtain ⟨p', hp', two, e⟩ := all l hl
  exact ⟨p', hp', by rw [← ((h.sat l id p' hp').listed two).1, onSet_eq e (mem_sdiff.1 hl).1], h.same _ _ _ _ hp' _ hp,
    (h.set_eq hp' hc).symm.trans set, two⟩
/-- After the pass all honest members hold one view, and the links of their shares sum to the kept link less the named part. -/
theorem Seats.passed (h : Seats C s) (hp : s.up.seats i id = some p) (hc : s.coin.coins id = some c) {u} (hu : c.shares = some u) :
    4 ≤ p.step ∧ (∀ l ∈ p.set \ C, ∃ p' ∈ s.up.seats l id, 4 ≤ p'.step ∧ p'.view = p.view) ∧ ∃ due ∈ c.due, ∀ g < p.order.quartets,
      ∑ l ∈ p.set \ C, linkOf p.lam (u l g).1 (u l g).2 = p.links.getD g 0 - linkOf p.lam (due g).1 (due g).2 := by
  obtain ⟨-, free, pass⟩ := h.taken id c hc
  obtain ⟨v, -, due, hd, all, sum⟩ := pass u hu
  have seat (l) (hl : l ∈ c.set \ C) : ∃ p' ∈ s.up.seats l id, 4 ≤ p'.step ∧ p'.view = v := by
    obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.1 fun e => by cases (all l hl).symm.trans (free l (mem_sdiff.1 hl).2 e).2.2
    obtain ⟨c', hc', -, -, -, -, e, -⟩ := (h.sat l id p' hp').coins
    obtain rfl := Option.mem_unique hc hc'
    rw [all l hl] at e
    split_ifs at e with four
    exact ⟨p', hp', four, (Option.some.inj e).symm⟩
  obtain ⟨c', hc', set, order, -⟩ := (h.sat i id p hp).coins
  obtain rfl := Option.mem_unique hc hc'
  rw [set] at seat sum
  obtain ⟨p', hp', four, rfl⟩ := seat i (mem_sdiff.2 ⟨(h.sat i id p hp).honest.2.1, (h.sat i id p hp).honest.1⟩)
  obtain rfl := Option.mem_unique hp hp'
  exact ⟨four, seat, due, hd, by rw [order] at sum; exact sum⟩
theorem Seats.readyOf (h : Seats C s) (hp : s.up.seats i id = some p) (five : p.step = 5) : ∃ c L u, Ready C s id p c L ∧ c.shares = some u ∧
    ∀ g, p.mine g = linkOf p.lam (u i g).1 (u i g).2 + p.sent g := by
  obtain ⟨c, hc, set, -, -, -, -, pass⟩ := (h.sat i id p hp).coins
  obtain ⟨u, hu, mine⟩ := pass five
  obtain ⟨c', L, r⟩ := h.listedOf hp (by omega) fun l hl => by
    obtain ⟨p', hp', four, e⟩ := (h.passed hp hc hu).2.1 l hl
    have := congrArg Transcript.lines e
    exact ⟨p', hp', by omega, by rwa [Seat.view, ← h.set_eq hp' hc, set] at this⟩
  obtain rfl := Option.mem_unique hc r.coins
  exact ⟨c, L, u, r, hu, mine⟩

end Glaze.Game.Joined.Hybrid
