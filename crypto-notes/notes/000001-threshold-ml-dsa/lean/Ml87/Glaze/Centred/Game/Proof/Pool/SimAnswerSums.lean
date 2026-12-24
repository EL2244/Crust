import Ml87.Glaze.Centred.Game.Proof.Pool.SimTools
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimAnswerSums` at the constants of ML-DSA-87.
/-! # Answer: when all checks pass, the proofs pass in the check -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ} {t : Right Γ}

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

/-- What a ready seat knows of its pool. -/
structure Ready (C : Finset (Party Γ.ρ)) (s : Left Γ) (id : B32) (p : Seat Γ) (c : Coins Γ) (L : Party Γ.ρ → Line) : Prop where
  coins : s.coin.coins id = some c
  set : c.set = p.set
  order : c.order = p.order
  list : s.up.lists id = some L
  lines : ∀ l ∈ p.set, L l = p.lines l
  tag : s.toss.tags id = some p.seed
  tossed : s.toss.tossed p.seed = some id
  sized : s.toss.size id = p.size
  seats : ∀ l ∈ p.set \ C, ∃ p', s.up.seats l id = some p' ∧ p'.own = p.lines l ∧ p'.size = p.size ∧ p'.set = p.set ∧ 2 ≤ p'.step
theorem Ready.size {id p c L} (r : Ready C s id p c L) : c.order.size = p.size := congrArg Order.size r.order
theorem Seats.readyOf (h : Seats C s) {i id p} (hp : s.up.seats i id = some p) (seven : p.step = 7) : ∃ c L, Ready C s id p c L := by
  obtain ⟨-, -, -, c, hc, set, size, -⟩ := h.honest i id p hp
  obtain ⟨tag, snd⟩ := h.ready i id p hp seven
  obtain ⟨⟨L, hL, eq⟩, -, -⟩ := snd c hc
  obtain ⟨c', hc', held, sized, tags, -⟩ := (h.lists id).2 L hL
  obtain rfl : c' = c := Option.mem_unique hc' hc
  refine ⟨c', L, hc, set, size, hL, fun l => onSet_eq eq, tag, (tags _ tag).1, sized.trans (congrArg Order.size size), fun l hl => ?_⟩
  obtain ⟨p', hp', two, eq'⟩ := held l (set ▸ hl)
  obtain ⟨-, -, -, c'', hc'', set', size', -⟩ := h.honest l id p' hp'
  obtain rfl : c'' = c' := Option.mem_unique hc'' hc
  have hl' := (mem_sdiff.1 hl).1
  exact ⟨p', hp', by rw [← ((h.roots l id p' hp').2 two).1, onSet_eq eq' (set ▸ hl'), onSet_eq eq hl'], congrArg Order.size (size'.symm.trans size),
    set'.symm.trans set, two⟩

/-- The share that the simulator calls due is the cheaters' share in the last hybrid. -/
theorem Rel.due_eq (h : Rel C k s t) {i id p c L} (hp : s.up.seats i id = some p) (r : Ready C s id p c L) {n} (hn : n < p.size) :
    (t.stand.ideal.coins id).elim 0 (fun q => q.shares.elim 0 fun u => (q.named n q.last).1 + ∑ l ∈ p.set, (u n l).1) -
      ∑ l ∈ p.set \ C, t.stand.held (id, l) n =
      (s.up.due C id p.set (fun n => c.named n c.last + ∑ l ∈ p.set ∩ C, c.named n l) n).1 := by
  obtain ⟨-, -, -, c', hc', -, -, -, some, -⟩ := h.seats.honest i id p hp
  obtain rfl : c' = c := Option.mem_unique hc' r.coins
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 some
  obtain ⟨-, -, last, -, named⟩ := h.seats.taken id c' r.coins
  have e (l) (hl : l ∈ p.set \ C) : t.stand.held (id, l) n = (u n l + (s.up.seats l id).elim 0 (·.known n) +
      signed (p.set \ C) l fun m => (s.key.hidden (.pads 0 id (min l m) (max l m) n)).getD (0 : Coin)).1 := by
    obtain ⟨p', hp', -, size, set, -⟩ := r.seats l hl
    rw [h.parties.held l id p' hp', hp']
    simp only [coinOf, size, hn, if_true, r.coins, Option.bind_some, hu, Option.elim_some, set]
  rw [sum_congr rfl e, ← Prod.fst_sum, sum_add_distrib, sum_add_distrib,
    sum_signed (p.set \ C) fun a b => (s.key.hidden (.pads 0 id a b n)).getD (0 : Coin), h.tables.coins, r.coins]
  simp only [Option.bind_some, hu, Option.elim_some, Up.due, add_zero, Prod.fst_add, Prod.fst_sub, Prod.fst_sum]
  rw [← sum_inter_add_sum_sdiff p.set C, sum_congr (s₁ := p.set ∩ C) rfl fun l hl => congrArg Prod.fst (named u hu n (r.size ▸ hn) l
    fun e => (mem_sdiff.1 last).2 (e ▸ (mem_inter.1 hl).2))]
  ring

/-- The statement that a check reads. -/
abbrev claimOf (p : Seat Γ) (n : ℕ) (ct : Dig) (c : Chal) (w : Twist Γ.R) (o : Score) (ℓ : Four) : FullClaim Γ := ⟨n, ct, c, w, p.lam, o, ℓ, p.order.row⟩
/-- All checks of `i` pass, and the links that came sum to the opened one. -/
structure Passed (s : Left Γ) (i : Party Γ.ρ) (id : B32) (p : Seat Γ) (n : ℕ) (ct : Dig) (c : Chal) (os : Party Γ.ρ → Score)
    (ω : Party Γ.ρ → Twist Γ.R) (ℓ : Party Γ.ρ → Four) : Prop where
  gate : (p.trip n).1 + ∑ m ∈ p.set.erase i, ℓ m = p.links n
  proved : ∀ l ∈ p.set.erase i, s.up.board.proved ((id, l, (p.lines l).1), (claimOf p n ct c (ω l) (os l) (ℓ l)).shown) ≠ none
variable {i id p c L n ct ch os ω ℓ}
theorem Rel.leaf_proves (h : Rel C k s t) (hp : s.up.seats i id = some p) (r : Ready C s id p c L) (a : Passed s i id p n ct ch os ω ℓ)
    {l} (hl : l ∈ p.set ∩ C) : ∃ v ∈ s.up.leaf id l n, v.Proves (claimOf p n ct ch (ω l) (os l) (ℓ l))
      ((s.up.board.proved ((id, l, (p.lines l).1), (claimOf p n ct ch (ω l) (os l) (ℓ l)).shown)).getD 0) := by
  obtain ⟨hS, hC⟩ := mem_inter.1 hl
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (a.proved l (mem_erase.2 ⟨fun e => (h.seats.honest i id p hp).1 (e ▸ hC), hS⟩))
  obtain ⟨c', e, he, all⟩ := h.seats.sound _ _ y hy hC
  obtain ⟨v, hv, pv⟩ := all _ rfl
  refine ⟨v, ?_, by rw [hy]; exact pv⟩
  simpa [Up.leaf, r.list, r.lines l hS, he] using hv
theorem Rel.honest_proved (h : Rel C k s t) (r : Ready C s id p c L) (a : Passed s i id p n ct ch os ω ℓ) {q} (hq : t.cfg.shared id = some q)
    {l} (hl : l ∈ p.set.erase i) (hC : l ∉ C) : ℓ l = (s.up.seats l id).elim 0 (fun p' => (p'.trip n).1) ∧
      ∃ x, t.Shift C id n x ∧ q.proved (n, l, ct, ch, os l + x l) ≠ none := by
  obtain ⟨c', -, -, -, -, -, -, -, -, pr⟩ := h.pools.present id q hq
  obtain ⟨p', hp', own, -, -, two⟩ := r.seats l (mem_sdiff.2 ⟨mem_of_mem_erase hl, hC⟩)
  rw [hp']
  exact (pr l hC p' hp' (by omega) _ (own ▸ a.proved l hl)).2
/-- The shares of the coin that the cheaters entered sum to their due share. -/
theorem Rel.entered_eq (h : Rel C k s t) (hp : s.up.seats i id = some p) (seven : p.step = 7) (r : Ready C s id p c L) (hn : n < p.size)
    (a : Passed s i id p n ct ch os ω ℓ) : ∑ l ∈ p.set ∩ C, (s.up.leaf id l n).elim 0 (·.2.1) =
      (s.up.due C id p.set (fun n => c.named n c.last + ∑ l ∈ p.set ∩ C, c.named n l) n).1 := by
  obtain ⟨iC, iS, -⟩ := h.seats.honest i id p hp
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 fun e => by simpa [hp] using (h.pools.absent id).1 e i
  obtain ⟨-, -, links⟩ := (h.seats.ready i id p hp seven).2 c r.coins
  obtain ⟨c', hc', -, -, tags, off⟩ := (h.seats.lists id).2 L r.list
  obtain rfl : c' = c := Option.mem_unique hc' r.coins
  have no := (tags _ r.tag).2 p.lam ((h.seats.lam id i).2 p hp (by omega)).2.1 n (r.sized ▸ hn)
  have off := off n (r.sized ▸ hn)
  have links := links n hn
  have gate := a.gate
  simp only [r.set] at off links
  have same : s.up.due C id p.set (fun n => if n < c'.order.size then c'.named n c'.last + ∑ l ∈ p.set ∩ C, c'.named n l else 0) n =
      s.up.due C id p.set (fun n => c'.named n c'.last + ∑ l ∈ p.set ∩ C, c'.named n l) n := by simp only [Up.due, r.size, hn, if_true]
  rw [same] at links
  generalize s.up.due C id p.set (fun n => c'.named n c'.last + ∑ l ∈ p.set ∩ C, c'.named n l) n = due at *
  have split : ∑ m ∈ p.set.erase i, ℓ m = ∑ m ∈ p.set ∩ C, ℓ m + ∑ m ∈ (p.set \ C).erase i, ℓ m := by
    rw [← sum_inter_add_sum_sdiff _ C, erase_sdiff_comm, erase_inter, erase_eq_of_notMem fun e => iC (mem_inter.1 e).2]
  rw [← add_sum_erase _ _ (mem_sdiff.2 ⟨iS, iC⟩), hp, ← sum_congr rfl fun l hl => (h.honest_proved r a hq
    (mem_erase.2 ⟨ne_of_mem_erase hl, (mem_sdiff.1 (mem_of_mem_erase hl)).1⟩) (mem_sdiff.1 (mem_of_mem_erase hl)).2).1, ← gate, split] at links
  have sum : ∑ m ∈ p.set ∩ C, ℓ m = due.link p.lam := by
    simp only [Option.elim_some] at links; linear_combination links
  by_contra ne
  refine no ⟨fun e => ne ?_, fun j => ?_⟩
  · rw [off, Prod.fst_sub, sub_eq_zero, Prod.fst_sum] at e
    rw [← e]; exact sum_congr rfl fun l _ => by cases s.up.leaf id l n <;> rfl
  · have each (l) (hl : l ∈ p.set ∩ C) : ℓ l j = ((s.up.leaf id l n).elim 0 (·.2)).2 j + p.lam j * ((s.up.leaf id l n).elim 0 (·.2)).1 := by
      obtain ⟨v, hv, pv⟩ := h.leaf_proves hp r a hl
      rw [Option.mem_def.1 hv]; exact (pv.2 j).symm
    have := congrFun sum j
    rw [Finset.sum_apply, sum_congr rfl each, sum_add_distrib, ← mul_sum] at this
    simp only [off, Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum, Pi.sub_apply, Finset.sum_apply]
    simp only [Coin.link] at this
    linear_combination this
/-- A cheater's shifted score passes in the check. -/
theorem Rel.cheater_proves (h : Rel C k s t) (hp : s.up.seats i id = some p) (seven : p.step = 7) (r : Ready C s id p c L)
    (hn : n < p.size) (a : Passed s i id p n ct ch os ω ℓ) {q} (hq : t.cfg.shared id = some q) (E : Party Γ.ρ → Score)
    {l} (hl : l ∈ p.set ∩ C) : ∃ e ∈ (q.entries l).bind (· n), e.Proves (Γ.row p.order.row) (ω l) ch
      ((s.up.board.proved ((id, l, (p.lines l).1), (claimOf p n ct ch (ω l) (os l) (ℓ l)).shown)).getD 0)
      (os l + shiftOf C id p.set n t.stand E l - E l) := by
  obtain ⟨c', hc', -, -, -, -, entries, -⟩ := h.pools.present id q hq
  obtain rfl : c' = c := Option.mem_unique hc' r.coins
  obtain ⟨v, hv, pv⟩ := h.leaf_proves hp r a hl
  obtain ⟨hS, hC⟩ := mem_inter.1 hl
  have leaf (m) : t.stand.leaf id m n = s.up.leaf id m n := by simp only [Stand.leaf, Up.leaf, h.tables.lists, h.tables.bound]
  refine ⟨v.1, by simp [entries, hC, r.set, hS, r.list, Option.mem_def.1 hv], ?_⟩
  convert pv.1 using 1
  simp only [shiftOf, hC, if_true, leaf, h.due_eq hp r hn, h.entered_eq hp seven r hn a, sub_self, ite_self, Option.mem_def.1 hv,
    Option.elim_some]
  ring

theorem sum_first {S : Finset (Party Γ.ρ)} (hS : S.Nonempty) (x : Score) : ∑ l ∈ S, (if S.min = l then x else 0) = x := by
  obtain ⟨m, hm⟩ := min_of_nonempty hS
  simp only [hm, WithTop.coe_eq_coe, sum_ite_eq, mem_of_min hm, if_true]
theorem gap_self {S : Finset (Party Γ.ρ)} {i x} : gap S i x i = 0 := if_neg fun e => notMem_erase i S (mem_of_min e)
theorem sum_gap {S : Finset (Party Γ.ρ)} {i x} (hS : (S.erase i).Nonempty) : ∑ l ∈ S, gap S i x l = ∑ l ∈ S, x l := by
  obtain ⟨m, hm⟩ := min_of_nonempty hS
  simp only [gap, hm, WithTop.coe_eq_coe, sum_ite_eq, mem_of_mem_erase (mem_of_min hm), if_true]
/-- When all checks pass, the shifts sum to zero over the set. -/
theorem Rel.shift_sum (h : Rel C k s t) (hp : s.up.seats i id = some p) (seven : p.step = 7) (r : Ready C s id p c L) (hn : n < p.size)
    (a : Passed s i id p n ct ch os ω ℓ) (E) : ∑ l ∈ p.set, shiftOf C id p.set n t.stand E l = 0 := by
  obtain ⟨iC, iS, -⟩ := h.seats.honest i id p hp
  have leaf (m) : t.stand.leaf id m n = s.up.leaf id m n := by simp only [Stand.leaf, Up.leaf, h.tables.lists, h.tables.bound]
  simp only [shiftOf, h.due_eq hp r hn, leaf, h.entered_eq hp seven r hn a, sub_self, ite_self, add_zero]
  rw [← sum_inter_add_sum_sdiff p.set C, sum_congr (s₁ := p.set ∩ C) rfl fun l hl => if_pos (mem_inter.1 hl).2,
    sum_congr (s₁ := p.set \ C) rfl fun l hl => if_neg (mem_sdiff.1 hl).2, sum_first ⟨i, mem_sdiff.2 ⟨iS, iC⟩⟩, sum_sub_distrib,
    h.entered_eq hp seven r hn a]
  ring

end Glaze.Game.Hybrid
