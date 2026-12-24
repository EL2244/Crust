import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameRead
import Ml87.Glaze.Centred.Game.Proof.Pool.SimAnswerSums
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimFrameShift` at the constants of ML-DSA-87.
/-! # The shifts of scores -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} (Qa Qs : ℕ) {k : Public} {s : Left Γ} {t : Right Γ}
/-- The share of an honest member in the split coins. -/
theorem lower_share {i id n c} {u : LowSt Γ} (hc : u.1.coins id = some c) (hi : i ∉ C) (taken : i ∈ c.taken) (hn : n < c.order.size) :
    lawWith (lower C true true true) (coin (.share i id n)) u = (peek (u.1.real (id, n)) (sharing c.set c.order.row)).map fun a =>
      (a i - if (c.set \ C).min = i then (c.named n c.last).1 + ∑ l ∈ c.set ∩ C, ((c.named n l).1 - a l) else 0,
        { u.1 with real := update u.1.real (id, n) (some a) }, u.2) := by
  rw [lowL_coin]
  simp only [coinLayer, hc, Option.elim_some, hi, taken, hn, not_false_eq_true, and_self, if_true, lawWith_map, lawWith_cell,
    PMF.map_comp]; rfl
theorem check_share {i id n q} {z : B32 → Option (Pool Γ)} (hq : z id = some q) (hi : i ∈ q.joined) (hn : n < q.order.size) (T) :
    lawWith (envHost Γ) (check (some i) (.share id n) z) T = (peek (q.shares n) (sharing q.set q.order.row)).map fun u =>
      ((some (u i), update z id (some { q with shares := update q.shares n (some u) })), T) := by
  simp only [check, poolFor, Ask.pool, hq, Option.elim_some, Pool.serve, hi, hn, and_self, if_true, lawWith_map, lawWith_cell,
    PMF.map_comp]; rfl
variable {i id p c L n}
/-- Once the check has drawn the shares, the shifts are a value. -/
theorem Rel.offsets (h : Rel C k s t) (r : Ready C s id p c L) (hn : n < p.size) {q u} (hq : t.cfg.shared id = some q)
    (hu : q.shares n = some u) : lawWith (checkHost Qa Qs) (offsets C id p.set n t.stand) t.2 =
      .pure (shiftOf C id p.set n t.stand fun l => if l ∈ p.set ∩ C then u l else 0, t.2) := by
  obtain ⟨c', hc', -, blocks, -, joined, -⟩ := h.pools.present id q hq
  obtain rfl : c' = c := Option.mem_unique hc' r.coins
  rw [Game.offsets, forMembers, lawWith_seq, lawWith_each_pure (v := fun l => if l ∈ p.set ∩ C then u l else 0), PMF.pure_bind]
  · rfl
  intro l
  split_ifs with hl
  · rw [lawWith_map, move, lawWith_call, check_ideal _ _ (by simpa using (h.logs.corrupt l).1.2 (mem_inter.1 hl).2),
      check_share hq ((joined l).2 (.inr ⟨r.set ▸ hl, by simp [r.list]⟩)) (by rwa [blocks, r.size]), hu]
    simp only [peek, Option.elim_some, PMF.pure_map, Option.join_some, Option.getD_some]
    rw [← hu, update_eq_self, ← show t.2.1.shared id = _ from hq, update_eq_self]
  · rfl
/-- The shift less the share in the check is minus the share in the last hybrid. -/
theorem Rel.shift_share (h : Rel C k s t) (hp : s.up.seats i id = some p) (r : Ready C s id p c L) (hn : n < p.size)
    (a : Party Γ.ρ → Score) :
    shiftOf C id p.set n t.stand (fun l => if l ∈ p.set ∩ C then (a + moved C s.up id p.set n) l else 0) i -
      (a + moved C s.up id p.set n) i =
    -(a i - (if (p.set \ C).min = i then (c.named n c.last).1 + ∑ l ∈ p.set ∩ C, ((c.named n l).1 - a l) else 0) + (p.known n).1) := by
  obtain ⟨iC, iS, -⟩ := h.seats.honest i id p hp
  have e : ∑ m ∈ p.set ∩ C, (if m ∈ p.set ∩ C then (a + moved C s.up id p.set n) m else 0) = ∑ m ∈ p.set ∩ C, a m :=
    sum_congr rfl fun m hm => by simp [hm, moved, (mem_inter.1 hm).2]
  have e' : ∑ l ∈ p.set \ C, ((s.up.seats l id).elim (0 : Coin) (·.known n)).1 =
      ∑ l ∈ p.set \ C, (s.up.seats l id).elim 0 fun p => (p.known n).1 := sum_congr rfl fun l _ => by cases s.up.seats l id <;> rfl
  simp only [shiftOf, h.due_eq hp r hn, iC, if_false, e, Up.due, Prod.fst_sub, Prod.fst_add, Prod.fst_sum, e', sum_sub_distrib]
  simp only [Pi.add_apply, moved, mem_sdiff, iS, iC, not_false_eq_true, and_self, if_true, hp, Option.elim_some]
  split_ifs <;> ring

end Glaze.Game.Hybrid
