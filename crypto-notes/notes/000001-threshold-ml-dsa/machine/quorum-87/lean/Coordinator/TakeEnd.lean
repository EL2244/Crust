import Coordinator.TakeStmt
import Coordinator.JLaidP
import Coordinator.JSheet
import Coordinator.JServe
/-! The end theorem on requests. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

theorem mem_mask (req : Bytes) {y : Nat} (hy : y ≤ 16) (j : Place) :
    j ∈ inMask (req.take 32) y ↔ j.val < 128 ∧ (req.getD (y + j.val / 8) 0).testBit (j.val % 8) = true := by
  simp only [inMask, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  refine and_congr_right fun l => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]
theorem begin_out {o : Ops} {U : Setup} {Q : SP} {cs k own ms I M} : outOf (begin o U Q cs k own ms I M).1 ≠ [] ↔ M.head? ≠ some 255 ∧
    (own ↔ Q.i ∈ inMask ms 16) ∧ Q.hd.kind = .batch ∧ cs.length = (U.par Q.hd).k + 9 ∧ Shape I ∧ (∀ t ∈ I, t ∈ Q.unused) ∧ Masks U Q.hd Q.i ms := by
  unfold Spec.begin
  split
  · next c => exact ⟨fun a => absurd rfl a, fun a => absurd a c⟩
  · next c =>
    refine ⟨fun _ => Classical.not_not.1 c, fun _ e => ?_⟩
    have := congrArg List.length (List.append_eq_nil_iff.1 e).2
    rw [xorB, List.length_zipWith, SB.take_length, Nat.min_self, plain, List.length_append, List.length_append, List.length_replicate,
      List.length_nil] at this
    omega
theorem masks_iff {U : Setup} {hd : E2E.Head} {i : Place} {req : Bytes} (lt : ∀ j ∈ (U.par hd).S, j.val < 128) (ln : 32 ≤ req.length) {f : Nat}
    (ef : (U.com hd.desc).T = 2 * f + 1) : let S := (U.par hd).S.map (·.val)
    let bit := fun y j => (req.getD (y + j / 8) 0).testBit (j % 8); let L := S.filter fun j => j = i.val ∨ bit 0 j
    Masks U hd i (req.take 32) ↔ (∀ j, j < 128 → bit 0 j ∨ bit 16 j → j ∈ S) ∧ 2 * f < L.length ∧ S.length + (U.com hd.desc).b ≤ 2 * L.length ∧
      (U.com hd.desc).t ≤ (L.filter (bit 16)).length := by
  intro S bit L
  have e : L = ((U.par hd).S.filter fun j => j = i ∨ j ∈ inMask (req.take 32) 0).map (·.val) := by
    rw [show L = _ from List.filter_map]
    exact congrArg _ (List.filter_congr fun j m => decide_eq_decide.2
      (or_congr Fin.ext_iff.symm ((mem_mask req (by decide) j).trans (and_iff_right (lt j m))).symm))
  have e' : (L.filter (bit 16)).length =
      (((U.par hd).S.filter fun j => j = i ∨ j ∈ inMask (req.take 32) 0).filter (· ∈ inMask (req.take 32) 16)).length := by
    rw [e, List.filter_map, List.length_map]
    exact congrArg _ (List.filter_congr fun j m => Bool.eq_iff_iff.2 (decide_eq_true_iff.trans
      ((mem_mask req (by decide) j).trans (and_iff_right (lt j (List.mem_filter.1 m).1)))).symm)
  have le := List.length_filter_le (bit 16) L
  have a := congrArg List.length e
  have sub : ∀ y, y ≤ 16 → (inMask (req.take 32) y ⊆ (U.par hd).S ↔ ∀ j, j < 128 → bit y j = true → j ∈ S) := fun y hy =>
    ⟨fun s j l t => List.mem_map.2 ⟨⟨j, by omega⟩, s ((mem_mask req hy _).2 ⟨l, t⟩), rfl⟩, fun s j m =>
      let ⟨l, t⟩ := (mem_mask req hy j).1 m; let ⟨_, u, v⟩ := List.mem_map.1 (s _ l t); Fin.ext v ▸ u⟩
  rw [List.length_map] at a
  unfold Masks Wide Cmt.need
  dsimp only
  rw [← a, ← e', sub 0 (by decide), sub 16 (by decide), ef, show S.length = _ from List.length_map _, List.length_take]
  exact ⟨fun ⟨_, p, q, r, t⟩ => ⟨fun j l z => z.elim (p j l) (q j l), by omega, by omega, t⟩,
    fun ⟨p, q, r, t⟩ => ⟨by omega, fun j l z => p j l (.inl z), fun j l z => p j l (.inr z), by omega, t⟩⟩
theorem head_at {W U o Q rid} {z : Store} (h : JPf.Up W U o Q rid z.1.toArray z.2.toArray) : z.1.getD 9080 0 = (U.com Q.hd.desc).t ∧
    (U.com Q.hd.desc).T = 2 * (z.1.getD 9081 0 - 192) + 1 ∧ z.1.getD 9083 0 = (U.com Q.hd.desc).b ∧ z.1.getD 9084 0 = Q.p.2.val := by
  have g := h.st.base.head
  have c : U.com Q.hd.desc = cmtOf (W (Fin.ofNat _ Q.p.1)) Q.p.1 := by rw [← h.st.base.adm.desc h.st.batch.1, h.st.base.adm.com]; rfl
  have l : (Moulin.head W (Fin.ofNat _ Q.p.1) ++ [Q.p.2.val]).length = 13 := by simp [Moulin.head]
  have r : ∀ n, z.1.getD n 0 = rd z.1.toArray n := fun n => by rw [← getD_toList]
  have f : rd z.1.toArray 9081 = 192 + (W (Fin.ofNat _ Q.p.1)).f := g.get (k := 9) (by omega)
  simp only [r, c, f, Nat.add_sub_cancel_left]
  exact ⟨g.get (k := 8) (by omega), rfl, g.get (k := 11) (by omega), g.get (k := 12) (by omega)⟩
theorem down_quiet {code room Rep} (hR : Refines code room Rep) (hL : Laid code Rep) {W h O o x} {s : Store} {req M : Bytes} (hO : Tied O o)
    (r : Rep W (setup W h) o x s) (n : ¬ Up s) (bi : IsBytes req) (bm : IsBytes M) {e : Entry} (he : e = .begin ∨ e = .assist) :
    let l := marks O (code e) [s.1, s.2, req, M, [], []]; ¬ wrong l ∧ heard l = [] := by
  have a := hR.call W h O o hO e (by rcases he with rfl | rfl <;> simp) req M s bi bm
  have k : ∀ l : Events, Ev.fault ∉ l → orderly l → replies l = [([], [])] → ¬ wrong l ∧ heard l = [] := fun l f d p =>
    ⟨fun c => c.elim (fun c => by rw [any_fault f] at c; cases c) (· d), by rw [heard, p]; rfl⟩
  cases x with
  | none => exact k _ (a.1 r).fault (a.1 r).order (a.1 r).reply
  | some Q =>
    have b := a.2 Q r
    have st : call o (setup W h) Q e req M = still Q := by
      by_cases h4 : s.1.head? = some 4
      · cases d : Q.dead
        · exact let ⟨_, _, _, l⟩ := hL.lay _ _ _ _ _ r h4 d; absurd ⟨h4, l.alive⟩ n
        · unfold call; exact if_pos d
      · exact hL.mute _ _ _ _ _ r h4 e (by rcases he with rfl | rfl <;> simp [online]) req M
    rw [st] at b
    exact k _ b.fault b.order b.reply
attribute [local irreducible] JCode.entry in
/-- **Ready stores take exactly the requests of good form, and other stores take none.** -/
theorem takes : Takes JCode.entry := by
  refine ⟨_, room_eq ▸ JPf.refines, fun W h O o x s req M mine hO r bi bm => ?_⟩
  by_cases up : Up s
  case neg =>
    have q := down_quiet JPf.refines laid hO r up bi bm (e := if mine then .begin else .assist) (by split <;> simp)
    exact ⟨q.1, fun z => absurd q.2 z, fun z => absurd z.1 up⟩
  obtain ⟨Q, rfl, d⟩ := laid.dead _ _ _ _ _ r up.1 up.2
  obtain ⟨rid, u⟩ := up_of r up.1 d
  obtain ⟨rid', cs, k, l⟩ := laid.lay _ _ _ _ _ r up.1 d
  obtain ⟨h1, h2, h3, h4⟩ := head_at u
  have ok := u.st.base.adm.ok
  obtain ⟨l1, l2, l3, l4, l5, l6, -, l8⟩ := l.up
  have ei : Q.p.2.val = Q.i.val := by rw [l8]; rfl
  simp only [l.pub.2.2.1, h1, h3, h4, ei, and_iff_right up]
  generalize he : (if mine = true then Entry.begin else .assist) = e
  have own : (e = .begin ∨ e = .assist) ∧ decide (e = .begin) = mine := by
    rw [← he]
    cases mine
    · exact ⟨.inr rfl, rfl⟩
    · exact ⟨.inl rfl, rfl⟩
  have ma : Q.i ∈ inMask (req.take 32) 16 ↔ Q.i.val ∈ asked req := by rw [mem_mask req (by decide), asked, List.mem_filter, List.mem_range]
  have a := (JPf.refines.call W h O o hO e (by rcases own.1 with rfl | rfl <;> simp) req M s bi bm).2 Q r
  have rp := a.reply
  rw [(online_call ok (by rcases own.1 with rfl | rfl <;> simp [online]) req M).1] at rp
  refine ⟨fun c => c.elim (fun c => by rw [any_fault a.fault] at c; cases c) (· a.order), ?_⟩
  have ce : call o (setup W h) Q e req M = if req.length % 2 = 0 ∧ M ≠ [] then
      begin o (setup W h) Q cs k (e = .begin) (req.take 32) (codesOf (req.drop 32)) M else still Q := by
    rcases own.1 with rfl | rfl <;> (unfold call; dsimp only; rw [if_neg (by rw [d]; nofun), l4, l2, l5])
  rw [heard, rp, ce]
  show outOf _ ≠ [] ↔ _
  split
  case isFalse c => exact ⟨fun z => absurd rfl z, fun z => absurd ⟨z.2.1, fun e => z.1 (by rw [e]; rfl)⟩ c⟩
  next c =>
  have hm : M.head? ≠ some 255 ↔ M.headD 255 ≠ 255 := by
    cases M with
    | nil => exact absurd rfl c.2
    | cons => simp
  rw [begin_out, hm, and_iff_right c.1, own.2, ma, and_iff_right l1, and_iff_right l3]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun sh =>
    and_congr (forall_congr' fun t => forall_congr' fun m => ?_) (masks_iff ok.S_old ?_ h2)
  · have lt : t < 1056 := by
      have p := sh.2.2.2.2.1
      unfold phNo at p
      have ne := List.ne_nil_of_mem m
      rw [← List.dropLast_concat_getLast ne] at m
      rcases List.mem_append.1 m with m | m
      · have := sh.2.2.2.2.2.1 t m; omega
      · rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne, Option.getD_some, ← List.mem_singleton.1 m] at p; omega
    rw [List.getD_eq_getElem?_getD, l.codes.1 t lt, Option.getD_some]
    split
    · next z => exact iff_of_true z rfl
    · next z => exact iff_of_false z (by split <;> nofun)
  · have := sh.2.1
    rw [codesOf, PB.Alg.tab_len, List.length_drop] at this
    omega
end Threshold.Moulin.Out
