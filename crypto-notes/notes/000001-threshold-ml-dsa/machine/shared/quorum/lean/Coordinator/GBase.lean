import Coordinator.GDef
import Coordinator.LFormC
import Honest.SRunA
import Honest.BOut
/-! Places, and the steps of the run. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}

theorem Ctx.par (g : Ctx o x) : x.c.U.par x.c.hd = x.c.R ∧ x.c.R.kind = .batch ∧ x.c.R.pk ∧ x.c.R.k = 10 ∧ x.c.R.K = 32 ∧ inner x.c.R = 17 ∧
    grp x.c.R = x.c.R.S ∧ dg x.c.R = x.c.R.f ∧ x.c.R.places.Nodup ∧ x.c.R.task.Ka = 8 ∧ nPairs x.c.R = 40 ∧ x.c.R.S ⊆ x.c.R.places := by
  have kb : x.c.R.kind = .batch := g.kind
  obtain ⟨p, k, n⟩ := Hon.kind_bt g.ok kb
  have nr : ¬ x.c.R.kind = .reshare := by rw [kb]; decide
  have t := JPf.Pk.task_eq p g.ok
  have a : x.c.R.task.Ka = 8 := by rw [MM.Index.Task.Ka, t.2.2.2.1, n]; rfl
  exact ⟨rfl, kb, p, k, n, by unfold inner; rw [if_neg nr, k], if_neg nr, if_neg nr, JPf.places_nodup (g.ok.P_ok p).2.2.1, a,
    by rw [nPairs, if_pos p, MM.Index.Task.Kc, a, t.2.2.2.1, n], fun _ h => List.mem_append_left _ h⟩
theorem Ctx.speaks (g : Ctx o x) (n : Nat) (i : Place) : Speaks x.c.R n i ↔ i ∈ if 18 < n then x.c.R.S else x.c.R.places := by
  obtain ⟨-, -, -, -, -, e, s, -⟩ := g.par
  unfold Speaks
  by_cases h : 18 < n
  · rw [if_neg (by omega), if_pos h, s]
  · rw [if_pos (by omega), if_neg h]; exact sends_iff g.ok (by omega) i
theorem Ctx.goes (g : Ctx o x) (n : Nat) (i : Place) : Hon.Goes x.c.R n i ↔ n = 18 ∧ i ∉ x.c.R.S := by
  have kb := g.par.2.1
  exact ⟨fun h => h.elim (fun z => by rw [kb] at z; cases z.1) (·.2), fun h => .inr ⟨kb, h⟩⟩
theorem Ctx.hears (g : Ctx o x) (n : Nat) (i : Place) : Hears x.c.R n i ↔ Speaks x.c.R (n + 1) i := by
  have sub := g.par.2.2.2.2.2.2.2.2.2.2.2
  unfold Hears
  rw [g.speaks, g.speaks, g.goes]
  by_cases a : n = 18
  · subst a
    exact ⟨fun h => Classical.byContradiction fun z => h.2 ⟨rfl, z⟩, fun h => ⟨sub h, fun z => z.2 h⟩⟩
  · simp only [show 18 < n + 1 ↔ 18 < n by omega]
    exact ⟨(·.1), fun h => ⟨h, fun z => a z.1⟩⟩
theorem Ctx.listed (g : Ctx o x) (n : Nat) : listed x.c.U x.c.hd n = if 18 < n then x.c.R.S else x.c.R.places := by
  have k : (x.c.U.par x.c.hd).k = 10 := g.par.2.2.2.1
  unfold RO.listed
  rw [k]
  simp only [g.kind, true_and]
  rfl
theorem Ctx.mates (g : Ctx o x) (n : Nat) (i : Place) : x.mates n i = (if 18 < n then x.c.R.S else x.c.R.places).filter (· ≠ i) := by
  unfold Mixed.mates RO.peers
  rw [if_neg (fun z => by rw [g.kind] at z; cases z.1), g.listed]
theorem Ctx.mem (g : Ctx o x) : j ∈ x.mates n i ↔ Speaks x.c.R n j ∧ j ≠ i := by
  rw [g.mates, g.speaks, List.mem_filter, decide_eq_true_iff]
theorem Ctx.len (g : Ctx o x) (h : Speaks x.c.R n i) : (x.mates n i).length = (if 18 < n then x.c.R.S else x.c.R.places).length - 1 ∧
    2 ≤ (x.mates n i).length ∧ (x.mates n i).Nodup := by
  have nd : (if 18 < n then x.c.R.S else x.c.R.places).Nodup ∧ 3 ≤ (if 18 < n then x.c.R.S else x.c.R.places).length := by
    have := g.ok.S_len; have := g.ok.f_pos
    split
    · exact ⟨g.ok.S_sorted.imp fun h => Fin.ne_of_lt h, by omega⟩
    · exact ⟨g.par.2.2.2.2.2.2.2.2.1, by rw [Par.places, List.length_append]; omega⟩
  have e := fa_ne nd.1 ((g.speaks n i).1 h)
  rw [g.mates]
  exact ⟨e, by omega, nd.1.filter _⟩
theorem Ctx.form (g : Ctx o x) (h : 2 ≤ n) (i : Place) : formAt x.c.R n i = x.c.form n i := by
  obtain ⟨-, -, -, -, -, e, s, -⟩ := g.par
  unfold formAt Lot.form
  rw [e, s]
  by_cases a : n ≤ 18
  · rw [if_pos a, if_pos (by omega)]
  · rw [if_neg a, if_neg (by omega), show n - 2 - 17 = n - 19 by omega]
theorem Ctx.to (g : Ctx o x) (h : 2 ≤ n ∧ n ≤ 20) (s : Speaks x.c.R n j) : i ∈ (formAt x.c.R n j).to ↔ x.c.Tags n j i := by
  obtain ⟨-, kb, p, -⟩ := g.par
  have m := (g.speaks n j).1 s
  rw [g.form h.1]
  unfold Lot.form Lot.Tags
  by_cases a : n ≤ 18
  · rw [if_neg (by omega)] at m
    rw [if_pos a, fc_to p m, show n - 2 + 2 = n by omega]
    split
    · next b => rw [List.mem_filter, decide_eq_true_iff]; exact ⟨fun z => ⟨z.1, z.2.symm, .inl ⟨b, m⟩⟩, fun z => ⟨z.1, z.2.1.symm⟩⟩
    · next b => exact ⟨nofun, fun z => z.2.2.elim (fun u => absurd u.1 b) fun u => by have := u.1; simp at this; omega⟩
  · rw [if_pos (by omega)] at m
    have e : (postForm x.c.R.S (post x.c.R (n - 19)) j).to = x.c.R.S.filter (· ≠ j) := by
      unfold post; rw [kb]
      rcases (by omega : n = 19 ∨ n = 20) with rfl | rfl <;> rfl
    rw [if_neg a, e, List.mem_filter, decide_eq_true_iff]
    exact ⟨fun z => ⟨z.1, z.2.symm, .inr ⟨by simp; omega, m⟩⟩, fun z => ⟨z.1, z.2.1.symm⟩⟩
theorem Ctx.start (g : Ctx o x) (h : i ∈ x.c.R.places) : (x.C.start o x.c.U i).2.i = i := by
  have l : i.val < 128 := (List.mem_append.1 h).elim (g.ok.S_old i) ((g.ok.P_ok g.par.2.2.1).2.2.2 i)
  show (if decide (x.C.hd.kind = .reshare ∧ (partyAt x.C.hd i).1 = x.C.hd.newDesc) then newId (partyAt x.C.hd i).2 else oldId (partyAt x.C.hd i).2) = i
  unfold partyAt
  rw [dif_pos l, if_neg (by simp [g.hd, g.kind])]; rfl
theorem gb_run (h : 2 ≤ n) : (x.run o n).2.2 = coordinatorLater o x.c.U x.c.hd x.C.salt n (x.rs o n) (x.msg o n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact if_neg (by omega)
theorem gb_own (m : i ∈ RO.listed x.c.U x.c.hd n) : let y := x.got o n i; y.2.2[(RO.listed x.c.U x.c.hd n).idxOf i]? =
    some (o.ro (.key [] (.rcpt (.later { y.1.x.prv with ok := fun _ => false } y.1.tags) y.2.1))).y := by
  have e : ∀ v, v = prvOf o x.c.U x.c.hd x.C.salt n (x.rs o n) (x.text o n) i → { v with ok := fun _ => false } = v := by
    intro v e; subst e
    unfold prvOf
    simp only []
    split
    · rfl
    · split <;> rfl
  intro y
  rw [e y.1.x.prv rfl]
  exact map_idxOf _ m
/-- A step of the coordinator and of a place. -/
theorem rs_succ (h : 2 ≤ n) : x.rs o (n + 1) = nextRS o x.c.U x.c.hd x.C.salt n (x.rs o n) (x.text o n) (sums o x n) := congrArg (·.1) (gb_run h)
theorem Ctx.reply (g : Ctx o x) (h : 2 ≤ n) {pl : Plan} (e : pl.roots = false) (j : Place) : (x.run o n).2.2.2 j = pl.wire (x.got o n j) := by
  refine (congrFun (congrArg (·.2) (gb_run h)) j).trans (wire_roots ?_ _)
  rw [e]; exact decide_eq_false fun z => by have := z.2; rw [show (x.c.U.par x.c.hd).kind = _ from g.kind] at this; cases this
theorem took (h : 1 ≤ n) (a : Hears x.c.R n i) (b : x.hon i) : let r := call o x.c.U (proc o x n i) (entryAt (n - 1)) ((x.run o n).2.2.2 i) []
    proc o x (n + 1) i = r.2.1 ∧ x.msg o (n + 1) i = outOf r.1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro r
  have e : (if Hears x.c.R (m + 1) i then r else still ((x.run o m).1 i)) = r := if_pos a
  exact ⟨congrArg (·.2.1) e, (if_pos b).trans (congrArg (outOf ·.1) e)⟩
theorem msg_bad (h : 1 ≤ n) (b : ¬ x.hon i) : x.msg o n i = x.bad n i := by
  match n, h with
  | 1, _ => exact if_neg b
  | m + 2, _ => exact if_neg b
theorem Ctx.keeps (g : Ctx o x) (h : 2 ≤ n) : (x.rs o n).rid = (x.rs o 2).rid ∧ (x.rs o n).rc = (x.rs o 2).rc ∧
    (x.rs o n).cs = tab (min (n - 2) 17) (fun r => kept o x (r + 2)) ∧ (x.rs o n).h = tab (min (n - 2) 17) fun r i => (x.text o (r + 2) i).m := by
  have e : inner (x.c.U.par x.c.hd) = 17 := g.par.2.2.2.2.2.1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear h
  induction m with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨a, b, c, d⟩ := ih
    have s := rs_succ (o := o) (x := x) (n := m + 2) (by omega)
    have k : kept o x (m + 2) = (x.rs o (m + 2 + 1)).cs.getD m .nil := rfl
    rw [show m + 1 + 2 = m + 2 + 1 from rfl]
    rw [s] at k ⊢
    refine ⟨a, b, ?_⟩
    simp only [nextRS, histOf, e, Nat.add_sub_cancel] at c d k ⊢
    by_cases l : m < 17
    · rw [Nat.min_eq_left (by omega)] at c d
      rw [if_pos l, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [c, SF.ltab]), c, SF.ltab, Nat.sub_self] at k
      rw [if_pos l, if_pos l, show min (m + 2 + 1 - 2) 17 = m + 1 by omega, E2E.Hon.tab_succ, E2E.Hon.tab_succ, ← c, ← d, k]
      exact ⟨rfl, rfl⟩
    · rw [if_neg l, if_neg l, show min (m + 2 + 1 - 2) 17 = min m 17 by omega]
      exact ⟨c, d⟩
theorem Ctx.kept (g : Ctx o x) (h : 2 ≤ n ∧ n ≤ 18) (j : Place) : kept o x n = { comIn o x.c.U x.c.hd x.C.salt n (x.rs o n) (x.text o n) with
    aux := if n = 2 then [(x.rs o 2).rc, (x.got o n j).2.2] else [(x.got o n j).2.2] } := by
  obtain ⟨-, b, c, -⟩ := g.keeps h.1
  have e : inner (x.c.U.par x.c.hd) = 17 := g.par.2.2.2.2.2.1
  have l : (x.rs o n).cs.length = n - 2 := by rw [c, SF.ltab]; omega
  unfold G.kept
  rw [rs_succ h.1]
  simp only [nextRS, e]
  rw [if_pos (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq l), l, Nat.sub_self, b,
    if_neg (show ¬ ((x.c.U.par x.c.hd).kind = .reshare ∧ _) from fun z => by have := z.1; rw [show (x.c.U.par x.c.hd).kind = _ from g.kind] at this; cases this)]
  simp only [show n - 2 = 0 ↔ n = 2 by omega]
  rfl
theorem Ctx.bound (g : Ctx o x) (h : 2 ≤ n) (s : Speaks x.c.R n i) (m : Nat) : Bound o x.c (x.ledger o m) i n (x.got o n i) := by
  refine ⟨(congrArg RS.th (rs_succ h)).symm, ?_⟩
  have m := (g.speaks n i).1 s
  rw [← g.listed] at m
  have e : x.c.R.places.idxOf i = (RO.listed x.c.U x.c.hd n).idxOf i := by
    rw [g.listed] at m ⊢
    split
    · next a => rw [if_pos a] at m; rw [Par.places, List.idxOf_append, if_pos m]
    · rfl
  rw [e]; exact gb_own m
/-- List and sum pass. -/
theorem Heard.receive (g : Ctx o x) (h : 2 ≤ n) (s : Speaks x.c.R n i) (a : Heard o x n i) (k : Common → Y → Spec.Res) : let y := x.got o n i
    receive o x.c.U (proc o x n i) y.1 y.2.1 y.2.2 k = k { y.1.x.com with aux := [y.2.2] } (x.rs o (n + 1)).th := by
  intro y
  have m := (g.speaks n i).1 s
  rw [← g.listed] at m
  unfold Spec.receive
  simp only [a.1.hd, a.1.round, a.1.me, a.1.th]
  rw [if_neg fun z => z ⟨List.length_map _, gb_own m, a.2⟩, rs_succ h]
  rfl
end Threshold.Moulin.Out.G
