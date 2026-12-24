import PaymentPages.PageGround
/-! What OnceLinks.read takes as a payment passes the device's user test, for means read off the pages. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.SingleDevice LedgerRules.ChainCircuits.DevicePress
variable {S : Setup}
def owns' : Pg W4 → Bool | .pg (.own ..) => true | _ => false
def toOf (y : W4 × U × List W4) : To W4 := (y.1, y.2.1.toNat, y.2.2)
def lmOf (y : TransparentLane.Scr × Bytes) : LMeans := ⟨y.1.vin, y.1.exp, y.1.named, y.1.rest, y.2, y.1.leaf⟩
theorem lm_ok (y) : (lmOf y).ok y = true := by simp [lmOf, LMeans.ok, isPerm_iff]
theorem mem_page {ps u w l} (h : Pg.inf u w l ∈ ps) : (w, l) ∈ page ps u := mem_filterMap.2 ⟨_, h, by simp⟩
theorem trips_sub : ∀ ps : List (Pg W4), (trips ps).map (fun y => (y.1, y.2.1)) <+ tos ps := fun ps => by
  fun_induction trips ps
  · next i => exact i.cons_cons _
  · next p r _ i => exact i.trans (show tos r <+ tos ([p] ++ r) by rw [tos_app]; exact sublist_append_right ..)
  · exact .slnil
theorem count_to : ∀ ps : List (Pg W4), ps.countP (fun | .pg (.to ..) | .pg (.acct ..) => true | _ => false) = (tos ps).length + ps.countP fun | .pg (.acct ..) => true | _ => false
  | [] => rfl
  | p :: r => by
    have := count_to r; rw [show tos (p :: r) = _ from tos_app [p] r]
    rcases p with (_ | _ | _ | _) | _ <;> simp only [countP_cons, this, length_append, tos, Pg.base, filterMap_cons, filterMap_nil, length_cons, length_nil, ite_true, Bool.false_eq_true, ite_false] <;> omega
def LnOk (y : TransparentLane.Scr × Bytes) : Prop := 1 ≤ y.1.exp ∧ 0 ≤ y.1.rest
/-- a press; the life is a choice: the expiry e, or the last index x1 -/
theorem read0 {s : Screen} {str z} (k : s.kind = 0) (h : read S (s, str) = some (.pay z 0)) : ∃ (M : Means W4) (e x1 : Int), M.src = z.src ∧ M.out = z.out ∧
    z.to = M.pay.map toOf ++ s.lane.toList.flatMap (laneTo S) ∧ (z.cap : Int) = M.cap + (s.lane.map (·.1.rest)).getD 0 ∧ (∀ y ∈ s.lane, LnOk y) ∧ (∀ y ∈ M.pay, y.2.2 ≠ []) ∧
    s.pages.countP owns' ≤ 2 ∧ (M.pay = trips s.pages ∧ (∀ g l, .inf .life g l ∈ s.pages → l = [e, x1]) ∧ ∀ g u l, .inf .range g (u :: l) ∈ s.pages → z.total = some (u.toNat + (s.lane.map (·.1.vin)).getD 0)) ∧
    z.till = ((if e = 0 then [] else [e.toNat]) ++ s.lane.toList.map fun y : TransparentLane.Scr × Bytes => y.1.exp - 1).foldl min (S.Hs.exp x1.toNat) ∧
    ∀ till last, e ≠ 0 ∧ e ≤ till ∨ x1 ≤ last → consents { M with till, last } s.pages = true := by
  obtain ⟨kd, hd, ps, ln, tl, dg⟩ := s; cases k
  simp only [read] at h
  split at h <;> rename_i q1 <;> try (first | cases h | omega | (rename_i q2; omega) | (rename_i q2 _; omega) | (rename_i q2 _ _; omega))
  rename_i ln _ _ _ a lb tt n ps
  split at h; swap; cases h
  rename_i w0 w cap t g v y u w1 e x1 w2 r0 r1 lo hi kk r w3 ks p1 p2 p3 p4 p5
  obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h
  simp only [Option.some.injEq, Scr.pay.injEq, Nat.add_eq_zero_iff, length_eq_zero_iff, flatMap_cons, flatMap_nil, append_eq_nil_iff, Int.natAbs_eq_zero] at h
  obtain ⟨rfl, ⟨⟨⟨⟨o2, rfl⟩, rfl⟩, -⟩, n1, n2, n3, -⟩, -⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, all_eq_true, Option.all_eq_true, decide_eq_true_eq, bne_iff_ne] at c
  obtain ⟨⟨⟨⟨⟨⟨-, rfl⟩, c2⟩, c3⟩, -⟩, c5⟩, c6⟩ := c
  have sb := trips_sub ps; have := sb.length_le; rw [length_map] at this; replace c6 := (count_to ps).symm.trans c6; clear h
  have et := sb.eq_of_length (by rw [length_map]; omega)
  have na : ∀ a b c d, Pg.pg (.acct a b c d) ∉ ps := fun _ _ _ _ m => by
    have := countP_pos_iff (p := fun | Pg.pg (.acct ..) => true | _ => false).2 ⟨_, m, rfl⟩; omega
  have tr : trips (.pg (.acct a lb tt n) :: ps) = trips ps := by rw [trips]; nofun
  refine ⟨⟨a, 0, 0, kk, trips ps, ks, some a, [], (t - (w - cap)).toNat, v, (ln.map (·.1.rest)).getD 0, 0, 0, g, none⟩, e, x1, rfl, rfl, rfl, ?_, fun y m => (c2 y m).1, c5, ?_, ⟨tr.symm, fun g' l m => ?_, fun _ _ _ m => by have := mem_page ((mem_cons.1 m).resolve_left nofun); rw [p4] at this; cases mem_singleton.1 this; rfl⟩, rfl, fun till last li => ?_⟩
  · cases ln with | none => simp | some y => have := (c2 y rfl).1.2; simp; omega
  · rw [countP_cons]; exact (show ps.countP owns' ≤ 2 from Nat.le_of_sub_eq_zero o2)
  · have := mem_page ((mem_cons.1 m).resolve_left nofun); rw [p3] at this; exact (Prod.mk.inj (mem_singleton.1 this)).2
  · simp only [consents, approvesK, DefaultFormat.approves, Bool.and_eq_true, isPerm_iff, tr, perm_nil, filter_eq_nil_iff, all_eq_true]
    refine ⟨⟨⟨⟨et ▸ .refl _, by simp [Pg.base]⟩, fun p m => ?_⟩, .refl _⟩, fun p m => ?_⟩
    · rcases mem_cons.1 m with rfl | m; nofun
      rcases p with _ | ⟨ti, _, _⟩; nofun
      have := mem_page m; cases ti <;> simp_all
    · rcases mem_cons.1 m with rfl | m; simp
      rcases p with (_ | _ | _ | _) | ⟨ti, _, _⟩ <;> try rfl
      · exact (na _ _ _ _ m).elim
      have := mem_page m
      cases ti <;> (try simp only [p1, p2, p3, p4, p5, n1, n2, n3, mem_singleton, Prod.mk.injEq, not_mem_nil] at this) <;> (try obtain ⟨rfl, rfl⟩ := this) <;> try rfl
      · simp; omega
      · simpa using fun x m => Int.le_of_eq (c3 x m)
      · simpa using li
      · simp
      · simp
theorem read1 {s : Screen} {str z r} (k : s.kind ≠ 0) (h : read S (s, str) = some (.pay z r)) : s.kind = 1 ∧ ∃ y ∈ s.lane, ∃ l t n, s.pages = [.pg (.acct z.src l t n)] ∧ LnOk y ∧
    z.to = laneTo S y ∧ z.out = 0 ∧ z.cap = y.1.rest ∧ z.till = y.1.exp - 1 ∧ z.total = some y.1.vin := by
  obtain ⟨kd, hd, ps, ln, tl, dg⟩ := s
  simp only [read] at h
  split at h <;> try (first | exact (k rfl).elim | cases h | (split at h <;> cases h; done) | (simp at h; done))
  obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.1 h; cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c; replace c := c.2
  exact ⟨rfl, _, rfl, _, _, _, rfl, c.1, rfl, rfl, by have := c.1.2; simp; omega, rfl, rfl⟩
end LedgerRules.HushGames.OnceLinks
#print axioms LedgerRules.HushGames.OnceLinks.read0
#print axioms LedgerRules.HushGames.OnceLinks.read1
