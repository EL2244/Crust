import SigningProofs.SlotAuthority
import SigningProofs.HonestCompleteness
/-! Honest slots and requests pass, with a free link. -/
set_option linter.unusedSectionVars false
namespace EitherOrderSigning.FreeLink
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List
section
variable {W : Type} [DecidableEq W] {E : Env W} {G : Cls W} {D : List (Call W)} {K : List (KC E)} {x : RunEither E}
variable (E G) in
/-- the honest slot of cell j: the base witness; its leaf reads no m -/
def slotFree (J : Job E) (j : Nat) (ky : Nat → E.I) (xs : Nat → E.X) (vk : Nat → E.VK) (r : Nat → E.Wc × E.X) : Slot1 E :=
  let w := J.wit E G j ky xs; let f := J.b.f E G j
  let i := hs E (dlC E [] w.A (z E) j w.Ap)
  ⟨i, f, f, i, ⟨w.Ap, w.A, z E, j, w.lo, w.hi, w.th, 0, w.cur, w.prev, w.pr, w.xw, w.bl, w.au, false, w.row, vk⟩, vk,
    fun n => E.kd G.pid n (vk n), r⟩
theorem fullEither (on : G.off = none') (fm : G.M = false) {J : Job E} (h : J.Ok E G) {ch C j ky xs vk r} (a : J.lo ≤ j) (b : j < J.hi E)
    (real : j = J.lo → ∀ n < J.a.th, ky n = J.key n)
    (rows : ∀ n < G.T, RowOk E.toLin (ch (muOf E G G.pid n (vk n) (J.b.g E G j))) (E.t (ky n)) (vk n) (xs n) (r n)) :
    let s := slotFree E G J j ky xs vk r; s.ok E G [] ch C (C (s.f0, J.b.f E G j)) = true := by
  obtain ⟨_, L, _, R⟩ := (S_iff on).1 (full_S on h a b real rows)
  simp only [RW_R on, Head.g, gOf, fm, Bool.false_eq_true, ite_false] at L R
  have th := h.th
  have k : (J.wit E G j ky xs).k = j ∧ (J.wit E G j ky xs).lo = J.lo ∧ (J.wit E G j ky xs).th = J.a.th := ⟨rfl, rfl, rfl⟩
  intro s
  have au : s.l.au E G [] = (J.wit E G j ky xs).au := by rw [L.au, auC, u_on on]; rfl
  have tw : s.l.tw E = J.a.th := Nat.max_eq_right th.1
  have re : s.l.real E G [] = (J.wit E G j ky xs).real E G := by
    refine Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ p q => (Nat.lt_asymm p q).elim) (pairwise_lt_range.filter _) (by
      unfold LWit.real; split; exact pairwise_lt_range; exact .nil) ((perm_ext_iff_of_nodup (nodup_range.filter _) (by
      unfold LWit.real; split; exact nodup_range; exact .nil)).2 fun n => Lw.mem_real.trans ?_)
    rw [tw, LWit.real, u_on on, k.1, k.2.1, k.2.2, show s.l.k - s.l.lo = j - J.lo from rfl]; split
    · next e => simp [e]; omega
    · have := Nat.le_mul_of_pos_right G.T (show 0 < j - J.lo by omega); simp; omega
  have := Nat.le_mul_of_pos_right G.T (Nat.succ_pos (j - J.lo))
  simp only [Slot1.ok, Slot1.cin, okEither, LFree, au, tw, re, side, not_mem_nil, decide_false, Bool.false_or, all_cons, all_nil, Bool.and_eq_true, all_eq_true,
    mem_range, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, and_true, ite_false, Bool.false_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨L.num.1, L.num.2.1⟩, L.num.2.2⟩, L.th.1⟩, Nat.two_pow_pos _⟩, L.len.1⟩, rfl, L.cell, L.h,
    (decide_eq_false (Nat.not_lt.2 (th.2.1.trans this))).symm, L.al, L.rng, fun n l => ⟨⟨L.dep n l, (L.ring n l).1⟩, (L.ring n l).2⟩, L.root, .inr L.rise,
    .inl th.2.1, (em _).imp_right fun n => ⟨⟨(L.prev n).1, (L.prev n).2.1⟩, (L.prev n).2.2⟩, .inl rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    fun n l => ⟨⟨rfl, rfl⟩, (R n l).2⟩⟩
/-- the honest request for row n of cell lo is answered -/
theorem fullEither_D {J : Job E} (h : J.Ok E G) (ne : J.cs ≠ []) (n bd th a) : let p : RowPress E := ⟨J.req E G n bd th a, J.lo, false, (J.a.auC E G).2⟩
    RowPress.called E G [] { p with y := { p.y with kd := E.kd G.pid n (p.vk E) } } = true := by
  have e := getElem?_eq_getElem (length_pos_iff.2 ne); have := h.hi.1
  simp only [RowPress.called, RowPress.logged, okEither, Job.req, Job.hi, not_mem_nil, decide_false, Bool.false_or, all_cons, all_nil, Bool.and_eq_true, all_eq_true,
    decide_eq_true_eq, beq_iff_eq, and_true, Nat.sub_self, e, Option.any_some, le_refl, true_and] at this ⊢
  exact ⟨⟨⟨decide_eq_true this, by omega⟩, fun c m => let r := h.cell _ _ (mem_zipIdx_iff_getElem?.1 m); ⟨r.1, r.2.1⟩, rfl, (h.cell 0 _ e).2.2.1⟩, rfl⟩
end
end EitherOrderSigning.FreeLink
#print axioms EitherOrderSigning.FreeLink.fullEither
#print axioms EitherOrderSigning.FreeLink.fullEither_D
