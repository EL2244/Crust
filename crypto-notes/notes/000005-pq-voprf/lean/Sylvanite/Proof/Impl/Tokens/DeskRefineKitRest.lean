import Sylvanite.Proof.Impl.Tokens.DeskRefineBase
/-! Periods, and what the passing of time leaves of the relation. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

theorem Ctx.day (Z : Ctx S Λ) : 86400 ≤ Z.P := Z.sound.2.2.2.1

theorem era_le {P t t' : ℕ} (h : t ≤ t') : era P t ≤ era P t' := Nat.div_le_div_right (Nat.sub_le_sub_right h _)

/-- A refill that can still act is in the period in which it began. -/
theorem era_refill {P t u lead : ℕ} (p : 86400 ≤ P) (l : lead ≤ 3000) (a : u ≤ t + 300) (b : t ≤ u + 3600)
    (d : 3600 ≤ (u + lead) % P ∧ (u + lead) % P < P - 7200) : era P t = (u + lead) / P := by
  have := Nat.div_add_mod (u + lead) P
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [mul_comm]; omega
  · rw [mul_comm, Nat.mul_succ]; omega

theorem Busy'.era {e c lead u a h cl j z} (b : Busy' Z e c lead u a h cl j z) (l : lead ≤ 3000) (o : j.op = 1#u8) (v : Live e.t j) :
    era Z.P e.t = cl.began / Z.P := by
  have d := b.due o
  rw [b.began.1] at d ⊢
  exact era_refill Z.day l b.began.2 (by simpa [Live, life, o] using v) ⟨d.1, d.2.1⟩

theorem Records.later {e : Env} {t N c lead u a} (h : Records Z e N c lead u a) (le : e.t ≤ t) :
    Records Z { e with t } N c lead u a := by
  have m : era Z.P e.t ≤ era Z.P t := era_le le
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := h.count
  refine ⟨⟨h.dir.1, h.dir.2.1, h.dir.2.2.1, fun x y => (h.dir.2.2.2 x y).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ m))⟩,
    ⟨c₁, c₂, fun x y => (c₃ x y).trans m, c₄, ?_⟩, h.key, ⟨by have := h.lease.1; dsimp only; omega, fun x => (h.lease.2 x).trans le⟩, h.version,
    fun s x y => let ⟨p, q, n, a, b, d, r⟩ := h.tokens s x y; ⟨p, q, n, a, b, d.trans (Nat.succ_le_succ m), r⟩, h.few⟩
  rcases m.eq_or_lt with m | m
  · simpa only [marks, tick, ← m] using c₅
  · refine le_trans (le_of_eq (List.countP_eq_zero.2 fun x y => ?_)) (Nat.zero_le _)
    have := c₃ x y
    simp only [decide_eq_true_eq]; omega

theorem Records.mem_later {e : Env} {t N c} {lead : Fin 3001} {u a} (h : Records Z e N c lead u a) (le : e.t ≤ t) (nw) :
    (u.mem Z.P a nw e.t (c, lead)).later Z.P e.t t = u.mem Z.P a nw t (c, lead) := by
  have m : era Z.P e.t ≤ era Z.P t := era_le le
  have p := Z.day
  have ls : (Fin.ofNat 4202 ((Fin.ofNat 4202 (u.lease.2 + 1 - lead - max e.t 1)).val - (t - e.t))) =
      Fin.ofNat 4202 (u.lease.2 + 1 - lead - max t 1) := by
    have := h.lease
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    congr 1; omega
  unfold Mem.later
  dsimp only
  split
  · rename_i x; simp only [Shelf.mem, x, ls]
  rename_i x
  simp only [Shelf.mem, ls, Mem.mk.injEq, true_and, and_true]
  refine ⟨funext fun i => (decide_eq_false fun y => ?_).symm, funext fun b => funext fun i => ?_⟩
  · have := h.dir.2.2.2 _ (List.mem_of_getElem? y)
    have := Nat.mul_le_mul_right Z.P (show era Z.P e.t + 1 ≤ era Z.P t by omega)
    rw [Nat.succ_mul] at this; unfold tick at *; omega
  · split
    · rename_i y; simp only [y.1, y.2, Bool.toNat_true, Bool.toNat_false, add_zero]
    rename_i y
    rw [List.countP_eq_zero.2]; · rfl
    intro v hv
    obtain ⟨-, -, n, q, -, r, -⟩ := h.tokens _ v hv
    simp only [decide_eq_true_eq]
    intro z
    obtain ⟨_, -, z⟩ := Option.map_eq_some_iff.1 z.symm
    have := congrArg Prod.snd z
    simp only [pileOf, q] at this
    have := Nat.eq_of_mul_eq_mul_right (by omega) this
    cases b <;> simp at this y <;> omega

theorem Tab'.later {e : Env} {t c lead u a h cl j z} (x : Tab' Z e c lead u a h cl j z) (l : lead ≤ 3000) (le : e.t ≤ t) :
    Tab' Z { e with t } c lead u a h cl j z := by
  refine ⟨x.same, x.stage, x.shelf, x.holds, x.visit, x.once, fun y => ?_⟩
  have b := x.busy y
  have lv : Live t j → Live e.t j := fun v => le.trans v
  refine ⟨b.op, ⟨b.began.1, by have := b.began.2; dsimp only; omega⟩, b.shelf, b.last, b.cell, b.shown, b.due, b.key, b.mem, b.none,
    fun y => ?_, fun y v => b.lease y (lv v), fun y v => b.bar y (lv v), b.release, fun y => ?_⟩
  · have := b.hold y
    split at this <;> rename_i f
    · rw [if_pos f]; exact ⟨this.1, by have := this.2; dsimp only; omega⟩
    · rwa [if_neg f]
  obtain ⟨v, p, q, r, s, d⟩ := b.doing y
  refine ⟨v, p, q, r, s, ?_⟩
  have er (o : opOf j.phase = some 1#u8) (v : Live t j) : era Z.P t = era Z.P e.t := by
    have o : j.op = 1#u8 := Option.some.inj (b.op.symm.trans o)
    rw [b.era l o (lv v)]
    have d := b.due o
    rw [b.began.1] at d ⊢
    exact era_refill Z.day l (by have := b.began.2; omega) (by simpa [Live, life, o] using v) ⟨d.1, d.2.1⟩
  have mk (o : opOf j.phase = some 1#u8) {old} (x : Live e.t j → if j.fresh .marks then old = a.dir else marks Z e.t old < marks Z e.t a.dir) :
      Live t j → if j.fresh .marks then old = a.dir else marks Z t old < marks Z t a.dir := fun v => by
    simpa only [marks, tick, er o v] using x (lv v)
  have rm (o : opOf j.phase = some 1#u8) (x : Live e.t j → counted Z (era Z.P e.t) a.count < marks Z e.t a.dir) :
      Live t j → counted Z (era Z.P t) a.count < marks Z t a.dir := fun v => by
    simpa only [marks, tick, er o v] using x (lv v)
  unfold Doing at d ⊢
  generalize j.phase = p at d mk rm
  cases p <;> dsimp only at d ⊢
  case list | peek | hold | unbar | mark => obtain ⟨o, q, r₁, r₂, r₃, r⟩ := d; exact ⟨o, q, r₁, r₂, r₃, mk rfl r⟩
  case key | count => obtain ⟨k, p, q, r⟩ := d; exact ⟨k, p, q, rm rfl r⟩
  case fetch => obtain ⟨k, p, o, q, r, t, v⟩ := d; exact ⟨k, p, o, q, rm rfl r, t, fun y => v (lv y)⟩
  case keep => obtain ⟨k, p, o, y, q, r, t, v, x⟩ := d; exact ⟨k, p, o, y, q, rm rfl r, t, fun y => v (lv y), x⟩
  case raise => obtain ⟨k, p, o, q, r, t, v, x, y⟩ := d; exact ⟨k, p, o, q, rm rfl r, t, v, x, fun w => y (lv w)⟩
  case refund => obtain ⟨y, o, p, q, r, t, v, x⟩ := d; exact ⟨y, o, p, q, r, t, v, fun w => x (lv w)⟩
  all_goals exact d

end Sylvanite.Tok.Desk
