import Lang.CSoundC
/-! The printed expressions have the values of the semantics, without undefined behaviour. -/
namespace MlDsa.Lang.C
variable {s t : St} {h : Head} {sc : List Nat} {x y v : Nat} {w : W} {e : Expr}

theorem isBool_le : ∀ {e : Expr} {v : Nat}, isBool e = true → e.eval s = some v → v ≤ 1 := by
  intro e
  induction e with
  | bin o w a b iha ihb =>
    intro v he hv
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, y, hy, hv⟩ := hv
    cases o <;> simp only [isBool, Op.isCmp, Bool.and_eq_true, Bool.false_or, Bool.true_or, reduceCtorEq, beq_iff_eq, Bool.or_eq_true, or_self,
      false_and] at he <;> cases hv
    case and.refl => exact Nat.le_trans Nat.and_le_left (iha he.1.2 hx)
    case or.refl => exact Nat.lt_succ_iff.1 (Nat.or_lt_two_pow (n := 1) (Nat.lt_succ_of_le (iha he.1.2 hx)) (Nat.lt_succ_of_le (ihb he.2 hy)))
    all_goals exact bit_le
  | _ => exact fun he => nomatch he
theorem isLit_eq {n : Nat} (he : isLit n e = true) : e = .lit n := by cases e <;> simp_all [isLit]
theorem bits_max (a b : W) : a.bits ≤ (a.max b).bits ∧ b.bits ≤ (a.max b).bits := by cases a <;> cases b <;> decide
theorem Rep.lit {n : Nat} (hn : n < 2 ^ 64) : Rep s (.lit n) n (.least n) := by
  refine (U.lit hn).rep (lt_least hn) ?_
  simp only [E.ty, W.least, Plain]; (repeat' split) <;> simp <;> omega

/-- When t agrees with s on the variables in scope, the printed expression has in t the value of e in s. -/
theorem toC_at (ht : Typed h s) (hs : InScope sc t s) : ∀ {e : Expr} {pub : Bool} {v : Nat}, e.wf h sc = .ok () → e.eval s = some v →
    Rep t (toC h pub e) v (e.width h) := by
  intro e
  induction e with
  | lit n => intro _ _ he hv; cases hv; exact .lit (of_decide_eq_true (need_ok.1 he))
  | var x =>
    intro _ _ he hv; cases hv
    exact (U.var (of_ne _) (hs.var x (by simpa using need_ok.1 he)) (of_lim _ ▸ ht.var x)).rep (ht.var x) (bin_of _)
  | len a =>
    intro _ _ _ hv; cases hv
    unfold toC lenOf; split
    · rename_i n hn; rw [ht.size a n hn]; exact (Rep.lit (ht.size a n hn ▸ ht.len a)).mono (w' := .u64) (by cases W.least n <;> decide)
    · exact (⟨by rw [E.eval, hs.arr]; exact load_ok (t := .u64) (by decide) (ht.len a), rfl, ht.len a⟩ : U t (.len _ a) .u64 _).rep (ht.len a) (bin_of .u64)
  | get a i ih =>
    intro _ v he hv
    have lt := Expr.eval_lt ht he hv
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨j, hj, hv⟩ := hv
    have := given_eq hv
    refine (⟨?_, rfl, up_fit (of_ne _) (of_lim _ ▸ lt)⟩ : U t _ (Ty.of (h.arr a).w).up v).rep lt (bin_of _)
    simp only [toC, E.eval, (ih he.2 hj).u.ev, Option.bind_eq_bind, Option.bind_some, Int.toNat_natCast, hs.arr, ← this.2]
    rw [if_pos (by omega), load_ok (of_ne _) (of_lim _ ▸ lt)]
  | tab T i ih =>
    intro _ v he hv
    have lt := Expr.eval_lt ht he hv
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨j, hj, hv⟩ := hv
    have := given_eq hv
    refine (⟨?_, rfl, up_fit (of_ne _) (of_lim _ ▸ lt)⟩ : U t _ (Ty.of T.w).up v).rep lt (bin_of _)
    simp only [toC, E.eval, (ih he.2 hj).u.ev, Option.bind_eq_bind, Option.bind_some, Int.toNat_natCast, ← this.2]
    rw [if_pos (by omega), load_ok (of_ne _) (of_lim _ ▸ lt)]
  | bin o w a b iha ihb =>
    intro pub v he hv
    have lt := Expr.eval_lt ht he hv
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, y, hy, hv⟩ := hv
    have ha := (iha (pub := pub) he.1 hx).mono (of_decide_eq_true (need_ok.1 he.2.2.1))
    have hb := (ihb (pub := pub || o.isShift) he.2.1 hy).mono (of_decide_eq_true (need_ok.1 he.2.2.2))
    simp only [toC]
    split
    · rename_i k
      simp only [Bool.and_eq_true, beq_iff_eq] at k
      obtain ⟨rfl, k⟩ := k
      obtain rfl := isLit_eq k
      cases hy; cases hv; exact ha.not
    split
    · rename_i k
      simp only [Bool.and_eq_true, beq_iff_eq] at k
      obtain ⟨⟨_, k⟩, rfl⟩ := k
      simp only [isBool, Op.isCmp, Bool.false_or, Bool.and_eq_true] at k
      cases hv; exact (ha.u.land hb.u (isBool_le k.1.2 hx) (isBool_le k.2 hy)).rep lt (.inl rfl)
    split
    · rename_i k
      simp only [Bool.and_eq_true, beq_iff_eq] at k
      obtain ⟨⟨_, k⟩, rfl⟩ := k
      simp only [isBool, Op.isCmp, Bool.false_or, Bool.and_eq_true] at k
      cases hv; exact (ha.u.lor hb.u (isBool_le k.1.2 hx) (isBool_le k.2 hy)).rep lt (.inl rfl)
    exact ha.op hb hv
  | sel c a b ihc iha ihb =>
    intro pub v he hv
    have lt := Expr.eval_lt ht he hv
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨z, hz, x, hx, y, hy, hv⟩ := hv
    obtain ⟨h1, rfl⟩ := given_eq hv
    have hc := ihc (pub := pub) he.1 hz
    have ha := (iha (pub := pub) he.2.1 hx).mono (bits_max _ (b.width h)).1
    have hb := (ihb (pub := pub) he.2.2 hy).mono (bits_max (a.width h) _).2
    simp only [toC]
    split
    · exact (hc.u.cond ha.u hb.u h1).rep lt (.join ha.ty hb.ty)
    split
    · rename_i k
      exact (hc.u.sel64 ha.u hb.u h1 (Nat.lt_of_lt_of_le ha.lt (lim_le_64 _)) (Nat.lt_of_lt_of_le hb.lt (lim_le_64 _))).rep lt
        (.inr (.inr ⟨rfl, beq_iff_eq.1 k⟩))
    · rename_i k
      exact (hc.u.sel32 ha.u hb.u h1 (Nat.lt_of_lt_of_le ha.lt (lim_32 k)) (Nat.lt_of_lt_of_le hb.lt (lim_32 k))).rep lt (.inr (.inl rfl))
  | low w e ih =>
    intro pub v he hv
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    simp only [toC]
    split
    · rename_i k; have r := (ih (pub := pub) he hx).mono k; exact (Nat.mod_eq_of_lt r.lt).symm ▸ r
    · exact (ih he hx).cast
  | fit w e ih =>
    intro pub v he hv
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, hv⟩ := hv
    obtain ⟨lt, rfl⟩ := given_eq hv
    simp only [toC]
    split
    · rename_i k; exact (ih he hx).mono k
    · exact (ih he hx).keep lt

theorem into_at (ht : Typed h s) (hs : InScope sc t s) (he : e.wf h sc = .ok ()) (hv : e.eval s = some v) (hw : (e.width h).bits ≤ w.bits) :
    Rep t (into h w e) v w := by
  have r := (toC_at (pub := false) ht hs he hv).mono hw
  unfold into; simp only; split
  · exact r.keep r.lt
  · exact r
/-- **place = e**, and the passing of arguments and results. -/
theorem Rep.stored {a : E} (r : Rep s a v w) : stored s (.of w) x none a = some (v : Int) := by
  simp only [C.stored, r.u.ev, Option.bind_eq_bind, Option.bind_some]
  exact conv_keep (by rw [top_bits (of_ne w), of_lim]; exact r.lt)
theorem Rep.compound {o : B} {b : E} (hx : x < w.lim) (hb : Rep s b y w) (h1 : o ≠ .land) (h2 : o ≠ .lor)
    (k : ∀ {a}, Rep s a x w → Wide w (a.ty.up.join b.ty.up) → Rep s (C.cut w (.bin o a b)) v w) :
    C.stored s (.of w) x (some o) b = some (v : Int) := by
  have ha : Rep s (.cast (.of w) (.lit x)) x w := (Rep.lit (Nat.lt_of_lt_of_le hx (lim_le_64 w))).keep hx
  have r := k ha (by rcases hb.ty with p | p | ⟨p, rfl⟩ <;> rw [p] <;> (try cases w) <;> simp [Wide, W.bits, Ty.of, Ty.up, E.ty, Ty.join])
  have r : Rep s (.cast (.of w) (.bin o (.cast (.of w) (.lit x)) b)) v w := by
    unfold C.cut at r; split at r
    · exact r
    · exact r.keep r.lt
  have e := r.u.ev
  rw [E.eval, bin_eval ha.u hb.u h1 h2] at e
  simp only [C.stored, hb.u.ev, load_ok (of_ne w) (of_lim w ▸ hx), Option.bind_eq_bind, Option.bind_some]
  exact e
theorem Rep.cutKeep {a : E} (r : Rep s a v w) : Rep s (C.cut w a) v w := by
  unfold C.cut; split
  · exact r.keep r.lt
  · exact r

theorem update_at {same : Expr → Bool} (ht : Typed h s) (hi : InScope sc t s) (he : e.wf h sc = .ok ()) (hv : e.eval s = some v)
    (hw : (e.width h).bits ≤ w.bits) (hs : ∀ a, same a = true → x < w.lim ∧ a.eval s = some x) :
    stored t (.of w) x (update h w same e).1 (update h w same e).2 = some (v : Int) := by
  have plain := (into_at ht hi he hv hw).stored (x := x)
  cases e with
  | bin o w' a b =>
    simp only [update]
    split
    · rename_i k
      simp only [Bool.and_eq_true, beq_iff_eq] at k
      obtain ⟨⟨⟨k, ka⟩, rfl⟩, _⟩ := k
      have lt := Expr.eval_lt ht he hv
      have hx := (hs a ka).1
      simp only [Expr.wf, bind_ok, exists_unit] at he
      simp only [Expr.eval, (hs a ka).2, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hv
      obtain ⟨y, hy, hv⟩ := hv
      have hb := fun k => into_at (w := w) ht hi he.2.1 hy k
      have hn := of_decide_eq_true (need_ok.1 he.2.2.2)
      cases o <;> first | cases k | skip
      all_goals
        replace hb := hb hn
        have := hb.lt
        refine Rep.compound hx hb (by decide) (by decide) fun ha p => ?_
      case add.refl | wadd.refl =>
        refine .cut (add_eval ha.u hb.u) (join_ty ha.u hb.u rfl) p (fun k => by have := small_lim k; omega) ?_
        first | (cases hv; rfl) | (obtain ⟨q, rfl⟩ := given_eq hv; rw [← Int.natCast_add, ← Int.natCast_emod, Nat.mod_eq_of_lt q])
      case sub.refl =>
        obtain ⟨q, rfl⟩ := given_eq hv
        refine .cut (sub_eval ha.u hb.u) (join_ty ha.u hb.u rfl) p (fun k => by have := small_lim k; omega) ?_
        rw [← Int.natCast_sub q, ← Int.natCast_emod, Nat.mod_eq_of_lt (by omega)]
      case wsub.refl =>
        cases hv
        refine .cut (sub_eval ha.u hb.u) (join_ty ha.u hb.u rfl) p (fun k => by have := small_lim k; omega) ?_
        rw [Int.natCast_emod, Int.natCast_sub (by omega), Int.natCast_add, show (x : Int) + _ - y = x - y + w.lim by omega, Int.add_emod_right]
      case and.refl => cases hv; exact ((ha.u.and hb.u).rep lt (.join ha.ty hb.ty)).cutKeep
      case or.refl => cases hv; exact ((ha.u.or hb.u).rep lt (.join ha.ty hb.ty)).cutKeep
      case xor.refl => cases hv; exact ((ha.u.xor hb.u).rep lt (.join ha.ty hb.ty)).cutKeep
    · exact plain
  | _ => exact plain

theorem eqv_eval : ∀ {a b : Expr}, a.eqv b = true → b.eval s = a.eval s := by
  intro a
  induction a <;> intro b hb <;> cases b <;> simp only [Expr.eqv, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, Bool.false_eq_true] at hb
  case lit.lit | var.var | len.len => rw [hb]
  case get.get ih _ _ => simp only [Expr.eval, ih hb.2, hb.1]
  case tab.tab ih _ _ => simp only [Expr.eval, ih hb.2, hb.1]
  case bin.bin iha ihb _ _ _ _ => simp only [Expr.eval, iha hb.1.2, ihb hb.2, hb.1.1.1, hb.1.1.2]
  case sel.sel ihc iha ihb _ _ _ => simp only [Expr.eval, ihc hb.1.1, iha hb.1.2, ihb hb.2]
  case low.low ih _ _ => simp only [Expr.eval, ih hb.2, hb.1]
  case fit.fit ih _ _ => simp only [Expr.eval, ih hb.2, hb.1]

end MlDsa.Lang.C
