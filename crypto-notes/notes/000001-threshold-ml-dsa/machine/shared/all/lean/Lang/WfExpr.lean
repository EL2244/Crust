import Lang.WfTight
import Lang.LogicFrame
import Lang.ArraysMore
/-! Inversion of the checks, and the soundness of static widths for expressions. -/
namespace Threshold.Lang
variable {h : Head} {sc sc' ix : List Nat} {s t : St} {w w' : W}

theorem bind_ok {α β : Type} {x : Chk α} {f : α → Chk β} {b : β} : (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]
theorem pure_ok {α : Type} {a b : α} : (pure a : Chk α) = .ok b ↔ a = b := by simp [pure, Except.pure]
theorem need_ok {b : Bool} {m : String} {u : Unit} : need b h m = .ok u ↔ b = true := by
  cases b <;> simp [need, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
theorem exists_unit {P : Unit → Prop} : (∃ u, P u) ↔ P () := ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
theorem forIn_ok {α : Type} {f : α → Unit → Chk (ForInStep Unit)} {P : α → Prop}
    (hf : ∀ a r, f a ⟨⟩ = .ok r → r = .yield ⟨⟩ ∧ P a) : ∀ {l : List α} {u}, forIn l () f = .ok u → ∀ a ∈ l, P a
  | [], _, _ => fun _ h => nomatch h
  | b :: l, u, hl => by
    rw [List.forIn_cons, bind_ok] at hl
    obtain ⟨r, h1, h2⟩ := hl
    obtain ⟨rfl, hb⟩ := hf b r h1
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hb
    · exact forIn_ok hf h2 a ha
theorem forM_ok {α : Type} {f : α → Chk Unit} : ∀ {l : List α} {u}, l.forM f = .ok u → ∀ a ∈ l, f a = .ok ()
  | [], _, _ => fun _ h => nomatch h
  | b :: l, u, hl => by
    obtain ⟨r, h1, h2⟩ := bind_ok.1 (show (f b >>= fun _ => l.forM f) = _ from hl)
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1
    · exact forM_ok h2 a ha

theorem lim_mono (hw : w.bits ≤ w'.bits) : w.lim ≤ w'.lim := by
  rw [lim_eq, lim_eq]; exact Nat.pow_le_pow_right (by decide) hw
theorem lim_le_64 (w : W) : w.lim ≤ W.u64.lim := lim_mono (by cases w <;> decide)
theorem narrower_ok {e : Expr} {u : Unit} (he : narrower h e w = .ok u) : (e.width h).lim ≤ w.lim :=
  lim_mono (of_decide_eq_true (need_ok.1 he))
theorem lt_least {n : Nat} (hn : n < 2 ^ 64) : n < (W.least n).lim := by
  unfold W.least; (repeat' split) <;> assumption
theorem le_max_left' (a b : W) : a.lim ≤ (a.max b).lim := by cases a <;> cases b <;> decide
theorem le_max_right' (a b : W) : b.lim ≤ (a.max b).lim := by cases a <;> cases b <;> decide
theorem given_eq {p : Prop} [Decidable p] {x v : Nat} (hv : given p x = some v) : p ∧ v = x := by
  unfold given at hv; split at hv <;> simp_all

theorem Op.eval_lt {op : Op} {x y v : Nat} (hv : op.eval w x y = some v) (hx : x < w.lim) (hy : op.isShift = false → y < w.lim) :
    v < (if op.isCmp then W.u8 else w).lim := by
  have hp := lim_pos w
  have hb : ∀ (p : Prop) [Decidable p], some (bit p) = some v → v < W.u8.lim := fun p _ e => by
    cases e; exact Nat.lt_of_le_of_lt bit_le (by decide)
  cases op <;> simp only [Op.eval, Op.isCmp, Op.isShift, if_true, if_false, Bool.false_eq_true, forall_const] at hv hy ⊢
  case add | mul | shl | sub => have := given_eq hv; omega
  case wadd | wsub | wmul => cases hv; exact Nat.mod_lt _ hp
  case wshl => rw [(given_eq hv).2]; exact Nat.mod_lt _ hp
  case mulhi => cases hv; exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx hy)
  case and => cases hv; exact and_lt_left hx
  case or => cases hv; exact or_lt (lim_eq w) hx hy
  case xor => cases hv; exact xor_lt (lim_eq w) hx hy
  case shr => rw [(given_eq hv).2]; exact Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) hx
  case rotl => rw [(given_eq hv).2]; exact rotl_lt hx
  case div => rw [(given_eq hv).2]; exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx
  case mod => rw [(given_eq hv).2]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) hx
  all_goals exact hb _ hv

theorem InScope.arr (hs : InScope sc s t) (a : Nat) : s.arr a = t.arr a := by simp only [St.arr, hs.arrs]

/-- e' on s behaves as e on t, and the value is below L. -/
structure Alike (s t : St) (e' e : Expr) (L : Nat) : Prop where
  eval : e'.eval s = e.eval t
  leak : e'.leak s = e.leak t
  lt : ∀ v, e.eval t = some v → v < L
theorem Alike.mono {e' e : Expr} {L L' : Nat} (a : Alike s t e' e L) (hL : L ≤ L') : Alike s t e' e L' :=
  ⟨a.eval, a.leak, fun v hv => Nat.lt_of_lt_of_le (a.lt v hv) hL⟩
theorem Alike.fit {e' e : Expr} {L : Nat} (a : Alike s t e' e L) (hL : L ≤ w.lim) : Alike s t (.fit w e') e L := by
  refine ⟨?_, a.leak, a.lt⟩
  simp only [Expr.eval, a.eval]
  cases hv : e.eval t with
  | none => rfl
  | some v => exact if_pos (Nat.lt_of_lt_of_le (a.lt v hv) hL)
theorem Alike.self {e' e : Expr} (a : Alike s t e' e w.lim) : Alike s t (.fit w e') e w.lim := a.fit (Nat.le_refl _)

theorem Expr.alike (ht : Typed h s) (hs : InScope sc s t) : ∀ {e : Expr}, e.wf h sc = .ok () → Alike s t (e.tight h) e (e.width h).lim := by
  intro e
  induction e with
  | lit n => exact fun he => Alike.self ⟨rfl, rfl, fun v hv => by cases hv; exact lt_least (of_decide_eq_true (need_ok.1 he))⟩
  | var x =>
    intro he
    have e := hs.var x (by simpa using need_ok.1 he)
    exact Alike.self ⟨congrArg some e, rfl, fun v hv => by cases hv; exact e ▸ ht.var x⟩
  | len a =>
    intro _
    refine Alike.self ⟨?_, by split <;> rfl, fun v hv => by cases hv; exact hs.arr a ▸ ht.len a⟩
    split
    · rename_i n hn; exact congrArg some (hs.arr a ▸ (ht.size a n hn).symm)
    · exact congrArg (fun b : Vec => some b.size) (hs.arr a)
  | get a i ih =>
    intro he
    simp only [Expr.wf, bind_ok, exists_unit] at he
    have ih := ih he.2
    refine Alike.self ⟨by simp only [Expr.eval, ih.eval, hs.arr a], by simp only [Expr.leak, ih.eval, ih.leak], fun v hv => ?_⟩
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨j, _, hv⟩ := hv
    rw [(given_eq hv).2, ← hs.arr a]; exact ht.arr a j
  | tab T i ih =>
    intro he
    simp only [Expr.wf, bind_ok, exists_unit, need_ok, Bool.and_eq_true] at he
    have ih := ih he.2
    refine Alike.self ⟨by simp only [Expr.eval, ih.eval], by simp only [Expr.leak, ih.eval, ih.leak], fun v hv => ?_⟩
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨j, _, hv⟩ := hv
    rw [(given_eq hv).2]
    exact Bnd.of_all (lim_pos _) (by first | exact he.1.1 | (rw [Array.all_toList]; exact he.1.1)) j
  | bin op w a b iha ihb =>
    intro he
    simp only [Expr.wf, bind_ok, exists_unit] at he
    have ha := ((iha he.1).mono (narrower_ok he.2.2.1)).self
    have hb := ((ihb he.2.1).mono (narrower_ok he.2.2.2)).self
    refine Alike.self ⟨?_, ?_, fun v hv => ?_⟩
    · rw [Expr.eval, ha.eval, hb.eval]; rfl
    · rw [Expr.leak, ha.eval, hb.eval, ha.leak, hb.leak]; rfl
    · simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨x, hx, y, hy, hv⟩ := hv
      exact Op.eval_lt hv (ha.lt x hx) fun e => by simpa [e] using hb.lt y hy
  | sel c a b ihc iha ihb =>
    intro he
    simp only [Expr.wf, bind_ok, exists_unit] at he
    have hc := ihc he.1; have ha := iha he.2.1; have hb := ihb he.2.2
    refine Alike.self ⟨by simp only [Expr.eval, hc.eval, ha.eval, hb.eval], by simp only [Expr.leak, hc.leak, ha.leak, hb.leak],
      fun v hv => ?_⟩
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨_, _, x, hx, y, hy, hv⟩ := hv
    rw [(given_eq hv).2]; split
    · exact Nat.lt_of_lt_of_le (ha.lt x hx) (le_max_left' ..)
    · exact Nat.lt_of_lt_of_le (hb.lt y hy) (le_max_right' ..)
  | low w e ih =>
    intro he
    have ih := ih he
    refine ⟨by simp only [Expr.tight, Expr.eval, ih.eval], ih.leak, fun v hv => ?_⟩
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨x, _, rfl⟩ := hv
    exact Nat.mod_lt _ (lim_pos w)
  | fit w e ih =>
    intro he
    have ih := ih he
    refine ⟨by simp only [Expr.tight, Expr.eval, ih.eval], ih.leak, fun v hv => ?_⟩
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, _, hv⟩ := hv
    have := given_eq hv; exact this.2 ▸ this.1

/-- Each value of an expression is below 2^width. -/
theorem Expr.eval_lt {e : Expr} {v : Nat} (ht : Typed h s) (he : e.wf h sc = .ok ()) (hv : e.eval s = some v) : v < (e.width h).lim :=
  (Expr.alike ht ⟨rfl, rfl, fun _ _ => rfl⟩ he).lt v hv

end Threshold.Lang
