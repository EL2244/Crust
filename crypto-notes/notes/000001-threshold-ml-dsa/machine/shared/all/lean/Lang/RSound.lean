import Lang.RSoundA
import Lang.Heap
/-! The tree of an expression has the value of the expression. -/
namespace Threshold.Lang.Rust
variable {h : Head} {sc : List Nat} {s t : St} {e : Expr} {w w' : W} {x y v : Nat} {q : Bool}

theorem widen_sure {a : E} (k : a.ty ≠ none) : (widen w' w a).ty ≠ none := by unfold widen; split; exact k; nofun
theorem A.widen {a : E} (r : A s a (.of w') v) (k : a.ty ≠ none) (hw : w'.bits ≤ w.bits) : A s (widen w' w a) (.of w) v := by
  unfold Rust.widen; split
  · rename_i z; exact beq_iff_eq.1 z ▸ r
  · exact r.up k (widens_of hw)
theorem plain_ty {op : Op} (h1 : op.isCmp = false) (h2 : op ≠ .mulhi) : (plain op).cmp = false ∧
    (op.isShift = true ↔ (plain op).shift = true ∨ plain op = .rotl) ∧ (plain op = .rotl ↔ op = .rotl) := by
  revert h1 h2; cases op <;> decide
theorem bin_sure {op : Op} {a b : E} (h1 : op.isCmp = false) (h2 : op ≠ .mulhi) (k : a.ty ≠ none ∨ op.isShift = false ∧ b.ty ≠ none) :
    (E.bin (plain op) a b).ty ≠ none := by
  obtain ⟨p1, p2, -⟩ := plain_ty h1 h2
  rw [E.ty, p1, if_neg Bool.false_ne_true]
  split
  · rename_i z; exact k.elim id fun n => absurd (p2.2 z) (by simp [n.1])
  · cases z : a.ty with
    | none => simpa using (k.resolve_left fun n => n z).2
    | some _ => nofun
theorem toR_sure : ∀ {e : Expr} {w : W} {q : Bool}, q = true ∨ isLit e = false → (toR h w q e).ty ≠ none := by
  intro e
  induction e with
  | lit n => intro w q k; rcases k with rfl | k; nofun; cases k
  | var | get | tab => exact fun _ => widen_sure nofun
  | len a => intro _ _ _; unfold toR; split <;> nofun
  | sel => exact fun _ => nofun
  | low v e ih | fit v e ih => intro _ _ _; refine widen_sure ?_; split; exact ih (.inl rfl); nofun
  | bin op v a b iha ihb =>
    intro w q _
    simp only [toR]
    split
    · exact widen_sure nofun
    rename_i c1
    refine widen_sure ?_
    split
    · nofun
    rename_i c2
    split
    · exact iha (.inl rfl)
    split
    · exact ihb (.inl rfl)
    refine bin_sure (by simpa using c1) (by simpa using c2) ?_
    cases z1 : op.isShift
    · cases z2 : isLit b
      · refine .inr ⟨rfl, ?_⟩
        split
        · nofun
        · exact ihb (.inr z2)
      · exact .inl (iha (.inl rfl))
    · exact .inl (iha (.inl rfl))

theorem plain_eval {op : Op} (h1 : op.isCmp = false) (h2 : op ≠ .mulhi) (hv : op.eval w x y = some v) :
    (plain op).eval (.of w) x y = some v := by
  have n := of_ne w
  cases op <;> first | (exact absurd h1 (by decide)) | (exact absurd rfl h2) | skip
  case and | or | xor => exact hv
  case shl =>
    obtain ⟨k, rfl⟩ := given_eq hv
    exact (if_neg n).trans ((given_pos (of_bits w ▸ k.1)).trans (congrArg some (Nat.mod_eq_of_lt (of_lim w ▸ k.2))))
  case rotl =>
    obtain ⟨k, rfl⟩ := given_eq hv
    refine (if_neg n).trans (congrArg some ?_)
    rw [of_bits, of_lim, Nat.mod_eq_of_lt k]
  all_goals (refine (if_neg n).trans ?_; (try simp only [of_lim, of_bits]); exact hv)
theorem cmp_eval {op : Op} {u : Ty} (h1 : op.isCmp = true) (hv : op.eval w x y = some v) :
    (plain op).cmp = true ∧ (plain op).eval u x y = some v ∧ v ≤ 1 := by
  cases op <;> first | (exact absurd h1 (by decide)) | (cases hv; exact ⟨rfl, rfl, bit_le⟩)
theorem shift_lt {op : Op} (h1 : op.isShift = true) (hv : op.eval w x y = some v) : y < w.bits := by
  cases op <;> first | (exact absurd h1 (by decide)) | exact (given_eq hv).1 | exact (given_eq hv).1.1
theorem lit_of (k : isLit e = true) : ∃ n, e = .lit n := by cases e <;> first | exact ⟨_, rfl⟩ | cases k
theorem index_at {i : Expr} {j : Nat} (r : A t (toR h (i.width h) false i) (.of (i.width h)) j) (hj : i.eval s = some j) :
    (index i (toR h (i.width h) false i)).eval t .usize = some j := by
  have l : j < Ty.usize.lim := Nat.lt_of_lt_of_le r.lt (show _ ≤ Ty.u64.lim from widens_lim (widens_64 _))
  unfold index; split
  · rename_i k; obtain ⟨n, rfl⟩ := lit_of k; cases hj
    exact (A.lit (.inl rfl) (by decide) l).ev
  · rename_i k; exact (r.keep (toR_sure (.inr (by simpa using k))) (by decide) l).ev
theorem le64 (w : W) : w.bits ≤ W.u64.bits := by cases w <;> decide
theorem narrow_le {u : Unit} (k : narrower h e w = .ok u) : (e.width h).bits ≤ w.bits := of_decide_eq_true (need_ok.1 k)

/-- The state t of Rust agrees with s on the variables in scope. -/
theorem toR_at (ht : Typed h s) (hs : InScope sc t s) : ∀ {e : Expr} {w : W} {q : Bool} {v : Nat}, e.wf h sc = .ok () → e.eval s = some v →
    (e.width h).bits ≤ w.bits → A t (toR h w q e) (.of w) v := by
  intro e
  induction e with
  | lit n =>
    intro w q v he hv hw
    have lt := Nat.lt_of_lt_of_le (Expr.eval_lt ht he hv) (lim_mono hw)
    cases hv
    exact .lit (by cases q <;> simp) (of_ne w) (of_lim w ▸ lt)
  | var x =>
    intro w q v he hv hw; cases hv
    exact (A.var (hs.var x (by simpa using need_ok.1 he)) (of_lim _ ▸ ht.var x)).widen nofun hw
  | len a =>
    intro w q v he hv hw; cases hv
    obtain rfl : w = .u64 := by revert hw; cases w <;> simp [Expr.width, W.bits]
    unfold toR; split
    · rename_i n hn; rw [ht.size a n hn]; exact .lit (.inr rfl) (by decide) (ht.size a n hn ▸ ht.len a)
    · exact A.keep (u := .usize) ⟨by rw [E.eval, hs.arr]; exact given_pos ⟨rfl, ht.len a⟩, ht.len a, same rfl⟩ nofun (by decide) (ht.len a)
  | get a i ih =>
    intro w q v he hv hw
    have lt := of_lim _ ▸ Expr.eval_lt ht he hv
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨j, hj, hv⟩ := hv
    obtain ⟨k, rfl⟩ := given_eq hv
    refine A.widen ⟨?_, lt, same rfl⟩ nofun hw
    rw [E.eval, index_at (ih he.2 hj (Nat.le_refl _)) hj, hs.arr]
    exact given_pos ⟨rfl, k, lt⟩
  | tab T i ih =>
    intro w q v he hv hw
    have lt := of_lim _ ▸ Expr.eval_lt ht he hv
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨j, hj, hv⟩ := hv
    obtain ⟨k, rfl⟩ := given_eq hv
    refine A.widen ⟨?_, lt, same rfl⟩ nofun hw
    rw [E.eval, index_at (ih he.2 hj (Nat.le_refl _)) hj]
    exact given_pos ⟨rfl, k, lt⟩
  | sel c a b ihc iha ihb =>
    intro w q v he hv hw
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨z, hz, x, hx, y, hy, hv⟩ := hv
    obtain ⟨h1, rfl⟩ := given_eq hv
    have m : ∀ a b : W, a.bits ≤ (a.max b).bits ∧ b.bits ≤ (a.max b).bits := fun a b => by cases a <;> cases b <;> decide
    exact (ihc he.1 hz (Nat.le_refl _)).select (toR_sure (.inl rfl)) (widens_64 _) (iha he.2.1 hx (Nat.le_trans (m ..).1 hw))
      (ihb he.2.2 hy (Nat.le_trans (m ..).2 hw)) h1
  | low u e ih =>
    intro w q v he hv hw
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    simp only [toR]
    split
    · rename_i k; have r := ih (q := true) he hx k
      exact (r.cast' (Nat.mod_eq_of_lt (of_lim u ▸ r.lt)).symm).widen (toR_sure (.inl rfl)) hw
    · exact (((ih he hx (Nat.le_refl _)).cast (toR_sure (.inl rfl)) (of_ne u)).cast' (by rw [of_lim])).widen nofun hw
  | fit u e ih =>
    intro w q v he hv hw
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, hv⟩ := hv
    obtain ⟨lt, rfl⟩ := given_eq hv
    simp only [toR]
    split
    · rename_i k; exact (ih he hx k).widen (toR_sure (.inl rfl)) hw
    · exact ((ih he hx (Nat.le_refl _)).fit (toR_sure (.inl rfl)) (widens_64 _) lt).widen nofun hw
  | bin op u a b iha ihb =>
    intro w q v he hv hw
    have lt := Expr.eval_lt ht he hv
    have sure : (toR h u true (.bin op u a b)).ty ≠ none := toR_sure (.inl rfl)
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, y, hy, hv⟩ := hv
    have ha := fun q => iha (q := q) he.1 hx (narrow_le he.2.2.1)
    have hb : ∀ q, op.isShift = false → A t (toR h u q b) (.of u) y := fun q k => ihb he.2.1 hy (by simpa [k] using narrow_le he.2.2.2)
    simp only [Expr.width] at lt hw
    simp only [toR] at sure ⊢
    by_cases c1 : op.isCmp = true
    · have z : op.isShift = false := by revert c1; cases op <;> decide
      rw [if_pos c1] at hw ⊢
      rw [z]; exact ((ha _).compare (hb _ z) c1 hv).widen nofun hw
    rw [if_neg c1] at hw lt sure ⊢
    have c1 : op.isCmp = false := by simpa using c1
    refine A.widen ?_ (by simpa [widen] using sure) hw
    split
    · rename_i k; obtain rfl := beq_iff_eq.1 k; cases hv; exact (ha _).mulhi (hb _ rfl)
    rename_i c2
    have c2 : op ≠ .mulhi := by simpa using c2
    split
    · rename_i k
      simp only [Bool.and_eq_true, beq_iff_eq] at k
      obtain ⟨rfl, rfl⟩ := k
      cases hy; cases hv
      exact ((ha _).not (toR_sure (.inl rfl))).cast' (by
        have l : x < 2 ^ u.bits := lim_eq u ▸ of_lim u ▸ (ha true).lt
        rw [of_lim, xor_ones (congrArg (· - 1) (lim_eq u)) l, lim_eq])
    split
    · rename_i k
      simp only [Bool.and_eq_true, beq_iff_eq] at k
      obtain ⟨rfl, rfl⟩ := k
      cases hx; cases hv
      exact ((hb _ rfl).neg (toR_sure (.inl rfl)) (of_ne u)).cast' (by rw [of_lim, Nat.zero_add])
    obtain ⟨p1, p2, p3⟩ := plain_ty c1 c2
    cases z : op.isShift
    · have n : ¬((plain op).shift = true ∨ plain op = .rotl) := fun k => by simp [p2.2 k] at z
      have n' : (op == .rotl) = false := by simpa using fun k => n (.inr (p3.2 k))
      simp only [n', Bool.false_and, Bool.false_eq_true, if_false]
      refine (ha _).bin (hb _ z) ?_ ⟨p1, by simpa using fun k => n (.inl k), fun k => n (.inr k)⟩ (plain_eval c1 c2 hv) (of_lim u ▸ lt)
      cases l : isLit b
      · exact .inr (toR_sure (.inr l))
      · exact .inl (toR_sure (.inl (by simp)))
    · have y32 : y < Ty.u32.lim := Nat.lt_of_lt_of_le (shift_lt z hv) (by cases u <;> decide)
      have rb := ihb (q := false) he.2.1 hy (Nat.le_refl _)
      have sa : (toR h u (true || isLit b || (plain op).text.2 == 9) a).ty ≠ none := toR_sure (.inl (by simp))
      simp only [if_true]
      refine (ha _).op ?_ p1 (by rw [E.ty, p1, if_neg Bool.false_ne_true, if_pos (p2.1 z)]; exact (ha _).ty sa) (plain_eval c1 c2 hv) (of_lim u ▸ lt)
      cases l : isLit b
      · have sb : (toR h (b.width h) false b).ty ≠ none := toR_sure (.inr l)
        by_cases r : op = .rotl
        · subst r
          show E.eval t .u32 (if (true && !(false || b.width h == .u32)) = true then _ else _) = _
          split
          · exact (rb.keep sb (by decide) y32).ev
          · rename_i k
            have k : b.width h = .u32 := by simpa using k
            exact (show Ty.of (b.width h) = .u32 by rw [k]; rfl) ▸ rb.ev
        · have r' : (op == .rotl) = false := by simpa using r
          simp only [r', Bool.false_and, Bool.false_eq_true, if_false, (p2.1 z).resolve_right fun k => r (p3.1 k), if_true, rb.ty sb, Option.getD_some]
          exact rb.ev
      · obtain ⟨n, rfl⟩ := lit_of l
        cases hy
        have e : ∀ p : Prop, [Decidable p] → ¬(p ∧ False) := fun _ _ k => k.2
        simp only [Bool.true_or, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false, toR, E.ty, Option.getD_none]
        have k : (if (plain op).shift = true then Ty.u32 else if plain op = .rotl then .u32 else .of u) = .u32 := by
          rcases p2.1 z with k | k <;> simp [k]
        rw [k]; exact (A.lit (.inl rfl) (by decide) y32).ev

theorem truth_at (ht : Typed h s) (hs : InScope sc t s) : ∀ {e : Expr} {c : E} {v : Nat}, e.wf h sc = .ok () → e.eval s = some v →
    truth h e = some c → A t c .bool v ∧ c.ty ≠ none := by
  intro e
  induction e with
  | bin op u a b iha ihb =>
    intro c v he hv hc
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, y, hy, hv⟩ := hv
    simp only [truth] at hc
    split at hc
    · rename_i k
      have z : op.isShift = false := by revert k; cases op <;> decide
      obtain ⟨p1, p2, p3⟩ := cmp_eval (u := .of u) k hv
      cases hc
      refine ⟨(toR_at ht hs he.1 hx (narrow_le he.2.2.1)).cmp (toR_at ht hs he.2.1 hy (by simpa [z] using narrow_le he.2.2.2)) ?_ p1 p2 p3,
        by rw [E.ty, if_pos p1]; nofun⟩
      cases l : isLit b
      · exact .inr (toR_sure (.inr l))
      · exact .inl (toR_sure (.inl rfl))
    split at hc
    · rename_i p q hp hq
      obtain ⟨ra, sa⟩ := iha he.1 hx hp
      obtain ⟨rb, -⟩ := ihb he.2.1 hy hq
      split at hc
      · rename_i k
        cases hc
        rcases Bool.or_eq_true_iff.1 k with k | k <;> obtain rfl := beq_iff_eq.1 k <;> cases hv
        · exact ⟨ra.and rb (.inl sa), bin_sure rfl nofun (.inl sa)⟩
        · exact ⟨ra.or rb (.inl sa), bin_sure rfl nofun (.inl sa)⟩
      · cases hc
    · rename_i p hp _
      obtain ⟨ra, sa⟩ := iha he.1 hx hp
      split at hc
      · rename_i k
        simp only [Bool.and_eq_true, beq_iff_eq] at k
        obtain ⟨rfl, rfl⟩ := k
        cases hc; cases hy; cases hv
        refine ⟨(ra.not sa).cast' ?_, sa⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ ra.lt) with rfl | rfl <;> rfl
      · cases hc
    · cases hc
  | _ => intro _ _ _ _ hc; cases hc
theorem cond_at (ht : Typed h s) (hs : InScope sc t s) (he : e.wf h sc = .ok ()) (hv : e.eval s = some v) :
    ∃ c, (cond h e).eval t .bool = some c ∧ (c = 0 ↔ v = 0) := by
  unfold cond
  cases k : truth h e with
  | some c => exact ⟨v, (truth_at ht hs he hv k).1.ev, .rfl⟩
  | none =>
    refine ⟨_, ((toR_at ht hs he hv (Nat.le_refl _)).cmp (o := .ne) (y := 0) (.lit (.inl rfl) (of_ne _) (tlim_pos _)) (.inl (toR_sure (.inl rfl)))
      rfl rfl bit_le).ev, ?_⟩
    rw [bit_eq_zero]; simp
theorem A.stored {a : E} {u : Ty} (r : A s a u v) : stored s u x none a = some v := by simp only [Rust.stored, r.ev]; rfl
theorem update_at {same : Expr → Expr → Bool} (ht : Typed h s) (hs : InScope sc t s) (he : e.wf h sc = .ok ()) (hv : e.eval s = some v)
    (hw : (e.width h).bits ≤ w.bits) (hx : ∀ a b, same a b = true → x < w.lim ∧ a.eval s = some x) :
    stored t (.of w) x (update h w same e).1 (update h w same e).2 = some v := by
  unfold update
  split
  · rename_i op u a b
    split
    · rename_i k
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq] at k
      obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, rfl⟩, k5⟩ := k
      have c2 : op ≠ .mulhi := fun z => k2 (z ▸ rfl)
      obtain ⟨p1, p2, -⟩ := plain_ty k1 c2
      simp only [Expr.wf, bind_ok, exists_unit] at he
      simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨x', hx', y, hy, hv⟩ := hv
      obtain rfl : x = x' := Option.some.inj ((hx a b k5).2.symm.trans hx')
      have n : (plain op).shift = false := Bool.eq_false_iff.2 fun z => by simp [p2.2 (.inl z)] at k3
      simp only [stored, (toR_at (q := false) ht hs he.2.1 hy (by simpa [k3] using narrow_le he.2.2.2)).ev, Option.bind_eq_bind, Option.bind_some]
      rw [if_pos ⟨of_lim u ▸ (hx a b k5).1, by simp [p1], by simp [n]⟩]
      exact plain_eval k1 c2 hv
    · exact (toR_at (q := false) ht hs he hv hw).stored
  · exact (toR_at (q := false) ht hs he hv hw).stored

end Threshold.Lang.Rust
