import Lang.RSound
import Lang.EraseLow
/-! What the Rust text of an expression lays open to branches and timing is public. -/
namespace Threshold.Lang.Rust
variable {s t u u' : St} {a b : E} {x y x' y' : Nat} {w w' : W} {h : Head} {sc : List Nat} {l q : Bool} {T : Ty}

theorem val_map {g : Nat → Nat} (r : A u a T x) (r' : A u' a T x') (k : g x = g x') : (a.val u).map g = (a.val u').map g := by
  unfold E.val
  cases z : a.ty with
  | none => rfl
  | some v => obtain rfl := r.ok v z; simp only [Option.bind_eq_bind, Option.bind_some, r.ev, r'.ev, Option.map_some, k]
theorem val_eq (r : A u a T x) (r' : A u' a T x) : a.val u = a.val u' := by simpa using val_map (g := id) r r' rfl
theorem widen_shows : (widen w' w a).shows u = a.shows u := by unfold widen; split <;> rfl
theorem app_shows {f : Fn} {es : List E} (he : E.showsAll u es = E.showsAll u' es) (k : ∀ s t, f.body.shows s = f.body.shows t) :
    (f.app es).shows u = (f.app es).shows u' := by simp only [Fn.app, E.shows, he]; rw [k]
theorem mulhi_shows (he : E.showsAll u [a, b] = E.showsAll u' [a, b]) (a1 : A u a (.of w) x) (a2 : A u' a (.of w) x') (b1 : A u b (.of w) y)
    (b2 : A u' b (.of w) y') (k : x / 2 ^ 32 = x' / 2 ^ 32 ∧ y / 2 ^ 32 = y' / 2 ^ 32) : ((mulhi w).app [a, b]).shows u = ((mulhi w).app [a, b]).shows u' := by
  have e : wide w ≠ .bool ∧ (Ty.of w).lim ≤ (wide w).lim := by cases w <;> decide
  have c : ∀ {s n j x}, s.var j = x → x < (Ty.of w).lim → A s (.cast (wide w) true (.var n (.of w) j)) (wide w) x := fun p k =>
    (A.var p k).keep nofun e.1 (Nat.lt_of_lt_of_le k e.2)
  have p := val_map (g := (· / 2 ^ 32)) (c (s := ⟨[x, y].toArray, #[]⟩) (n := "a") (j := 0) rfl a1.lt) (c (s := ⟨[x', y'].toArray, #[]⟩) rfl a2.lt) k.1
  have q := val_map (g := (· / 2 ^ 32)) (c (s := ⟨[x, y].toArray, #[]⟩) (n := "b") (j := 1) rfl b1.lt) (c (s := ⟨[x', y'].toArray, #[]⟩) rfl b2.lt) k.2
  simp only [Fn.app, mulhi, two, fn, E.shows, he, List.map_cons, List.map_nil, pass_cons a1.ev (pass_cons b1.ev pass_nil),
    pass_cons a2.ev (pass_cons b2.ev pass_nil), Option.getD_some, B.shows, List.getD_cons_zero, List.getD_cons_succ, p, q]
  rfl
theorem ite_tail {p : Prop} [Decidable p] {a b b' : Option Nat} (k : b = b') : (if p then [a, b] else []) = if p then [a, b'] else [] := by rw [k]
theorem index_shows {i : Expr} : (index i a).shows u = a.shows u := by unfold index; split <;> rfl
theorem index_val {i : Expr} (r : A u (toR h (i.width h) false i) T x) (r' : A u' (toR h (i.width h) false i) T x) :
    (index i (toR h (i.width h) false i)).val u = (index i (toR h (i.width h) false i)).val u' := by
  unfold index; split
  · exact val_eq r r'
  · rename_i k
    exact val_eq (r.cast (toR_sure (.inr (by simpa using k))) (by decide)) (r'.cast (toR_sure (.inr (by simpa using k))) (by decide))

section
variable (hs : Typed h s) (ht : Typed h t) (lo : Low (h.env l) s t) (ku : InScope sc u s) (ku' : InScope sc u' t)
include lo
theorem low_same {e : Expr} {v v' : Nat} (k : e.hi (h.env l) = false) (p : e.eval s = some v) (q : e.eval t = some v') : v = v' :=
  Option.some.inj (p.symm.trans ((lo.eval _ k).trans q))
include hs ht ku ku'
/-- **Timing of the text.** On states that agree on public data, an expression that passes the type check shows the same. -/
theorem toR_shows : ∀ {e : Expr} {w : W} {q : Bool} {v v' : Nat}, e.wf h sc = .ok () → e.ok (h.env l) = true → e.eval s = some v →
    e.eval t = some v' → (e.width h).bits ≤ w.bits → (toR h w q e).shows u = (toR h w q e).shows u' := by
  intro e
  induction e with
  | lit => intros; rfl
  | var => intros; simp only [toR, widen_shows, E.shows]
  | len a => intros; unfold toR; split <;> rfl
  | get a i ih | tab a i ih =>
    intro _ _ _ _ he ok hv hv' _
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.ok, Bool.and_eq_true, Bool.not_eq_true'] at ok
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv hv'
    obtain ⟨j, hj, -⟩ := hv; obtain ⟨j', hj', -⟩ := hv'
    obtain rfl := low_same lo ok.2 hj hj'
    simp only [toR, widen_shows, E.shows, index_shows, ih he.2 ok.1 hj hj' (Nat.le_refl _),
      index_val (toR_at hs ku he.2 hj (Nat.le_refl _)) (toR_at ht ku' he.2 hj' (Nat.le_refl _))]
  | sel c a b ihc iha ihb =>
    intro _ _ _ _ he ok hv hv' hw
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.ok, Bool.and_eq_true] at ok
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv hv'
    obtain ⟨z, hz, x, hx, y, hy, -⟩ := hv; obtain ⟨z', hz', x', hx', y', hy', -⟩ := hv'
    have m : ∀ a b : W, a.bits ≤ (a.max b).bits ∧ b.bits ≤ (a.max b).bits := fun a b => by cases a <;> cases b <;> decide
    exact app_shows (by simp only [E.showsAll, ihc he.1 ok.1.1 hz hz' (Nat.le_refl _), iha he.2.1 ok.1.2 hx hx' (Nat.le_trans (m ..).1 hw),
      ihb he.2.2 ok.2 hy hy' (Nat.le_trans (m ..).2 hw)]) fun _ _ => rfl
  | low v e ih | fit v e ih =>
    intro _ _ _ _ he ok hv hv' _
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv hv'
    obtain ⟨x, hx, -⟩ := hv; obtain ⟨x', hx', -⟩ := hv'
    simp only [toR, widen_shows]
    split
    · exact ih he ok hx hx' ‹_›
    · first | exact ih (q := true) he ok hx hx' (Nat.le_refl _) |
        exact app_shows (by simp only [E.showsAll, ih he ok hx hx' (Nat.le_refl _)]) fun _ _ => rfl
  | bin op v a b iha ihb =>
    intro _ _ _ _ he ok hv hv' _
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv hv'
    obtain ⟨x, hx, y, hy, hv⟩ := hv; obtain ⟨x', hx', y', hy', -⟩ := hv'
    rw [Expr.ok, Bool.and_eq_true] at ok
    obtain ⟨ok, wd⟩ := ok
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp] at ok
    have n1 := narrow_le he.2.2.1
    have n2 : (b.width h).bits ≤ (if op.isShift then b.width h else v).bits := by
      have := narrow_le he.2.2.2; split <;> simp_all
    have ha := fun q => iha (q := q) he.1 ok.1.1.1 hx hx' n1
    have hb := fun q => ihb (q := q) he.2.1 ok.1.1.2 hy hy' n2
    have a1 := fun q => toR_at (q := q) hs ku he.1 hx n1
    have a2 := fun q => toR_at (q := q) ht ku' he.1 hx' n1
    have b1 := toR_at (q := false) hs ku he.2.1 hy n2
    have b2 := toR_at (q := false) ht ku' he.2.1 hy' n2
    have up : op = .mul ∨ op = .wmul ∨ op = .mulhi → x / 2 ^ 32 = x' / 2 ^ 32 ∧ y / 2 ^ 32 = y' / 2 ^ 32 := fun k => by
      have z : op.isShift = false := by rcases k with rfl | rfl | rfl <;> rfl
      by_cases c : v = .u64
      · have c : op.wide v = true := by rcases k with rfl | rfl | rfl <;> simp [Op.wide, c]
        rw [c, Bool.not_true, Bool.false_or, Bool.and_eq_true] at wd
        have p := lo.upper wd.1; have q := lo.upper wd.2
        rw [hx, hx'] at p; rw [hy, hy'] at q
        exact ⟨p, q⟩
      · have L : (Ty.of v).lim ≤ 2 ^ 32 := by revert c; cases v <;> decide
        rw [z] at b1 b2
        have := (a1 true).lt; have := (a2 true).lt; have : y < (Ty.of v).lim := b1.lt; have : y' < (Ty.of v).lim := b2.lt
        omega
    simp only [toR]
    split
    · rw [widen_shows, widen_shows]
      exact app_shows (by simp only [E.showsAll, ha, hb]) fun _ _ => by cases op <;> rfl
    rename_i c1
    rw [widen_shows, widen_shows]
    split
    · rename_i k; obtain rfl := beq_iff_eq.1 k
      exact mulhi_shows (by simp only [E.showsAll, ha]; rw [hb]) (a1 _) (a2 _) b1 b2 (up (by simp))
    rename_i c2
    split
    · exact ha _
    split
    · rename_i k
      simp only [Bool.and_eq_true, beq_iff_eq] at k
      obtain ⟨rfl, -⟩ := k
      exact hb true
    have eb : op.second = true → ∀ c : Bool, (if c then E.cast .u32 false (toR h (if op.isShift then b.width h else v) false b) else
        toR h (if op.isShift then b.width h else v) false b).val u = (if c then E.cast .u32 false (toR h (if op.isShift then b.width h else v) false b) else
        toR h (if op.isShift then b.width h else v) false b).val u' := fun k c => by
      obtain rfl := low_same lo (ok.2 k) hy hy'
      cases c
      · exact val_eq b1 b2
      · cases z : (toR h (if op.isShift then b.width h else v) false b).ty with
        | none => simp only [if_true, E.val, E.ty, E.eval, z]; rfl
        | some _ => exact val_eq (b1.cast (by simp [z]) (by decide)) (b2.cast (by simp [z]) (by decide))
    have sb : ∀ c : Bool, ∀ u e, (if c then E.cast .u32 false e else e).shows u = e.shows u := fun c _ _ => by cases c <;> rfl
    simp only [E.shows, ha, sb, hb]
    congr 1
    cases op <;> first | (exact absurd rfl c1) | (exact absurd rfl c2) | rfl | skip
    case mul | wmul =>
      simp only [plain, B.shows, val_map (g := (· / 2 ^ 32)) (a1 _) (a2 _) (up (by simp)).1]
      exact ite_tail (val_map (g := (· / 2 ^ 32)) b1 b2 (up (by simp)).2)
    case div | mod =>
      obtain rfl := low_same lo (ok.1.2 rfl) hx hx'
      simp only [plain, B.shows, val_eq (a1 _) (a2 _), eb rfl]
    all_goals simp only [plain, B.shows, eb rfl]
theorem truth_shows : ∀ {e : Expr} {c : E} {v : Nat}, e.wf h sc = .ok () → e.ok (h.env l) = true → e.hi (h.env l) = false → e.eval s = some v →
    truth h e = some c → c.shows u = c.shows u' := by
  intro e
  induction e with
  | bin op w a b iha ihb =>
    intro c v he ok hi hv hc
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, y, hy, -⟩ := hv
    simp only [Expr.ok, Bool.and_eq_true] at ok
    simp only [Expr.hi, Bool.or_eq_false_iff] at hi
    have hx' := lo.eval _ hi.1 ▸ hx; have hy' := lo.eval _ hi.2 ▸ hy
    simp only [truth] at hc
    split at hc
    · rename_i k
      have z : op.isShift = false := by revert k; cases op <;> decide
      have n1 := narrow_le he.2.2.1
      have n2 : (b.width h).bits ≤ w.bits := by simpa [z] using narrow_le he.2.2.2
      cases hc
      simp only [E.shows, toR_shows hs ht lo ku ku' he.1 ok.1.1.1.1 hx hx' n1, toR_shows hs ht lo ku ku' he.2.1 ok.1.1.1.2 hy hy' n2,
        val_eq (toR_at hs ku he.1 hx n1) (toR_at ht ku' he.1 hx' n1), val_eq (toR_at hs ku he.2.1 hy n2) (toR_at ht ku' he.2.1 hy' n2)]
    split at hc
    · rename_i p q hp hq
      split at hc
      · rename_i k
        cases hc
        rcases Bool.or_eq_true_iff.1 k with k | k <;> obtain rfl := beq_iff_eq.1 k <;>
          simp only [E.shows, plain, B.shows, iha he.1 ok.1.1.1.1 hi.1 hx hp, ihb he.2.1 ok.1.1.1.2 hi.2 hy hq]
      · cases hc
    · rename_i p hp _
      split at hc
      · cases hc; exact (iha he.1 ok.1.1.1.1 hi.1 hx hp :)
      · cases hc
    · cases hc
  | _ => intro _ _ _ _ _ _ hc; cases hc
theorem cond_shows {e : Expr} {v : Nat} (he : e.wf h sc = .ok ()) (ok : e.pub (h.env l) = true) (hv : e.eval s = some v) (hv' : e.eval t = some v) :
    (cond h e).shows u = (cond h e).shows u' ∧ (cond h e).eval u .bool = (cond h e).eval u' .bool := by
  simp only [Expr.pub, Bool.and_eq_true, Bool.not_eq_true'] at ok
  unfold cond
  cases k : truth h e with
  | some c => exact ⟨truth_shows hs ht lo ku ku' he ok.1 ok.2 hv k, (truth_at hs ku he hv k).1.ev.trans (truth_at ht ku' he hv' k).1.ev.symm⟩
  | none =>
    have r := toR_at (q := true) hs ku he hv (Nat.le_refl _); have r' := toR_at (q := true) ht ku' he hv' (Nat.le_refl _)
    refine ⟨by simp only [Option.getD_none, E.shows, toR_shows hs ht lo ku ku' he ok.1 hv hv' (Nat.le_refl _), val_eq r r']; rfl, ?_⟩
    exact (r.cmp (o := .ne) (y := 0) (.lit (.inl rfl) (of_ne _) (tlim_pos _)) (.inl (toR_sure (.inl rfl))) rfl rfl bit_le).ev.trans
      (r'.cmp (o := .ne) (y := 0) (.lit (.inl rfl) (of_ne _) (tlim_pos _)) (.inl (toR_sure (.inl rfl))) rfl rfl bit_le).ev.symm
end

end Threshold.Lang.Rust
