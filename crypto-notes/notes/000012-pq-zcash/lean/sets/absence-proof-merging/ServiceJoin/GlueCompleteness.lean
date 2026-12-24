import ServiceJoin.GlueSoundness
import RecursiveNode.InstanceObjects
import ServiceJoin.JoinLiveness
/-! Completeness of the gate relations (the converse of their soundness): each step of DerB has variables on which the glue text of its id holds, with the same roots at the ports. Not covered: rows of the dumps, children's provers. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Jn
open CompiledCircuits List LedgerRules.RecursiveRows Safe CachedHistory
abbrev V4 := Vars W4 U Bool
/-- g below b, then blocks of m -/
def asm (g : V4) (b m : Nat) (s : Nat → V4) : V4 := let f := fun k => if k < b then (g, k) else (s ((k - b) / m), (k - b) % m); ⟨fun k => (f k).1.w (f k).2, fun k => (f k).1.n (f k).2, fun k => (f k).1.b (f k).2⟩
def Ag (v : V4) (e m : Nat) (s : V4) : Prop := ∀ j < m, v.w (e + j) = s.w j ∧ v.n (e + j) = s.n j ∧ v.b (e + j) = s.b j
/-- listed values, a path from c on, bits β from 16 on -/
def mkV (ws : List W4) (ns : List U) (bs : List Bool) (c : Nat) (p : Path W4 Bool) (β : Nat → Bool := fun _ => false) : V4 :=
  ⟨fun j => if j < c then ws.getD j .z else (p.getD (j - c) (false, .z)).2, (ns.getD · 0), fun j => if j < c then bs.getD j false else if j < c + p.length then (p.getD (j - c) (false, .z)).1 else β (j - 16)⟩
variable {P : Par} {E : Nat → W4} {o : Ops W4} {D : Cs W4} {v : V4} (hP : P.Ok) (hE : ∀ k ≤ 8, CachedHistory.cw (val o) E k = emp o k)
local notation "hc" => CachedHistory.hc
theorem asm_at (g b m s i) : Ag (asm g b m s) (b + m * i) m (s i) := fun j l => by
  simp only [asm, show ¬ b + m * i + j < b by omega, ite_false, show b + m * i + j - b = m * i + j by omega, Nat.mul_add_div (show 0 < m by omega), Nat.div_eq_of_lt l, Nat.mul_add_mod, Nat.mod_eq_of_lt l, Nat.add_zero, and_self]
theorem asm_lo {g b m s e k t} (h : Ag g e k t) (l : e + k ≤ b) : Ag (asm g b m s) e k t := fun j z => by simp only [asm, show e + j < b by omega, ite_true]; exact h j z
theorem Ag.self {k} : Ag v 0 k v := fun _ _ => by simp
theorem Ag.pth {e m ws ns bs c p β n} (h : Ag v e m (mkV ws ns bs c p β)) (l : p.length = n) (k : c + n ≤ m) : pth v (e + c) n = p := by
  subst l; refine ext_getElem (by simp [LedgerRules.RecursiveRows.pth]) fun i _ z => ?_
  have := h (c + i) (by omega); simp [LedgerRules.RecursiveRows.pth, Nat.add_assoc, this, mkV, z]
theorem up_climb : ∀ {p x t}, CachedHistory.Up o D x p t → (val o).climb 1026 x p = t
  | [], _, _, e => e | (b, _) :: _, _, _, e => by have := up_climb e.2; cases b <;> exact this
theorem pg_gate {u w t t' f g p} (a : CachedHistory.Up o D (CachedHistory.full o u 3 0) p t) (b : CachedHistory.Up o D (CachedHistory.full o w 3 0) p t') (e : pth v 10 5 = p) (x : ∀ i < 8, f i = u i ∧ g i = w i) : pgA (val o) v f = t ∧ pgA (val o) v g = t' := by
  simp only [pgA, full_val, e, ← up_climb a, ← up_climb b, CachedHistory.full, x, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, and_self]
def z8 : Path W4 Bool := replicate 8 (false, .z)
theorem slot_gate {t u w} (s : Sl o 5 D t u w) : ∃ x, ∀ v i, Ag v (20 + 16 * i) 16 x → v.w 3 = t → (∀ c ∈ upK (val o) v (20 + 16 * i), c.2.ok = true) ∧ v.w (20 + 16 * i) = u ∧ upO (val o) v i = w := by
  have ⟨w1, _, t1, le, nt, _⟩ := ok_iff (o := o)
  have z : ∀ k k' a p q l m l' e b0 b1 b2 b3 b4 b5 pa, pa.length = 8 → let x := mkV [u, k, k', a, p, q] [l, m, l', e] [b0, b1, b2, b3, b4, b5] 8 pa; let F := fun l t k => hc o (CachedHistory.Un.c o ⟨l, t, k, b3⟩); let y := hc o (pr p q)
      (b1 = true → CachedHistory.Up o D a pa t) → ((b2 = true → b1 = true ∧ F l m k = u ∧ F l' e k' = a ∧ l' ≤ m) ∧ (b3 = false → k = k') ∧ (b3 = true → p = u ∧ q = a) ∧ (b4 = true → b1 = true ∧ p = u ∧ y = a) ∧ (b5 = true → b1 = true ∧ p = a ∧ y = u)) →
      (if b5 then q else if b4 then q else if b2 then F l e (if b3 then y else k) else if b1 then a else if b0 then u else zero o) = w → ∃ x, ∀ v i, Ag v (20 + 16 * i) 16 x → v.w 3 = t → (∀ c ∈ upK (val o) v (20 + 16 * i), c.2.ok = true) ∧ v.w (20 + 16 * i) = u ∧ upO (val o) v i = w := by
    intro k k' a p q l m l' e b0 b1 b2 b3 b4 b5 pa n x F y c ⟨c2, c3, c4, c5, c6⟩ r
    refine ⟨x, fun v i h g => ?_⟩
    have h0 := h 0 (by omega); rw [Nat.add_zero] at h0
    simp only [upK, upO, fA, map_cons, map_nil, forall_mem_cons, w1, t1, le, nt, h.pth n (Nat.le_refl _), g, h0, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega)]
    exact ⟨⟨(c2 · |>.1), (c5 · |>.1), (c6 · |>.1), (up_climb <| c ·), (c2 · |>.2.1), (c2 · |>.2.2.1), (c2 · |>.2.2.2), c3, (c4 · |>.1), (c4 · |>.2), (c5 · |>.2.1), (c5 · |>.2.2), (c6 · |>.2.1), (c6 · |>.2.2), nofun⟩, rfl, r⟩
  cases s with
  | drop => exact z u u u u u 0 0 0 0 false false false false false false z8 rfl nofun ⟨nofun, fun _ => rfl, nofun, nofun, nofun⟩ rfl
  | keep => exact z u u u u u 0 0 0 0 true false false false false false z8 rfl nofun ⟨nofun, fun _ => rfl, nofun, nofun, nofun⟩ rfl
  | take a => obtain ⟨p, n, a⟩ := a; exact z u u _ u u 0 0 0 0 false true false false false false p n (fun _ => a) ⟨nofun, fun _ => rfl, nofun, nofun, nofun⟩ rfl
  | ap l _ _ _ e a => obtain ⟨p, n, a⟩ := a; exact z _ _ _ u u _ _ _ _ false true true false false false p n (fun _ => a) ⟨fun _ => ⟨rfl, e, rfl, l⟩, fun _ => rfl, nofun, nofun, nofun⟩ rfl
  | mg l _ y _ e a => obtain ⟨p, n, a⟩ := a; subst y; exact z _ _ _ _ _ _ _ _ _ false true true true false false p n (fun _ => a) ⟨fun _ => ⟨rfl, e, rfl, l⟩, nofun, fun _ => ⟨e, rfl⟩, nofun, nofun⟩ rfl
  | ex _ a => obtain ⟨p, n, a⟩ := a; exact z u u _ u w 0 0 0 0 false true false false true false p n (fun _ => a) ⟨nofun, fun _ => rfl, nofun, fun _ => ⟨rfl, rfl, rfl⟩, nofun⟩ rfl
  | bn _ e a => obtain ⟨p, n, a⟩ := a; exact z u u _ _ w 0 0 0 0 false true false false false true p n (fun _ => a) ⟨nofun, fun _ => rfl, nofun, nofun, fun _ => ⟨rfl, rfl, e⟩⟩ rfl
def ar (b : Jn.Rg W4) : RgA W4 U := ⟨b.lo, b.x, b.t, b.ka, b.L⟩
theorem walk_gate {b n e} (w : Walk o P true D b n e) : ∃ β : Nat → Bool, ∀ (v : V4) p, (∀ j < n, v.b (p + j) = β j) → wkA (val o) v p (ar b) n = ar e := by
  induction w with
  | nil => exact ⟨fun _ => false, fun _ _ _ => rfl⟩
  | @off n _ _ i =>
    obtain ⟨β, i⟩ := i; refine ⟨fun j => j ≠ n ∧ β j, fun v p h => ?_⟩
    rw [wkA, i v p fun j l => by simp [h j (by omega), Nat.ne_of_lt l], show v.b (p + n) = false by simp [h n], show (val o).add _ ((val o).bits [false]) = _ from UInt64.add_zero _]; rfl
  | @on n _ _ _ i =>
    obtain ⟨β, i⟩ := i; refine ⟨fun j => j = n ∨ β j, fun v p h => ?_⟩
    rw [wkA, i v p fun j l => by simp [h j (by omega), Nat.ne_of_lt l], show v.b (p + n) = true by simp [h n]]; rfl
variable (o) in
def aA : Option (Jn.Rg W4) → U × RgA W4 U | none => (0, ⟨0, 0, 0, (val o).z, (val o).z⟩) | some y => (1, { ar y with L := (ar y).h1 (val o) })
/-- one lane: r is loaded, go as given; from the state before its steps to its end -/
theorem lane_gate {t n r b w a e u y} (go : Bool) (l : LoadB o 5 D t r) (k : Walk o P true D b n w) (f : Fold o D a w e) (q : y = u ∨ y = e.f.h o) : ∃ x, ∀ v i, Ag v (at_ n i) (n + 16) x →
    (v.b (at_ n i) = go ∧ ldA v (at_ n i) = ar r ∧ v.w (at_ n i) = u) ∧ (inA (val o) v n i = (aA o a, ar b) → v.n 9 = 1 → dvT (val o) E v = t → enA (val o) v n i = ar e ∧ dvO (val o) v n i = y ∧ ∀ c ∈ dvK (val o) E v n i, c.2.ok = true) := by
  have ⟨w1, n1, t1, le, nt, tt⟩ := ok_iff (o := o)
  obtain ⟨β, k⟩ := walk_gate k
  obtain ⟨ld, lp, p, n8, c1, c2⟩ : ∃ (ld lp : Bool) (p : Path W4 Bool), p.length = 8 ∧ (ld = true → (val o).climb 1026 ((val o).sel lp ((ar r).vow (val o)) ((ar r).h2 (val o))) p = t) ∧ (ld = false → r.t = r.lo) := by
    obtain ⟨-, p, x, y⟩ | ⟨-, ⟨-, p, x, y⟩ | e⟩ := l.2
    exacts [⟨true, true, p, x, fun _ => up_climb y, nofun⟩, ⟨true, false, p, x, fun _ => up_climb y, nofun⟩, ⟨false, false, z8, rfl, nofun, fun _ => e.symm⟩]
  obtain ⟨fo, f1, f2⟩ : ∃ fo : Bool, foA (val o) fo (aA o a).2 (ar w) = ar e ∧ (fo = true → (aA o a).1 = 1 ∧ (aA o a).2.ka = w.ka ∧ (aA o a).2.x ≤ (aA o a).2.t) := by
    obtain rfl | ⟨y, rfl, f1, f2, -, rfl⟩ := f
    · exact ⟨false, rfl, nofun⟩
    · exact ⟨true, by simp only [foA, ar, aA, Rg.fo, val, decide_eq_true_eq]; rfl, fun _ => ⟨rfl, f1, f2⟩⟩
  obtain ⟨wr, q⟩ : ∃ wr : Bool, (val o).sel wr ((ar e).vow (val o)) u = y := q.elim (fun q => ⟨false, q.symm⟩) fun q => ⟨true, q.symm⟩
  refine ⟨mkV [u, r.ka, r.L] [r.lo, r.x, r.t] [go, ld, lp, fo, wr] 5 p β, fun v i h => ?_⟩
  have h0 := h 0 (by omega); rw [Nat.add_zero] at h0
  have r0 : ldA v (at_ n i) = ar r := by simp only [ldA, h0, h 1 (by omega), h 2 (by omega)]; rfl
  refine ⟨⟨h0.2.2, r0, h0.1⟩, fun s one g => ?_⟩
  have md : mdA (val o) v n i = ar w := by rw [mdA, s]; exact k v _ fun j z => by rw [Nat.add_assoc, (h _ (by omega)).2.2]; simp [mkV, n8, show ¬ 16 + j < 5 by omega, show ¬ 16 + j < 13 by omega]
  have en : enA (val o) v n i = ar e := by rw [enA, s, md, (h 3 (by omega)).2.2]; exact f1
  refine ⟨en, by rw [dvO, en, (h 4 (by omega)).2.2, h0.1]; exact q, ?_⟩
  simp only [dvK, map_cons, map_nil, forall_mem_cons, w1, n1, t1, le, nt, h.pth n8 (by omega), g, r0, s, md, one, h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  exact ⟨c1, c2, fun _ => l.1, (f2 · |>.1), (f2 · |>.2.1), fun z => by split; rfl; exact (le ..).2 (f2 z).2.2, nofun⟩
include hP in
theorem lift_gate {a0} : ∀ n a ls, ls.length ≤ n → unlift o P a ls = some a0 → ∃ s : Nat → V4, ∀ v, (∀ i < n, Ag v (130 + (P.lgE + 5) * i) (P.lgE + 5) (s i)) → (∀ c ∈ (lfA (val o) P v a0 n).1, c.2.ok = true) ∧ (lfA (val o) P v a0 n).2 = a
  | 0, _, [], _, e => ⟨fun _ => mkV [] [] [] 0 [], fun _ _ => ⟨nofun, (Option.some.inj e).symm⟩⟩
  | n+1, a, [], _, e => by
    obtain ⟨s, i⟩ := lift_gate n a [] (Nat.zero_le _) e
    refine ⟨fun j => if j = n then mkV [] [] [] 0 [] else s j, fun v h => ?_⟩
    have i := i v fun j l => by simpa [Nat.ne_of_lt l] using h j (by omega)
    have b : v.b (130 + (P.lgE + 5) * n) = false := by simpa [mkV] using (h n (by omega) 0 (by omega)).2.2
    simp only [lfA, b, forall_mem_cons]; exact ⟨⟨rfl, i.1⟩, i.2⟩
  | n+1, a, l :: r, z, e => by
    obtain ⟨e1, e2, e3⟩ := ChainCircuits.unlift_cons.1 e; rw [lift_ok hP] at e2
    obtain ⟨s, i⟩ := lift_gate n _ r (by simpa using z) e3
    refine ⟨fun j => if j = n then mkV [l.rt, l.hr, l.sp] [l.e] [true] 3 l.path else s j, fun v h => ?_⟩
    have i := i v fun j l => by simpa [Nat.ne_of_lt l] using h j (by omega)
    have h := h n (by omega); simp only [ite_true] at h
    have h0 := h 0 (by omega); rw [Nat.add_zero] at h0
    simp only [lfA, lw, forall_mem_cons, h.pth e1 (by omega), h0, h 1 (by omega), h 2 (by omega), i.2, e2.2]
    exact ⟨⟨((ok_iff (o := o)).1 ..).2 fun _ => rfl, i.1⟩, e2.1.symm⟩
include hE
theorem up_gate {n0 n1 tn o0 o1 t t' u w} {start : Bool} (y) (e : o1 = n1 ∨ o1 = n0 ∨ o1 = zero o) (s : ∀ i < 8, Sl o 5 D tn (u i) (w i)) (g : Pg o 5 D u w (if start then emp o (3 + 5) else t) t') :
    ∃ v, (upR E).Holds o v y [hc o (cr (if start then n1 else o0) n1 t'), hc o (cr n0 n1 tn), hc o (cr o0 o1 t)] := by
  obtain ⟨-, -, p, n, a, b⟩ := g
  obtain ⟨b0, b2, e⟩ : ∃ b0 b2, (val o).sel b2 (val o).z ((val o).sel b0 n1 n0) = o1 := by obtain rfl | rfl | rfl := e; exacts [⟨true, false, rfl⟩, ⟨false, false, rfl⟩, ⟨false, true, rfl⟩]
  have : Nonempty V4 := ⟨mkV [] [] [] 0 []⟩
  choose! x s using fun i l => slot_gate (s i l)
  let v := asm (mkV [y, n0, n1, tn, o0, o1, t] [] [b0, start, b2] 10 p) 20 16 x
  have s := fun i l => s i l v i (asm_at _ _ _ _ _) rfl
  have q := pg_gate (v := v) a b ((asm_lo (.self (k := 20)) (Nat.le_refl _)).pth n (by omega)) fun i l => (s i l).2
  have w1 := (ok_iff (o := o)).1
  refine ⟨v, ?_, rfl, congrArg (fun z => [hc o (cr _ _ z), _, _]) q.2⟩
  simp only [upR, forall_mem_cons, forall_mem_flatMap, w1, q.1, dvT, hE 8 (Nat.le_refl _), mem_range]
  exact ⟨fun _ => e, fun _ => rfl, fun i l => (s i l).1⟩
theorem dv_gate {n c0 c1 c2 a0 a t t' u w s} (y) (e : a0 = c0 ∧ a = c1 ∧ t = c2 ∨ a0 = zero o ∧ a = zero o ∧ t = emp o (3 + 5)) (l : ∀ i < 8, LanesB o P true 5 D t n s i)
    (q : ∀ i < 8, w i = u i ∨ w i = (s i).2.f.h o) (g : Pg o 5 D u w t t') : ∃ v, (dvR E n).Holds o v y [hc o (cr a0 a t'), hc o (cr c0 c1 c2)] := by
  obtain ⟨-, -, p, n5, a1, a2⟩ := g
  obtain ⟨st, rfl, rfl, et⟩ : ∃ st, a0 = (val o).sel st (val o).z c0 ∧ a = (val o).sel st (val o).z c1 ∧ (val o).sel st (CachedHistory.cw (val o) E 8) c2 = t := by
    rw [hE 8 (Nat.le_refl _)]; obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := e; exacts [⟨false, rfl, rfl, rfl⟩, ⟨true, rfl, rfl, rfl⟩]
  have : Nonempty V4 := ⟨mkV [] [] [] 0 []⟩
  have k : ∀ i < 8, ∃ x, ∀ v, Ag v (at_ n i) (n + 16) x → v.n 9 = 1 → dvT (val o) E v = t → (∀ j, i = j + 1 → (inA (val o) v n j).1 = aA o (s j).1 ∧ enA (val o) v n j = ar (s j).2) →
      ((inA (val o) v n i).1 = aA o (s i).1 ∧ enA (val o) v n i = ar (s i).2) ∧ (v.w (at_ n i) = u i ∧ dvO (val o) v n i = w i) ∧ ∀ c ∈ dvK (val o) E v n i, c.2.ok = true := fun i z => by
    cases i with
    | zero =>
      obtain ⟨b, r, c, d⟩ := l 0 z; obtain ⟨x, h⟩ := lane_gate (E := E) (a := none) false c d (.inl rfl) (q 0 z)
      refine ⟨x, fun v g one top _ => ?_⟩; obtain ⟨⟨-, h1, h2⟩, h⟩ := h v 0 g; have h := h (by rw [inA, h1]; rfl) one top
      exact ⟨⟨by rw [b]; rfl, h.1⟩, ⟨h2, h.2.1⟩, h.2.2⟩
    | succ i =>
      obtain ⟨b, m, c, d, f⟩ := l _ z
      obtain ⟨go, r, c, e1, e2⟩ : ∃ (go : Bool) (r : _), LoadB o 5 D t r ∧ (s (i+1)).1 = (if go then (s i).1 else some (s i).2) ∧ b = if go then (s i).2 else r :=
        c.elim (fun c => ⟨true, ⟨0, 0, 0, t, t⟩, fresh (UInt64.le_refl _) rfl, c⟩) fun c => ⟨false, b, c.2, c.1, rfl⟩
      obtain ⟨x, h⟩ := lane_gate (E := E) go c d f (q _ z)
      refine ⟨x, fun v g one top ih => ?_⟩; obtain ⟨⟨h0, h1, h2⟩, h⟩ := h v _ g; obtain ⟨i1, i2⟩ := ih i rfl
      have j : inA (val o) v n (i+1) = (aA o (s (i+1)).1, ar b) := by
        rw [enA, mdA] at i2; rw [inA, i2, i1, h0, h1, one, e1, e2]; cases go <;> rfl
      have h := h j one top
      exact ⟨⟨by rw [j], h.1⟩, ⟨h2, h.2.1⟩, h.2.2⟩
  choose! x k using k
  let v := asm (mkV [y, y, y, y, c0, c1, c2] (replicate 10 1) [st, st] 10 p) 20 (n + 16) x
  have k := fun i l => k i l v (asm_at _ _ _ _ _) rfl et
  have m : ∀ i < 8, ∀ j, i = j + 1 → _ := fun i => by
    induction i with | zero => exact fun _ => nofun | succ i ih => rintro z _ ⟨⟩; exact (k i (by omega) (ih (by omega))).1
  have q := pg_gate (v := v) a1 a2 ((asm_lo (.self (k := 20)) (Nat.le_refl _)).pth n5 (by omega)) fun i l => (k i l (m i l)).2.1
  have ⟨w1, n1, _⟩ := ok_iff (o := o)
  refine ⟨v, ?_, rfl, congrArg (fun z => [hc o (cr _ _ z), _]) q.2⟩
  simp only [dvR, forall_mem_cons, forall_mem_flatMap, w1, n1, q.1, mem_range]
  exact ⟨fun _ => et.symm, fun _ => rfl, fun i l => (k i l (m i l)).2.2⟩
omit hE in
theorem pws_of {hr} {ports : Rows W4} {l : Nat → List U} {x : Nat → Bool} {p : Nat → Path W4 Bool} (n : ports.length = 8) (h : ∀ j r, ports[j]? = some r → Ag v (10 + 12 * j) 12 (mkV [r.w (val o) 0] (r.n (val o) 0 :: 0 :: 0 :: l j) [r.b (val o) 0, false, false, x j] 4 (p j))) :
    hr :: pws (val o) v = CompiledCircuits.wordsQuad (val o) hr ports := by
  rw [show ports = (range 8).map fun j => ports.getD j ⟨[], [], [], []⟩ from ext_getElem (by simp [n]) fun i a _ => by simp [a], CompiledCircuits.wordsQuad, flatMap_map, pws]
  refine congrArg _ (flatMap_congr fun j m => ?_)
  have a : j < ports.length := n ▸ mem_range.1 m; have h := h j _ (getElem?_eq_getElem a); have h0 := h 0 (by omega); rw [Nat.add_zero] at h0
  simp only [h0, h 1 (by omega), h 2 (by omega), getD_eq_getElem _ _ a]; rfl
omit hE in
theorem full8 {f g : Nat → W4} (x : ∀ i < 8, f i = g i) : CachedHistory.full o f 3 0 = CachedHistory.full o g 3 0 := by simp only [CachedHistory.full, x, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT]
include hP
theorem hv_gate {n e rt hr sp a0 ls f} {R : Nat → U → W4 → W4 → Prop} (y) (l : ls.length ≤ n) (k : unlift o P (ancOf (val o) P e rt hr sp) ls = some a0) (s : ∀ j < 4, HvL o D (R j) e (f j)) (z : ∀ j, 4 ≤ j → f j = zero o) :
    ∃ v u : V4, (hvR P E n).Holds o v y [hc o (cr a0 (ancOf (val o) P e rt hr sp) (tr o 5 f)), (hR true).out (val o) u] ∧ u.w 0 = hr ∧ ∀ j, u.b j = true → j < 4 ∧ R j (u.n j) (u.w (1 + j)) (u.w (1 + (j + 4))) := by
  obtain ⟨x, k⟩ := lift_gate hP n _ _ l k
  have : Nonempty W4 := ⟨y⟩
  choose! be ex l lo i out s using fun j c => show ∃ (be ex : Bool) (l lo : U) (i x : W4), (be = true → R j lo i x) ∧ (ex = false → l = lo) ∧ (val o).sel be ((val o).sel ex (prA (val o) (sgA (val o) l lo i) (sgA (val o) l e x)) (sgA (val o) l e x)) (val o).z = f j by
    obtain q | ⟨_, _, _, _, r, -, q | ⟨q, q'⟩⟩ := s j c
    exacts [⟨false, false, 0, 0, y, y, nofun, fun _ => rfl, q.symm⟩, ⟨true, true, _, _, _, _, fun _ => r, nofun, q.symm⟩, ⟨true, false, _, _, _, _, fun _ => r, fun _ => q, q'.symm⟩]
  let u : V4 := ⟨fun j => if j = 0 then hr else if j < 5 then i (j - 1) else out (j - 5), lo, fun j => j < 4 ∧ be j⟩
  have u1 : ∀ j < 4, u.w (1 + j) = i j ∧ u.w (1 + (j + 4)) = out j ∧ u.b j = be j := fun j c => by interval_cases j <;> simp [u]
  let v := asm (asm (mkV [y, hr, rt, sp, a0, y, y, y, y, (val o).z] [0, e] [] 10 []) 10 12 fun j => mkV [u.w (1 + j)] [lo j, 0, 0, l j] [u.b j, false, false, ex j] 4 []) 130 (P.lgE + 5) x
  have k := k v fun i _ => asm_at _ _ _ _ _
  have g : ∀ j < 8, Ag v (10 + 12 * j) 12 _ := fun j c => asm_lo (asm_at _ _ _ _ j) (by omega)
  have g0 : ∀ j < 8, v.w (10 + 12 * j) = u.w (1 + j) ∧ v.n (10 + 12 * j) = lo j ∧ v.b (10 + 12 * j) = u.b j := fun j c => g j c 0 (by omega)
  have g3 : ∀ j < 8, v.n (10 + 12 * j + 3) = l j ∧ v.b (10 + 12 * j + 3) = ex j := fun j c => (g j c 3 (by omega)).2
  have ⟨w1, n1, _, _, nt, _⟩ := ok_iff (o := o)
  refine ⟨v, u, ⟨?_, rfl, ?_⟩, rfl, fun j b => ?_⟩
  · simp only [hvR, hvK, forall_mem_cons, forall_mem_append, forall_mem_map, w1, n1, nt, mem_range]
    exact ⟨fun _ => k.2, fun _ => rfl, fun j c => by simp only [g0 j (by omega), g3 j (by omega)]; exact (s j c).2.1, k.1⟩
  · simp only [hvR]
    rw [full_val, pad_val hE _ _ (Nat.le_refl _), pws_of (ports := (range 8).map (frow u)) (l := fun j => [l j]) (x := ex) (p := fun _ => []) rfl fun j r c => ?_, full8 (g := f) fun j c => ?_]; rfl
    · simp only [hvF]; split
      · next d => simp only [g0 j c, g0 (j + 4) (by omega), g3 j c, u1 j d]; exact (s j d).2.2
      · rw [z j (by omega)]; split <;> rfl
    · have a := (List.getElem?_eq_some_iff.1 c).1; simp only [length_map, length_range] at a
      rw [getElem?_map, getElem?_range a] at c; cases c; exact g j a
  · have c := of_decide_eq_true b; rw [(u1 j c.1).1, (u1 j c.1).2.1]; exact ⟨c.1, (s j c.1).1 c.2⟩
theorem hs_gate {n e rt hr sp a0 ls f} {ports : Rows W4} (y) (l : ls.length ≤ n) (k : unlift o P (ancOf (val o) P e rt hr sp) ls = some a0) (n8 : ports.length = 8)
    (s : ∀ j < 8, ∃ r, ports[j]? = some r ∧ f j = if r.b (val o) 0 then hc o ((CachedHistory.port o e false r).c o) else zero o) :
    ∃ v, (hsR P E false n).Holds o v y [hc o (cr a0 (ancOf (val o) P e rt hr sp) (tr o 5 f)), o.H 1040 (CompiledCircuits.wordsQuad (val o) hr ports)] := by
  obtain ⟨x, k⟩ := lift_gate hP n _ _ l k
  let v := asm (asm (mkV [y, hr, rt, sp, a0] [0, e] [] 10 []) 10 12 fun j => let r := ports[j]?.getD ⟨[], [], [], []⟩; mkV [r.w (val o) 0] [r.n (val o) 0, 0, 0] [r.b (val o) 0, false, false, false] 4 []) 130 (P.lgE + 5) x
  have k := k v fun i _ => asm_at _ _ _ _ _
  have g : ∀ j < 8, Ag v (10 + 12 * j) 12 _ := fun j c => asm_lo (asm_at _ _ _ _ j) (by omega)
  refine ⟨v, forall_mem_cons.2 ⟨((ok_iff (o := o)).1 ..).2 fun _ => k.2, k.1⟩, rfl, ?_⟩
  simp only [hsR]
  rw [full_val, pad_val hE _ _ (Nat.le_refl _), pws_of (l := fun _ => []) (x := fun _ => false) (p := fun _ => []) n8 fun j r c => ?_, full8 (g := f) fun j c => ?_]; rfl
  · obtain ⟨r, a, b⟩ := s j c; have := g j c 0 (by omega); rw [a, Nat.add_zero] at this; simp only [hsF, this, b]; rfl
  · have := g j (n8 ▸ (List.getElem?_eq_some_iff.1 c).1); rwa [c] at this
omit hE in
theorem val_gate {o0 o1 t a e ls} {ports : Rows W4} (y x hr) (l : ls.length ≤ 1) (k : unlift o P a ls = some o1) (n8 : ports.length = 8)
    (s : ∀ r ∈ ports, r.b (val o) 0 = true → ∃ lo, lo ≤ r.n (val o) 0 ∧ Under o 5 D ⟨lo, e, r.w (val o) 0, false⟩ t) :
    ∃ v, (valR P).Holds o v y [o.H DomainTagNumber.it [x, a], hc o (cr o0 o1 t), o.H 1041 (x :: a :: (val o).n e :: (CompiledCircuits.wordsQuad (val o) hr ports).tail)] := by
  obtain ⟨z, k⟩ := lift_gate hP 1 _ _ l k
  choose! lo p s using fun r m => show ∃ lo, ∃ p : Path W4 Bool, p.length = 8 ∧ (r.b (val o) 0 = true → lo ≤ r.n (val o) 0 ∧ (val o).climb 1026 (hc o ((un lo e (r.w (val o) 0)).c o)) p = t) from
    if b : _ then let ⟨lo, a, _, p, c, d⟩ := s r m b; ⟨lo, p, c, fun _ => ⟨a, up_climb d⟩⟩ else ⟨0, z8, rfl, fun c => (b c).elim⟩
  let q : Nat → LedgerRules.ChainCircuits.Row W4 U Bool := fun j => ports[j]?.getD ⟨[], [], [], []⟩
  let v := asm (asm (mkV [y, x, a, y, o0, o1, t] [0, e] [] 10 []) 10 12 fun j => let r := q j; mkV [r.w (val o) 0] [r.n (val o) 0, 0, 0, lo r, e] [r.b (val o) 0, false, false, false] 4 (p r)) 130 (P.lgE + 5) z
  have k := k v fun i _ => asm_at _ _ _ _ _
  have g : ∀ j < 8, Ag v (10 + 12 * j) 12 _ := fun j c => asm_lo (asm_at _ _ _ _ j) (by omega)
  have ⟨w1, n1, t1, le, _⟩ := ok_iff (o := o)
  refine ⟨v, ?_, rfl, ?_⟩
  · simp only [valR, poK, cons_append, forall_mem_cons, forall_mem_append, forall_mem_flatMap, w1, n1, t1, le, mem_range]
    refine ⟨fun _ => k.2, k.1, fun j c => ?_⟩
    have s := s (q j) (by simp [q, n8, c]); have h := g j c; have h0 := h 0 (by omega); rw [Nat.add_zero] at h0
    simp only [h.pth s.1 (Nat.le_refl _), h0, (h 3 (by omega)).2.1, (h 4 (by omega)).2.1]
    exact ⟨fun b => (s.2 b).2, fun _ => rfl, fun b => (s.2 b).1, nofun⟩
  · rw [← pws_of (v := v) (l := fun j => [lo (q j), e]) (x := fun _ => false) (p := fun j => p (q j)) n8 fun j r c => by
      have := g j (n8 ▸ (List.getElem?_eq_some_iff.1 c).1); rwa [← show q j = r by simp only [q, c]; rfl]]; rfl
omit hP hE
variable (o P E D) (d K K' a b n : Nat) in
/-- a tree of i assignments on which the glue texts hold (a, b lifts in hs, hv; n values a lane), roots linked through the ports, with rows for the children -/
inductive GD : Nat → W4 → Prop
  | hs {v y r hr} {ports rs : Rows W4} : (hsR P E false a).Holds o v y [r, o.H 1040 (CompiledCircuits.wordsQuad (val o) hr ports)] → ports.length = 8 → rs.length = K' → P.ok (innerQuad (val o) P true d hr ports rs) = true → GD 1 r
  | hv {v y r} {u : V4} {m : Nat → Nat} : (hvR P E b).Holds o v y [r, (hR true).out (val o) u] → m 0 + m 1 + m 2 + m 3 ≤ K → (∀ j, u.b j = true → j < 4 ∧ SrvR o d D (u.n j) (u.w (1 + j)) (m j) (u.w 0) (u.w (1 + (j + 4)))) → GD 1 r
  | up {i j v y r p q} : (upR E).Holds o v y [r, p, q] → GD i p → GD j q → GD (i + j + 1) r
  | dv {i v y r p} : (dvR E n).Holds o v y [r, p] → GD i p → GD (i + 1) r
variable {d K K' L L' a b n i k : Nat} {r : W4}
theorem DerB.opn (h : DerB o P true d 5 D K K' L L' n i k r) : ∃ x y z, r = hc o (cr x y z) := by
  cases h with
  | hs h => generalize 1 = i at h; cases h <;> exact ⟨_, _, _, rfl⟩
  | _ => exact ⟨_, _, _, rfl⟩
include hP hE in
/-- Completeness of the gate relations -/
theorem DerB.gate (la : L' ≤ a) (lb : L ≤ b) (h : DerB o P true d 5 D K K' L L' n i k r) : GD P E o D d K K' a b n i r := by
  induction h with
  | hs h =>
    have z : ∀ {i r}, CachedHistory.DerB o P true d 5 D K' L' i r → 0 < i := fun h => by cases h <;> omega
    generalize e1 : 1 = i at h; revert e1
    induction h with
    | hs n8 m c _ _ l _ u g => intro; obtain ⟨_, x⟩ := hs_gate hP hE .z (Nat.le_trans l la) u n8 fun j q => (g j q).imp fun _ w => ⟨w.1, w.2.2⟩; exact .hs x n8 m c
    | up a => have := z a; omega
  | hv _ l _ u m s z => obtain ⟨_, _, x, e, y⟩ := hv_gate hP hE .z (Nat.le_trans l lb) u s z; exact .hv x m (e ▸ y)
  | up _ _ _ _ e s g _ x y => obtain ⟨_, z⟩ := up_gate (start := false) hE .z e s g; exact .up z x y
  | dv h e l w g _ x =>
    obtain ⟨rfl, -⟩ | e := e
    · obtain ⟨_, z⟩ := dv_gate hE .z (.inl ⟨rfl, rfl, rfl⟩) l (fun i q => (w i q).imp_right (·.2)) g; exact .dv z x
    · obtain ⟨_, _, _, rfl⟩ := h.opn; obtain ⟨_, z⟩ := dv_gate hE .z (.inr e) l (fun i q => (w i q).imp_right (·.2)) g; exact .dv z x
include hP hE in
/-- with pay_live: val's glue holds over such a tree, on V's anchor, index and ports -/
theorem ValB.gate (la : L' ≤ a) (lb : L ≤ b) {c e ports} (n8 : ports.length = 8) (y x hr) : ValB o P true d 5 D K K' L L' n c e ports →
    ∃ i r v, GD P E o D d K K' a b n i r ∧ (valR P).Holds o v y [o.H DomainTagNumber.it [x, c], r, o.H 1041 (x :: c :: (val o).n e :: (CompiledCircuits.wordsQuad (val o) hr ports).tail)] :=
  fun ⟨_, _, _, _, h, _, s⟩ => let ⟨v, z⟩ := val_gate hP y x hr (ls := []) (Nat.zero_le _) rfl n8 s; ⟨_, _, v, h.gate hP hE la lb, z⟩
end LedgerRules.ChainCircuits.Jn
#print axioms LedgerRules.ChainCircuits.Jn.ValB.gate
#print axioms LedgerRules.ChainCircuits.Jn.DerB.gate
#print axioms LedgerRules.ChainCircuits.Jn.val_gate
