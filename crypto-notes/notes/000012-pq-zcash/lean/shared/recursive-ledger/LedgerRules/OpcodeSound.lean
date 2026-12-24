import LedgerRules.BlockFacts
/-! Rows => terms: one lemma for each opcode, the fold, the check. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits
open TowerField RowChecker Leaf
/-- the forms y have the values x, and the flagged ones are bits -/
def Val (w : Nat → K) (y : List (Kv × Bool)) (x : List K) : Prop := y.map (ev w ·.1) = x ∧ ∀ e ∈ y, e.2 = true → Bit (ev w e.1)
variable {w : Nat → K}
theorem Val.one {f b a} (h : ev w f = a) (k : b = true → Bit a) : Val w [(f, b)] [a] := ⟨by simp [h], by simpa [h] using k⟩
theorem Val.cons {f b a y x} (h : ev w f = a) (k : b = true → Bit a) (t : Val w y x) : Val w ((f, b) :: y) (a :: x) :=
  ⟨by rw [List.map_cons, t.1, h], List.forall_mem_cons.2 ⟨h ▸ k, t.2⟩⟩
theorem Val.get {y x} (h : Val w y x) (i) : ev w (y.getD i ([], false)).1 = x.getD i 0 ∧ ((y.getD i ([], false)).2 = true → Bit (x.getD i 0)) := by
  obtain ⟨rfl, k⟩ := h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases e : y[i]? with
  | none => simp
  | some a => exact ⟨rfl, k a (List.mem_of_getElem? e)⟩
theorem Val.cols (c) : Val w (cols c 4) (d4 w c).l := ⟨by simp [CompiledCircuits.cols, List.range_succ, d4, D.l], by simp [CompiledCircuits.cols]⟩
theorem Val.app {a b x y} (h : Val w a x) (k : Val w b y) : Val w (a ++ b) (x ++ y) := ⟨by rw [List.map_append, h.1, k.1], List.forall_mem_append.2 ⟨h.2, k.2⟩⟩
theorem Bit.xor {a b} (h : Bit a) (k : Bit b) : Bit (a ^^^ b) := by rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> simp [Bit]
theorem Val.xor : ∀ {y x}, Val w y x → ev w ((y.map (·.1)).foldr add []) = x.foldr (· ^^^ ·) 0 ∧ (y.all (·.2) = true → Bit (x.foldr (· ^^^ ·) 0))
  | [], _, ⟨rfl, _⟩ => ⟨rfl, fun _ => .inl rfl⟩
  | e :: l, _, ⟨rfl, k⟩ => by
    have := Val.xor (y := l) ⟨rfl, fun a m => k a (.tail _ m)⟩
    simp only [List.map_cons, List.foldr_cons, ev_add, this.1, List.all_cons, Bool.and_eq_true, true_and]
    exact fun b => (k e (.head _) b.1).xor (this.2 b.2)
theorem Bit.not {a} (h : Bit a) : 1 ^^^ a = bitK (a ≠ 1) := by rcases h with rfl | rfl <;> decide
theorem isz_ok {a i f : K} (h : kmul a i = 1 ^^^ f) (k : kmul a f = 0#64) : f = bitK (a = 0) := by
  by_cases e : a = 0
  · subst e; exact (xz.1 ((zero_kmul i).symm.trans h)).symm
  · rw [decide_eq_false e]; exact ((kmul_eq_zero _ _).1 k).resolve_left e
theorem d4_blk (b o) : d4 (blk w b) o = d4 w (256 * b + o) := rfl
theorem d4_dg {c o} {x : List K} (h : ∀ i < 4, w (c + i) = x.getD (o + i) 0) : d4 w c = dg x o := D.ext (h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega)) (h 3 (by omega))
variable {Lg : Calls} {c : Cf} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) (X : Nat → List K → List K) {L : Lay} {cap : Nat}
  (one : w 168 = 1#64) (bk : ∀ b < cap, BK Lg (blk w b))
/-- the variables as the assignment gives them -/
def Lay.env (L : Lay) (w : Nat → K) (c : Cf) (X : Nat → List K → List K) : Env := ⟨fun i => ev w (L.var i), c, X⟩
include hL one bk
theorem symb_sound (r o) {y x} (h : Val w y x) (ok : (symb L cap r o y).ok = true) (rows : ∀ q ∈ (symb L cap r o y).rows, Holds w q) :
    Val w (symb L cap r o y).val (sem (L.env w c X) o x) := by
  have G : ∀ i, ev w ((y.map (·.1)).getD i []) = x.getD i 0 := fun i => by rw [← (h.get i).1]; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases y[i]? <;> rfl
  have B := fun i => (h.get i).2
  have M : (y.map (·.1)).map (ev w) = x := by rw [← h.1, List.map_map]; rfl
  have o1 : ∀ a, kmul 1 a = a := one_kmul
  cases o <;> simp only [symb, sem, Lay.env, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_range, holds_wire, holds_eq, holds_mul, holds_prs, ev_vr, ev_add, ev_scl, ev_ck one, ev_cons, ev_nil, G,
      Bool.and_eq_true, decide_eq_true_eq, List.not_mem_nil, false_implies, implies_true, and_true, kmul_idem, o1, BitVec.xor_zero, Bool.false_eq_true] at ok rows ⊢
  case var => exact .one rfl nofun
  case bit => exact .one (Bit.eq rows).symm fun _ => bit_bitK _
  case cst => exact .one (ev_ck one _) (by simp [Bit])
  case xor => exact .one h.xor.1 h.xor.2
  case sc => exact .one (by rw [ev_scl, G]) nofun
  case dot => exact .one (M ▸ rows) nofun
  case fdot => have u := dot_fx (w := w) (y.map (·.1)); rw [M] at u; exact .cons (rows.1.trans u.1) nofun (.cons (rows.2.1.trans u.2.1) nofun (.one (rows.2.2.trans u.2.2) nofun))
  case bits =>
    refine ⟨?_, List.forall_mem_map.2 fun j m _ => rows.2 j (List.mem_range.1 m)⟩
    rw [List.map_map]; refine List.map_congr_left fun j m => ?_
    rw [← rows.1, sum_bits _ j _ List.nodup_range fun a m => ⟨List.mem_range.1 m, rows.2 a (List.mem_range.1 m)⟩]
    rcases rows.2 j (List.mem_range.1 m) with u | u <;> simp [u, m, bitK, -List.mem_range]
  case gate => exact .one (by rw [← rows]; rcases B 1 ok with u | u <;> rw [u] <;> simp) fun b => by split; exacts [B 0 b, .inl rfl]
  case not => exact .one (by rw [ev_add, ev_ck one, G]; exact (B 0 ok).not) fun _ => bit_bitK _
  case isz => exact .one (isz_ok rows.1 rows.2) fun _ => bit_bitK _
  case tst => exact .one (tst_ok ok.2 (by rw [← rows.2.2, ← rows.1, ← rows.2.1]; exact (bk _ ok.1).2.2.2.2.2.symm)) fun _ => bit_bitK _
  case call n fl hi =>
    obtain ⟨e, ⟨t, k⟩, m⟩ := rows
    have u := call_ok hL (bk _ ok.1.1) ok.1.2 ok.2 e
    rw [show blk w (L.blk r) 166 = x.getD 0 0 from t 0 (by omega), d4_blk, d4_blk, d4_blk, d4_blk, d4_blk, d4_dg k, d4_dg (o := 5) fun i l => m i (by omega),
      d4_dg (c := 256 * L.blk r + 172) (o := 9) (x := x) fun i l => by have := m (4 + i) (by omega); rwa [← Nat.add_assoc, ← Nat.add_assoc] at this] at u
    refine .app (u.1 ▸ .cols _) ?_
    cases hi; exact ⟨rfl, nofun⟩; exact u.2 rfl ▸ .cols _
  case node fl =>
    obtain ⟨e, ⟨⟨t, k⟩, cu⟩, m⟩ := rows
    have u := node_ok hL (bk _ ok.1.1) ok.1.2 (B 5 ok.2) e
    rw [show blk w (L.blk r) 166 = x.getD 0 0 from t 0 (by omega), d4_blk, d4_blk, d4_blk, d4_blk, d4_blk, d4_blk, d4_dg k] at u
    have v : ∀ {a b}, d4 w a = d4 w b → ∀ i < 4, w (a + i) = w (b + i) := fun e i l => by
      interval_cases i; exacts [congrArg D.a e, congrArg D.b e, congrArg D.c e, congrArg D.d e]
    by_cases b : x.getD 5 0 = 1 <;> simp only [b, ite_true, ite_false] at u ⊢ <;> rw [← d4_dg cu, u.2]
    · rw [← d4_dg (w := w) (c := 256 * L.blk r + 168) (o := 10) fun i l => by rw [← m i l, v u.2 i l]; simp, ← u.1]; exact .cols _
    · rw [← d4_dg (w := w) (c := 256 * L.blk r + 172) (o := 10) fun i l => by rw [← m i l, v u.2 i l, BitVec.xor_comm (w (_ + 172 + i)), ← BitVec.xor_assoc]; simp, ← u.1]; exact .cols _
  case band => exact .one (by rw [ev_vr, ← show _ = x.getD 0 0 from rows 0 (by omega), ← show _ = x.getD 1 0 from rows 1 (by omega)]; exact (bk _ ok).2.2.2.2.2) nofun
  case bit1 => exact .one (Bit.eq (bit1_ok rows)).symm fun _ => bit_bitK _
  case dig i =>
    simp only [dot_fx, List.map_cons, List.map_nil] at rows
    obtain ⟨p, q, u, s, a⟩ := dig_ok rows.1 rows.2.1 rows.2.2.1 rows.2.2.2.1 rows.2.2.2.2
    have b := fun x (_ : true = true) => bit_bitK x
    refine .cons p.eq.symm (b _) (.cons q.eq.symm (b _) (.cons u.eq.symm (b _) (.cons ?_ (b _) (.cons ?_ (b _) (.cons ?_ (b _) (.one ?_ (b _))))))) <;> simp only [ev_add, a, s] <;>
      rcases p with p | p <;> rcases q with q | q <;> rcases u with u | u <;> simp only [p, q, u] <;> decide +kernel
  case tri fl =>
    obtain ⟨e, ⟨t, k⟩, m⟩ := rows
    have u := tri_ok hL (bk _ ok.1.1.1) ok.1.1.2 (B 13 ok.1.2) (B 14 ok.2) e
    have m0 := d4_dg (o := 5) fun i l => m i (by omega)
    have m1 := d4_dg (w := w) (c := 256 * L.blk r + 172) (o := 9) (x := x) fun i l => by have := m (4 + i) (by omega); rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
    rw [show blk w (L.blk r) 166 = x.getD 0 0 from t 0 (by omega), d4_blk, d4_blk, d4_blk, d4_blk, d4_blk, d4_blk, d4_dg k, m0, m1] at u
    refine .app (u.1 ▸ .cols _) ?_
    have v := u.2; split_ifs at v ⊢; exacts [m1 ▸ v ▸ .cols _, m0 ▸ v ▸ .cols _, d4_dg k ▸ v ▸ .cols _]
  case alu =>
    have u := alu_ok (bk _ ok.1) (B 2 ok.2) rows.1
    have e0 : w (256 * L.blk r + 188) = x.getD 0 0 := rows.2 0 (by omega)
    have e1 : w (256 * L.blk r + 189) = x.getD 1 0 := rows.2 1 (by omega)
    unfold blk at u; rw [e0, e1] at u; rw [(B 2 ok.2).eq]
    exact .cons (by simp only [ev_cons, ev_nil, o1, e0, e1, BitVec.xor_zero]; exact u.1) nofun (.cons (by rw [ev_add, ev_vr, ev_scl, G]; exact u.2.1) (fun _ => bit_bitK _) (.one (by rw [ev_vr]; exact u.2.2) nofun))
omit hL one bk
/-- every register's forms have the values of its term -/
def Inv (w : Nat → K) (ρ : Env) (R : Array Rg) : Prop := ∀ x ∈ R, Val w x.val (x.t.ev ρ)
theorem Inv.get {ρ R} (h : Inv w ρ R) (r : Nat) : Val w R[r]!.val (R[r]!.t.ev ρ) := by
  by_cases l : r < R.size
  · rw [getElem!_pos R r l]; exact h _ (Array.getElem_mem l)
  · rw [getElem!_neg R r l]; exact ⟨rfl, nofun⟩
theorem Inv.v {ρ R} (h : Inv w ρ R) (r : Nat) : ev w (R[r]!.at 0).1 = R[r]!.t.v ρ := ((h.get r).get 0).1
theorem Inv.args {ρ R} (h : Inv w ρ R) (a : List Nat) : Val w ((a.map (R[·]!)).map (·.at 0)) (((a.map (R[·]!)).map (·.t)).map (·.v ρ)) := by
  refine ⟨by simp only [List.map_map]; exact List.map_congr_left fun r _ => h.v r, ?_⟩
  simp only [List.forall_mem_map]; exact fun r _ b => h.v r ▸ ((h.get r).get 0).2 b
variable {σ : Type} {emit : σ → Rq → σ} {P : σ → Prop} (hE : ∀ s q, P (emit s q) → P s ∧ Holds w q)
include hE
theorem fold_emit : ∀ (l : List Rq) (s), P (l.foldl emit s) → P s ∧ ∀ q ∈ l, Holds w q
  | [], _, h => ⟨h, nofun⟩
  | q :: l, s, h => have a := fold_emit l _ h; have b := hE s q a.1; ⟨b.1, List.forall_mem_cons.2 ⟨b.2, a.2⟩⟩
include hL one bk
theorem step_sound (z : Sy σ) (p) (ok : (step L cap emit z p).ok = true) (e : P (step L cap emit z p).s) :
    z.ok = true ∧ P z.s ∧ (Inv w (L.env w c X) z.regs → Inv w (L.env w c X) (step L cap emit z p).regs) := by
  obtain ⟨R, b, s⟩ := z
  cases p with
  | app o a =>
    simp only [step, Bool.and_eq_true] at ok e ⊢
    have k := fold_emit hE _ _ e
    refine ⟨ok.1, k.1, fun h x m => ?_⟩
    rcases Array.mem_push.1 m with m | rfl; exact h x m
    rw [ev_ap]; exact symb_sound hL X one bk _ _ (h.args a) ok.2 k.2
  | out j r =>
    refine ⟨ok, e, fun h x m => ?_⟩
    rcases Array.mem_push.1 m with m | rfl; exact h x m
    exact .one ((h.get r).get j).1 ((h.get r).get j).2
theorem steps_sound : ∀ (l : List Op) (z : Sy σ), (l.foldl (step L cap emit) z).ok = true → P (l.foldl (step L cap emit) z).s →
    z.ok = true ∧ P z.s ∧ (Inv w (L.env w c X) z.regs → Inv w (L.env w c X) (l.foldl (step L cap emit) z).regs)
  | [], _, a, b => ⟨a, b, id⟩
  | p :: l, z, a, b => have u := steps_sound l _ a b; have v := step_sound hL X one bk hE z p u.1 u.2.1; ⟨v.1, v.2.1, u.2.2 ∘ v.2.2⟩
omit hL one bk hE in
/-- the statement s holds under ρ, with the public words and the port columns pc of w -/
def Stm.Sat (s : Stm) (ρ : Env) (w : Nat → K) (pc : List Nat) : Prop :=
  (∀ z ∈ s.zs, z.v ρ = 0) ∧ (∀ i t, s.pub[i]? = some t → w (169 + i) = t.v ρ) ∧ s.port.map (·.v ρ) = pc.map w
/-- any emitter: if the rows that it was given hold, the program's own statement holds -/
theorem run_sound (p : Prog) (s) (ok : (p.run L cap emit s).ok = true) (e : P (p.run L cap emit s).s) :
    (p.stm (p.run L cap emit s).regs).Sat (L.env w c X) w (p.port.map (·.2)) := by
  simp only [Prog.run, ← Array.foldl_toList] at ok e ⊢
  have k := fold_emit hE _ _ e
  have h := (steps_sound hL X one bk hE _ _ ok k.1).2.2 (by intro x m; simp at m)
  have k := k.2
  simp only [Prog.tail, Prog.ties, List.map_append, List.forall_mem_append, List.forall_mem_map, holds_zero, holds_eq, ev_vr, h.v] at k
  refine ⟨List.forall_mem_map.2 k.1, fun i t u => ?_, ?_⟩
  · simp only [Prog.stm, List.getElem?_map, Option.map_eq_some_iff] at u
    obtain ⟨r, u, rfl⟩ := u
    exact k.2.1 (r, 169 + i) (List.mk_add_mem_zipIdx_iff_getElem?.2 u)
  · simp only [Prog.stm, List.map_map]; exact List.map_congr_left fun x m => (k.2.2 x m).symm
omit hE
/-- the emitter that lists the rows -/
theorem emit_sound (p : Prog) (ok : (p.run L cap Array.push #[]).ok = true) (rows : ∀ q ∈ (p.run L cap Array.push #[]).s, Holds w q) :
    (p.stm (p.run L cap Array.push #[]).regs).Sat (L.env w c X) w (p.port.map (·.2)) :=
  run_sound hL X one bk (P := fun s => ∀ q ∈ s, Holds w q) (fun _ _ h => ⟨fun _ m => h _ (Array.mem_push.2 (.inl m)), h _ Array.mem_push_self⟩) p _ ok rows
theorem check_sat {R s find p} (h : check R cap s find p L = true) (rows : ∀ r ∈ R, r.Holds w) : s.Sat (L.env w c X) w (p.port.map (·.2)) := by
  simp only [check, Bool.and_eq_true, same_eq] at h
  rw [Stm.tm_inj h.2]
  refine run_sound hL X one bk (P := (· = true)) (fun s q e => ?_) p _ h.1.1 h.1.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  exact ⟨e.1, (holds_toRow q).1 (rows _ (Array.mem_of_getElem? e.2))⟩
omit one bk
/-- ROWS => TERMS, for any layout, index, program and compression function -/
theorem check_sound {R s find p} (h : check R cap s find p L = true) (one : w 168 = 1#64) (bk : ∀ b < cap, BK Lg (blk w b)) (rows : ∀ r ∈ R, r.Holds w) :
    let ρ : Env := ⟨fun i => ev w (L.var i), c, X⟩
    (∀ z ∈ s.zs, z.v ρ = 0) ∧ (∀ i t, s.pub[i]? = some t → w (169 + i) = t.v ρ) ∧ s.port.map (·.v ρ) = p.port.map fun e => w e.2 := by
  have := check_sat hL X one bk h rows
  exact ⟨this.1, this.2.1, this.2.2.trans List.map_map⟩
#print axioms emit_sound
#print axioms check_sound
end CompiledCircuits
