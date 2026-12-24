import LedgerRules.CompletedBlocks
/-! The plain layout is complete. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits
open TowerField RowChecker Leaf
variable {w : Nat → K} {ρ : Env} {off : Off} {k nv cap : Nat} {isb : Nat → Bool}
theorem good_congr {c} {z z' : Nat → K} (h : ∀ j < 200, 166 ≤ j → z j = z' j) (g : Good c off z') : Good c off z := by
  obtain ⟨⟨a, b, d⟩, e⟩ := g
  refine ⟨⟨?_, fun u l => ?_, ?_⟩, ?_⟩
  · simpa (disch := omega) only [Gate, d4, h] using a
  · rw [h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by unfold Block.inW; split <;> omega) (by unfold Block.inW; split <;> omega)]; exact b u l
  · unfold Block.AluRel Block.cin; rw [h 188, h 189, h 190, h 191, h 192] <;> first | omega | exact d
  · simpa (disch := omega) only [oOf, d4, h] using e
theorem xr {a b : K} : a ^^^ (b ^^^ a) = b ∧ a ^^^ (b ^^^ b) = a := ⟨by rw [BitVec.xor_comm b, ← BitVec.xor_assoc]; simp, by simp⟩
theorem symb_full (one : w 168 = 1#64) (r o) {y x} (h : Val w y x) (hb : ∀ j < 200, w (256 * (nv + 1 + r) + j) = fin ρ.c off (inp ρ o x) j)
    (bt : ∀ i ∈ o.bv, w (256 * i + (200 + k)) = bitK (ρ.v i = 1)) (ex : ∀ f, o = .tri f → x.getD 13 0 = 1 → x.getD 14 0 ≠ 1) (ok : (symb (L0 k nv) cap r o y).ok = true) : ∀ q ∈ (symb (L0 k nv) cap r o y).rows, Holds w q := by
  have G : ∀ i, ev w ((y.map (·.1)).getD i []) = x.getD i 0 := fun i => by rw [← (h.get i).1]; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases y[i]? <;> rfl
  have B := fun i => (h.get i).2
  have o1 : ∀ a, kmul 1 a = a := one_kmul
  have M : (y.map (·.1)).map (ev w) = x := by rw [← h.1, List.map_map]; rfl
  have F : ∀ k < 64, w (256 * (nv + 1 + r) + (100 + k)) = if o = .isz ∧ k = 1 then kinv (x.getD 0 0) else (sem ρ o x).getD k 0 := fun k l => by
    rw [hb _ (by omega), fin_in (.inl (by omega)), inp.eq_def]; dsimp only; rw [if_pos (by omega), Nat.add_sub_cancel_left]; simp only [show 100 + k = 101 ↔ k = 1 by omega]
  have f := (F 0 (by omega)).trans (if_neg fun e => absurd e.2 (by omega))
  have f1 := F 1 (by omega)
  have f2 := (F 2 (by omega)).trans (if_neg fun e => absurd e.2 (by omega))
  have hi : ∀ a i, a + i < 200 → w (256 * (nv + 1 + r) + a + i) = fin ρ.c off (inp ρ o x) (a + i) := fun a i l => Nat.add_assoc .. ▸ hb _ l
  cases o <;> simp only [symb, L0, sem, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_range, holds_wire, holds_eq, holds_mul, holds_prs, M, dot_fx, ev_vr, ev_add, ev_scl, ev_ck one, ev_cons, ev_nil, G,
      Bool.and_eq_true, decide_eq_true_eq, List.not_mem_nil, false_implies, implies_true, and_true, kmul_idem, o1, BitVec.xor_zero, Bool.false_eq_true, f, f1, f2, List.getD_cons_zero, List.getD_cons_succ, reduceCtorEq, false_and, and_self, ite_true, ite_false] at ok ⊢
  case bit => exact bt _ (.head _) ▸ bit_bitK _
  case band => exact fun i l => by rw [hi _ _ (by omega)]; interval_cases i <;> rfl
  case bit1 i => rw [bt _ (.head _)]; cases decide (ρ.v i = 1) <;> decide +kernel
  case dig i =>
    rw [F 5 (by omega), F 6 (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [List.map_cons, List.map_nil, ev_vr, sem, List.getD_cons_zero, List.getD_cons_succ, bt _ (.head _), bt _ (.tail _ (.head _)), bt _ (.tail _ (.tail _ (.head _)))]
    cases decide (ρ.v i = 1) <;> cases decide (ρ.v (i + 1) = 1) <;> cases decide (ρ.v (i + 2) = 1) <;> decide +kernel
  case tri fl =>
    refine ⟨(hb _ (by omega)).trans ?_, ⟨fun i l => ?_, fun i l => ?_⟩, fun i l => ?_⟩
    · show BitVec.ofNat 64 _ ^^^ (kmul (bitK (x.getD 13 0 = 1 ∧ x.getD 14 0 ≠ 1)) _ ^^^ kmul (bitK (x.getD 14 0 = 1)) _) = _
      rw [Nat.mod_eq_of_lt ok.1.1.2, decide_eq_decide.2 (and_iff_left_of_imp (ex _ rfl)), (B 13 ok.1.2).eq, (B 14 ok.2).eq]
    all_goals rw [hi _ _ (by omega)]; interval_cases i <;> rfl
  case bits =>
    have u : ∀ j < 64, w (256 * (nv + 1 + r) + (100 + j)) = bitK ((x.getD 0 0).getLsbD j) := fun j l => by rw [F j l]; simp [sem, l, -BitVec.getLsbD_eq_getElem]
    refine ⟨BitVec.eq_of_getLsbD_eq fun i l => ?_, fun j l => u j l ▸ bit_bitK _⟩
    rw [sum_bits (fun k => vr (256 * (nv + 1 + r) + (100 + k))) i _ List.nodup_range fun a m => ⟨List.mem_range.1 m, by rw [ev_vr, u a (List.mem_range.1 m)]; exact bit_bitK _⟩, ev_vr, u i l]
    cases (x.getD 0 0).getLsbD i <;> simp [l, bitK]
  case gate => rcases B 1 ok with u | u <;> rw [u] <;> simp
  case isz =>
    by_cases e : x.getD 0 0 = 0
    · rw [decide_eq_true e, e]; simp [bitK]
    · rw [kinv_ok e, decide_eq_false e]; simp [bitK]
  case tst j =>
    refine ⟨hb _ (by omega), hb _ (by omega), (hb _ (by omega)).trans ?_⟩
    show x.getD 0 0 &&& .twoPow 64 j = _
    rw [BitVec.and_twoPow]; cases (x.getD 0 0).getLsbD j <;> simp [bitK]
  case call n fl hi' =>
    refine ⟨(hb _ (by omega)).trans ?_, ⟨fun i l => ?_, fun i l => ?_⟩, fun i l => ?_⟩
    · show BitVec.ofNat 64 _ = _; rw [Nat.mod_eq_of_lt ok.1.2, Nat.mod_eq_of_lt ok.2]; congr 1; omega
    all_goals rw [hi _ _ (by omega)]; interval_cases i <;> rfl
  case node fl =>
    have cu : ∀ i < 4, w (256 * (nv + 1 + r) + 180 + i) = x.getD (6 + i) 0 := fun i l => by rw [hi _ _ (by omega), fin_cur (node_63 fl x) (by omega)]; interval_cases i <;> rfl
    refine ⟨(hb _ (by omega)).trans ?_, ⟨⟨fun i l => ?_, fun i l => ?_⟩, cu⟩, fun i l => ?_⟩
    · show BitVec.ofNat 64 _ ^^^ kmul (bitK (x.getD 5 0 = 1)) _ = _; rw [Nat.mod_eq_of_lt ok.1.2, (B 5 ok.2).eq]
    · rw [hi _ _ (by omega)]; interval_cases i; rfl
    · rw [hi _ _ (by omega)]; interval_cases i <;> rfl
    · rw [cu i l, hi _ _ (by omega), hi _ _ (by omega), fin_in (.inl (by omega)), fin_in (.inl (by omega))]
      by_cases e : x.getD 5 0 = 1 <;> simp only [inp, e, ite_true, ite_false] <;> interval_cases i <;> first | exact xr.1 | exact xr.2
  case alu =>
    refine ⟨?_, fun i l => by rw [hi _ _ (by omega)]; interval_cases i <;> rfl⟩
    have : Block.cin (inp ρ .alu x) = decide (x.getD 2 0 = 1) := (cw_bits _ _).1
    rw [hb _ (by omega), ← (B 2 ok.2).eq, ← this]; exact (cw_bits _ _).2.2.2
/-- the block of a register -/
def tb (ρ : Env) : Tm → Nat → K
  | .app o a => inp ρ o (a.ev ρ)
  | _ => fun _ => 0
theorem tb_good {c} (t) : Good c off (fin c off (tb ρ t)) := by cases t; exacts [idle_good rfl, idle_good rfl, inp_good .., idle_good rfl]
theorem nth_ev : ∀ (a : Tm) n, a.nth n ≠ .nil → (a.ev ρ).getD n 0 = (a.nth n).v ρ
  | .cons .., 0, _ => rfl
  | .cons _ t, n + 1, h => nth_ev t n h
  | .nil, _, h | .app .., _, h | .out .., _, h => absurd (by simp only [Tm.nth]) h
theorem ex_ok {f a} (h : (Tm.app (.tri f) a).ex = true) (p : (a.ev ρ).getD 13 0 = 1) : (a.ev ρ).getD 14 0 ≠ 1 := by
  simp only [Tm.ex] at h; split at h
  · next e => rw [nth_ev _ _ (by rw [e]; nofun), e, of_decide_eq_true h]; exact (by decide : (0 : K) ≠ 1)
  · next i _ _ _ _ d e =>
    rw [nth_ev _ _ (by rw [d]; nofun), d] at p; rw [nth_ev _ _ (by rw [e]; nofun), e]; revert p
    obtain ⟨rfl, rfl, rfl | rfl⟩ := of_decide_eq_true h <;> simp only [Tm.v, Tm.ev, sem, List.getD_cons_zero, List.getD_cons_succ] <;>
      cases decide (ρ.v i = 1) <;> cases decide (ρ.v (i + 1) = 1) <;> cases decide (ρ.v (i + 2) = 1) <;> decide
  · cases h
/-- the blocks of the registers R lie from nv + 1 on -/
def Ag (w : Nat → K) (ρ : Env) (off : Off) (nv : Nat) (R : Array Rg) : Prop := ∀ r < R.size, R[r]!.t.ex = true ∧ ∀ j < 200, w (256 * (nv + 1 + r) + j) = fin ρ.c off (tb ρ R[r]!.t) j
theorem Ag.push {R x} (h : Ag w ρ off nv (R.push x)) : Ag w ρ off nv R ∧ x.t.ex = true ∧ ∀ j < 200, w (256 * (nv + 1 + R.size) + j) = fin ρ.c off (tb ρ x.t) j :=
  ⟨fun r l => by have := h r (by rw [Array.size_push]; omega); rwa [getElem!_pos _ r (by rw [Array.size_push]; omega), Array.getElem_push_lt l, ← getElem!_pos R r l] at this,
   by have := h R.size (by simp); rwa [getElem!_pos _ _ (by simp), Array.getElem_push_eq] at this⟩
theorem push_all {P : Rq → Prop} : ∀ (l : List Rq) (s : Array Rq), (∀ q ∈ s, P q) → (∀ q ∈ l, P q) → ∀ q ∈ l.foldl Array.push s, P q
  | [], _, a, _ => a
  | x :: l, _, a, b => push_all l _ (fun q m => (Array.mem_push.1 m).elim (a q) (· ▸ b x (.head _))) fun q m => b q (.tail _ m)
def OkInv (w : Nat → K) (ρ : Env) (z : Sy (Array Rq)) : Prop := Inv w ρ z.regs ∧ ∀ q ∈ z.s, Holds w q
variable (one : w 168 = 1#64) (hv : ∀ i, w (256 * i + (200 + k)) = if isb i then bitK (ρ.v i = 1) else ρ.v i) (gd : ∀ b, Good ρ.c off (blk w b))
include one hv gd
theorem step_full (z : Sy (Array Rq)) (p : Op) (b : p.bitOk isb = true) (ok : (step (L0 k nv) cap Array.push z p).ok = true) (a : Ag w ρ off nv (step (L0 k nv) cap Array.push z p).regs) :
    z.ok = true ∧ Ag w ρ off nv z.regs ∧ (OkInv w ρ z → OkInv w ρ (step (L0 k nv) cap Array.push z p)) := by
  obtain ⟨R, _, s⟩ := z
  cases p with
  | out j r => exact ⟨ok, a.push.1, fun h => ⟨fun x m => (Array.mem_push.1 m).elim (h.1 x) (· ▸ .one ((h.1.get r).get j).1 ((h.1.get r).get j).2), h.2⟩⟩
  | app c l =>
    simp only [step, Bool.and_eq_true] at ok a ⊢
    refine ⟨ok.1, a.push.1, fun h => ?_⟩
    have bt : ∀ i ∈ c.bv, w (256 * i + (200 + k)) = bitK (ρ.v i = 1) := fun i m => by
      rw [hv, if_pos (by cases c <;> first | exact List.all_eq_true.1 b i m | cases m)]
    have bb : ∀ a, decide (bitK a = 1) = a := by decide
    have u := symb_full (off := off) one _ _ (h.1.args l) (fun j u => by rw [a.push.2.2 j u, ← ev_tup]; rfl) bt (fun f e => by subst e; rw [← ev_tup]; exact ex_ok a.push.2.1) ok.2
    have e : ∀ x, sem ((L0 k nv).env w ρ.c ρ.x) c x = sem ρ c x := fun x => by
      cases c
      case var i => simp only [Op.bitOk, Bool.not_eq_true'] at b; simp only [sem, Lay.env, L0, ev_vr, hv, b]; rfl
      case bit i | bit1 i => simp only [sem, Lay.env, L0, ev_vr, bt _ (.head _), bb]
      case dig i => simp only [sem, Lay.env, L0, ev_vr, bt _ (.head _), bt _ (.tail _ (.head _)), bt _ (.tail _ (.tail _ (.head _))), bb]
      all_goals rfl
    refine ⟨fun x m => (Array.mem_push.1 m).elim (h.1 x) fun t => ?_, push_all _ _ h.2 u⟩
    subst t; rw [ev_ap, ← e]; exact symb_sound (Lg := graph ρ.c) (fun _ _ _ _ _ _ _ x => x) ρ.x one (fun b _ => (gd b).1) _ _ (h.1.args l) ok.2 u
theorem steps_full : ∀ (l : List Op) (z : Sy (Array Rq)), (∀ p ∈ l, p.bitOk isb = true) → (l.foldl (step (L0 k nv) cap Array.push) z).ok = true → Ag w ρ off nv (l.foldl (step (L0 k nv) cap Array.push) z).regs →
    z.ok = true ∧ Ag w ρ off nv z.regs ∧ (OkInv w ρ z → OkInv w ρ (l.foldl (step (L0 k nv) cap Array.push) z))
  | [], _, _, a, b => ⟨a, b, id⟩
  | p :: l, z, c, a, b => have u := steps_full l _ (fun q m => c q (.tail _ m)) a b; have v := step_full one hv gd z p (c p (.head _)) u.1 u.2.1; ⟨v.1, v.2.1, u.2.2 ∘ v.2.2⟩
omit one hv gd in
/-- the zero terms vanish; px holds the public words -/
def Stm.Top (s : Stm) (ρ : Env) (px : Nat → K) : Prop := (∀ z ∈ s.zs, z.v ρ = 0) ∧ ∀ i t, s.pub[i]? = some t → px (169 + i) = t.v ρ
/-- all rows of the plain layout hold -/
theorem run_full (p : Prog) (b : p.ops.all (·.bitOk isb) = true) {z} (e : z = Prog.run { p with port := [] } (L0 k nv) cap Array.push #[]) (ok : z.ok = true) (a : Ag w ρ off nv z.regs)
    (s : (p.stm z.regs).Top ρ w) : OkInv w ρ z := by
  subst e; simp only [Prog.run, ← Array.foldl_toList] at ok s a ⊢
  have h := (steps_full one hv gd _ _ (fun q m => Array.all_eq_true_iff_forall_mem.1 b q (Array.mem_def.2 m)) ok a).2.2 ⟨by intro x m; simp at m, by intro x m; simp at m⟩
  refine ⟨h.1, push_all _ _ h.2 ?_⟩
  simp only [Prog.tail, Prog.ties, List.append_nil, List.forall_mem_append, List.forall_mem_map, holds_zero, holds_eq, ev_vr, h.1.v]
  refine ⟨List.forall_mem_map.1 s.1, fun ⟨r, i⟩ m => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (List.mem_zipIdx m).1
  exact s.2 i _ (by simp only [Prog.stm, List.getElem?_map, List.mk_add_mem_zipIdx_iff_getElem?.1 m]; rfl)
omit one hv gd
/-- the plain assignment; E k = values of program k, tm = terms of the registers, px = words 168..175 of block 0 -/
def w0 (c : Cf) (off : Off) (a : Adv) (E : Nat → Env) (tm : Nat → Tm) (px : Nat → K) (x : Nat) : K := let b := x / 256; let j := x % 256
  if 200 ≤ j then (if a.isb (j - 200) b then bitK ((E (j - 200)).v b = 1) else (E (j - 200)).v b) else
  fin c off (if b ≤ a.nv then fun j => if j = 167 then 0 else px j else tb (E ((b - (a.nv + 1)) / a.S)) (tm (b - (a.nv + 1)))) j
variable {c : Cf} {a : Adv} {E : Nat → Env} {tm : Nat → Tm} {px : Nat → K}
theorem w0_v (l : k < 56) (i) : w0 c off a E tm px (256 * i + (200 + k)) = if a.isb k i then bitK ((E k).v i = 1) else (E k).v i := by
  rw [w0, if_pos (by omega), show (256 * i + (200 + k)) / 256 = i by omega, show (256 * i + (200 + k)) % 256 - 200 = k by omega]
theorem w0_blk (b) {j} (l : j < 200) : w0 c off a E tm px (256 * b + j) = fin c off (if b ≤ a.nv then fun j => if j = 167 then 0 else px j else tb (E ((b - (a.nv + 1)) / a.S)) (tm (b - (a.nv + 1)))) j := by
  rw [w0, if_neg (by omega), show (256 * b + j) / 256 = b by omega, show (256 * b + j) % 256 = j by omega]
theorem w0_op (r) {j} (l : j < 200) : w0 c off a E tm px (256 * (a.nv + 1 + r) + j) = fin c off (tb (E (r / a.S)) (tm r)) j := by rw [w0_blk _ l, if_neg (by omega), Nat.add_sub_cancel_left]
theorem w0_px {j} (x : 168 ≤ j) (l : j < 176) : w0 c off a E tm px j = px j := by
  have := w0_blk (c := c) (off := off) (a := a) (E := E) (tm := tm) (px := px) 0 (j := j) (by omega)
  rwa [Nat.mul_zero, Nat.zero_add, if_pos a.nv.zero_le, fin_in (.inl (by omega)), if_neg (by omega)] at this
theorem w0_good (b) : Good c off (blk (w0 c off a E tm px) b) := good_congr (fun _ l _ => w0_blk b l) (by split; exacts [idle_good rfl, tb_good _])
end CompiledCircuits
