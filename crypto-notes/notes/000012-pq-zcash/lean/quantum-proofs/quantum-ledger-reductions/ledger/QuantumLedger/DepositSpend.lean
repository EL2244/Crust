import QuantumLedger.MintingChain
/-! A deposit and a spend of its change at real widths, for every matrix; c = true: slot 0 of the spend shows the name of
the other output. The hash H is a toy that copies parts of its input: the last 64 bits, a window, one inherited bit and the first bits. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option exponentiation.threshold 600
set_option maxRecDepth 4000
noncomputable section
namespace BindingLedger.Spend
open Par BindingLedger.RealWidths
open BindingLedger.Mint (rd rd_lt rd_ge tags rd_bl tie tie_y bt)
irreducible_def H (s : Str) (i : ℕ) : Bool :=
  if i < 64 then rd s i else s.getD (if i < 120 then i + 448 else if i = 455 ∨ i = 504 then 504 else i - 120) false
abbrev D : Free 8 := { Mint.D with H := H, tins := fun r => r.1.map fun _ => ⟨1, by decide⟩ }
def hc (c : Cl 8) : BitVec 512 := win 512 0 (H (enc 0 c))
theorem hc_bit (c) {i} (h : i < 512) : (hc c).getLsbD i = H (enc 0 c) i := by
  simp only [hc, win_def, BitVec.getLsbD_ofNat, Nat.testBit_ofBits, h, decide_true, Bool.true_and, dif_pos, zero_add]
theorem tl (c) {i} (h : i < 64) : (hc c).getLsbD i = rd (enc 0 c) i := by rw [hc_bit _ (by omega), H_def, if_pos h]
theorem rd8 (l t i) : rd (l ++ nb 8 t) (8 + i) = rd l i := by rw [← rd_ge l (nb 8 t), nb, bl_len]
theorem hd0 {n} (x : BitVec n) (l) {i} (h : i < n) : (bl x ++ l).getD i false = x.getLsbD i := by
  rw [List.getD_append _ _ _ _ (by rwa [bl_len]), List.getD_eq_getElem _ _ (by rwa [bl_len]), BitVec.getLsbD_eq_getElem h]; simp [bl]
theorem hd1 {n} (x : BitVec n) (l i) : (bl x ++ l).getD (n + i) false = l.getD i false := by
  rw [List.getD_append_right _ _ _ _ (by rw [bl_len]; omega), bl_len, Nat.add_sub_cancel_left]
theorem bt_bit {x y : BitVec 512} (e : bt x = bt y) (i) (h : i < 254) : x.getLsbD (i + 1) = y.getLsbD (i + 1) := by
  have : x.toNat % 2 ^ 255 / 2 = y.toNat % 2 ^ 255 / 2 := by simp only [bt, nmf_def, BitVec.toNat_setWidth] at e; omega
  have := congrArg (·.testBit i) this
  simp only [← Nat.testBit_succ, Nat.testBit_mod_two_pow, show i.succ < 255 by omega, decide_true, Bool.true_and] at this
  exact this
theorem nm_bit {x y} (e : bt (hc (.nm x)) = bt (hc (.nm y))) (i) (h : i < 135) : x.getLsbD i = y.getLsbD i := by
  have k : ∀ x, (hc (.nm x)).getLsbD (119 + i + 1) = x.getLsbD i := fun x => by
    rw [hc_bit _ (by omega), H_def, if_neg (by omega), if_neg (by omega), if_neg (by omega), show 119 + i + 1 - 120 = i by omega]
    exact hd0 _ _ (by omega)
  rw [← k, ← k, bt_bit e _ (by omega)]
theorem num {a b : Cl 8} {x x' f f'} (p : (body 0 a).2 = x ++ nb 56 f) (p' : (body 0 b).2 = x' ++ nb 56 f')
    (e : ∀ k < 56, (hc a).getLsbD (8 + k) = (hc b).getLsbD (8 + k)) : f % 2 ^ 56 = f' % 2 ^ 56 := by
  have k : ∀ {a x f}, (body 0 a).2 = x ++ nb 56 f → ∀ i < 56, (hc a).getLsbD (8 + (55 - i)) = (BitVec.ofNat 56 f).getLsbD i :=
    fun p i hi => by
      rw [tl _ (by omega), enc, p, rd8,
        rd_lt _ _ (by rw [nb, bl_len]; omega), nb, rd_bl _ (by omega)]; congr 1; omega
  exact (on_inj _ _ _).1 (BitVec.eq_of_getLsbD_eq fun i hi => by rw [← k p i hi, ← k p' i hi, e _ (by omega)])
theorem mark (t x y) {i} (h : i = 455 ∨ i = 504) : (hc (.nd false t x y)).getLsbD i = x.getLsbD 504 := by
  rw [hc_bit _ (by omega), H_def, if_neg (by omega), if_neg (by omega), if_pos h]
  simp only [enc, body, List.append_assoc]; exact hd0 _ _ (by omega)
variable (α : Fin 16 → G)
abbrev P := D.par α
def A : (P α).Acct := ⟨⟨[], by decide⟩, 0, fun _ => 0, fun _ => 0, fun _ => (), fun _ => (), 0⟩
def rc : BitVec 256 := (A α).rcm0 0
def v (b : Bool) (j : ℕ) : ℕ := bif b then (if j = 0 then 9 else 3) else if j = 0 then 6 else 2
def r1 : (P α).Req := ⟨2, -13, ⟨[true], by decide⟩, 0, 10, 1, 5, fun _ => none, fun _ => .pay ((A α).ak 0) ((A α).N 0) () 3 (rc α) () ()⟩
def r : Bool → (P α).Req
  | true => r1 α
  | false => ⟨2, 0, ⟨[], by decide⟩, 0, 7, 1, 5, fun i => if i = 1 then some ⟨0, rc α, 9, (r1 α).a (A α), 0⟩ else none,
      fun _ => .pay ((A α).ak 0) ((A α).N 0) () 2 (rc α) () ()⟩
def op (b : Bool) (j : ℕ) : (P α).Opening := (A α).op ⟨0, rc α, v b j, (r α b).a (A α), j⟩
def cmc (b : Bool) (j : ℕ) : Cl 8 := (P α).ccall (op α b j).op (op α b j).a j
def nfc (j f : ℕ) : Cl 8 := .nf (op α true j).kx (op α true j).cm f
def l (b : Bool) : ℕ := bif b then 0 else 1
def yc (c b : Bool) (i : ℕ) : Cl 8 := bif b then .dm (.ofNat _ i) 0 else if i = 1 then nfc α 0 0 else bif c then nfc α 1 0 else .dm (.ofNat _ 2) 0
def f (c b : Bool) : (P α).Form := { (r α b).form (A α) 0 (l b) 1 with nf0 := fun i => (P α).name (hc (yc α c b i)) }
def q (c b : Bool) : (P α).Ports := { (r α b).ports (A α) 0 (l b) 1 0 0 0 0 with y0 := fun i => hc (yc α c b i) }
def it (c b : Bool) : (P α).Item := (⟨l b, f α c b⟩, q α c b)
def V (c : Bool) : View (P α) := ⟨2, [it α false true, it α c false], 1, fun _ => A α, [(0, r α true), (0, r α false)],
  [op α true 0, op α true 1]⟩
irreducible_def lv : Bool → ℕ → BitVec 512 := fun t => nleaf (chain (bif t then [it α false true] else []))
irreducible_def pth : List (Bool × BitVec 512) := path (P α) false (lv α true) 0 39 0
def w (b : Bool) : (P α).Wit := ⟨⟨[], by decide⟩, 0, 0, 0, 0, (r α b).w, 1, 5, fun _ => (P α).rv (rc α), v b, fun i =>
  if b = false ∧ i = 1 then ⟨true, 0, 0, rc α, 9, (r1 α).a (A α), 0, 0, 0, pth α, fun _ => ⟨0, 0, 0, 0, []⟩⟩
  else ⟨false, 0, 0, 0, 0, 0, 0, 0, .ofNat _ (bif b then i else 2), [], fun _ => ⟨0, 0, 0, 0, []⟩⟩⟩
def ndc (t : Bool) (e p : ℕ) : Cl 8 := .nd false (e + 1) ((P α).tn false (lv α t) e (2 * p)) ((P α).tn false (lv α t) e (2 * p + 1))
/-- The calls that give names, and all listed calls. -/
def Nm (c : Cl 8) : Prop := (∃ i < 3, ∃ g < 2, c = .dm (.ofNat _ i) g) ∨ ∃ j < 2, ∃ g < 2 ^ 10, c = nfc α j g
def Cn (c : Cl 8) : Prop := Nm α c ∨ (∃ b, ∃ j < 2, c = cmc α b j) ∨ (∃ t, ∃ e < 39, c = ndc α t e 0) ∨
  c ∈ [.vk (A α).vk, .kd (hc (.vk (A α).vk)) 0, .ak 0 (A α).kd, .pin .nk 0, .pin .ow (rc α)]
theorem n2 (b) : (r α b).n = 2 := by cases b <;> rfl
theorem ixl (b) : (P α).ix (l b) = 0 := (by decide : ∀ b, (l b - 512) / 2 ^ 15 = 0) b
theorem pbl (b) : (P α).pb (l b) = false := (by decide : ∀ b, decide ((l b - 512) / 2 ^ 15 < (l b + 4096 - 1) / 2 ^ 15) = false) b
theorem v51 (b j) : v b j < 2 ^ 51 := by unfold v; cases b <;> split_ifs <;> decide
theorem leaf (c b j) (h : j < 2) : Leaf.call (it α c b, j) = cmc α b j := by cases b <;> interval_cases j <;> rfl
theorem tie' (c b) : Tie (f α c b) (q α c b) := tie_y (tie _ (n2 α b) _ _ _ _ _ _ _ _) _
theorem cms : (f α false true).cms = [(op α true 0).cm, (op α true 1).cm] := (tie' α false true).outs
theorem lv0 (p) : lv α false p = 0 := by rw [lv_def]; rfl
theorem lv1 (p) : lv α true p = if p = 0 then lf (op α true 0).cm 0 else if p = 1 then lf (op α true 1).cm 0 else 0 := by
  by_cases c : 0 = p / 536870912
  · have : p % 536870912 = p := by omega
    rcases p with _ | _ | p <;> simp [lv_def, nleaf, notes, era, cms, it, l, ← c, this]
  · rw [if_neg (by omega), if_neg (by omega)]; simp [lv_def, nleaf, notes, era, c, it, l]
theorem flat (t) : ∀ d p, t = false ∨ 2 ≤ p → (P α).tn false (lv α t) d p = (P α).tn false (lv α false) d 0
  | 0, p, h => by cases t; exacts [(lv0 α _).trans (lv0 α _).symm, by rw [tn, tn, lv0, lv1, if_neg (by simp at h; omega), if_neg (by simp at h; omega)]]
  | d + 1, p, h => by rw [tn, tn, flat t d (2 * p) (h.imp_right (by omega)), flat t d (2 * p + 1) (h.imp_right (by omega)), flat false d (2 * 0 + 1) (.inl rfl)]
theorem cnd (t e p) (h : e < 39) : Cn α (ndc α t e p) := .inr (.inr (.inl (by
  cases p with
  | zero => exact ⟨t, e, h, rfl⟩
  | succ p => exact ⟨false, e, h, by rw [ndc, ndc, flat _ _ _ _ (by omega), flat _ t _ _ (by omega), flat _ false e (2 * 0 + 1) (.inl rfl)]⟩)))
theorem lf504 (c β) : (lf c β).getLsbD 504 = true := by
  have := c.isLt
  rw [lf, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
theorem m504 (t) : ∀ d, ((P α).tn false (lv α t) d 0).getLsbD 504 = t
  | 0 => by cases t; exacts [by rw [tn, lv0]; rfl, by rw [tn, lv1, if_pos rfl, lf504]]
  | d + 1 => (mark _ _ _ (.inr rfl)).trans (m504 t d)
variable {α}
theorem cm_eq {b j b' j'} (h : j < 2) (h' : j' < 2) (e : ∀ k < 56, (hc (cmc α b j)).getLsbD (8 + k) = (hc (cmc α b' j')).getLsbD (8 + k)) :
    b = b' ∧ j = j' := by
  have p : ∀ b j, ∃ x, (body 0 (cmc α b j)).2 = x ++ nb 56 ((v b j + (P α).vpad ((P α).rv (rc α))) % 2 ^ 51) := fun b j =>
    ⟨_, by simp only [cmc, ccall, body, ow, ← List.append_assoc]; rfl⟩
  have := num (p b j).choose_spec (p b' j').choose_spec e
  cases b <;> cases b' <;> interval_cases j <;> interval_cases j' <;> simp only [v, cond, if_true, one_ne_zero, if_false] at this <;>
    first | exact ⟨rfl, rfl⟩ | omega
theorem Cn.eq {a b} (x : Cn α a) (y : Cn α b) (e : ∀ i < 135, (hc a).getLsbD i = (hc b).getLsbD i)
    (m : Nm α a ∨ (hc a).getLsbD 455 = (hc b).getLsbD 455) : a = b := by
  have t := fun x y => tags (a := a) (b := b) x y fun i hi => by rw [← tl _ (by omega), ← tl _ (by omega), e _ (by omega)]
  have n := fun x x' f f' p p' => num (a := a) (b := b) (x := x) (x' := x') (f := f) (f' := f') p p' fun k hk => e _ (by omega)
  simp only [Cn, List.mem_cons, List.not_mem_nil, or_false] at x y
  rcases x with (⟨i, hi, g, hg, rfl⟩ | ⟨i, hi, g, hg, rfl⟩) | ⟨i, g, hg, rfl⟩ | ⟨i, g, hg, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;>
    rcases y with (⟨i', hi', g', hg', rfl⟩ | ⟨i', hi', g', hg', rfl⟩) | ⟨i', g', hg', rfl⟩ | ⟨i', g', hg', rfl⟩ | rfl | rfl | rfl | rfl | rfl <;>
    simp only [body, nfc, cmc, ndc, ccall, tnum] at t <;> (try omega)
  · have k : ∀ s g, ∀ j < 2, (hc (.dm s g)).getLsbD (120 + j) = s.getLsbD j := fun s g j hj => by
      rw [hc_bit _ (by omega), H_def, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
      simp only [enc, body, List.append_assoc]; exact hd0 _ _ (by omega)
    have := n _ _ g g' (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
    rw [show g = g' by omega, (by decide : ∀ i < 3, ∀ i' < 3, (∀ j < 2, (BitVec.ofNat 256 i).getLsbD j = (BitVec.ofNat 256 i').getLsbD j) →
      i = i') i hi i' hi' fun j hj => by rw [← k _ g j hj, ← k _ g' j hj, e _ (by omega)]]
  · have k : ∀ i g, ∀ j < 56, (hc (nfc α i g)).getLsbD (64 + j) = (hc (cmc α true i)).getLsbD (8 + j) := fun i g j hj => by
      rw [hc_bit _ (by omega), H_def, if_neg (by omega), if_pos (by omega), show 64 + j + 448 = 256 + (248 + (8 + j)) by omega]
      simp only [nfc, enc, body, List.append_assoc]
      rw [hd1, hd1, hd0 _ _ (by omega), show (op α true i).cm = (hc (cmc α true i)).setWidth 456 from rfl, BitVec.getLsbD_setWidth,
        decide_eq_true (by omega), Bool.true_and]
    have p : ∀ i g, ∃ x, (body 0 (nfc α i g)).2 = x ++ nb 56 g := fun i g => ⟨_, by simp only [nfc, body, ← List.append_assoc]; rfl⟩
    have := n _ _ _ _ (p _ _).choose_spec (p _ _).choose_spec
    rw [show g = g' by omega, (cm_eq hi hi' fun j hj => by rw [← k _ g j hj, ← k _ g' j hj, e _ (by omega)]).2]
  · obtain ⟨rfl, rfl⟩ := cm_eq hg hg' fun k hk => e _ (by omega); rfl
  · have k : ∀ t d i, i < 17 → (hc (ndc α t d 0)).getLsbD i = rd (nb 8 (d + 1) ++ ([false] ++ nb 8 23)) i := fun t d i h => by
      rw [tl _ (by omega)]
      simp only [ndc, enc, body, List.append_assoc]
      rw [rd_lt, rd_lt] <;> simp [nb, bl_len] <;> omega
    have m := m.resolve_left (by rintro (⟨_, _, _, _, c⟩ | ⟨_, _, _, _, c⟩) <;> cases c)
    rw [ndc, ndc, mark _ _ _ (.inl rfl), mark _ _ _ (.inl rfl), m504, m504] at m
    rw [m, (by decide +kernel : ∀ d < 39, ∀ d' < 39, (∀ i < 17, rd (nb 8 (d + 1) ++ ([false] ++ nb 8 23)) i =
      rd (nb 8 (d' + 1) ++ ([false] ++ nb 8 23)) i) → d = d') g hg g' hg' fun j h => by rw [← k i _ j h, ← k i' _ j h, e _ (by omega)]]
  all_goals rfl
abbrev All (α : Fin 16 → G) (C : List (Cl 8)) : Prop := ∀ c ∈ C, Cn α c
theorem app {C D} (a : All α C) (b : All α D) : All α (C ++ D) := fun c h => (List.mem_append.1 h).elim (a c) (b c)
theorem All.nc {C} (h : All α C) : NC (P α) C := fun a ha b hb e =>
  have k : ∀ i < 456, (hc a).getLsbD i = (hc b).getLsbD i := fun i hi => by
    simpa only [hc, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] using congrArg (BitVec.getLsbD · i) e
  (h a ha).eq (h b hb) (fun i hi => k i (by omega)) (.inr (k _ (by omega)))
theorem Nm.eq {a b} (x : Nm α a) (y : Nm α b) (e : (P α).name (hc a) = (P α).name (hc b)) : a = b :=
  Cn.eq (.inl x) (.inl y) (nm_bit e) (.inl x)
theorem All.rng {C} (h : All α C) : AllIn (P := P α) C := fun c hc => by
  have := h c hc
  simp only [Cn, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with (⟨i, hi, g, hg, rfl⟩ | ⟨i, hi, g, hg, rfl⟩) | ⟨i, g, hg, rfl⟩ | ⟨i, g, hg, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  exacts [show g < 2 ^ 10 by omega, hg, ⟨((P α).fmt_lt _).le, show g < 256 by omega, msk_lt _ _⟩, show g + 1 ≤ 10 + 29 + 28 by omega,
    trivial, trivial, trivial, trivial, trivial]
variable (α)
theorem nyc (c b i) (h : i < 2) : Nm α (yc α c b i) := by
  cases b
  · interval_cases i
    · cases c; exacts [.inl ⟨2, by omega, 0, two_pos, rfl⟩, .inr ⟨1, one_lt_two, 0, by norm_num, rfl⟩]
    · exact .inr ⟨0, two_pos, 0, by norm_num, rfl⟩
  · exact .inl ⟨i, by omega, 0, two_pos, rfl⟩
theorem ctree (t) : ∀ d p, d ≤ 39 → All α ((P α).tcalls false (lv α t) d p)
  | 0, _, _ => nofun
  | d + 1, p, h => List.forall_mem_cons.2 ⟨cnd α t d p h, app (ctree t d _ (by omega)) (ctree t d _ (by omega))⟩
theorem cpath : ∀ k d, d + k ≤ 39 → All α ((P α).pcalls false d ((P α).tn false (lv α true) d 0) (path (P α) false (lv α true) d k 0))
  | 0, _, _ => nofun
  | k + 1, d, h => List.forall_mem_cons.2 ⟨cnd α true d 0 (by omega), cpath k (d + 1) (by omega)⟩
theorem cop (j) (h : j < 2) : All α (op α true j).calls := by
  simp only [All, Opening.calls, List.forall_mem_cons]
  exact ⟨.inr (.inr (.inr (.tail _ (.tail _ (.head _))))), .inr (.inl ⟨true, j, h, rfl⟩), .inr (.inr (.inr (.tail _ (.tail _ (.tail _ (.head _)))))),
    .inr (.inr (.inr (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), nofun⟩
theorem ckey : All α ((P α).kcalls (A α).vk 0) :=
  List.forall_mem_cons.2 ⟨.inr (.inr (.inr (.head _))), List.forall_mem_singleton.2 (.inr (.inr (.inr (.tail _ (.head _)))))⟩
theorem lf0 : (P α).leaf ((w α false).op 1).cm 0 = (P α).tn false (lv α true) 0 0 := by rw [tn, lv1, if_pos rfl]; rfl
theorem cw (b c b') : All α ((w α b).calls (f α c b')) := by
  rw [Wit.calls, show (f α c b').sd.n = 2 from n2 α b']
  refine app (ckey α) (List.forall_mem_flatMap.2 fun i hi => ?_)
  have hi := List.mem_range.1 hi
  rw [Wit.inCalls, show (f α c b').l = l b' from rfl, ixl, List.range_zero, List.filter_nil, List.flatMap_nil, List.append_nil]
  by_cases k : b = false ∧ i = 1
  · obtain ⟨rfl, rfl⟩ := k
    refine app (List.forall_mem_cons.2 ⟨.inl (.inr ⟨0, two_pos, 0, by norm_num, rfl⟩), List.forall_mem_singleton.2
      (.inl (.inr ⟨0, two_pos, 1, by norm_num, rfl⟩))⟩) (app (cop α 0 two_pos) ?_)
    rw [show ((w α false).ins 1).β = 0 from rfl, lf0, show ((w α false).ins 1).path = pth α from rfl, pth_def]
    exact cpath α 39 0 le_rfl
  · simp only [Wit.ycall, w, if_neg k, Bool.false_eq_true, if_false, List.append_nil, List.forall_mem_cons]
    have : (bif b then i else 2) < 3 := by cases b; exacts [(by decide : 2 < 3), hi.trans (by decide)]
    exact ⟨.inl (.inl ⟨_, this, 0, two_pos, rfl⟩), .inl (.inl ⟨_, this, 1, one_lt_two, rfl⟩), nofun⟩
theorem ccm {Z} (h : ∀ y ∈ Z, ∃ c b, y = it α c b) : All α (cmCalls Z) := List.forall_mem_map.2 fun ⟨y, j⟩ hz => by
  obtain ⟨m, j2⟩ := mem_leaves.1 hz
  obtain ⟨c, b, rfl⟩ := h _ m
  have j2 : j < 2 := j2.trans_eq (n2 α b)
  exact .inr (.inl ⟨b, j, j2, leaf α c b j j2⟩)
theorem chs (t b) : All α (hcalls (chain (bif t then [it α false true] else [])) ((P α).ix (l b))) := by
  rw [hcalls, ixl, List.range_zero, List.flatMap_nil, List.append_nil, ← lv_def]; exact ctree α t _ _ le_rfl
theorem its (c) : ∀ y ∈ (V α c).items, ∃ c b, y = it α c b := fun y h => by rcases List.mem_pair.1 h with rfl | rfl <;> exact ⟨_, _, rfl⟩
theorem up' (c b) : upto (V α c).items (l b) = bif !b then [it α false true] else [] := by cases b <;> simp [upto, V, it, l]
theorem cnamed (c) : ∀ o ∈ (V α c).named, ∃ j < 2, o = op α true j := fun o h => by
  rcases List.mem_pair.1 h with rfl | rfl; exacts [⟨0, two_pos, rfl⟩, ⟨1, one_lt_two, rfl⟩]
theorem wide (c) : All α (V α c).wide := by
  refine app (app (app (fun z h => ?_) (ccm α (its α c))) fun z h => ?_) fun z h => ?_ <;> obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c', b, rfl⟩ := its α c y hy
    rw [show (it α c' b).1.f.l = l b from rfl, ← chain_upto, up'] at h
    exact chs α _ b z h
  · exact ckey α z h
  · obtain ⟨j, hj, rfl⟩ := cnamed α c x hx
    exact app (cop α j hj) (List.forall_mem_map.2 fun g hg => .inl (.inr ⟨j, hj, g, List.mem_range.1 hg, rfl⟩)) z h
theorem y1 (c b i) : (q α c b).y1 i = 0 := if_neg (by rw [pbl]; decide)
theorem short (c) : NS (P α) (V α c).short := by
  have cls : ∀ z ∈ (V α c).short, (∃ b, z = .tx ((r α b).sd (A α))) ∨ (∃ b, z = (r α b).acall (A α)) ∨ z = .nm 0 ∨ ∃ d, Nm α d ∧ z = .nm (hc d) := by
    intro z h
    simp only [View.short, List.mem_append, List.mem_flatMap, tieCalls, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (⟨x, hx, h⟩ | ⟨x, hx, h⟩) | ⟨x, hx, h⟩
    · obtain ⟨c, b, rfl⟩ := its α c x hx
      rcases h with (rfl | rfl) | ⟨i, hi, rfl | rfl⟩
      exacts [.inl ⟨b, rfl⟩, .inr (.inl ⟨b, rfl⟩), .inr (.inr (.inr ⟨_, nyc α c b i ((List.mem_range.1 hi).trans_eq (n2 α b)), rfl⟩)),
        .inr (.inr (.inl (congrArg _ (y1 α c b i))))]
    · rcases List.mem_pair.1 hx with rfl | rfl <;> exact h.imp (⟨_, ·⟩) (.inl ⟨_, ·⟩)
    · obtain ⟨j, hj, rfl⟩ := cnamed α c x hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
      exact .inr (.inr (.inr ⟨nfc α j g, .inr ⟨j, hj, g, List.mem_range.1 hg, rfl⟩, rfl⟩))
  have z : ∀ d, Nm α d → bt (hc (.nm (hc d))) ≠ bt (hc (.nm 0)) := fun d n e => by
    have := nm_bit e 4 (by omega)
    rw [tl _ (by omega), enc, rd_lt _ _ (by rw [nb, bl_len]; omega)] at this
    rcases n with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp only [nfc, body] at this <;> exact absurd this (by decide)
  intro a ha b hb e
  have k := bt_bit (x := hc a) (y := hc b) e
  have t := fun x y => tags (a := a) (b := b) x y fun i hi => by rw [← tl _ (by omega), ← tl _ (by omega), k _ (by omega)]
  rcases cls a ha with ⟨x, rfl⟩ | ⟨x, rfl⟩ | rfl | ⟨x, n, rfl⟩ <;> rcases cls b hb with ⟨y, rfl⟩ | ⟨y, rfl⟩ | rfl | ⟨y, n', rfl⟩ <;>
    simp only [body, Req.acall] at t <;> (try omega)
  · have u : ∀ b, (hc (.tx ((r α b).sd (A α)))).getLsbD (7 + 1) = b := fun b => by
      rw [tl _ (by omega), enc, show 7 + 1 = 8 + 0 from rfl, rd8]
      have : ((r α b).sd (A α)).ents.flatMap bl ++ ((r α b).sd (A α)).rest.1 = bl (0 : BitVec 8) ++ bif b then [true] else [] := by
        cases b <;> rfl
      simp only [body, this]
      rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, rd_lt] <;> cases b <;> decide
    rw [← u x, k 7 (by omega), u y]
  · have u : ∀ b, (hc ((r α b).acall (A α))).getLsbD (14 + 1) = (!b ^^ ((P α).sb ((P α).ky .pl 0).1 1).getLsbD 504) := fun b => by
      rw [tl _ (by omega), enc, show 14 + 1 = 8 + 7 from rfl, rd8]
      simp only [Req.acall, body, ow, Plan.B, Req.plan, n2, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
        List.map_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc]
      rw [rd_lt _ _ (by rw [bl_len]; omega), rd_bl _ (by omega), BitVec.getLsbD_xor]
      cases b
      exacts [congrArg (· ^^ _) (lf504 _ _), congrArg (· ^^ _) (BitVec.getLsbD_zero (w := 512) (i := 504))]
    have := (u x).symm.trans ((k 14 (by omega)).trans (u y))
    rw [Bool.not_inj (Bool.xor_left_inj.1 this)]
  exacts [rfl, absurd e.symm (z y n'), absurd e (z x n), by rw [n.eq n' e]]
theorem ok (b) : (r α b).Ok := by
  cases b
  · refine ⟨le_rfl, (by decide : 2 ≤ 16), (by decide : 1 ≤ 7), (by decide : 7 < 2 ^ 51), (by decide : 5 < 2 ^ 56), (by decide : 0 < 2 ^ 51),
      fun i _ z h => ?_, fun _ _ => (by decide : 2 < 2 ^ 51), rfl⟩
    simp only [r] at h; split_ifs at h; cases h
    exact ⟨(by decide : 9 < 2 ^ 51), ((P α).fmt_lt _).le, (by decide : 0 < 256)⟩
  · exact ⟨le_rfl, (by decide : 2 ≤ 16), (by decide : 1 ≤ 10), (by decide : 10 < 2 ^ 51), (by decide : 5 < 2 ^ 56), (by decide : 13 < 2 ^ 51),
      nofun, fun _ _ => (by decide : 3 < 2 ^ 51), rfl⟩
theorem clean (c) : (V α c).Clean := by
  have n : ∀ c b, (f α c b).sd.n = 2 := fun _ => n2 α
  have fl : ∀ c b, (f α c b).l = l b := fun _ _ => rfl
  have er : ∀ b, (P α).era (l b) = 0 := (by decide : ∀ b, l b / 2 ^ 15 = 0)
  refine ⟨⟨by simp [V, View.ch, it, l], by simp [V, View.ch, it, l], fun x h => ?_, ?_, fun t => ?_⟩, ⟨List.nodup_singleton _, fun x h z => ?_⟩,
    fun x h => ?_, fun x h => ?_, fun x h => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    obtain ⟨c, b, rfl⟩ := its α c y hy
    exact ⟨le_rfl, Nat.lt_add_of_pos_right (by decide : 0 < 4096), one_pos, (by decide : 1 < 2 ^ 51), (ok α b).fmt _,
      fun _ _ _ => if_neg (by rw [pbl]; decide), (congrArg (· + 1) (er b)).trans_lt (by decide : 1 < 2 ^ 10),
      ⟨128, rfl, (ixl α b).trans_le (Nat.zero_le _)⟩, rfl⟩
  · have ne : ∀ c b i c' b' i', i < 2 → i' < 2 → yc α c b i ≠ yc α c' b' i' → (f α c b).nf0 i ≠ (f α c' b').nf0 i' :=
      fun c b i c' b' i' h h' x e => x ((nyc α c b i h).eq (nyc α c' b' i' h') e)
    have d : nfc α 1 0 ≠ nfc α 0 0 := fun e => absurd (cm_eq (α := α) one_lt_two two_pos fun k hk => by
      simpa only [BitVec.getLsbD_setWidth, show 8 + k < 456 by omega, decide_true, Bool.true_and] using
        congrArg (BitVec.getLsbD · (8 + k)) (show (hc (cmc α true 1)).setWidth 456 = (hc (cmc α true 0)).setWidth 456 from (Call.nf.inj e).2.1)).2
      one_ne_zero
    simp only [V, View.ch, it, chain, slots, Mined.slots, n, List.range_succ, Passes, Mined.slot, filed, fl, ixl, pbl, er, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.range_zero, List.nil_append, List.cons_append, List.append_nil, List.pairwise_cons,
      List.forall_mem_cons, if_true, true_and, Bool.false_eq_true, false_and, not_false_iff, and_true, List.not_mem_nil, false_imp_iff,
      implies_true, List.Pairwise.nil]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> refine ne _ _ _ _ _ _ (by omega) (by omega) ?_ <;> cases c <;>
      first | exact d | exact fun e => absurd (Call.dm.inj e).1 (by decide) | nofun
  · exact le_trans ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _) (by decide : 2 + (2 + 0) ≤ 2 ^ 14)
  · rcases List.mem_pair.1 h with rfl | rfl
    exacts [List.cons_ne_nil _ _, absurd (show (0 : ℤ) < 0 from z) (by decide)]
  · obtain ⟨c, b, rfl⟩ := its α c x h; exact tie' α c b
  · rcases List.mem_pair.1 h with rfl | rfl; exacts [ok α true, ok α false]
  · obtain ⟨j, hj, rfl⟩ := cnamed α c x h
    exact ⟨v51 true j, ((P α).fmt_lt _).le, show j < 256 by omega⟩
/-- The label of form b. -/
def LB (c b : Bool) : (P α).Label := ⟨onto (chain (bif !b then [it α false true] else [])) (f α c b), q α c b, bif !b then [it α false true] else [], True⟩
theorem lb (c c' b) : (V α c).label (it α c' b) = LB α c' b := by
  rw [View.label, stmt, show (it α c' b).1.f.l = l b from rfl, ← chain_upto, up']; rfl
theorem rel (b) : Rel (LB α false b).x (q α false b) (w α b) := by
  have re : ∀ {i}, ((w α b).ins i).real = true → b = false ∧ i = 1 := fun h => by_contra fun c => by simp [w, c] at h
  have n : (LB α false b).x.f.sd.n = 2 := n2 α b
  have ix : (P α).ix (LB α false b).x.f.l = 0 := ixl α b
  refine ⟨fun i _ x => ?_, fun i hi => ?_, fun i _ => (y1 α _ b i).trans (if_neg fun h => absurd ((pbl α b).symm.trans h) Bool.false_ne_true).symm,
    fun i _ x => ?_, fun i _ x => ?_, fun _ _ _ _ _ h => absurd (ix ▸ h) (Nat.not_lt_zero _), fun j hj => ?_, by cases b <;> rfl, le_rfl,
    by cases b; exacts [(ok α false).cap, (ok α true).cap], (ok α b).wlt, (by decide : ∀ b, l b ≤ 5) b, (by decide : 5 < 2 ^ 56), by cases b <;> rfl,
    by cases b <;> rfl, rfl, rfl, fun i _ x => ?_⟩
  · obtain ⟨rfl, rfl⟩ := re x
    rw [show ((w α false).ins 1).β = 0 from rfl, lf0, show ((w α false).ins 1).path = pth α from rfl, pth_def, climb_path, path_length,
      zero_add, Nat.zero_div, lv_def]
    exact ⟨(by decide : 0 < 2 ^ 12), rfl, rfl⟩
  · rw [ix]; rw [n] at hi; cases b <;> interval_cases i <;> rfl
  · simp only [w] at x ⊢; split_ifs at x ⊢; rfl
  · obtain ⟨rfl, rfl⟩ := re x; exact (clean α false).fits _ List.mem_cons_self
  · rw [n] at hj; refine and_assoc.1 ⟨?_, v51 b j⟩; cases b <;> interval_cases j <;> exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := re x; rfl
theorem spends : ((w α false).ins 1).real = true ∧ ((w α false).op 1).cm = (f α false true).cm0 := ⟨rfl, rfl⟩
theorem clb (c b) : All α (LB α c b).calls := app (chs α _ b) (ccm α fun y h => by
  cases b; exacts [⟨_, _, List.mem_singleton.1 h⟩, nomatch h])
theorem leaf_ne {W : Type} {P : Par W} {Ω : P.Omega} {Z q i z} (h : Ω.leaf Z q i = some z) : Ω.c q i ≠ P.zero := fun e => by
  have := List.find?_some h
  exact P.leaf_ne _ _ ((@of_decide_eq_true _ (_) this).trans e)
/-- Every form has a valid word, including the one that shows a foreign name. -/
theorem val (c b) : Val (LB α c b) (w α b).omega := by
  have v : Val (LB α false b) (w α b).omega := by_contra fun n =>
    let ⟨x, hx, y, hy, _, _, ne, e⟩ := invalid_col (l := LB α false b) (rel α b) n
    ne ((app (cw α b false b) (clb α false b)).nc x hx y hy e)
  refine v.imp (fun n p => n ⟨⟨trivial, p.1.2, p.1.3, p.1.4, rfl, p.1.6⟩, p.2⟩) fun v =>
    ⟨v.tag, v.there, v.opens, fun i hi z h => ?_, v.y1, v.gap, v.tv, v.chg, v.fee, v.cap, v.wlt, v.last, v.bal⟩
  refine Eq.trans ?_ (v.y0 i hi z h)
  cases b
  · have hi : i < 2 := hi
    interval_cases i
    · exact absurd ((P α).wxor_cancel _ _) (leaf_ne h)
    · rfl
  · rfl
/-- On a matrix that binds, the word of the deposit is not valid for the spend. -/
theorem not_val (bd : (P α).Bind) (c) : ¬ Val (LB α c false) (w α true).omega := fun v => by
  have v := v.resolve_left fun n => n ⟨lb α c c false ▸ (clean α c).sound (List.mem_cons_of_mem _ List.mem_cons_self), fun r => r (by
    refine List.pairwise_pair.2 fun e => absurd (cm_eq (α := α) (b := true) (b' := true) two_pos one_lt_two fun k hk => ?_).2 zero_ne_one
    simpa only [BitVec.getLsbD_setWidth, show 8 + k < 456 by omega, decide_true, Bool.true_and] using
      congrArg (BitVec.getLsbD · (8 + k)) (show (hc (cmc α true 0)).setWidth 456 = (hc (cmc α true 1)).setWidth 456 from e))⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (v.there 1 one_lt_two fun e => (P α).leaf_ne _ _ (((P α).wxor_cancel _ _).symm.trans e))
  have t : (P α).tg .ow (rc α) = (P α).tg .ow 0 := by
    rcases List.mem_pair.1 (List.mem_of_find?_eq_some hz) with rfl | rfl <;> exact (v.opens 1 one_lt_two _ hz).tag
  have k : ∀ x, (hc (.pin .ow x)).getLsbD 123 = x.getLsbD 3 := fun x => by
    rw [hc_bit _ (by omega), H_def, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [enc, body, List.append_assoc]; exact hd0 _ _ (by omega)
  have := (k _).symm.trans ((congrArg (BitVec.getLsbD · 123) ((P α).pin_h _ _ _ t (bd _ _ _ t))).trans (k _))
  rw [show rc α = (hc (.ch 0 (hc (.en ⟨[], by decide⟩)))).setWidth 256 from rfl, BitVec.getLsbD_setWidth, tl _ (by omega), enc,
    rd_lt _ _ (by rw [nb, bl_len]; omega)] at this
  exact absurd this (by decide : ¬ (decide (3 < 256) && rd (nb 8 18) 3) = (0 : BitVec 256).getLsbD 3)
end BindingLedger.Spend
