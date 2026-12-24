import QuantumLedger.Events
/-! Time, trees, files, openings and plans under "no collision on omega bytes". -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BindingLedger.Par
variable {W : Type} {P : Par W}

theorem NC.full {C : List P.Cl} (h : NC P C) {a b} (ha : a ∈ C) (hb : b ∈ C) (e : P.h a = P.h b) : a = b :=
  h a ha b hb (by simp only [e])

theorem NC.nf {C : List P.Cl} (h : NC P C) : NF P C := fun _ ha _ hb => h.full ha hb
theorem NF.full {C : List P.Cl} (h : NF P C) {a b} (ha : a ∈ C) (hb : b ∈ C) (e : P.h a = P.h b) : a = b := h a ha b hb e

/-! Time -/
theorem era_mono {s t : ℕ} (h : s ≤ t) : P.era s ≤ P.era t := Nat.div_le_div_right h
theorem ix_le {l t : ℕ} (h : l ≤ t) : P.ix l ≤ P.era t := Nat.div_le_div_right (by omega)
theorem ix_lt (l : ℕ) : l < (P.ix l + 1) * P.E + P.γ := by
  have := Nat.lt_mul_div_succ (l - P.γ) P.E_pos
  unfold ix; rw [mul_comm]; omega
theorem era_le {l t : ℕ} (h : t < l + P.Λ) : P.era t ≤ P.ix l + 1 := by
  have h1 := ix_lt (P := P) l
  have h2 := P.lag
  have : t / P.E < P.ix l + 2 := (Nat.div_lt_iff_lt_mul P.E_pos).mpr (by nlinarith)
  unfold era; omega
theorem era_window {l t : ℕ} (h0 : l ≤ t) (h : t < l + P.Λ) :
    P.era t = P.ix l ∨ (P.pb l = true ∧ P.era t = P.ix l + 1) := by
  have h1 := ix_le (P := P) h0
  have h2 := era_le (P := P) h
  have h3 : P.era t ≤ P.era (l + P.Λ - 1) := era_mono (by omega)
  by_cases e : P.era t = P.ix l
  · exact Or.inl e
  · exact Or.inr ⟨by simp only [pb, decide_eq_true_eq]; omega, by omega⟩
theorem lt_of_era {l t : ℕ} (h : P.era t < P.ix l) : t < l := by
  by_contra c
  have := ix_le (P := P) (not_lt.mp c); omega

/-! Trees -/
theorem descend {C : List P.Cl} (hC : NF P C) (tr : Bool) (lf : ℕ → W) (zs : List (Bool × W)) : ∀ d x p,
    P.climb tr d x zs = P.tn tr lf (d + zs.length) p → P.pcalls tr d x zs ⊆ C → P.tcalls tr lf (d + zs.length) p ⊆ C →
    ∃ q, q < (p + 1) * 2 ^ zs.length ∧ x = P.tn tr lf d q ∧ P.tcalls tr lf d q ⊆ C := by
  induction zs with
  | nil => intro d x p h _ h2; exact ⟨p, by simp, h, h2⟩
  | cons z zs ih =>
    intro d x p h h1 h2
    have e1 : d + (z :: zs).length = d + 1 + zs.length := by simp; omega
    rw [e1] at h h2
    simp only [pcalls, List.cons_subset] at h1
    obtain ⟨q, hq, h3, h4⟩ := ih (d + 1) _ p h h1.2 h2
    simp only [tcalls, List.cons_subset, List.append_subset] at h4
    have h5 := hC.full h1.1 h4.1 h3
    have hb : (p + 1) * 2 ^ (z :: zs).length = 2 * ((p + 1) * 2 ^ zs.length) := by simp [pow_succ]; ring
    unfold up at h5
    split_ifs at h5 with hp
    · exact ⟨2 * q + 1, by omega, (Call.nd.inj h5).2.2.2, h4.2.2⟩
    · exact ⟨2 * q, by omega, (Call.nd.inj h5).2.2.1, h4.2.1⟩

/-- The honest path. -/
def path (P : Par W) (tr : Bool) (lf : ℕ → W) : ℕ → ℕ → ℕ → List (Bool × W)
  | _, 0, _ => []
  | d, k+1, q => (decide (q % 2 = 1), P.tn tr lf d (if q % 2 = 1 then q - 1 else q + 1)) :: path P tr lf (d+1) k (q / 2)
theorem path_length (tr : Bool) (lf : ℕ → W) (k : ℕ) : ∀ d q, (path P tr lf d k q).length = k := by
  induction k with
  | zero => intros; rfl
  | succ k ih => intro d q; simp [path, ih]
theorem climb_path (tr : Bool) (lf : ℕ → W) (k : ℕ) : ∀ d q,
    P.climb tr d (P.tn tr lf d q) (path P tr lf d k q) = P.tn tr lf (d + k) (q / 2 ^ k) := by
  induction k with
  | zero => intro d q; simp [path, climb]
  | succ k ih =>
    intro d q
    have : P.h (P.up tr d (P.tn tr lf d q) (decide (q % 2 = 1), P.tn tr lf d (if q % 2 = 1 then q - 1 else q + 1))) =
        P.tn tr lf (d + 1) (q / 2) := by
      by_cases c : q % 2 = 1
      · simp only [up, c, decide_true, if_true, tn]
        rw [show 2 * (q / 2) = q - 1 by omega, show q - 1 + 1 = q by omega]
      · simp only [up, c, decide_false, if_false, tn, Bool.false_eq_true]
        rw [show 2 * (q / 2) = q by omega]
    simp only [path, climb, this, ih]
    rw [Nat.div_div_eq_div_mul, ← pow_succ', show d + 1 + k = d + (k + 1) by omega]

/-! Files -/
theorem srt (l : List ℕ) : (0 :: l.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) := by
  refine List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, ?_⟩
  have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b)) (fun a b c => by simp; omega) (fun a b => by simp; omega) l
  exact this.imp (by simp)
theorem no_gap (l : List ℕ) (j x : ℕ) (h1 : P.key l j < x) (h2 : x < P.key l (j + 1)) : x ∉ l := by
  intro hx
  have hs := List.pairwise_iff_getElem.mp (srt l)
  set s := 0 :: l.mergeSort (fun a b => decide (a ≤ b)) with hsd
  have hm : x ∈ s := List.mem_cons_of_mem _ (List.mem_mergeSort.mpr hx)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  unfold key at h1 h2
  rw [← hsd] at h1 h2
  by_cases c : j < s.length
  · rw [List.getD_eq_getElem _ _ c] at h1
    have ij : j < i := by
      by_contra c'
      rcases Nat.eq_or_lt_of_le (not_lt.mp c') with e | e
      · subst e; omega
      · have := hs i j hi c e; omega
    rw [List.getD_eq_getElem _ _ (by omega)] at h2
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt ij) with e | e
    · subst e; exact lt_irrefl _ h2
    · have := hs (j + 1) i (by omega) hi e; omega
  · rw [List.getD_eq_default _ _ (by omega)] at h1 h2; omega
theorem has_gap (l : List ℕ) (x : ℕ) (h0 : 0 < x) (h1 : x < P.top) (hx : x ∉ l) :
    ∃ j ≤ l.length, P.key l j < x ∧ x < P.key l (j + 1) := by
  classical
  have k0 : P.key l 0 < x := by simpa [key] using h0
  refine ⟨Nat.findGreatest (fun j => P.key l j < x) l.length, Nat.findGreatest_le _,
    Nat.findGreatest_spec (P := fun j => P.key l j < x) (Nat.zero_le _) k0, ?_⟩
  set j := Nat.findGreatest (fun j => P.key l j < x) l.length with hj
  by_cases c : j + 1 ≤ l.length
  · have a := Nat.findGreatest_is_greatest (P := fun j => P.key l j < x) (Nat.lt_succ_self j) c
    have b : P.key l (j + 1) ∈ l := by
      unfold key
      rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; omega)]
      exact List.mem_mergeSort.mp (List.getElem_mem _)
    have : P.key l (j + 1) ≠ x := fun e => hx (e ▸ b)
    simp only [Nat.succ_eq_add_one] at a; omega
  · unfold key; rw [List.getD_eq_default _ _ (by simp; omega)]; exact h1

theorem key_le (l : List ℕ) (h : ∀ y ∈ l, y ≤ P.top) (j : ℕ) : P.key l j ≤ P.top := by
  unfold key
  by_cases c : j < (0 :: l.mergeSort (fun a b => decide (a ≤ b))).length
  · rw [List.getD_eq_getElem _ _ c]
    rcases List.mem_cons.mp (List.getElem_mem c) with e | e
    exacts [e.trans_le (Nat.zero_le _), h _ (List.mem_mergeSort.mp e)]
  · rw [List.getD_eq_default _ _ (by omega)]
theorem read_sound {C : List P.Cl} (hC : NF P C) (l : List ℕ) (r : Read W) (x : ℕ) (g : r.Gap x)
    (len : r.path.length = P.dF) (e : P.climb true 0 (P.h (P.rcall r)) r.path = P.fileRoot l)
    (h1 : P.rcall r :: P.pcalls true 0 (P.h (P.rcall r)) r.path ⊆ C) (h2 : P.fileCalls l ⊆ C) : x ∉ l := by
  simp only [fileCalls, List.cons_subset, List.append_subset] at h1 h2
  obtain ⟨q, hq, h3, -⟩ := descend hC true (fun j => P.h (P.fcall l j)) r.path 0 _ 0 (by rw [zero_add, len]; exact e) h1.2
    (by rw [zero_add, len]; exact h2.1)
  rw [len] at hq
  have := Call.fl.inj (hC.full h1.1 (h2.2 (List.mem_map_of_mem (List.mem_range.mpr (by omega)))) h3)
  obtain ⟨e0, e1, e2, e3⟩ := this
  unfold Read.Gap at g
  rw [e0, e1, e2, e3] at g
  rcases g with g | g | g
  exacts [no_gap l _ x g.1 g.2, no_gap l _ x g.1 g.2, no_gap l _ x g.1 g.2]
theorem read_exists (l : List ℕ) (x : ℕ) (h0 : 0 < x) (h1 : x < P.top) (hx : x ∉ l) (fit : l.length / 3 < 2 ^ P.dF) :
    ∃ r : Read W, r.Gap x ∧ r.path.length = P.dF ∧ P.climb true 0 (P.h (P.rcall r)) r.path = P.fileRoot l ∧
      ((∀ y ∈ l, y ≤ P.top) → r.Fits P) := by
  obtain ⟨j, hj, a, b⟩ := has_gap l x h0 h1 hx
  refine ⟨⟨P.key l (3 * (j / 3)), P.key l (3 * (j / 3) + 1), P.key l (3 * (j / 3) + 2), P.key l (3 * (j / 3) + 3),
    path P true (fun j => P.h (P.fcall l j)) 0 P.dF (j / 3)⟩, ?_, path_length _ _ _ _ _, ?_,
    fun h => ⟨key_le l h _, key_le l h _, key_le l h _, key_le l h _⟩⟩
  · unfold Read.Gap
    have : j = 3 * (j / 3) ∨ j = 3 * (j / 3) + 1 ∨ j = 3 * (j / 3) + 2 := by omega
    rcases this with e | e | e <;> rw [e] at a b
    exacts [Or.inl ⟨a, b⟩, Or.inr (Or.inl ⟨a, b⟩), Or.inr (Or.inr ⟨a, b⟩)]
  · have := climb_path (P := P) true (fun j => P.h (P.fcall l j)) P.dF 0 (j / 3)
    rw [zero_add, Nat.div_eq_of_lt (a := j / 3) (lt_of_le_of_lt (Nat.div_le_div_right hj) fit)] at this
    exact this

theorem leaf_sound {C : List P.Cl} (hC : NF P C) (ch : List P.Mined) (c : P.Cm) (β : ℕ) (hβ : β < P.X)
    (zs : List (Bool × W)) (len : zs.length = P.dE + P.dN) (e : P.climb false 0 (P.leaf c β) zs = root ch)
    (h1 : P.pcalls false 0 (P.leaf c β) zs ⊆ C) (h2 : P.tcalls false (nleaf ch) (P.dE + P.dN) 0 ⊆ C) :
    c ∈ notes ch β := by
  obtain ⟨q, hq, h3, -⟩ := descend hC false (nleaf ch) zs 0 _ 0 (by rw [zero_add, len]; exact e) h1
    (by rw [zero_add, len]; exact h2)
  rw [len, zero_add, one_mul, pow_add] at hq
  have lt : q / 2 ^ P.dN < P.X := lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hq) P.X_ge
  simp only [tn, nleaf] at h3
  cases hl : (notes ch (q / 2 ^ P.dN))[q % 2 ^ P.dN]? with
  | none => rw [hl] at h3; exact absurd h3 (P.leaf_ne _ _)
  | some y =>
    rw [hl] at h3
    obtain ⟨rfl, rfl⟩ := P.leaf_inj _ _ _ _ hβ lt h3
    exact List.mem_of_getElem? hl
theorem leaf_exists (ch : List P.Mined) (c : P.Cm) (β : ℕ) (hβ : β < 2 ^ P.dE) (hc : c ∈ notes ch β)
    (fit : (notes ch β).length ≤ 2 ^ P.dN) :
    ∃ zs : List (Bool × W), zs.length = P.dE + P.dN ∧ P.climb false 0 (P.leaf c β) zs = root ch := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have p2 : 0 < 2 ^ P.dN := by positivity
  have d1 : (β * 2 ^ P.dN + i) / 2 ^ P.dN = β := by
    rw [add_comm, Nat.add_mul_div_right _ _ p2, Nat.div_eq_of_lt (by omega), zero_add]
  have d2 : (β * 2 ^ P.dN + i) % 2 ^ P.dN = i := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨path P false (nleaf ch) 0 (P.dE + P.dN) (β * 2 ^ P.dN + i), path_length _ _ _ _ _, ?_⟩
  have := climb_path (P := P) false (nleaf ch) (P.dE + P.dN) 0 (β * 2 ^ P.dN + i)
  rw [zero_add, Nat.div_eq_of_lt (by rw [pow_add]; nlinarith)] at this
  simp only [tn, nleaf, d1, d2, List.getElem?_eq_getElem hi, Option.elim] at this
  exact this

/-! Masks, openings and plans -/
theorem unm_msk {v : ℕ} (h : v < 2 ^ 51) (r : P.K) : P.unm (P.msk v r) r = v := by unfold unm msk; omega
theorem msk_unm {x : ℕ} (h : x < 2 ^ 51) (r : P.K) : P.msk (P.unm x r) r = x := by unfold unm msk; omega
theorem msk_lt (v : ℕ) (r : P.K) : P.msk v r < 2 ^ 51 := Nat.mod_lt _ (by positivity)
theorem Bind.vpad (b : P.Bind) {r r'} (e : P.tg .cv r = P.tg .cv r') : P.vpad r = P.vpad r' := by
  unfold Par.vpad; rw [b _ _ _ e]
theorem Bind.unm (b : P.Bind) {r r'} (e : P.tg .cv r = P.tg .cv r') (x) : P.unm x r = P.unm x r' := by
  unfold Par.unm; rw [b.vpad e]
theorem Opening.opens (o : P.Opening) : Opens o.op o.nk o.rcm := ⟨rfl, P.nxor_cancel _ _, rfl⟩
/-- Under BIND the ports of a note fix the values of rcs and rv, and the names. -/
theorem Opens.same (b : P.Bind) {op : P.Op} {nk rcm nk' rcm'} (h : Opens op nk rcm) (h' : Opens op nk' rcm') :
    P.rcs rcm = P.rcs rcm' ∧ P.rv rcm = P.rv rcm' ∧ P.yf nk rcm = P.yf nk' rcm' := by
  have e := b _ _ _ (h.tag.symm.trans h'.tag)
  have e1 : P.rcs rcm = P.rcs rcm' := congrArg Prod.fst e
  have e2 : P.nks nk = P.nks nk' := congrArg Prod.fst (b _ _ _ (h.N.symm.trans (e1 ▸ h'.N)))
  exact ⟨e1, congrArg Prod.snd e, by funext c f; simp only [yf, kx, e1, e2]⟩
theorem ccall_inj {op op' : P.Op} {a j a' j'} (e : P.ccall op a j = P.ccall op' a' j') : op = op' ∧ a = a' ∧ j = j' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := Call.cm.inj e
  cases op; cases op'; simp_all
theorem same_ak (b : P.Bind) {o o' : P.Opening} (e : o.op = o'.op) : o.ak = o'.ak := by
  have ea := congrArg (fun z : P.Op => P.wxor z.ow.2.1 (P.pa (P.rcs o'.rcm)).1) e
  simpa only [Opening.op, mkOw, (o.opens.same b (e ▸ o'.opens)).1, P.wxor_cancel] using ea
theorem opening_eq (b : P.Bind) {C} (nc : NC P C) {o o' : P.Opening} (h : o.calls ⊆ C) (h' : o'.calls ⊆ C) (v : o.Fits)
    (v' : o'.Fits) (e : o.cm = o'.cm) : o = o' := by
  simp only [Opening.calls, List.cons_subset] at h h'
  obtain ⟨eo, ea, ej⟩ := ccall_inj (nc _ h.2.1 _ h'.2.1 e)
  have e1 := Call.ak.inj (nc.full h.1 h'.1 (same_ak b eo))
  have p := (eo ▸ o'.opens : Opens o.op o'.nk o'.rcm)
  have e2 := (Call.pin.inj (nc.full h.2.2.2.1 h'.2.2.2.1 (P.pin_h _ _ _ p.tag (b _ _ _ p.tag)))).2
  have n := o.opens.N.symm.trans (e2 ▸ p.N)
  have e3 := (Call.pin.inj (nc.full h.2.2.1 h'.2.2.1 (P.pin_h _ _ _ n (b _ _ _ n)))).2
  have e4 := congrArg (fun z : P.Op => P.unm z.x (P.rv o'.rcm)) eo
  simp only [Opening.op, e2, unm_msk v.1, unm_msk v'.1] at e4
  cases o; cases o'; simp_all
theorem X_pos : 0 < P.X := lt_of_lt_of_le (by positivity) P.X_ge
theorem cw_inj {c c' : Option P.Cm} (e : P.cw c = P.cw c') : c = c' := by
  cases c <;> cases c'
  exacts [rfl, absurd e.symm (P.leaf_ne _ _), absurd e (P.leaf_ne _ _), congrArg _ (P.leaf_inj _ _ _ _ X_pos X_pos e).1]
/-- A theta with the plan's keys reads the plan from B. -/
theorem plan_read {q : P.Ports} {pl : P.Plan} {θ : P.K} (e : q.B = pl.B) (k : P.ky .pl θ = P.ky .pl pl.θ) :
    (∀ i < pl.n, q.c θ i = P.cw (pl.c i)) ∧
    (pl.cap ≤ pl.w → pl.w < 2 ^ 51 → pl.lmax < 2 ^ 56 → q.nums θ = (pl.w, pl.cap, pl.lmax)) := by
  refine ⟨fun i hi => ?_, fun a b c => ?_⟩
  · simp [Ports.c, e, k, Plan.B, List.getD_eq_getElem?_getD, hi, P.wxor_cancel]
  · simp only [Ports.nums, e, k, Plan.B, P.hxor_cancel]; exact P.unh_hd _ _ _ b (by omega) c
end BindingLedger.Par
