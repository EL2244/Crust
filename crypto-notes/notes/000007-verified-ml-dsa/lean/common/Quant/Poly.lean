import Quant.PolyDef
import Quant.PolyA
import Signer.JoinBase
import Target.RealA
/-! The random oracle that a quantum solver keeps for itself may consist of random polynomials, one for each size of input. -/
namespace MlDsa.Signer.Poly
open Skel Skel.Q Skel.Dist Classical Quant Target
open Problems (Y matLaw keyLaw flatT tOf unifT Sb Mat Sol advMLWE succSTM)
open FinSum (univ peval)
attribute [local irreducible] FinSum.funsOn
set_option exponentiation.threshold 600

theorem digits : ∀ (m a b : Nat), a < 256 ^ m → b < 256 ^ m → (∀ i < m, a / 256 ^ i % 256 = b / 256 ^ i % 256) → a = b
  | 0, _, _, _, _, _ => by omega
  | m + 1, a, b, ha, hb, h => by
    have z := h 0 (by omega)
    have := digits m (a / 256) (b / 256) (by rw [Nat.pow_succ] at ha; omega) (by rw [Nat.pow_succ] at hb; omega) fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    simp only [Nat.pow_zero, Nat.div_one] at z
    omega
theorem full : Full (univ Y) := ⟨FinSum.nodup_univ, FinSum.mem_univ⟩
theorem balanced (j : Nat) (g : Y → Rat) : (unif (univ (tower (9 + j)).T)).E (fun a => g (bytes a)) = (unif (univ Y)).E g := by
  induction j with
  | zero =>
    have e : 2 ^ 2 ^ 9 = 256 ^ 64 := by decide +kernel
    refine unif_bij (bytes (n := 9)) (fun a b h => num_inj 9 a b (digits 64 _ _ (e ▸ num_lt 9 a) (e ▸ num_lt 9 b) fun i hi =>
      congrArg Fin.val (congrFun h ⟨i, hi⟩))) ?_ g
    rw [tower_card, e, FinSum.card_fun, FinSum.card_fin, FinSum.card_fin]
  | succ j ih =>
    refine Eq.trans (E_congr _ fun a => congrArg g (funext fun i => Fin.ext ?_))
      ((unif_fst (α := (tower (9 + j)).T) (0 : (tower (9 + j)).T) fun a => g (bytes a)).trans ih)
    have l : 8 * i.val + 8 ≤ 2 ^ (9 + j) := by
      have := Nat.two_pow_pos j
      have := i.isLt
      rw [Nat.pow_add]; omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le l
    have p : 2 ^ 2 ^ (9 + j) = 256 ^ i.val * (256 * 2 ^ r) := by
      rw [hr, Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc]
    show (num (9 + j) (Prod.fst a) + 2 ^ 2 ^ (9 + j) * num (9 + j) (Prod.snd a)) / 256 ^ i.val % 256 = num (9 + j) (Prod.fst a) / 256 ^ i.val % 256
    rw [p, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.mul_assoc, Nat.add_mul_mod_self_left]
theorem grade_ge (m : Nat) : 9 ≤ grade m := Nat.le_max_left ..
theorem lt_grade (m : Nat) : m < 2 ^ 2 ^ grade m := by
  have a : m.log2 < 2 ^ grade m :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) a)
theorem log_lt {v k : Nat} (hk : 0 < k) (h : v < 2 ^ k) : v.log2 < k := by
  by_cases z : v = 0
  · subst z; exact hk
  · exact (Nat.log2_lt z).2 h
theorem grade_le {m l : Nat} (hl : 9 ≤ l) (h : m < 2 ^ 2 ^ l) : grade m ≤ l :=
  Nat.max_le.2 ⟨hl, log_lt (by omega) (log_lt (Nat.two_pow_pos l) h)⟩
section
variable {X : Type} {c : X → Nat} {k : Nat}
theorem graded_mass : ∀ n, (graded c k n).mass = 1
  | 0 => E_pure ..
  | n + 1 => by
    have a := iid_mass (K := (tower n).T) k
    have b := graded_mass n
    unfold mass at a b ⊢
    simp only [graded, E_bind, E_map, unifT, a, b]
/-- The value at a point is uniform and independent of the values at fewer than k other points. -/
theorem graded_new (hc : ∀ x y, c x = c y → x = y) (x : X) (S : List X) (hS : x ∉ S) (hk : S.length < k) (g : Y → Rat) :
    ∀ n, grade (c x) < n → ∀ G : (X → Y) → Rat, (∀ h h', (∀ z ∈ S, h z = h' z) → G h = G h') →
      (graded c k n).E (fun h => g (h x) * G h) = (unif (univ Y)).E g * (graded c k n).E G
  | 0, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, G, hG => by
    simp only [graded, E_bind, E_map]
    by_cases e : grade (c x) = n
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (e ▸ grade_ge (c x) : 9 ≤ n)
      rw [← E_mul_left, ← balanced j]
      refine E_congr _ fun f => ?_
      simp only [if_pos e]
      refine poly_fresh (tower_field _) (ofNum (9 + j) (c x)) ((S.filter fun z => grade (c z) = 9 + j).map fun z => ofNum (9 + j) (c z))
        (fun m => ?_) (by rw [List.length_map]; exact Nat.lt_of_le_of_lt (List.length_filter_le ..) hk) (fun a => g (bytes a))
        (fun q => G fun p => if grade (c p) = 9 + j then bytes (q (ofNum (9 + j) (c p))) else f p) fun q q' w => hG _ _ fun z hz => ?_
      · obtain ⟨y, m, u⟩ := List.mem_map.1 m
        rw [List.mem_filter, decide_eq_true_eq] at m
        have := congrArg (num (9 + j)) u
        rw [num_ofNum, num_ofNum, Nat.mod_eq_of_lt (m.2 ▸ lt_grade (c y)), Nat.mod_eq_of_lt (e ▸ lt_grade (c x))] at this
        exact hS (hc y x this ▸ m.1)
      · by_cases u : grade (c z) = 9 + j
        · rw [if_pos u, if_pos u, w _ (List.mem_map.2 ⟨z, List.mem_filter.2 ⟨hz, decide_eq_true u⟩, rfl⟩)]
        · rw [if_neg u, if_neg u]
    · simp only [if_neg e, E_mul_left]
      refine graded_new hc x S hS hk g n (by omega) _ fun f f' w => E_congr _ fun cs => hG _ _ fun z hz => ?_
      rw [w z hz]
theorem graded_fresh (hc : ∀ x y, c x = c y → x = y) (y0 : Y) {zs : List X} {n : Nat} (hn : ∀ x ∈ zs, grade (c x) < n) :
    Quant.Fresh (univ Y) y0 zs k ((graded c k n).map fun f x => if x ∈ zs then f x else y0) where
  mass := (E_map ..).trans (graded_mass n)
  off h hh x hx := by obtain ⟨f, -, rfl⟩ := supp_map hh; exact if_neg hx
  new x hx S hS hk g G hG := by
    rw [E_map, E_map]
    simp only [if_pos hx]
    exact graded_new hc x S hS hk g n (hn x hx) _ fun f f' w => hG _ _ fun z hz => by rw [w z hz]
/-- Each level has its polynomial, which alone answers the points of that level. -/
theorem graded_form : ∀ n f, (graded c k n).Supp f → ∀ j < n, ∃ cs : List (tower j).T, cs.length = k ∧
    ∀ p, grade (c p) = j → f p = bytes (peval cs (ofNum j (c p)))
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, f, hf, j, h => by
    obtain ⟨f', a, b⟩ := supp_bind hf
    obtain ⟨cs, d, rfl⟩ := supp_map b
    by_cases e : j = n
    · subst e; exact ⟨cs, iid_length _ _ d, fun p u => if_pos u⟩
    · obtain ⟨cs', l, w⟩ := graded_form n f' a j (by omega)
      exact ⟨cs', l, fun p u => (if_neg (u ▸ e)).trans (w p u)⟩
theorem num_zero : ∀ n, num n (0 : (tower n).T) = 0
  | 0 => rfl
  | n + 1 => by
    show num n 0 + 2 ^ 2 ^ n * num n 0 = 0
    rw [num_zero n]; rfl
theorem graded_zero (G : (X → Y) → Rat) : ∀ n, (graded c 0 n).E G = G fun _ _ => 0
  | 0 => E_pure ..
  | n + 1 => by
    have z : bytes (0 : (tower n).T) = fun _ => 0 := funext fun i => by rw [bytes, num_zero, Nat.zero_div]; rfl
    simp only [graded, iid, E_bind, E_map, E_pure, FinSum.peval_nil, z]
    rw [graded_zero (fun f => G fun p => if grade (c p) = n then fun _ => 0 else f p) n]
    simp only [ite_self]
end

section
variable {X α : Type} {R : Reg X Y} (inH : X → Option Bytes) (O : Bytes → Y)
def mix (f : X → Y) (p : X) : Y := (inH p).elim (f p) O
theorem deg_mix {d : Nat} {f : (X → Y) → Rat} (h : Deg d f) : Deg d fun t => f (mix inH O t) := by
  induction h with
  | const d c => exact .const d c
  | add _ _ a b => exact a.add b
  | @pin d f x s _ a =>
    have e : (∀ t, mix inH O t x = t x) ∨ ∃ y, ∀ t, mix inH O t x = y := by
      unfold mix; cases inH x
      · exact .inl fun _ => rfl
      · exact .inr ⟨_, fun _ => rfl⟩
    rcases e with e | ⟨y, e⟩
    · simp only [e]; exact a.pin x s
    · simp only [e]
      by_cases c : y = s
      · simp only [if_pos c]; exact a.more (Nat.le_succ _)
      · simp only [if_neg c]; exact .const _ 0
theorem ev_local {zs : List X} (hp : ∀ x ∈ R.pts, x ∈ zs) {h h' : X → Y} (e : ∀ x ∈ zs, h x = h' x) (g : α → Rat) {T : QP R X Y α}
    (c : Cov zs T) (v : R.V) : ev h g T v = ev h' g T v := by
  induction T generalizing v with
  | ret x => rfl
  | ask x k ih => rw [ev, ev, e x c.1]; exact ih _ (c.2 _) v
  | coin d k ih => exact E_congr_supp fun b hb => ih b (c b hb) v
  | meas I k ih => exact lsum_congr fun o ho => ih o (c o ho) _
  | qry u k ih =>
    have : R.orc (over u h) v = R.orc (over u h') v := funext fun b => by
      simp only [Reg.orc, over, e _ (hp _ (List.mem_map.2 ⟨b, R.all b, rfl⟩))]
    rw [ev, ev, this]; exact ih c _
theorem swap {zs : List X} (hn : zs.Nodup) (hp : ∀ x ∈ R.pts, x ∈ zs) {n q : Nat} {num : X → Nat} (hc : ∀ x y, num x = num y → x = y)
    (hi : ∀ x ∈ zs, grade (num x) < n) {T : QP R X Y α} (c : Cov zs T) (hT : T.Budget (fun _ => 1) 1 q) (g : α → Rat) :
    (tabs (univ Y) R.y0 zs).E (fun h => ev (mix inH O h) g T R.v0) =
      (graded num (2 * q) n).E fun f => ev (mix inH O f) g T R.v0 := by
  have w := (tabs_fresh full R.y0 hn (2 * q)).wise (graded_fresh hc R.y0 hi)
  have := w.deg (deg_mix inH O (deg_ev full g hT (d := 0) (Ψ := fun _ => R.v0) fun b => .const 0 _)) [] (by simp)
  simp only [List.all_nil, ind_true, Rat.one_mul, E_map] at this
  exact this.trans (E_congr _ fun cs => ev_local hp (fun x hx => by simp only [mix, if_pos hx]) g c _)
theorem pv_supply (f : X → Y) (g : α → Rat) (P : Prog X Y α) : pv O g ((P.via (supply inH f) ()).map (·.1)) = pv (mix inH O f) g P := by
  rw [Prog.map, pv_bind]
  induction P with
  | ret x => rfl
  | ask p k ih =>
    rw [Prog.via, pv_bind, pv, ← ih]
    cases e : inH p <;> simp only [supply, mix, e, pv, Option.elim]
  | coin d k ih => exact E_congr _ ih
theorem run_supply (f : X → Y) (g : α → Rat) (P : Prog X Y α) (st : Step Unit Bytes Y) :
    (((P.via (supply (fun _ => none) f) ()).map (·.1)).run st ()).E (fun r => g r.1) = pv f g P := by
  rw [Prog.E_run_map]
  induction P with
  | ret x => exact E_pure ..
  | ask p k ih => exact ih _
  | coin d k ih => exact (E_bind ..).trans (E_congr _ ih)
theorem pv_spare {zs : List X} (y0 : Y) (hn : zs.Nodup) (g : α → Rat) (P : Prog X Y α) (c : Br.PCov zs P) (τ : Table X Y) :
    pv O g ((P.via (spare inH) τ).map (·.1)) = (tabs (univ Y) y0 zs).E fun h => pv (mix inH O (over τ h)) g P := by
  rw [Prog.map, pv_bind]
  induction P generalizing τ with
  | ret x => simp only [Prog.via, pv]; rw [E_const, tabs_mass full, Rat.one_mul]
  | ask x k ih =>
    rw [Prog.via, pv_bind]
    cases i : inH x with
    | some z =>
      have m : ∀ f, mix inH O f x = O z := fun f => by simp only [mix, i, Option.elim]
      simp only [spare, i, pv, m]
      exact ih _ (c.2 _) τ
    | none =>
      have m : ∀ f, mix inH O f x = f x := fun f => by simp only [mix, i, Option.elim]
      simp only [spare, i, pv, m] at ih ⊢
      cases e : look τ x with
      | some y =>
        rw [E_lazy_some e, ih y (c.2 y)]
        exact E_congr _ fun h => by rw [Br.over_some e]
      | none =>
        rw [E_lazy_none e, tabs_resample full y0 hn c.1, E_comm (tabs (univ Y) y0 zs)]
        refine E_congr _ fun y => ?_
        rw [ih y (c.2 y)]
        refine E_congr _ fun h => ?_
        rw [Br.over_set e, Br.over_some (τ := (x, y) :: τ) (y := y) (by simp only [look, if_true])]
  | coin d k ih =>
    simp only [Prog.via, pv]
    rw [E_comm (tabs (univ Y) y0 zs)]
    exact E_congr_supp fun b hb => ih b (c b hb) τ
end
theorem out_eq {P Q : Prog Bytes Y Bool} (h : ∀ O, pv O ind P = pv O ind Q) : (P.out Problems.sysH).Pr id = (Q.out Problems.sysH).Pr id := by
  obtain ⟨a, ha⟩ := Join.pcov_some full P
  obtain ⟨b, hb⟩ := Join.pcov_some full Q
  obtain ⟨zs, hn, hm⟩ := exists_cover (a ++ b)
  simp only [Prog.out, Problems.sysH, Dist.Pr, E_map, E_bind, E_pure, id]
  rw [Br.run_pv full (fun _ => 0) hn ind P (Join.pcov_mono (fun x m => hm x (List.mem_append_left _ m)) ha),
    Br.run_pv full (fun _ => 0) hn ind Q (Join.pcov_mono (fun x m => hm x (List.mem_append_right _ m)) hb)]
  exact E_congr _ fun _ => h _

variable (B : QRed) {n q : Nat} {num : B.X → Nat} (h9 : ∀ x y, num x = num y → x = y) {zs : List B.X} (hn : zs.Nodup)
  (hi : ∀ x ∈ zs, grade (num x) < n) (hp : ∀ x ∈ B.R.pts, x ∈ zs) {α : Type} {T : QP B.R B.X Y α} (c : Cov zs T)
  (hT : T.Budget (fun _ => 1) 1 q)
include h9 hn hi hp c hT
theorem alone (g : α → Rat) : ((sampled B (graded num (2 * q) n) (fun _ => none) T).out ⟨Unit, .pure (), fun _ _ => .zero⟩).E g =
    ((T.den id).out ⟨_, .pure [], lazy (univ Y)⟩).E g := by
  simp only [Prog.out, E_map, E_bind, E_pure, sampled, Prog.run]
  rw [run_den full hn hp T c]
  refine Eq.trans (E_congr _ fun cs => (run_supply _ g _ _).trans (pv_den ..)) ?_
  exact (swap (fun _ => none) (fun _ _ => 0) hn hp h9 hi c hT g).symm
theorem judged (J : α → Prog Bytes Y Bool) : (((sampled B (graded num (2 * q) n) B.inH T).bind J).out Problems.sysH).Pr id =
    (((((T.den id).via (spare B.inH) []).map (·.1)).bind J).out Problems.sysH).Pr id := out_eq fun O => by
  rw [pv_bind, pv_bind, pv_spare B.inH O B.R.y0 hn _ (T.den id) ((Br.pcov_read _ _ hp).bind fun h => Br.pcov_born h T c _)]
  simp only [sampled, pv, pv_supply, pv_den, over_nil]
  exact (swap B.inH O hn hp h9 hi c hT _).symm
omit hn hi hp c hT
attribute [local irreducible] matLaw keyLaw flatT unifT sampled lazy graded
theorem same {z : List B.X} (hR : Reach B z) (hi : ∀ x ∈ z, grade (num x) < n) (hq : ∀ M, (B.short M).Budget (fun _ => 1) 1 q ∧ ∀ t, (B.dist M t).Budget (fun _ => 1) 1 q ∧
    ∀ sb, (B.solve sb M t).Budget (fun _ => 1) 1 q) : let C := B.sampled (graded num (2 * q) n)
      advMLWE C.dist = advMLWE B.den.dist ∧ succSTM C.solve = succSTM B.den.solve ∧ succMSIS C.short = succMSIS B.den.short := by
  obtain ⟨hp, hc⟩ := hR
  obtain ⟨u, hn, hu⟩ := exists_cover z
  have nd : (u.filter (· ∈ z)).Nodup := hn.filter _
  have mem : ∀ x, x ∈ u.filter (· ∈ z) ↔ x ∈ z := fun x => by
    rw [List.mem_filter, decide_eq_true_eq]; exact ⟨And.right, fun h => ⟨hu x h, h⟩⟩
  have hi' := fun x a => hi x ((mem x).1 a)
  have hp' := fun x a => (mem x).2 (hp x a)
  have up : ∀ {α : Type} {T : QP B.R B.X Y α}, Cov z T → Cov (u.filter (· ∈ z)) T := fun c => c.mono fun x => (mem x).2
  refine ⟨?_, ?_, ?_⟩
  · unfold advMLWE
    exact congr (congrArg HSub.hSub (E_congr_supp fun M a => E_congr_supp fun s b => alone B h9 nd hi' hp' (up ((hc M a).2.1 s b)) ((hq M).2 _).1 _))
      (E_congr_supp fun M a => E_congr_supp fun t b => alone B h9 nd hi' hp' (up ((hc M a).2.2 t b).1) ((hq M).2 _).1 _)
  · unfold succSTM
    exact E_congr_supp fun sb s => E_congr_supp fun M a => E_congr_supp fun t b =>
      judged B h9 nd hi' hp' (up (((hc M a).2.2 t b).2 sb s)) (((hq M).2 t).2 sb) _
  · unfold succMSIS
    exact E_congr_supp fun M a => alone B h9 nd hi' hp' (up (hc M a).1) (hq M).1 _
omit h9
theorem none_drawn (p : B.X) (f : Y → Nat → Int) (M : Mat) (e : B.short M = .ask p fun y => .ret (f y)) (g : (Nat → Int) → Rat) :
    ((B.sampled (graded num 0 n)).short M).E g = g (f fun _ => 0) := by
  simp only [QRed.sampled, Prog.out, E_map, E_bind, E_pure, sampled, Prog.run]
  refine Eq.trans (E_congr _ fun cs => (run_supply _ g _ _).trans (pv_den ..)) ?_
  rw [e, graded_zero]
  simp only [ev, Reg.nrm_v0, Rat.one_mul]
theorem reach : ∃ zs, Reach B zs := by
  obtain ⟨a, -, -, -, ha⟩ := exists_cov full (.coin matLaw B.short) []
  obtain ⟨b, -, -, mb, hb⟩ := exists_cov full (.coin matLaw fun M => .coin keyLaw fun s => B.dist M (tOf M s)) a
  obtain ⟨e, -, -, mc, he⟩ := exists_cov full (.coin matLaw fun M => .coin flatT (B.dist M)) b
  obtain ⟨d, -, pd, md, hd⟩ := exists_cov full (.coin matLaw fun M => .coin flatT fun t => .coin (unifT Sb) (B.solve · M t)) e
  exact ⟨d, pd, fun M m => ⟨(ha M m).mono fun x h => md x (mc x (mb x h)), fun s h => (hb M m s h).mono fun x h => md x (mc x h),
    fun t h => ⟨(he M m t h).mono md, hd M m t h⟩⟩⟩
omit B
theorem odd_inj : ∀ (a b x y : Nat), 2 ^ a * (2 * x + 1) = 2 ^ b * (2 * y + 1) → a = b ∧ x = y
  | 0, 0, _, _, h => by omega
  | 0, b + 1, _, _, h => by rw [Nat.pow_succ, Nat.mul_right_comm] at h; omega
  | a + 1, 0, _, _, h => by rw [Nat.pow_succ, Nat.mul_right_comm] at h; omega
  | a + 1, b + 1, x, y, h => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_right_comm (2 ^ b)] at h
    have := odd_inj a b x y (by omega)
    omega
theorem code_inj : ∀ l m : List Nat, code l = code m → l = m
  | [], [], _ => rfl
  | [], v :: _, h | v :: _, [], h => by
    have := Nat.two_pow_pos (v.log2 + 1)
    simp only [code, Nat.mul_add, Nat.mul_one] at h
    omega
  | v :: l, w :: m, h => by
    obtain ⟨a, b⟩ := odd_inj _ _ _ _ h
    have x := congrArg (· % 2 ^ (v.log2 + 1)) b
    have hw : w < 2 ^ (v.log2 + 1) := a ▸ Nat.lt_log2_self
    simp only [← a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt Nat.lt_log2_self, Nat.mod_eq_of_lt hw] at x
    subst x
    rw [code_inj l m (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel b))]
theorem number_inj (p p' : XQ) (h : number p = number p') : p = p' := by
  obtain ⟨d, x, i⟩ := p
  obtain ⟨d', x', i'⟩ := p'
  have := code_inj _ _ h
  simp only [List.cons.injEq] at this
  obtain ⟨a, rfl, rfl⟩ := this
  cases d <;> cases d' <;> simp at a ⊢
theorem code_cons {v k : Nat} {l : List Nat} (h : code l < 2 ^ k) : code (v :: l) < 2 ^ (k + 2 * v.log2 + 3) := by
  have a : v < 2 ^ (v.log2 + 1) := Nat.lt_log2_self
  have b := Nat.mul_le_mul_left (2 ^ (v.log2 + 1)) (Nat.succ_le_of_lt h)
  have e : 2 ^ (k + 2 * v.log2 + 3) = 2 ^ (v.log2 + 1) * (2 * (2 ^ (v.log2 + 1) * 2 ^ k)) := by
    rw [← Nat.pow_add, ← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  rw [code, e]
  rw [Nat.mul_succ] at b
  exact (Nat.mul_lt_mul_left (Nat.two_pow_pos _)).2 (by omega)
theorem log_le {v k : Nat} (h : v < 2 ^ (k + 1)) : v.log2 ≤ k := by
  by_cases z : v = 0
  · subst z; exact Nat.zero_le k
  · exact Nat.le_of_lt_succ ((Nat.log2_lt z).2 h)
theorem code_lt : ∀ l : List Nat, (∀ b ∈ l, b < 256) → code l < 2 ^ (17 * l.length)
  | [], _ => by decide
  | v :: l, h => by
    have a := code_cons (v := v) (code_lt l fun b hb => h b (List.mem_cons_of_mem _ hb))
    have b := log_le (k := 7) (h v (List.mem_cons_self ..))
    exact Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by rw [List.length_cons]; omega))
theorem number_lt (p : XQ) (h : ∀ b ∈ p.2.1, b < 256) : number p < 2 ^ (17 * p.2.1.length + 2 * p.2.2.log2 + 8) := by
  have a := code_cons (v := if p.1 = .shake128 then 0 else if p.1 = .shake256 then 1 else 2) (code_cons (v := p.2.2) (code_lt _ h))
  have b : (if p.1 = .shake128 then 0 else if p.1 = .shake256 then 1 else 2 : Nat).log2 ≤ 1 := log_le (by split; decide; split <;> decide)
  exact Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega))
theorem grade_number (p : XQ) (h : ∀ b ∈ p.2.1, b < 256) (l : Nat) (hl : 9 ≤ l) (u : 17 * p.2.1.length + 2 * p.2.2.log2 + 8 ≤ 2 ^ l) :
    grade (number p) ≤ l := grade_le hl (Nat.lt_of_lt_of_le (number_lt p h) (Nat.pow_le_pow_right (by decide) u))
theorem levels {X : Type} (c : X → Nat) : ∀ zs : List X, ∃ l, ∀ x ∈ zs, grade (c x) < l
  | [] => ⟨0, fun _ h => nomatch h⟩
  | z :: zs => have ⟨l, h⟩ := levels c zs
    ⟨l + grade (c z) + 1, fun x m => (List.mem_cons.1 m).elim (fun e => by rw [e]; omega) fun m => by have := h x m; omega⟩
end MlDsa.Signer.Poly
