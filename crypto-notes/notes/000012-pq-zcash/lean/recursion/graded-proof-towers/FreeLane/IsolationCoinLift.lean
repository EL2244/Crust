import FreeLane.IsolationMainTheorem
import FreeLane.IsolationGenerator
/-! The coins c_i lifted to K[X], th, then (nu, la) keep a false row false, whatever else the lane does. -/
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open Finset Polynomial IP IndexMaps
attribute [local irreducible] instFintypeQ
instance : Al Q := ⟨id, List.sum, fun m a => Q.apl (m.getD · 0) a 128, fun a j => a ^ 2 ^ j, fun p c => (p.map fun x => x.1 * x.2).sum + c⟩
def btI (i : ℕ) (a : Q) : Q := Q.apl ((bitM.getD i #[]).getD · 0) (Q.apl (canM.getD · 0) a 128) 128
noncomputable def lfI (a : Q) : Q[X] := ∑ i ∈ range 127, C (btI i a) * X ^ i
theorem matI_get (f) {i} (h : i < 128) : (mat f).getD i 0 = f i := by simp [mat, h]
theorem aplI_one (i) (b : Q) : ∀ n, Q.apl (fun j => if j = i then 1 else 0) b n = if i < n ∧ b.bit i then 1 else 0
  | 0 => by simp [Q.apl]
  | n + 1 => by
    rw [Q.apl, aplI_one i b n]; by_cases e : n = i
    · subst e; simp
    · simp only [if_neg e, add_zero, ite_self, show i < n + 1 ↔ i < n by omega]
theorem lf_fib (y) : (pr fun a => lfI a = y) ≤ (2 : ℕ) / Fintype.card Q := by
  refine @pr_card _ _ _ (fun _ => Classical.propDecidable _) _ (Nat.cast_le.2 (card_le_card_of_injOn (t := (univ : Finset Bool)) (·.bit 127) (fun _ _ => mem_univ _) fun a u b v e => ?_))
  have w : lfI a = lfI b := by simp only [coe_filter, Set.mem_setOf_eq] at u v; exact u.2.trans v.2.symm
  have k : ∀ a : Q, Q.apl (canM.getD · 0) a 128 = Q.apl (fun i => Q.of (2 ^ i)) a 127 + if a.bit 127 then Q.of 3 else 0 := fun a => by
    rw [Q.apl, Q.apl_congr (m' := fun i => Q.of (2 ^ i)) a 127 fun i l => by rw [canM, matI_get _ (by omega), if_pos l], canM, matI_get _ (by omega), if_neg (lt_irrefl 127)]; split <;> simp
  have t : ∀ i < 127, ∀ a, (lfI a).coeff i = if (a.bit i ^^ (if a.bit 127 then Q.of 3 else 0).bit i) then 1 else 0 := fun i l a => by
    rw [lfI, finset_sum_coeff, sum_eq_single i (fun j _ n => by rw [coeff_C_mul_X_pow, if_neg n.symm]) (fun n => absurd (mem_range.2 l) n), coeff_C_mul_X_pow, if_pos rfl, btI,
      Q.apl_congr (m' := fun j => if j = i then 1 else 0) _ 128 fun j u => by rw [show bitM.getD i #[] = mat fun j => if j = i then 1 else 0 by simp [bitM, show i < 128 by omega], matI_get _ u], aplI_one, k, Q.bit_add, Q.apl_bit _ _ _ (by omega)]
    simp [l, show i < 128 by omega]
  refine BitVec.eq_of_getLsbD_eq fun i l => ?_
  by_cases q : i = 127; · subst q; exact e
  have := t i (by omega) a; rw [w, t i (by omega) b, show a.bit 127 = b.bit 127 from e] at this
  show a.bit i = b.bit i
  revert this; cases a.bit i <;> cases b.bit i <;> cases (if b.bit 127 then Q.of 3 else 0).bit i <;> simp
theorem lf_deg (a) : (lfI a).natDegree ≤ 126 := natDegree_sum_le_of_forall_le _ _ fun i m => (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 m; omega)
theorem lf_eval (t a : Q) : (lfI a).eval t = ph ((R 128).map (t ^ ·)) a := by
  have : (((R 128).map (t ^ ·)).take 127).zipIdx = (R 127).map fun i => (t ^ i, i) := List.ext_getElem (by simp [R]) fun i _ _ => by simp [R]
  simp only [ph, this, Al.dot, Al.view, Al.con, List.map_map, List.map_nil, List.sum_nil, zero_add, id, add_zero, Cx.sum_R, lfI, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]; rfl
/-- mle over K[X]; l names the coordinates -/
noncomputable def Ph (σ : ℕ → Q[X]) : List ℕ → (ℕ → Q) → Q[X]
  | [], F => C (F 0)
  | t :: l, F => (1 - σ t) * Ph σ l (fun i => F (2 * i)) + σ t * Ph σ l fun i => F (2 * i + 1)
theorem Ph_congr {σ τ} : ∀ l F, (∀ t ∈ l, σ t = τ t) → Ph σ l F = Ph τ l F
  | [], _, _ => rfl
  | t :: l, F, h => by rw [Ph, Ph, h t (.head _), Ph_congr l _ fun t m => h t (.tail _ m), Ph_congr l _ fun t m => h t (.tail _ m)]
theorem Ph_eval (σ x) : ∀ l F, (Ph σ l F).eval x = TowerProofs.mle (l.map fun t => (σ t).eval x) F
  | [], _ => by simp [Ph, TowerProofs.mle]
  | t :: l, F => by
    simp only [Ph, eval_add, eval_mul, eval_sub, eval_one, Ph_eval σ x l, mle_eq, TowerProofs.ip, List.map_cons, List.length_cons, sum_pow, eqT, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [if_pos (by omega), if_neg (by omega), show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]; ring
theorem Ph_deg {σ} (h : ∀ t, (σ t).natDegree ≤ 126) : ∀ l F, (Ph σ l F).natDegree ≤ 126 * l.length
  | [], _ => by simp [Ph]
  | t :: l, F => by
    have := fun F => Ph_deg h l F
    rw [List.length_cons, Nat.mul_succ, add_comm]
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (add_le_add ((natDegree_sub_le _ _).trans (max_le (by simp) (h t))) (this _))) (natDegree_mul_le.trans (add_le_add (h t) (this _))))
theorem Ph_aff (σ t) : ∀ l F, l.Nodup → ∃ α β, ∀ y, Ph (Function.update σ t y) l F = α + y * β
  | [], F, _ => ⟨C (F 0), 0, fun _ => by simp [Ph]⟩
  | u :: l, F, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    by_cases e : u = t
    · subst e
      have k : ∀ y F, Ph (Function.update σ u y) l F = Ph σ l F := fun y F => Ph_congr _ _ fun t m => Function.update_of_ne (by rintro rfl; exact h1 m) _ _
      exact ⟨Ph σ l fun i => F (2 * i), Ph σ l (fun i => F (2 * i + 1)) - Ph σ l fun i => F (2 * i), fun y => by rw [Ph, k, k, Function.update_self]; ring⟩
    · obtain ⟨a, b, x⟩ := Ph_aff σ t l (fun i => F (2 * i)) h2; obtain ⟨c, d, z⟩ := Ph_aff σ t l (fun i => F (2 * i + 1)) h2
      exact ⟨(1 - σ u) * a + σ u * c, (1 - σ u) * b + σ u * d, fun y => by rw [Ph, x, z, Function.update_of_ne e]; ring⟩
theorem Ph_nz : ∀ (l : List ℕ) (F : ℕ → Q), l.Nodup → (∃ j < 2 ^ l.length, F j ≠ 0) → ∃ σ, Ph σ l F ≠ 0
  | [], F, _, ⟨j, a, b⟩ => ⟨0, by obtain rfl : j = 0 := by simpa using a
                                  simpa [Ph] using b⟩
  | u :: l, F, h, ⟨j, a, b⟩ => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h; rw [List.length_cons, pow_succ] at a
    have k : ∀ σ y F, Ph (Function.update σ u y) l F = Ph σ l F := fun σ y F => Ph_congr _ _ fun t m => Function.update_of_ne (by rintro rfl; exact h1 m) _ _
    by_cases e : j % 2 = 0
    · obtain ⟨σ, x⟩ := Ph_nz l (fun i => F (2 * i)) h2 ⟨j / 2, by omega, by rwa [show 2 * (j / 2) = j by omega]⟩
      exact ⟨Function.update σ u 0, by simpa [Ph, k] using x⟩
    · obtain ⟨σ, x⟩ := Ph_nz l (fun i => F (2 * i + 1)) h2 ⟨j / 2, by omega, by rwa [show 2 * (j / 2) + 1 = j by omega]⟩
      exact ⟨Function.update σ u 1, by simpa [Ph, k] using x⟩
theorem gt_mul (a : Q) (L : Array Q) (i) : gt (L.map (a * ·)) i = a * gt L i := by simp only [gt, Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases L[i]? <;> simp [Al.con]
theorem ex2_mul (a : Q) (O) : ∀ p L, ex2 O p (L.map (a * ·)) = (ex2 O p L).map (a * ·)
  | [], _ => rfl
  | o :: p, L => by
    have := ex2_mul a O p (L.push (Al.dot (o.map fun x => (gt L x.1, gt O x.2)) (Al.con 0)))
    simp only [ex2, List.foldl_cons, Array.map_push] at this ⊢; rw [← this]
    simp only [gt_mul, Al.dot, Al.con, id, add_zero, List.map_map, Function.comp_def, mul_assoc, List.sum_map_mul_left]
variable {Msg Cell : Type} [Fintype Cell] (c : Coin Cell) (dK : Msg → ℕ → Q)
noncomputable def segT : List Dr → Array Q × (ℕ → Q) → IP Msg Cell (Array Q × (ℕ → Q))
  | [], s => .ret s
  | d :: l, s => .send (2 * d.nw) fun m => chal (c.rd d.G (· 0)) fun y => segT l (upd d ((R d.nw).map (dK m)) y s)
theorem draw1 {X G a : ℕ} (n : 0 < c.n) (g : X ≤ G ∧ G ≤ 64) (h : a ≤ 2 ^ (G - X)) : Draw (1 / 2 ^ (128 + X)) (a / Fintype.card Q) (c.rd G (· 0)) :=
  c.one n (by omega) (by positivity) (by have := Coin.dd (G - X) X (a := a) (by exact_mod_cast h); rwa [Nat.sub_add_cancel g.1] at this)
theorem seg_safe {X l F} (n : 0 < c.n) (nd : List.Nodup l) : ∀ (a : List Dr) (P : ℕ → Prop) s, (a.filterMap (·.t)).Nodup → (∀ t ∈ a.filterMap (·.t), ¬ P t) → (∀ d ∈ a, d.t ≠ none → 1 + X ≤ d.G ∧ d.G ≤ 64) →
    (∃ σ, (∀ t, P t → σ t = lfI (s.2 t)) ∧ Ph σ l F ≠ 0) → Safe (1 / 2 ^ (128 + X)) (fun o => ∃ σ, (∀ t, P t ∨ t ∈ a.filterMap (·.t) → σ t = lfI (o.2 t)) ∧ Ph σ l F ≠ 0) (segT c dK a s)
  | [], _, _, _, _, _, ⟨σ, x, y⟩ => ⟨σ, fun t m => x t (m.resolve_right nofun), y⟩
  | ⟨nw, G, none⟩ :: a, P, s, u, v, w, x => fun m => safe_chal0 (by positivity) fun y => seg_safe n nd a P _ u v (fun d m => w d (.tail _ m)) (by simpa [upd] using x)
  | ⟨nw, G, some t⟩ :: a, P, s, u, v, w, ⟨σ, x, z⟩ => fun m => by
    obtain ⟨u1, u2⟩ := List.nodup_cons.1 (show (t :: a.filterMap (·.t)).Nodup from u)
    obtain ⟨α, β, e⟩ := Ph_aff σ t l F nd; have g := w _ (.head _) nofun; dsimp only at g
    refine safe_chal (draw1 c (a := 2) n ⟨by omega, g.2⟩ (Nat.le_self_pow (by omega) 2)) (fun y => α + lfI y * β = 0) ?_ fun y q =>
      (seg_safe n nd a (fun i => P i ∨ i = t) _ u2 (fun i m b => b.elim (v i (.tail _ m)) fun b => u1 (b ▸ m)) (fun d m => w d (.tail _ m)) ⟨Function.update σ t (lfI y), fun i b => ?_, e _ ▸ q⟩).mono
        fun o ⟨τ, p, r⟩ => ⟨τ, fun i b => p i (b.elim (fun b => .inl (.inl b)) fun b => (List.mem_cons.1 b).imp .inr id), r⟩
    · by_cases k : ∃ y, α + lfI y * β = 0
      · obtain ⟨y, k⟩ := k
        have b : β ≠ 0 := by rintro rfl; rw [← Function.update_eq_self t σ, e] at z; simp only [mul_zero] at z k; exact z k
        exact (pr_mono fun y' k' => mul_right_cancel₀ b (add_left_cancel (k'.trans k.symm))).trans (lf_fib (lfI y))
      · rw [pr_false fun y b => k ⟨y, b⟩]; positivity
    · by_cases q : i = t
      · subst q; simp [upd]
      · rw [Function.update_of_ne q, x i (b.resolve_right q)]; simp [upd, Ne.symm q]
def aw (n : ℕ) (l : List (ℕ × Q)) (s y : ℕ) : Q := (l.map fun x => if (x.1 / 2 % 25 = y ∧ x.1 / 50 < n) ∧ x.1 / 50 = s then x.2 else 0).sum
namespace Vk
variable (k : Vk) (J : Lnx)
def post (z : List Q × Q × (ℕ → List (ℕ × Q)) × List Q) : RK.Pre Q := let A := fun io s (y : Ix) => aw (64 * k.f.nU) (z.2.2.1 io) s y.1 * z.2.2.2.getD (brev 6 y.2) 0
  ((R (k.f.gg + 3)).map fun i => z.1.getD (if i < k.f.gg then k.f.gg - 1 - i else i) 0, ten (mon (z.1.drop (k.f.gg + 3))), z.2.1, A 0, A 1)
noncomputable def preT : IP Msg Cell (RK.Pre Q) := (segT c dK J.a (#[], fun _ => 0)).bind fun s => .send (2 * J.d.nw) fun m => chal (c.rd J.d.G (· 0)) fun t => (segT c dK J.b (upd J.d ((R J.d.nw).map (dK m)) t s)).bind fun u =>
  chal (c.rd (5 + k.f.X) fun w (i : Fin (k.NRB + 1)) => w (if i.1 = 0 then k.NRB else i - 1)) fun n => .ret (k.post (sw J (k.f.gg + 3) k.NRB ((R 128).map (t ^ ·)) s.2 u.1 ((List.ofFn n).tail ++ [n 0])))
variable {k J}
theorem pre_ok (h : k.lnOk J = true) (x : k.f.X ≤ 12) (n : 4096 ≤ c.n) : (k.rk c dK).PreOk (1 / 2 ^ (128 + k.f.X)) (k.preT c dK J) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := of_decide_eq_true h
  rintro F a b ⟨j, hj, i0, hi, nz⟩
  dsimp only [rk] at hj hi ⊢
  generalize hl : ((R (k.f.gg + 3)).map fun i => if i < k.f.gg then k.f.gg - 1 - i else i) = l
  have ll : l.length = k.f.gg + 3 := by simp [← hl, R]
  have lm : ∀ t ∈ l, t < k.f.gg + 3 := by rw [← hl]; exact List.forall_mem_map.2 fun i m => by have := List.mem_range.1 m; split <;> omega
  have nd : l.Nodup := by rw [← hl]; exact List.Nodup.map (fun a b e => by split_ifs at e <;> omega) List.nodup_range
  obtain ⟨σ0, z0⟩ := Ph_nz l (F · i0) nd ⟨j, ll ▸ hj, nz⟩
  refine (seg_safe c dK (by omega) nd J.a (fun _ => False) _ h1 (fun _ _ => id) h3 ⟨σ0, nofun, z0⟩).bind fun s ⟨σ, e, z⟩ m => ?_
  rw [Ph_congr (τ := fun t => lfI (s.2 t)) _ _ fun t m => e t (.inr (h2 t (lm t m)))] at z
  refine safe_chal (draw1 c (by omega) ⟨h4, h5⟩ h6) _ (poly_pr (ll ▸ Ph_deg (fun _ => lf_deg _) l _) z) fun t z => (safe_true (φ := fun _ => True) (by positivity) _ fun _ => trivial).bind fun u _ => ?_
  simp only [Ph_eval, lf_eval] at z
  generalize (R 128).map (t ^ ·) = T at z ⊢
  generalize hc : (l.map fun t => ph T (s.2 t)) = C at z
  generalize hO : ex1 J.o (u.1 ++ (T ++ (List.range (k.f.gg + 3)).map fun i => ph T (s.2 i))) = O
  let A := fun io s (y : Ix) => aw (64 * k.f.nU) ((J.w io).map fun x => (x.1, gt (ex2 O J.l #[1]) x.2)) s y.1 * (J.z.map (gt O)).getD (brev 6 y.2) 0
  let δ := TowerProofs.mle C (fun j => ∑ y ∈ IX, (TowerProofs.ip (k.LC + 6) (A 0 · y) (a j · y) + TowerProofs.ip (k.LC + 6) (A 1 · y) (b j · y))) - gt (ex2 O J.l #[1]) J.v
  refine safe_chal (c.draw (fun i : Fin (k.NRB + 1) => if i.1 = 0 then k.NRB else i - 1) (Equiv.refl _) (fun _ => rfl) (fun a b e => Fin.ext (by have := a.2; have := b.2; dsimp only at e; split_ifs at e <;> omega)) (fun i => by have := i.2; split <;> omega)
    (by omega) (by positivity) (Coin.dd 5 _ (a := (k.NRB + 1 : ℕ)) (by exact_mod_cast h7))) _ (prs_nz _ 1 0 (fun y => if y % 2 = 0 then TowerProofs.mle C (F · (y / 2)) else if y / 2 = 0 then δ else 0)
    ⟨2 * i0, by rw [pow_succ]; omega, by rwa [if_pos (by omega), show 2 * i0 / 2 = i0 by omega]⟩) fun w q => ⟨by simp [post, R], fun e => q ?_⟩
  rw [List.ofFn_succ, List.tail_cons] at e; rw [List.ofFn_succ]
  have lw : (List.ofFn fun i : Fin k.NRB => w i.succ).length = k.NRB := List.length_ofFn
  generalize (List.ofFn fun i : Fin k.NRB => w i.succ) = v, w 0 = la at lw e ⊢
  have e1 : ex2 O J.l #[la] = (ex2 O J.l #[1]).map (la * ·) := by rw [← ex2_mul]; simp
  have e2 : ((R (k.f.gg + 3)).map fun i => ((List.range (k.f.gg + 3)).map (fun i => ph T (s.2 i)) ++ v).getD (if i < k.f.gg then k.f.gg - 1 - i else i) 0) = C := by
    rw [← hc, ← hl, List.map_map]; exact List.map_congr_left fun i m => by
      have := lm _ (hl ▸ List.mem_map_of_mem m); rw [List.getD_append _ _ _ _ (by simpa using this)]; simp [this]
  have e3 : ∀ io s y, aw (64 * k.f.nU) ((J.w io).map fun x => (x.1, la * gt (ex2 O J.l #[1]) x.2)) s y = la * aw (64 * k.f.nU) ((J.w io).map fun x => (x.1, gt (ex2 O J.l #[1]) x.2)) s y := fun io s y => by
    simp only [aw, List.map_map, Function.comp_def, ← List.sum_map_mul_left, mul_ite, mul_zero]
  have e4 : ∀ l : List Q, ten (mon l) 0 = 1 := fun l => by induction l with | nil => rfl | cons _ _ ih => exact (one_mul _).trans ih
  simp only [post, sw, hO, List.take_left' lw, List.getD_append_right _ _ _ _ lw.le, lw, Nat.sub_self, List.getD_cons_zero, e1, gt_mul, e2, e3, List.drop_left' (show ((List.range (k.f.gg + 3)).map fun i => ph T (s.2 i)).length = k.f.gg + 3 by simp)] at e
  simp only [Nat.lt_one_iff, exists_eq_left, not_not, tf_eq, prs_eq, List.take_zero, List.drop_zero, eqP, List.map_nil, List.nil_append]
  rw [show (mon (la :: v)).length = k.NRB + 1 by simp [mon, lw], sum_pow, sum_congr rfl (g := fun i => ten (mon v) i * TowerProofs.mle C (F · i) + if i = 0 then la * δ else 0) fun i _ => by
    simp only [mon, List.map_cons, ten, show 2 * i % 2 = 0 by omega, show (2 * i + 1) % 2 = 1 by omega, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, if_true, one_ne_zero, if_false, one_mul]
    split; · subst i; rw [show ten (v.map fun x => (1, x)) 0 = 1 from e4 v]; ring
    · rw [mul_zero], sum_add_distrib, sum_ite_eq', if_pos (mem_range.2 (Nat.two_pow_pos _)), mul_sub, e, ← mle_cmul, TowerProofs.mle, TowerProofs.mle, mle_add, folds_sum]
  simp only [A, TowerProofs.mle, TowerProofs.ip, mul_sum, mul_add, mul_assoc]; ring
#print axioms pre_ok
end Vk
end TowerProofs.ReferenceVerifier
