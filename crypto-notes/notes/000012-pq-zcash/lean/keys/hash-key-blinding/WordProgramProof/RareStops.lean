import WordProgramProof.SimulatorTape
/-! The prover's two stops are rare, whatever the messages: round by round, and on a uniform vector of coins. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
open IP
variable {K Msg Cell Qq S : Type} [Field K]
def N01 (l : List K) : Prop := ∀ x ∈ l, x ≠ 0 ∧ x ≠ 1
def N0 (l : List K) : Prop := ∀ x ∈ l, x ≠ 0
theorem N01.prod {l : List K} (h : N01 l) : l.prod ≠ 0 := List.prod_ne_zero fun m => (h 0 m).1 rfl
theorem N01.eqT : ∀ {l : List K}, N01 l → ∀ i < 2 ^ l.length, eqT l i ≠ 0
  | [], _, i, h => by simp at h; simp [TowerProofs.eqT, h]
  | x :: l, h, i, u => by
    have := h x (.head _)
    refine mul_ne_zero ?_ (N01.eqT (fun y m => h y (.tail _ m)) _ (Nat.div_lt_of_lt_mul (by rwa [List.length_cons, pow_succ'] at u)))
    split; exacts [sub_ne_zero.2 this.2.symm, this.1]
theorem N0.map {l : List K} (h : N0 l) {a} (n : a ≠ 0) : N0 (l.map (a * ·)) := List.forall_mem_map.2 fun x m => mul_ne_zero n (h x m)
theorem N0.app {a b : List K} (x : N0 a) (y : N0 b) : N0 (a ++ b) := List.forall_mem_append.2 ⟨x, y⟩
theorem N0.get {l : List K} (h : N0 l) {i} (u : i < l.length) : l.getD i 0 ≠ 0 := by rw [List.getD_eq_getElem _ _ u]; exact h _ (List.getElem_mem u)
variable [CharP K 2]
theorem N01.pw {l : List K} (h : N01 l) : N0 (pw l) := by
  induction l using List.reverseRecOn with
  | nil => exact nofun
  | append_singleton l x ih =>
    obtain ⟨a, b⟩ := List.forall_mem_append.1 h; have b := b x (.head _)
    rw [pw_snoc]; refine ((ih a).map b.1).app ?_
    simp only [N0, List.forall_mem_cons, sq, ← mul_one_add]
    exact ⟨one_ne_zero, mul_ne_zero b.1 fun e => b.2 (CharTwo.add_eq_zero.1 e).symm, nofun⟩
variable [Fintype K]
omit [CharP K 2] in
theorem root1 {f : K → K} (i : Function.Injective f) (a) : pr (f · = a) ≤ 1 / Fintype.card K := pr_card (Nat.cast_le_one.2 (card_le_one.2 fun x (m : x ∈ ({x | f x = a} : Finset K)) y n => i ((mem_filter.1 m).2.trans (mem_filter.1 n).2.symm)))
theorem root2 (a b : K) : (pr fun x => ¬ (a + x ≠ 0 ∧ b + x ^ 2 ≠ 0)) ≤ 2 / Fintype.card K :=
  (pr_or fun x => by tauto).trans ((add_le_add (root1 (add_right_injective a) 0) (root1 ((add_right_injective b).comp (frobenius_inj K 2)) 0)).trans_eq (by ring))
theorem ew_step {ta rs : List K} (h : N0 (ew ta rs)) : (pr fun r => ¬ N0 (ew ta (rs ++ [r]))) ≤ 2 / Fintype.card K :=
  (pr_mono fun r => mt fun x => by rw [ew_snoc]; exact h.app (by simpa [N0] using x)).trans (root2 (ta.getD rs.length 0) (ta.getD rs.length 0))
omit [CharP K 2]
theorem n01_step {rs : List K} (h : N01 rs) : (pr fun r => ¬ N01 (rs ++ [r])) ≤ 2 / Fintype.card K :=
  (pr_or (p := (id · = 0)) (q := (id · = 1)) fun r x => by by_contra z; exact x (List.forall_mem_append.2 ⟨h, by simpa using z⟩)).trans ((add_le_add (root1 Function.injective_id 0) (root1 Function.injective_id 1)).trans_eq (by ring))
theorem n0_step {rs : List K} (h : N0 rs) : (pr fun r => ¬ N0 (rs ++ [r])) ≤ 1 / Fintype.card K :=
  (pr_mono (q := (id · = 0)) fun r x => by by_contra z; exact x (h.app (by simpa [N0] using z))).trans (root1 Function.injective_id 0)
theorem u_step {n} {f : ℕ → K} {rs : List K} (h : N01 rs ∧ ∃ i < 2 ^ (n + 1), folds rs f i ≠ 0) : (pr fun r => ¬ (N01 (rs ++ [r]) ∧ ∃ i < 2 ^ n, folds (rs ++ [r]) f i ≠ 0)) ≤ 3 / Fintype.card K :=
  (pr_or fun _ => not_and_or.1).trans ((add_le_add (n01_step h.1) (by simpa only [folds_snoc] using fold_nz (pow_succ' 2 n ▸ h.2))).trans_eq (by ring))
theorem seq (I : ℕ → List K → Prop) {δ : ℝ} (d : 0 ≤ δ) (h : ∀ n rs, I (n + 1) rs → (pr fun r => ¬ I n (rs ++ [r])) ≤ δ) (n) (i : I n []) : (pr fun c : Fin n → K => ¬ I 0 (List.ofFn c)) ≤ n * δ := by
  have e : ∀ l s : List K, l.foldl (fun rs r => rs ++ [r]) s = s ++ l := fun l => by induction l <;> simp_all
  simpa only [e, List.nil_append, sum_const, card_range, nsmul_eq_mul] using pr_seq (fun rs r => rs ++ [r]) I (fun _ => δ) (fun _ => d) h n [] i
namespace Fr
variable (F : Fr K Msg Cell) {C : PC K Qq Msg Cell S} (c : Co K)
/-- the front, returning its coins -/
def frontC : IP Msg Cell (Co K × K × Msg) := chal F.cta fun t => (rounds (F.ch 1) 2 (stE F.dK (F.ta t)) 9 [] 0).bind fun a => (rounds (F.ch 1) 2 (stP F.dK) 6 [] a.2).bind fun b =>
  send 2 fun m => chal (F.ch 1) fun th => (rounds (F.ch 1) 2 (stP F.dK) 7 [] (b.2 + F.dK m 0 * (F.dK m 1 + th) + th ^ 2 * F.dK m 1 + F.P.pubK (eqT a.1) (F.gW b.1 th) F.u)).bind fun r =>
  (rounds (F.ch 0) 1 (stS F.dK) 7 [] r.2).bind fun d => (rounds (F.ch 1) 2 (stP F.dK) F.LR [] d.2).bind fun e =>
  send 3 fun n => chal (F.ch 2) fun be => ret (⟨F.ta t, a.1, b.1, r.1, d.1, e.1, F.dK m 0, F.dK m 1, th, be⟩, e.2, n)
def GoodCoins : Prop := (((N0 (ew c.ta c.rho) ∧ N01 c.s) ∧ c.bb + c.th ≠ 0 ∧ c.ab + c.th ^ 2 ≠ 0) ∧ N01 c.r) ∧ N0 c.sg
def aT (i : ℕ) : K := if i < F.w then F.A c (i * F.m + (F.m - 1)) else 0
variable {F c} [CharP K 2] (h : F.HO C) (m : F.m < F.L + 61) (g : GoodCoins c) (l : c.rho.length = 9 ∧ c.s.length = 6 ∧ c.r.length = 7 ∧ c.sg.length = 7)
omit [Fintype K] in
include g l in
theorem y_nz {n} (u : F.L ≤ n ∧ n < F.L + 61) : (F.y c).getD n 0 ≠ 0 := by
  obtain ⟨⟨⟨⟨a, b⟩, d⟩, e⟩, f⟩ := g; unfold L at u
  rw [y, List.getD_append_right _ _ _ _ (by simpa using u.1)]
  exact ((((a.map b.prod).app b.pw).map e.prod).app (e.pw.app ((N0.map (by simpa [N0] using d) e.prod).app (N0.app (by simp [N0]) f)))).get (by simp [ew_len, pw_len, l]; omega)
include h m g l
omit [Fintype K] in
theorem aT_nz : N01 ([] : List K) ∧ ∃ i < 2 ^ F.LR, folds [] (F.aT c) i ≠ 0 := by
  obtain ⟨-, n1, n2, n3, -⟩ := h.num
  obtain ⟨w, e⟩ : ∃ w, F.w = w + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by simp [e] at n3
  have ns : F.NS = w * F.m + F.m + F.m := by rw [NS, e]; ring
  rw [e, Nat.succ_mul] at n3
  exact ⟨nofun, w, by omega, by have := xs_lt h; rw [folds_nil, aT, if_pos (by omega), A, if_neg (by omega), zero_add]; exact y_nz g l (by omega)⟩
theorem be_step (lu : c.u.length = F.LR) (u : N01 c.u ∧ ∃ i < 2 ^ 0, folds c.u (F.aT c) i ≠ 0) : (pr fun be => ¬ (F.T1 { c with be } ∧ F.T2 { c with be })) ≤ 2 / Fintype.card K := by
  obtain ⟨-, n1, n2, n3, -⟩ := h.num; obtain ⟨u, i, z, v⟩ := u; obtain rfl : i = 0 := by omega
  have a : F.a c (F.m - 1) ≠ 0 := by unfold aT at v; rwa [← mle, mle_eq, ip, lu, sum_tr n1] at v
  have t : F.T1 c := ⟨a, u.eqT _ (lu ▸ (Nat.div_lt_of_lt_mul (mul_comm F.w _ ▸ n3)).trans_le n1)⟩
  refine (pr_or (p := (id · = 0)) (q := fun be => be * F.a c F.xs + F.e c F.xs = 0) fun be x => by by_contra z; exact x ⟨t, not_or.1 z⟩).trans ((add_le_add (root1 Function.injective_id 0) (?_ : _ ≤ (1 : ℝ) / Fintype.card K)).trans_eq (by ring))
  by_cases k : F.a c F.xs = 0; swap; exact root1 ((add_left_injective _).comp (mul_left_injective₀ k)) 0
  rw [pr_false fun be => ?_]; positivity
  have := xs_lt h; have x : F.xs ≠ F.m - 1 := fun e => a (e ▸ k)
  rw [k, mul_zero, zero_add, e]
  by_cases o : F.m - 1 - F.xs < F.L
  · rw [y, List.getD_append _ _ _ _ (by simpa [L] using o), List.getD_replicate _ (show _ < 1 + 2 * F.LR from o), mul_zero, zero_add, show F.m - 1 - F.xs = F.m - 2 - F.xs + 1 by omega]; exact u.pw.get (by rw [pw_len, lu]; unfold L at o; omega)
  · rw [List.getD_eq_default (_ :: _) _ (by rw [List.length_cons, pw_len, lu]; unfold L at o; omega), add_zero]; exact mul_ne_zero u.prod (y_nz g l (by omega))
omit g l
/-- round by round: every coin has at most 3 bad values -/
theorem live [Fintype Cell] {ε : ℝ} (e0 : 0 ≤ ε) (d0 : Draw ε (1 / Fintype.card K) (F.ch 0)) (d1 : Draw ε (3 / Fintype.card K) (F.ch 1)) (d2 : Draw ε (2 / Fintype.card K) (F.ch 2)) : Safe ε (fun z => F.T1 z.1 ∧ F.T2 z.1) F.frontC := by
  have d := d1.le (show 2 / _ ≤ _ by gcongr; norm_num)
  refine safe_chal0 e0 fun t => (safe_rounds d (fun _ rs _ => N0 (ew (F.ta t) rs)) (fun _ _ _ _ => ew_step) _ [] _ (List.forall_mem_nil _)).bind fun a x => (safe_rounds d (fun _ rs _ => N01 rs) (fun _ _ _ _ => n01_step) _ _ _ (List.forall_mem_nil _)).bind fun b y n =>
    safe_chal d _ (root2 (F.dK n 1) (F.dK n 0)) fun th z => (safe_rounds d (fun _ rs _ => N01 rs) (fun _ _ _ _ => n01_step) _ _ _ (List.forall_mem_nil _)).bind fun r u => (safe_rounds d0 (fun _ rs _ => N0 rs) (fun _ _ _ _ => n0_step) _ _ _ (List.forall_mem_nil _)).bind fun s v => ?_
  have g := fun o => (⟨⟨⟨⟨x.1, y.1⟩, not_not.1 z⟩, u.1⟩, v.1⟩ : GoodCoins ⟨F.ta t, a.1, b.1, r.1, s.1, o, F.dK n 0, F.dK n 1, th, 0⟩)
  exact (safe_rounds d1 (fun k rs _ => N01 rs ∧ ∃ i < 2 ^ k, folds rs _ i ≠ 0) (fun _ _ _ _ => u_step) _ _ _ (aT_nz h m (g []) ⟨x.2, y.2, u.2, v.2⟩)).bind fun o w _ =>
    safe_chal d2 _ (be_step h m (g o.1) ⟨x.2, y.2, u.2, v.2⟩ (w.2.trans (zero_add _)) w.1) fun _ => not_not.1
/-- ab: on uniform coins, with a, b any functions of the coins before them -/
theorem stops (ta : List K) (ab : (Fin 9 → K) × (Fin 6 → K) → K × K) : (pr fun x : ((((((Fin 9 → K) × (Fin 6 → K)) × K) × (Fin 7 → K)) × (Fin 7 → K)) × (Fin F.LR → K)) × K =>
    let c : Co K := ⟨ta, .ofFn x.1.1.1.1.1.1, .ofFn x.1.1.1.1.1.2, .ofFn x.1.1.1.2, .ofFn x.1.1.2, .ofFn x.1.2, (ab x.1.1.1.1.1).1, (ab x.1.1.1.1.1).2, x.1.1.1.1.2, x.2⟩; ¬ (F.T1 c ∧ F.T2 c)) ≤ (55 + 3 * F.LR) / Fintype.card K := by
  have st : ∀ {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} {q : A → B → Prop} {a b : ℝ}, (pr fun x => ¬ p x) ≤ a → 0 ≤ b → (∀ x, p x → (pr fun y => ¬ q x y) ≤ b) → (pr fun z : A × B => ¬ (p z.1 ∧ q z.1 z.2)) ≤ a + b :=
    fun x y z => (pr_prod2 y fun a n => by simpa only [not_not.1 n, true_and] using z a (not_not.1 n)).trans (add_le_add x le_rfl)
  have s := fun n => seq (K := K) (fun _ => N01) (by positivity) (fun _ _ => n01_step) n nofun
  let c := fun (x : ((((Fin 9 → K) × (Fin 6 → K)) × K) × (Fin 7 → K)) × (Fin 7 → K)) u => (⟨ta, .ofFn x.1.1.1.1, .ofFn x.1.1.1.2, .ofFn x.1.2, .ofFn x.2, u, (ab x.1.1.1).1, (ab x.1.1.1).2, x.1.1.2, 0⟩ : Co K)
  have := st (st (st (st (st (st (seq (fun _ rs => N0 (ew ta rs)) (by positivity) (fun _ _ => ew_step) 9 nofun) (by positivity) fun _ _ => s 6) (by positivity) fun x _ => root2 (ab x).2 (ab x).1) (by positivity) fun _ _ => s 7) (by positivity)
    fun _ _ => seq (fun _ => N0) (by positivity) (fun _ _ => n0_step) 7 nofun) (by positivity) fun x g => seq (fun k rs => N01 rs ∧ ∃ i < 2 ^ k, folds rs (F.aT (c x [])) i ≠ 0) (by positivity) (fun _ _ => u_step) _ (aT_nz h m (c := c x []) g (by simp [c])))
    (by positivity) fun x g => be_step h m (c := c x.1 (.ofFn x.2)) g.1 (by simp [c]) (by simp [c]) g.2
  exact (pr_mono fun x => mt And.right).trans (this.trans_eq (by push_cast; ring))
omit h m [CharP K 2] [Fintype K] in
theorem front_eq : F.front = F.frontC.bind fun z => ret (F.out z.1 z.2.1 (F.dK z.2.2)) := by
  have a : ∀ {α β γ} (p : IP Msg Cell α) (f : α → IP Msg Cell β) (g : β → IP Msg Cell γ), (p.bind f).bind g = p.bind fun a => (f a).bind g := fun p _ _ => by induction p <;> simp only [IP.bind, *]
  have b : ∀ {X α β} (π : Cell → Option X) (k : X → IP Msg Cell α) (g : α → IP Msg Cell β), (chal π k).bind g = chal π fun c => (k c).bind g := fun π _ _ => by simp only [chal, IP.bind]; congr; funext _; congr; funext y; cases π y <;> rfl
  simp only [front, frontC, a, b, IP.bind]
#print axioms live
#print axioms stops
#print axioms front_eq
end Fr
end TowerProofs.SlotPrograms
