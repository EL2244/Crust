import RecursiveGate.FastDecider
import RecursiveVerifier.EvaluatorTables
/-! The fast evaluators equal the reference ones, so they compute the table that the files define. -/
open Finset Classical
set_option linter.deprecated false
namespace RecursiveGate
open TowerProofs TowerField CompiledCircuits RecursiveVerifier RecursiveVerifier.ProductDecider
open TowerProofs.HiddenFolds (Cl)
open LedgerRules.BackendDecider hiding V om el ch add rd sq Out run sum prod
open RowChecker (goU xtU kU)
theorem and1 (b : U) : b &&& 1 = 0 ∨ b &&& 1 = 1 := by simp only [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_one, UInt64.toNat_zero, Nat.and_one_is_mod]; omega
theorem mk1_and (x b : U) : x &&& mk1 b = if b &&& 1 == 1 then x else 0 := by
  unfold mk1; rcases and1 b with e | e <;> rw [e]
  · exact UInt64.and_zero
  · exact UInt64.and_neg_one
theorem xb_eq (a : U) : xb a = xtU a := by
  have : (a >>> 63) &&& (1 : U) = a >>> 63 := by
    have := a.toNat_lt; simp only [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rw [show (63 : UInt64).toNat % 64 = 63 from rfl]; omega
  rw [xb, xtU, mk1_and, this]
theorem goU_acc : ∀ n a b r, goU n a b r = r ^^^ goU n a b 0
  | 0, _, _, _ => UInt64.xor_zero.symm
  | n + 1, a, b, r => by rw [goU, goU, goU_acc n, goU_acc n _ _ (ite _ _ _)]; split <;> simp [UInt64.xor_assoc]
theorem goU_s (n a b) : goU (n + 1) a b 0 = (a &&& mk1 b) ^^^ goU n (xb a) (b >>> 1) 0 := by rw [goU, goU_acc, mk1_and, xb_eq]; simp
theorem go9_eq : ∀ n a b c x y z r s t, go9 n a b c x y z r s t = let G := (goU n · · 0)
    ⟨r ^^^ (G a x ^^^ (G b z ^^^ G c y)), s ^^^ (G a y ^^^ G b x ^^^ (G b z ^^^ G c y) ^^^ G c z), t ^^^ (G a z ^^^ G b y ^^^ G c x ^^^ G c z)⟩
  | 0, _, _, _, _, _, _, _, _, _ => by simp [go9, goU]
  | n + 1, a, b, c, x, y, z, r, s, t => by
    have d : ∀ p q m, (p ^^^ q) &&& mk1 m = (p &&& mk1 m) ^^^ (q &&& mk1 m) := fun p q m => by simp only [mk1_and]; split <;> simp
    simp only [go9, go9_eq n, goU_s, d, F.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ac_rfl
theorem km_eq (a b) : km a b = goU 64 a b 0 := by
  have z : ∀ n a, goU n a 0 0 = 0 := fun n => by induction n with | zero => exact fun _ => rfl | succ n i => exact fun a => i _
  unfold km kU; split; rw [beq_iff_eq.1 ‹(b == 0) = true›, z]; rfl
theorem fm_eq (u v) : fm u v = u * v := by show _ = F.mul u v; simp only [fm, go9_eq, F.mul, km_eq, UInt64.zero_xor]
theorem eqF_eq : eqF = eq := by funext r; simp only [eqF, eq, fm_eq]
theorem φ_inj {x y : F} (h : φ x = φ y) : x = y := by
  have := iF_inj h; cases x; cases y; simp only [F.t, T.mk.injEq, UInt64.toBitVec_inj] at this; rw [this.1, this.2.1, this.2.2]
variable {k b : ByteArray} {C : ℕ → ByteArray} {zb nb g c ib : ℕ}
theorem wu_eq (b i) : wu b i = .ofNat (CompiledCircuits.wd b i) := by
  unfold wu CompiledCircuits.wd; split; swap; rfl
  simp only [CompiledCircuits.le, b8, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_uInt8ToNat, Nat.add_assoc, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero]; rfl
theorem wd_lt (b i) : CompiledCircuits.wd b i < 2 ^ 64 := by
  have : ∀ n o, CompiledCircuits.le b o n < 256 ^ n := fun n => by
    induction n with | zero => exact fun _ => Nat.one_pos | succ n i => intro o; have := i (o + 1); have := (b.get! o).toNat_lt; rw [CompiledCircuits.le, pow_succ]; omega
  unfold CompiledCircuits.wd; split; exact this 8 _; positivity
theorem wn_eq (b i) : wn b i = CompiledCircuits.wd b i := by rw [wn, wu_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (wd_lt b i)]
theorem look_eq (eb ew n j w) : φ (look (tab eb ew n) eb ew j w) = φ eb[j]! * φ ew[w]! := by
  rw [← φ_mul, look, fm_eq]; split; swap; rfl
  next h => rw [tab] at h ⊢; rw [φ_tab, trunc, if_pos (by simpa using h.2.2), fm_eq, show (46 * j + (w - 166)) / 46 = j by omega, show 166 + (46 * j + (w - 166)) % 46 = w by omega]
/-- the coefficient of the entry at word p -/
def co (b : ByteArray) (p : ℕ) : T := ⟨.ofNat 64 (CompiledCircuits.wd b (p + 1)), .ofNat 64 (CompiledCircuits.wd b (p + 2)), .ofNat 64 (CompiledCircuits.wd b (p + 3))⟩
theorem ents_eq (f) : ∀ n p r s t, φ (ents b f n p r s t) = φ ⟨r, s, t⟩ + ∑ i ∈ range n, iF (co b (p + 4 * i)) * φ (f (CompiledCircuits.wd b (p + 4 * i)))
  | 0, _, _, _, _ => by simp [ents]
  | n + 1, p, r, s, t => by
    have e : ∀ u : F, u = f (wn b p) * ⟨wu b (p + 1), wu b (p + 2), wu b (p + 3)⟩ → φ (ents b f n (p + 4) (r ^^^ u.a) (s ^^^ u.b) (t ^^^ u.c)) = φ ⟨r, s, t⟩ + ∑ i ∈ range (n + 1), iF (co b (p + 4 * i)) * φ (f (CompiledCircuits.wd b (p + 4 * i))) := by
      rintro _ rfl; rw [ents_eq f n, sum_range_succ', ← add_assoc, add_right_comm]
      refine congrArg₂ _ ((φ_add ⟨r, s, t⟩ _).trans (congrArg _ ?_)) (sum_congr rfl fun i _ => by rw [show p + 4 + 4 * i = p + 4 * (i + 1) by omega])
      rw [φ_mul, mul_comm, wn_eq, wu_eq, wu_eq, wu_eq]; rfl
    have o : ∀ a, km a 1 = a := fun a => UInt64.toBitVec_inj.1 ((RowChecker.kU_eq a 1).trans (kmul_one _))
    have z : ∀ a, km a 0 = 0 := fun _ => rfl
    rw [ents]; dsimp only; split_ifs with x y w
    · exact e ⟨_, _, _⟩ (by show _ = F.mul _ _; simp [x, F.mul, o, z])
    · exact e ⟨_, _, _⟩ (by show _ = F.mul _ _; simp [y, F.mul, o, z])
    · exact e ⟨_, _, _⟩ (by show _ = F.mul _ _; simp [w, F.mul, o, z])
    · exact e _ (fm_eq ..)
/-- word of entry i of row r -/
def at_ (b : ByteArray) (o r i : ℕ) : ℕ := o + 2 + CompiledCircuits.wd b o + 4 * (fst b o r + i)
theorem msum_eq (e f o) : φ (msum b e f o) = ∑ r ∈ range (CompiledCircuits.wd b o), φ (e r) * ∑ i ∈ range (cnt b o r), iF (co b (at_ b o r i)) * φ (f (CompiledCircuits.wd b (at_ b o r i))) := by
  rw [msum, wn_eq]; simp only [at_, mul_add, ← add_assoc]; generalize o + 2 + CompiledCircuits.wd b o = a; generalize CompiledCircuits.wd b o = n
  induction n with
  | zero => exact φ_0
  | succ n i => rw [Nat.fold_succ, sum_range_succ, ← i]; split; simp [*]; rw [φ_add, fm_eq, φ_mul, ents_eq, show φ ⟨0, 0, 0⟩ = 0 from φ_0, zero_add]
theorem rowC_eq (o r y) : rowC b o r y = (List.range (cnt b o r)).map fun i => let x := CompiledCircuits.wd b (at_ b o r i); ((if x / 256 < CompiledCircuits.wd b 5 then x else x + 256 * y) - 256 * CompiledCircuits.wd b 1, co b (at_ b o r i)) := by
  simp only [rowC, cnt, fst, wn_eq, at_, List.range'_eq_map_range, List.map_map]; rfl
theorem rowv_map (f o) (u : ℕ → ℕ × T) : ∀ n, φ (rowv f o ((List.range n).map u)) = ∑ i ∈ range n, iF (u i).2 * φ (f ((u i).1 + o)) := fun n => by
  induction n generalizing u with
  | zero => exact φ_0
  | succ n i =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, rowv, φ_add, i, sum_range_succ', add_comm]; congr 1
    rw [show iF (u 0).2 = φ (fT (u 0).2) from rfl]; dsimp only; split; rw [‹fT _ = _›, φ_1, one_mul]; exact φ_mul _ _
theorem allE_ok {p o} (h : allE b p o = true) {r i} (x : r < CompiledCircuits.wd b o) (y : i < cnt b o r) : p (CompiledCircuits.wd b (at_ b o r i) / 256) = true := by
  rw [allE, wn_eq] at h; simp only [wn_eq, Nat.all_eq_finRange_all, List.all_eq_true] at h
  simpa only [at_, mul_add, ← add_assoc] using h ⟨r, x⟩ (List.mem_finRange _) ⟨i, y⟩ (List.mem_finRange _)
theorem cOkF_sp (h : cOkF b zb nb = true) : CompiledCircuits.wd b 1 = zb ∧ kb b ≤ nb ∧ ∀ q < 32, let O := offs b; nrow b O q ≤ 2 ^ (nb + 2) ∧
    (∀ r < CompiledCircuits.wd b O[q]!, ∀ i < cnt b O[q]! r, let x := CompiledCircuits.wd b (at_ b O[q]! r i) / 256; (zb ≤ x ∧ x < 2 ^ nb) ∧ (x < CompiledCircuits.wd b 5 ∨ x % 2 ^ kb b = 0 ∧ x + 2 ^ kb b ≤ 2 ^ nb)) ∧
    ∀ r < CompiledCircuits.wd b O[32 + q]!, ∀ i < cnt b O[32 + q]! r, let x := CompiledCircuits.wd b (at_ b O[32 + q]! r i) / 256; zb ≤ x ∧ x < 2 ^ nb := by
  simp only [cOkF, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, fun q l => ⟨(h.2 q l).1.1, fun r x i y => by simpa using allE_ok (h.2 q l).1.2 x y, fun r x i y => by simpa using allE_ok (h.2 q l).2 x y⟩⟩
theorem cOkF_ok (h : cOkF b zb nb = true) : cOk b zb nb = true := by
  obtain ⟨a, -, h⟩ := cOkF_sp h
  simp only [cOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨a, fun q l => ⟨(h q l).1, fun r _ e m => ?_⟩⟩
  have p := Nat.two_pow_pos (kb b); have := Nat.mod_lt r p
  rw [matC, ← kb] at m; rw [pow_add]; split_ifs at m with u v
  · rw [rowC_eq] at m; obtain ⟨i, x, rfl⟩ := List.mem_map.1 m; have := (h q l).2.1 _ ((Nat.div_lt_iff_lt_mul p).2 u) i (List.mem_range.1 x); dsimp only at this ⊢; split <;> omega
  · rw [rowC_eq] at m; obtain ⟨i, x, rfl⟩ := List.mem_map.1 m; have := (h q l).2.2 _ v i (List.mem_range.1 x); dsimp only at this ⊢; split <;> omega
  · cases m
theorem cOkF_empty : cOkF .empty 0 0 = true := by decide +kernel
theorem eq_size (r : Fs) : (eq r).size = 2 ^ r.size := by
  obtain ⟨l⟩ := r; rw [eq, ← Array.foldl_toList]; dsimp only
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l y i => rw [List.foldl_append]; simp at i ⊢; rw [i, pow_succ, mul_two]
theorem marg_eq {r : Fs} {j} (l : j ≤ r.size) (x) : φ (marg (eq r) j)[x]! = eqT ((ls r).drop j) x := by
  have s := ls_len r
  unfold marg; split; subst j; exact φ_eq r x
  rw [φ_tab, eq_size, Nat.pow_div l two_pos, trunc]; split; swap; exact (eqT_hi _ _ (by rw [List.length_drop, s]; omega)).symm
  rw [ProductDecider.φ_sum, sum_congr rfl fun i m => by rw [φ_eq, eqT_cut _ (s ▸ l) (mem_range.1 m)], sum_eqT (by simp) fun _ => eqT ((ls r).drop j) x, mle_c]
theorem valF_eq (h : cOkF b zb nb = true) {pr pb ew : Fs} (l : kb b ≤ pr.size ∧ nb ≤ pb.size) (es n) : valF b es pr pb (eq pr) (eq pb) ew (tab (eq pb) ew n) = valC pr.size b es (eq pr) (gv (grid (eq pb) ew) (eq pb) ew) := by
  obtain ⟨a, j, h⟩ := cOkF_sp h; have p := Nat.two_pow_pos (kb b); have s := ls_len pr; have t := ls_len pb
  apply φ_inj; simp only [valF, valC, fm_eq, eqF_eq, wn_eq, ProductDecider.φ_sum, φ_if, φ_add, φ_mul, msum_eq, φ_eq, look_eq, apply_ite φ (_ < _), marg_eq l.1, marg_eq (j.trans l.2), ← kb.eq_1]
  refine sum_congr rfl fun q m => congrArg _ ?_
  obtain ⟨-, u, v⟩ := h q (mem_range.1 m)
  rw [sum_subset (range_mono (min_le_left (nrow b (offs b) q) (2 ^ pr.size))) fun x a c => by rw [eqT_hi _ _ (by simp at a c; rw [s]; omega), zero_mul], nrow, ← kb, sum_range_add, mul_comm _ (2 ^ _), sum_split]
  refine congrArg₂ _ (sum_congr rfl fun r x => ?_) (sum_congr rfl fun r x => congrArg _ ?_) <;> replace x := mem_range.1 x
  · rw [sum_congr rfl (s₁ := range (2 ^ kb b)) fun y w => by
      rw [matC, if_pos (by have := mem_range.1 w; nlinarith), (dm (mem_range.1 w) r).1, (dm (mem_range.1 w) r).2, rowC_eq, rowv_map, eqT_cut _ (s ▸ l.1) (mem_range.1 w), mul_comm (eqT _ y), mul_assoc, mul_sum], ← mul_sum, sum_comm]
    refine congrArg _ (sum_congr rfl fun i w => ?_)
    have := u r x i (mem_range.1 w); simp only [φ_gv, φ_eq, mul_left_comm (eqT _ _) (iF _), ← mul_sum, a] at this ⊢; generalize CompiledCircuits.wd b (at_ _ _ _ _) = z at *
    refine congrArg _ ?_; split
    · rw [Nat.sub_add_cancel (by omega), sum_eqT (by simp) fun _ => eqT (ls pb) (z / 256) * φ ew[z % 256]!, mle_c]
    · have e : φ (ew.map (· * LedgerRules.BackendDecider.sum (2 ^ kb b) fun c => (eq (pr.extract 0 (kb b)))[c]! * (eq (pb.extract 0 (kb b)))[c]!))[z % 256]! = φ ew[z % 256]! * ∑ c ∈ range (2 ^ kb b), eqT ((ls pr).take (kb b)) c * eqT ((ls pb).take (kb b)) c := by
        by_cases d : z % 256 < ew.size
        · rw [getElem!_pos _ _ (by simpa), getElem!_pos ew _ d, Array.getElem_map]; simp only [φ_mul, ProductDecider.φ_sum, φ_eq, ls_ext, List.drop_zero, Nat.sub_zero]
        · rw [φ_hi (by simpa using d), φ_hi (by omega), zero_mul]
      rw [e, mul_sum, mul_sum]; refine sum_congr rfl fun y w => ?_
      have d := Nat.div_add_mod (z / 256) (2 ^ kb b)
      rw [Nat.sub_add_cancel (by omega), show (z + 256 * y) % 256 = z % 256 by omega, show (z + 256 * y) / 256 = y + 2 ^ kb b * (z / 256 / 2 ^ kb b) by omega, eqT_cut _ (by omega) (mem_range.1 w)]; ring
  · rw [matC, mul_comm _ (2 ^ _), if_neg (by omega), Nat.add_sub_cancel_left, if_pos x, rowC_eq, rowv_map]
    refine sum_congr rfl fun i w => congrArg _ ?_
    have := v r x i (mem_range.1 w); simp only [φ_gv, φ_eq, mul_zero, add_zero, ite_self, a] at this ⊢; rw [Nat.sub_add_cancel (by omega)]
theorem v2F_n (o : cOkF b zb nb = true) {cf t Q : Fs} (lt : nb + 6 ≤ t.size) (lq : nb + 8 ≤ Q.size) : v2F b cf t Q = v2n b cf t Q := by
  have := (cOkF_sp o).2.1
  simp only [v2F, v2n, eqF_eq]; rw [valF_eq o (by simp; omega)]; simp
theorem par_eq {α β} (f : α → β) (l) : LedgerRules.BackendDecider.par f l = l.map f := by unfold LedgerRules.BackendDecider.par; rw [Array.map_map]; rfl
theorem decF_eq (l : 13 ≤ g) (hC : ∀ i, 0 < i → i < 2 ^ ib → ∃ zb nb, nb ≤ c ∧ cOkF (C i) zb nb = true) (A) : decF k C g c ib A = ProductDecider.decider k C g c ib A := by
  unfold decF ProductDecider.decider; by_cases s : A.size = g + c + 8 + (5 + ib) + 1; swap; simp [s]
  have p := Nat.two_pow_pos ib
  refine congrArg (fun x => _ && decide (_ = x)) (φ_inj ?_)
  have z : ∀ x y : Fs, (#[x, y].map eq)[0]! = eq x ∧ (#[x, y].map eq)[1]! = eq y := by simp
  simp only [valA, ProductDecider.val, par_eq, eqF_eq, φ_add, ProductDecider.φ_sum, φ_tab, trunc, p, if_true, z]
  refine congrArg₂ _ rfl (sum_congr rfl fun i m => ?_)
  have m := mem_range.1 m; obtain ⟨z, n, a, o⟩ := hC (i + 1) (by omega) (by omega)
  have e : (A.extract 0 g).size = g := by simp; omega
  rw [if_pos (by omega), if_neg (by omega)]; exact congrArg φ ((valF_eq o (pr := A.extract 0 g) (pb := A.extract g (g + c)) ⟨by unfold kb; omega, by simp; omega⟩ _ _).trans (by rw [e]))
/-- The decider: the value is the table at the point -/
theorem decF_ok (h : kOk k = true) (l : 14 ≤ g ∧ 6 ≤ c) (hC : ∀ i, 0 < i → i < 2 ^ ib → ∃ zb nb, nb ≤ c ∧ cOkF (C i) zb nb = true) {A} (d : decF k C g c ib A = true) :
    let n := g + c + 8 + (5 + ib); φ A[n]! = mle ((List.range n).map fun i => φ A[i]!) (Mx g c (Mt k C)) :=
  decider_ok h l (fun i p q => let ⟨z, n, a, o⟩ := hC i p q; ⟨z, n, a, cOkF_ok o⟩) ((decF_eq (g := g) (by omega) hC A).symm.trans d)
theorem v2F_eq (o : cOkF b zb nb = true) (N : Fr FF Cl) (e : ∀ q < 32, N.Mg q = fun r => mgL (256 * zb) (Gm b q r)) {μ a} {cf t Q : Fs} (lt : nb + 6 ≤ t.size) (lq : Q.size = nb + 8) (hc : ∀ q < 32, φ cf[q]! = N.cf μ a (ls t) q) :
    φ (v2F b cf t Q) = N.v2 μ a (ls t) (ls Q) := v2F_n o lt lq.ge ▸ v2_eq (cOkF_ok o) N e lq hc
#print axioms decF_ok
#print axioms v2F_eq
#print axioms cOkF_ok
end RecursiveGate
