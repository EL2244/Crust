import LedgerRules.WeightSlicesSuffice
/-! Degrees. Axes 0 to 6 are the atoms (0, 7), …, (0, 13); axis 7 is the group (5, ·), (11, ·); axis 8 is the group (4, ·). -/
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
open TowerProofs LedgerRules.ChainCircuits.ChildWeights Finset
abbrev F := Val → M
def np (j : ℕ) : ℕ := if j < 7 then 2 else if j = 7 then 25 else 5
/-- point k of axis j: the atom is k, or all atoms of the group but number k are 0 -/
noncomputable def pt (j k : ℕ) (v : Val) : Val := fun s i => if j < 7 then (if s = 0 ∧ i = 7 + j then (if k = 0 then 0 else 1) else v s i) else
  if j = 7 then (if s = 5 ∧ i ≠ k ∨ s = 11 ∧ i + 8 ≠ k then 0 else v s i) else if s = 4 ∧ i ≠ k then 0 else v s i
noncomputable def co (j k : ℕ) (v : Val) : M := if j < 7 then (if k = 0 then 1 + v 0 (7 + j) else v 0 (7 + j)) else 1
def Free (j : ℕ) (f : F) : Prop := ∀ k v, f (pt j k v) = f v
def Aff (j : ℕ) (f : F) : Prop := ∀ v, f v = ∑ k ∈ range (np j), co j k v * f (pt j k v)
theorem sum_co (j v) : ∑ k ∈ range (np j), co j k v = 1 := by
  have t : (2 : M) = 0 := one_add_one_eq_two.symm.trans (h2 1)
  unfold np co; split_ifs
  · simp [sum_range_succ, add_assoc, h2]
  · simp only [sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; linear_combination 12 * t
  · simp only [sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; linear_combination 2 * t
theorem Free.aff {j f} (h : Free j f) : Aff j f := fun v => by simp only [h _ v, ← sum_mul, sum_co, one_mul]
/-- degree at most 1 on every axis, and 0 on the axes outside m -/
def Cl (m : ℕ) (f : F) : Prop := ∀ j < 9, (m.testBit j = false → Free j f) ∧ Aff j f
theorem Cl.free {m f} (h : ∀ j < 9, Free j f) : Cl m f := fun j l => ⟨fun _ => h j l, (h j l).aff⟩
theorem Cl.mono {a b f} (h : Cl a f) (e : a ||| b = b) : Cl b f := fun j l => ⟨fun z => (h j l).1 (by rw [← e, Nat.testBit_or] at z; exact (Bool.or_eq_false_iff.1 z).1), (h j l).2⟩
theorem Cl.add' {a f g} (p : Cl a f) (q : Cl a g) : Cl a (f + g) := fun j l => ⟨fun z k v => congrArg₂ (· + ·) ((p j l).1 z k v) ((q j l).1 z k v),
  fun v => by rw [Pi.add_apply, (p j l).2 v, (q j l).2 v, ← sum_add_distrib]; simp only [Pi.add_apply, mul_add]⟩
theorem Cl.add {a b f g} (p : Cl a f) (q : Cl b g) : Cl (a ||| b) (f + g) := (p.mono (by rw [← Nat.or_assoc, Nat.or_self])).add' (q.mono (by rw [Nat.or_comm a, ← Nat.or_assoc, Nat.or_self]))
theorem Cl.mul {a b f g} (p : Cl a f) (q : Cl b g) (e : a &&& b = 0) : Cl (a ||| b) (f * g) := fun j l => by
  refine ⟨fun z k v => ?_, fun v => ?_⟩
  · rw [Nat.testBit_or, Bool.or_eq_false_iff] at z; exact congrArg₂ (· * ·) ((p j l).1 z.1 k v) ((q j l).1 z.2 k v)
  have := congrArg (·.testBit j) e; simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at this
  obtain z | z := this
  · rw [Pi.mul_apply, (q j l).2 v, mul_sum]; exact sum_congr rfl fun k _ => by rw [Pi.mul_apply, (p j l).1 z]; ring
  · rw [Pi.mul_apply, (p j l).2 v, sum_mul]; exact sum_congr rfl fun k _ => by rw [Pi.mul_apply, (q j l).1 z]; ring
theorem Cl.zero (a) : Cl a 0 := .free fun _ _ _ _ => rfl
theorem Cl.one (a) : Cl a 1 := .free fun _ _ _ _ => rfl
theorem Cl.sum {a} : ∀ {l : List F}, (∀ f ∈ l, Cl a f) → Cl a l.sum
  | [], _ => .zero a
  | _ :: _, h => (h _ (.head _)).add' (.sum fun f m => h f (.tail _ m))
noncomputable def AF : Alg F := AR fun s i v => v s i
/-- the axes of an atom; 512 = no bound -/
def cls (s i e : ℕ) : ℕ := if e = 0 then 0 else
  let d := if s = 0 ∧ 7 ≤ i ∧ i ≤ 13 then 2 ^ (i - 7) else if s = 5 then (if i < 25 then 128 else 512) else if s = 11 then (if i + 8 < 25 then 128 else 512) else if s = 4 then (if i < 5 then 256 else 512) else 0
  if e = 1 ∨ d = 0 then d else 512
theorem atm_cl {s i e} (h : cls s i e < 512) : Cl (cls s i e) (AF.atm s i e) := fun j l => by
  have fr : (if j < 7 then ¬ (s = 0 ∧ i = 7 + j) else if j = 7 then s ≠ 5 ∧ s ≠ 11 else s ≠ 4) → Free j (AF.atm s i e) := fun c k v => by
    show pt j k v s i ^ e = v s i ^ e; unfold pt; split_ifs at c ⊢ <;> first | rfl | omega
  have one : ∀ n t, t < n → (∀ k v, pt j k v s i = if k = t then v s i else 0) → np j = n → ¬ j < 7 → Aff j (AF.atm s i 1) := fun n t u p q r v => by
    show v s i ^ 1 = ∑ k ∈ _, co j k v * pt j k v s i ^ 1; simp [q, p, co, r, u]
  unfold cls at h ⊢
  by_cases e0 : e = 0
  · subst e0; exact Cl.free (m := 0) (fun j _ k v => show pt j k v s i ^ 0 = v s i ^ 0 by rw [pow_zero, pow_zero]) j l
  rw [if_neg e0] at h ⊢; dsimp only at h ⊢
  by_cases c : s = 0 ∧ 7 ≤ i ∧ i ≤ 13
  · simp only [if_pos c] at h ⊢
    obtain rfl : e = 1 := by by_contra n; rw [if_neg (by simp [n])] at h; omega
    rw [if_pos (.inl rfl), Nat.testBit_two_pow]
    by_cases z : i - 7 = j; swap
    · have := fr (by split_ifs <;> omega); exact ⟨fun _ => this, this.aff⟩
    refine ⟨by simp [z], fun v => ?_⟩
    obtain ⟨rfl, c⟩ := c; obtain rfl : i = 7 + j := by omega
    show v 0 _ ^ 1 = ∑ k ∈ _, co j k v * pt j k v 0 _ ^ 1; simp [np, co, pt, sum_range_succ, show j < 7 by omega]
  simp only [if_neg c] at h ⊢
  by_cases g : s = 5 ∨ s = 11 ∨ s = 4; swap
  · have := fr (by split_ifs <;> omega); exact ⟨fun _ => this, this.aff⟩
  obtain rfl : e = 1 := by by_contra n; rw [if_neg (by rintro (y | y); exact n y; split_ifs at y <;> omega)] at h; omega
  rw [if_pos (.inl rfl)] at h ⊢
  by_cases z : j = if s = 4 then 8 else 7; swap
  · have := fr (by split_ifs at z ⊢ <;> omega); exact ⟨fun _ => this, this.aff⟩
  obtain rfl | rfl | rfl := g <;> subst z <;> simp only [Nat.reduceEqDiff, if_true, if_false] at h ⊢ <;> split_ifs at h ⊢ <;> first | omega | refine ⟨fun y => absurd y (by decide), ?_⟩
  · exact one 25 i ‹_› (fun k v => by simp [pt, eq_comm]) rfl (by decide)
  · exact one 25 (i + 8) ‹_› (fun k v => by simp [pt, eq_comm]) rfl (by decide)
  · exact one 5 i ‹_› (fun k v => by simp [pt, eq_comm]) rfl (by decide)
/-- bounds on the axes, computed along the operations -/
def AD : Alg ℕ := ⟨Nat.lor, fun a b => Nat.lor (Nat.lor a b) (cond (Nat.beq (Nat.land a b) 0) 0 512), 0, 0, List.foldr Nat.lor 0, cls⟩
abbrev Sub := {x : F × ℕ // x.2 < 512 → Cl x.2 x.1}
theorem or_lt {a b : ℕ} (h : a ||| b < 512) : a < 512 ∧ b < 512 := ⟨Nat.left_le_or.trans_lt h, Nat.right_le_or.trans_lt h⟩
noncomputable def Sub.add (x y : Sub) : Sub := ⟨(x.1.1 + y.1.1, AD.add x.1.2 y.1.2), fun h => (x.2 (or_lt h).1).add (y.2 (or_lt h).2)⟩
noncomputable def Sub.mul (x y : Sub) : Sub := ⟨(x.1.1 * y.1.1, AD.mul x.1.2 y.1.2), fun h => by
  have a := or_lt h; have b := or_lt a.1
  cases e : Nat.beq (Nat.land x.1.2 y.1.2) 0
  · rw [e] at a; exact absurd a.2 (lt_irrefl _)
  · exact ((x.2 b.1).mul (y.2 b.2) (Nat.eq_of_beq_eq_true e)).mono (show (x.1.2 ||| y.1.2) ||| ((x.1.2 ||| y.1.2) ||| _) = (x.1.2 ||| y.1.2) ||| _ by rw [← Nat.or_assoc, Nat.or_self])⟩
noncomputable def AS : Alg Sub := ⟨Sub.add, Sub.mul, ⟨(0, 0), fun _ => .zero 0⟩, ⟨(1, 0), fun _ => .one 0⟩, List.foldr Sub.add ⟨(0, 0), fun _ => .zero 0⟩, fun s i e => ⟨(AF.atm s i e, cls s i e), atm_cl⟩⟩
theorem toF : AH AS AF (·.1.1) := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun l => by induction l with | nil => rfl | cons a l ih => exact congrArg (a.1.1 + ·) ih, fun _ _ _ => rfl⟩
theorem toD : AH AS AD (·.1.2) := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun l => by induction l with | nil => rfl | cons a l ih => exact congrArg (Nat.lor a.1.2) ih, fun _ _ _ => rfl⟩
theorem OP_cl : Cl 511 (AF.OP (srtK cmpL) AF.look S0) := by
  have e : AD.OP (srtK cmpL) AD.look S0 = 511 := by decide +kernel
  have := (AS.OP (srtK cmpL) AS.look S0).2
  rw [toF.OP _ _ toF.look, toD.OP _ _ toD.look, e] at this; exact this (by decide)
theorem SP_cl : Cl 511 AF.SP := by
  have a : ∀ s i e d, cls s i e = d → d < 512 → Cl d (AF.atm s i e) := fun s i e d p q => p ▸ atm_cl (p ▸ q)
  have a0 : ∀ s i e, s ∈ [1, 2, 3, 6, 7, 8, 9, 10, 12] ∨ s = 0 ∧ (i < 7 ∨ i = 14) → Cl 0 (AF.atm s i e) := fun s i e h => a s i e 0 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rw [cls, if_neg (show ¬ (s = 0 ∧ 7 ≤ i ∧ i ≤ 13) by omega), if_neg (show s ≠ 5 by omega), if_neg (show s ≠ 11 by omega), if_neg (show s ≠ 4 by omega)]; simp) (by decide)
  have m0 : ∀ {d f g}, Cl 0 f → Cl d g → Cl d (AF.mul f g) := fun p q => (p.mul q (Nat.zero_and _)).mono (by rw [Nat.zero_or, Nat.or_self])
  have ad : ∀ {d f g}, Cl d f → Cl d g → Cl d (AF.add f g) := Cl.add'
  have sm : ∀ {d n f}, (∀ i < n, Cl d (f i)) → Cl d (AF.sm n f) := fun h => .sum (List.forall_mem_map.2 fun i m => h i (List.mem_range.1 m))
  have e1 : ∀ i b d, cls 0 i 1 = d → d < 512 → Cl d (AF.e1 i b) := fun i b d p q => by unfold Alg.e1; split; exacts [ad (.one d) (a _ _ _ _ p q), a _ _ _ _ p q]
  have up : ∀ w z, Cl 112 (AF.Up w z) := fun w z => m0 (a0 _ _ _ (by simp)) (m0 (a0 _ _ _ (by simp)) ((e1 11 _ 16 rfl (by decide)).mul ((e1 12 _ 32 rfl (by decide)).mul
    ((e1 13 _ 64 rfl (by decide)).mul (m0 (a0 _ _ _ (by simp)) (a0 _ _ _ (by simp))) rfl) rfl) rfl))
  have eq : ∀ q, Cl 391 (AF.Eqq q) := fun q => (e1 8 _ 2 rfl (by decide)).mul ((e1 9 _ 4 rfl (by decide)).mul ((a 4 _ 1 256 (by simp [cls]; omega) (by decide)).mul
    ((a 5 _ 1 128 (by simp [cls]; omega) (by decide)).mul (e1 7 _ 1 rfl (by decide)) rfl) rfl) rfl) rfl
  have ez : ∀ z, Cl 8 (AF.Ez z) := fun z => m0 (a0 _ _ _ (by simp)) (m0 (a0 _ _ _ (by simp)) (e1 10 _ 8 rfl (by decide)))
  have x0 : ∀ (p : Prop) [Decidable p] z, Cl 0 (if p then AF.atm 0 0 z else AF.zero) := fun p _ z => by split; exacts [a0 _ _ _ (by simp), .zero 0]
  have sv : ∀ s l, Cl 112 (AF.svP s l) := fun s l => .sum (List.forall_mem_map.2 fun e _ => by
    split; swap; exact .zero _
    refine m0 (sm fun _ _ => x0 _ _) ?_; split; exacts [sm fun _ _ => m0 (x0 _ _) (up _ _), up _ _])
  have t3 : ∀ s t q, Cl 112 (AF.t3P s t q) := fun s t q => have f := fun j => sm (n := 3) fun c _ => m0 (a0 0 1 c (by simp)) (sv s (pk8 t q (3 * j + c)))
    ad (ad (f 0) (m0 (a0 _ _ _ (by simp)) (f 1))) (m0 (a0 _ _ _ (by simp)) (f 2))
  refine ad (sm fun l u => ((a 11 l 1 128 (by simp [cls]; omega) (by decide)).mul (b := 112) (sm fun j _ => sm fun z _ => m0 (m0 (m0 (a0 _ _ _ (by simp)) (a0 _ _ _ (by simp))) (m0 (a0 _ _ _ (by simp)) (a0 _ _ _ (by simp)))) ?_) rfl).mono rfl)
    (ad (sm fun q _ => ((eq q).mul (ad (ad (ad (ad (t3 _ _ _) (m0 (a0 _ _ _ (by simp)) (t3 _ _ _))) (m0 (a0 _ _ _ (by simp)) (t3 _ _ _))) (m0 (a0 _ _ _ (by simp)) (sv _ _))) (m0 (a0 _ _ _ (by simp)) (t3 _ _ _))) rfl).mono rfl)
      (sm fun p u => (eq _).mul (b := 120) (sm fun z v => ?_) rfl))
  · have : ∀ j z, Cl 112 ((if j < 21 then inSrc l j else none).elim AF.zero (AF.Up · z)) := fun j z => by cases (if j < 21 then inSrc l j else none); exacts [.zero _, up _ _]
    simp only [KeccakPerm.linB, KeccakPerm.colB]; repeat first | exact this _ _ | apply ad
  · have y := @br_map _ _ ⟨AF.add⟩ ⟨AF.zero⟩ ⟨AF.add⟩ ⟨AF.zero⟩ (fun f _ => Cl 112 f) (.zero _) ad AF.hvP AF.Up AF.hvP AF.Up (fun k z _ => nvK_rel (r := fun (f : ℕ → F) (_ : Unit) => ∀ z, Cl 112 (f z)) (b' := fun _ => ()) (op' := fun _ _ _ => ())
      (fun _ _ => by split; exacts [.zero _, up _ _]) (fun _ _ _ _ _ p q _ => ad (p _) (q _)) _ k z) (fun w _ z _ => up w z) p z ⟨u, v⟩
    exact (ez z).mul (ad (ad y.2.2 (m0 (a0 _ _ _ (by simp)) y.1)) (m0 (a0 _ _ _ (by simp)) y.2.1)) rfl
/-- the first n atoms of (0, 7), … take the values β -/
noncomputable def bits (n : ℕ) (β : ℕ → Bool) (v : Val) : Val := fun s i => if s = 0 ∧ 7 ≤ i ∧ i < 7 + n then (if β (i - 7) then 1 else 0) else v s i
theorem of_bits {f} (h : ∀ j < 9, Aff j f) (v) : ∀ n ≤ 7, (∀ β, f (bits n β v) = 0) → f v = 0
  | 0, _, z => (congrArg f (funext₂ fun s i => (if_neg (by omega)).symm)).trans (z fun _ => false)
  | n + 1, l, z => of_bits h v n (by omega) fun β => by
    rw [h n (by omega)]; refine sum_eq_zero fun k _ => ?_
    rw [show pt n k (bits n β v) = bits (n + 1) (Function.update β n (k ≠ 0)) v from funext₂ fun s i => ?_, z, mul_zero]
    unfold pt bits; rw [if_pos (by omega)]
    by_cases c : s = 0 ∧ i = 7 + n
    · rw [if_pos c, if_pos (show s = 0 ∧ 7 ≤ i ∧ i < 7 + (n + 1) by omega), show i - 7 = n by omega]; by_cases k = 0 <;> simp [*]
    · rw [if_neg c]; by_cases d : s = 0 ∧ 7 ≤ i ∧ i < 7 + n
      · rw [if_pos d, if_pos (show s = 0 ∧ 7 ≤ i ∧ i < 7 + (n + 1) by omega), Function.update_of_ne (by omega)]
      · rw [if_neg d, if_neg (by omega)]
theorem omOk_slices (q : ∀ t < 8, ∀ u < 5, Slice t u) (l : ∀ t < 25, 8 ≤ t → Slice t 5) : OmPolyForm.omOk S0 = true := by
  have h : ∀ j < 9, Aff j AF.G := fun j c => ((OP_cl.add' SP_cl) j c).2
  have ev : ∀ v, AF.G v = (AR v).G := fun v => AH.G (φ := fun f : F => f v) ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun l => by induction l with | nil => rfl | cons a l ih => exact congrArg (a v + ·) ih, fun _ _ _ => rfl⟩
  have z : ∀ t u (v : Val), Slice t u → (∀ s i, v s i = if keepT t u s i then v0 s i else 0) → AF.G v = 0 := fun t u v s e => of_bits h v 7 le_rfl fun β => by
    have := slice_zero s (Nat.ofBits_lt_two_pow fun i : Fin 7 => β i)
    rw [← ev] at this; refine (congrArg _ (funext₂ fun s i => ?_)).trans this
    unfold bits vp; by_cases c : s = 0 ∧ 7 ≤ i ∧ i ≤ 13
    · rw [if_pos c, if_pos (by omega), Nat.testBit_ofBits_lt _ _ (by omega)]
    · rw [if_neg c, if_neg (by omega), e]
  have kp : ∀ t u s i, keepT t u s i = true ↔ (s = 5 → i = t) ∧ (s = 11 → i + 8 = t) ∧ (s = 4 → u = 5 ∨ i = u) := fun t u s i => by
    unfold keepT; by_cases s = 5 <;> by_cases s = 11 <;> by_cases s = 4 <;> simp_all
  refine omOk_of ((ev _).symm.trans ((h 7 (by decide) _).trans (sum_eq_zero fun t m => mul_eq_zero_of_right _ ?_)))
  replace m : t < 25 := mem_range.1 m
  by_cases c : t < 8
  · refine (h 8 (by decide) _).trans (sum_eq_zero fun u n => mul_eq_zero_of_right _ (z t u _ (q t c u (mem_range.1 n)) fun s i => ?_))
    replace n : u < 5 := mem_range.1 n
    simp only [pt, kp, Nat.reduceLT, Nat.reduceEqDiff, lt_irrefl, if_true, if_false]; split_ifs <;> first | rfl | omega
  · refine z t 5 _ (l t m (by omega)) fun s i => ?_
    simp only [pt, kp, lt_irrefl, if_true, if_false, true_or, implies_true, and_true]; split_ifs <;> first | rfl | omega
end CompiledCircuits.WeightIdentity
