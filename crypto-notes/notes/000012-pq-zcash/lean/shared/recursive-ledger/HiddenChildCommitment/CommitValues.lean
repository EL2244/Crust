import TowerProofs.OneTreeCommitment
import TowerProofs.BuiltBasis
import TowerProofs.NlFrontRounds
/-! The hidden child's commitment on values: ring switch, folds from the top bit, list levels with an outside point, the last level in clear. One premise: MCA. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
namespace TowerProofs.AgreeCount
open IP SeededPinCounts
variable {K Msg Cell S Q σ α : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Q]
def tf (b : ℕ) (r : K) (f : ℕ → K) (i : ℕ) : K := f i + r * f (i + 2 ^ b)
def ta (b : ℕ) (r : K) (A : ℕ → K) (i : ℕ) : K := r * A i + A (i + 2 ^ b)
/-- the first coin goes with the top bit -/
def steps (st : ℕ → K → σ → σ) : List K → σ → σ
  | [], s => s
  | r :: l, s => steps st l (st l.length r s)
def fF : List K → (ℕ → K) → ℕ → K := steps tf
def fA (m : ℕ) : List K → (ℕ → K) → ℕ → K := steps fun n => ta (m + n)
/-- length, coefficient bits, dimension, row bits, rows, queries, agreement, list bound, MCA bound; point x is read at place rp x; qc = ground coin (positions, gam) -/
structure Lv (K Cell S Q : Type) where
  (n m k R nr t a L B : ℕ)
  dec : S → ℕ → K
  rp : ℕ → ℕ
  qc : Cell → Option (Q × K)
  ps : Q → Fin t → Fin n
variable (pt : ℕ → K) (dE : Msg → ℕ → K) (ch : Cell → Option K)
def sr : ℕ → K → IP Msg Cell (List K × K)
  | 0, c => .ret ([], c)
  | n + 1, c => send 6 fun e => chal ch fun r => (sr n (dE e 0 + r * (c + r * dE e 1))).bind fun o => .ret (r :: o.1, o.2)
noncomputable def xw (x : K) (i : ℕ) : K := (XP i).eval x
def Lv.ask (L : Lv K Cell S Q) (l : ℕ) (k : Q × K → (Fin L.t → S) → IOP Msg Cell S α) : IOP Msg Cell S α := (chal L.qc .ret).andThen fun w => readF l L.t (fun j => L.rp (L.ps w.1 j)) (k w)
/-- queries to table l: weights gam on (Z, y), gam^(j+2) on column j -/
noncomputable def Lv.qry (L : Lv K Cell S Q) (l : ℕ) (rs : List K) (A : ℕ → K) (c : K) (Z : ℕ → K) (y : K) (k : (ℕ → K) → K → IOP Msg Cell S α) : IOP Msg Cell S α := L.ask l fun w cs =>
  k (fun i => A i + w.2 * Z i + ∑ j : Fin L.t, w.2 ^ (j.1 + 2) * xw (pt (L.ps w.1 j)) i) (c + w.2 * y + ∑ j : Fin L.t, w.2 ^ (j.1 + 2) * fF rs (L.dec (cs j)) 0)
/-- table l is of level L; the levels r follow -/
noncomputable def opn : List (Lv K Cell S Q) → Lv K Cell S Q → ℕ → (ℕ → K) → K → IOP Msg Cell S Unit
  | [], L, l, A, c => (sr dE ch L.R c).andThen fun a => .send 0 fun f => L.qry pt l a.1 (fA L.m a.1 A) a.2 0 0 fun A c => (sr dE ch L.m c).andThen fun b =>
      if b.2 = fA 0 b.1 A 0 * fF b.1 (trunc L.k (dE f)) 0 then .ret () else .rej
  | L' :: r, L, l, A, c => (sr dE ch L.R c).andThen fun a => .commit 0 <| (chal ch .ret).andThen fun z => .send 0 fun y => L.qry pt l a.1 (fA L.m a.1 A) a.2 (xw z) (dE y 0) (opn r L' (l + 1))
/-- open: the claim is v = sum_z ez z <wt, bit z>; TF = the basis of symbols -/
noncomputable def top (r : List (Lv K Cell S Q)) (L : Lv K Cell S Q) (l : ℕ) (TF ez wt : ℕ → K) (v : K) : IOP Msg Cell S Unit := .send 96 fun s => (chal ch .ret).andThen fun x =>
  if v = ∑ z ∈ range 32, ez z * dE s z then opn pt dE ch r L l (fun i => ∑ j ∈ range 32, (x * wt i) ^ 2 ^ j) (∑ j ∈ range 32, x ^ 2 ^ j * ∑ z ∈ range 32, TF z * dE s z ^ 2 ^ j) else .rej
/-- The premise: mutual correlated agreement on a line of Reed-Solomon words -/
def MCA (n k a B : ℕ) : Prop := ∀ u v : Fin n → K, #{r : K | ∃ I : Finset (Fin n), a ≤ #I ∧ (∃ p : K[X], p.degree < k ∧ ∀ x ∈ I, p.eval (pt x) = u x + r * v x) ∧
  ¬ ∃ p q : K[X], p.degree < k ∧ q.degree < k ∧ ∀ x ∈ I, p.eval (pt x) = u x ∧ q.eval (pt x) = v x} ≤ B
namespace Lv
variable (L : Lv K Cell S Q)
noncomputable def row (f : ℕ → K) (ρ : ℕ) : K[X] := cmb XP L.k fun I => f (I + 2 ^ L.m * ρ)
def orc (T : List (Tab S)) (l : ℕ) : Orc K := fun x => (T[l]?.bind fun u => u (L.rp x)).map L.dec
noncomputable def ag (h : ℕ) (u : Orc K) (f : ℕ → K) : Finset (Fin L.n) := {x | ∃ s, u x = some s ∧ ∀ ρ < 2 ^ h, (L.row f ρ).eval (pt x) = s ρ}
def Sp (h : ℕ) (f : ℕ → K) : Prop := ∀ i, L.k ≤ i % 2 ^ L.m ∨ 2 ^ h ≤ i / 2 ^ L.m → f i = 0
/-- the list near a table of 2^h rows -/
def Cand (h : ℕ) (u : Orc K) (f : ℕ → K) : Prop := L.Sp h f ∧ L.a ≤ #(L.ag pt h u f)
def Dead (h : ℕ) (u : Orc K) (A : ℕ → K) (c : K) : Prop := ∀ f, L.Cand pt h u f → ip (L.m + h) A f ≠ c
variable [Fintype Cell] (ε : ℝ)
/-- d = the degree count of the query round -/
def Q0 (d : ℕ) : Prop := (Function.Injective fun x : Fin L.n => pt x) ∧ L.k ≤ 2 ^ L.m ∧ L.k ≤ L.a ∧
  ∃ μ, 0 ≤ μ ∧ (∀ I : Finset (Fin L.n), #I < L.a → (pr fun w => ∀ j, L.ps w j ∈ I) ≤ μ) ∧ Draw ε (μ + d / Fintype.card K) L.qc
def OK : Prop := (L.n : ℤ) * (L.a - (L.k - 1 : ℕ)) < (L.L + 1) * (L.a ^ 2 - L.n * (L.k - 1 : ℕ)) ∧ MCA pt L.n L.k L.a L.B ∧ Draw ε (((2 ^ (L.R - 1) : ℕ) * L.B + L.L * 2) / Fintype.card K) ch
def Nx (L' : Lv K Cell S Q) : Prop := L.m = L'.m + L'.R ∧ L'.k = 2 ^ L'.m ∧ L.k = L'.k * L'.nr ∧ 0 < L.a
end Lv
variable [Fintype Cell] (ε : ℝ)
def Chain : List (Lv K Cell S Q) → Lv K Cell S Q → Prop
  | [], L => L.OK pt ch ε ∧ L.Q0 pt ε (1 * (L.t + 1)) ∧ 0 < L.a
  | L' :: r, L => L.OK pt ch ε ∧ L.Q0 pt ε (L'.L * (L.t + 1)) ∧ L.Nx L' ∧ (∀ s ρ, L'.nr ≤ ρ → L'.dec s ρ = 0) ∧ Draw ε (L'.L * (L'.L * 2 ^ L.m) / Fintype.card K) ch ∧ Chain r L'
variable {pt ch ε}
theorem pr_fin {C κ : Type} [Fintype C] (P : Finset κ) {p : κ → C → Prop} {δ : ℝ} {n : ℕ} (d : 0 ≤ δ) (l : #P ≤ n) (h : ∀ i ∈ P, pr (p i) ≤ δ) : (pr fun c => ∃ i ∈ P, p i c) ≤ n * δ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) d); clear l
  induction P using Finset.induction_on with
  | empty => simp [pr_false]
  | insert a P m ih => rw [card_insert_of_notMem m, Nat.cast_succ, add_comm, one_add_mul]; exact (pr_or fun c x => by simpa using x).trans (add_le_add (h a (by simp)) (ih fun i u => h i (by simp [u])))
theorem rnd_pr {A f : ℕ → K} {b c} (h : ip (b + 1) A f ≠ c) (x y) : (pr fun r => ip b (ta b r A) (tf b r f) = x + r * (c + r * y)) ≤ 2 / Fintype.card K := by
  refine le_trans (pr_mono fun r e => ?_) (pow_ne (n := 3) (a := ([ip b (fun i => A (i + 2 ^ b)) f, ip (b + 1) A f, ip b A fun i => f (i + 2 ^ b)].getD · 0)) (b := ([x, c, y].getD · 0)) ⟨1, by omega, h⟩ (by norm_num))
  simp only [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, List.getD_cons_zero, List.getD_cons_succ, ip, pow_succ 2 b, mul_two, sum_range_add, mul_sum, ← sum_add_distrib, add_comm (2 ^ b)]
  exact Eq.trans (sum_congr rfl fun _ _ => by simp only [ta, tf]; ring) (e.trans (by ring))
theorem sr_safe {δ} (d : Draw ε δ ch) (st : ℕ → K → σ → σ) (I : ℕ → σ → K → Prop) (h : ∀ n s c x y, I (n + 1) s c → (pr fun r => ¬ I n (st n r s) (x + r * (c + r * y))) ≤ δ) :
    ∀ n s c, I n s c → Safe ε (fun o => o.1.length = n ∧ I 0 (steps st o.1 s) o.2) (sr dE ch n c)
  | 0, _, _, i => ⟨rfl, i⟩
  | n + 1, s, c, i => fun _ => safe_chal d _ (h n s c _ _ i) fun r z => (sr_safe d st I h n _ _ (not_not.1 z)).bind fun o x => ⟨congrArg (· + 1) x.1, by rw [steps, x.1]; exact x.2⟩
def of (m n : ℕ) (r : K) (s : Orc K × (ℕ → K)) : Orc K × (ℕ → K) := (fun x => (s.1 x).map (tf n r), ta (m + n) r s.2)
theorem of_eq (m) : ∀ (l : List K) u A, steps (of m) l (u, A) = (fun x => (u x).map (fF l), fA m l A)
  | [], _, _ => by simp [steps, fF, fA]
  | r :: l, u, A => by rw [steps, of, of_eq m l]; simp only [Option.map_map]; rfl
theorem tail_safe (d : Draw ε (2 / Fintype.card K) ch) (n) (A f : ℕ → K) {c} (h : ip n A f ≠ c) : Safe ε (fun o => o.2 ≠ fA 0 o.1 A 0 * fF o.1 f 0) (sr dE ch n c) :=
  (sr_safe dE d (of 0) (fun n s c => ∀ f, s.1 0 = some f → ip n s.2 f ≠ c) (fun n ⟨u, A⟩ c x y i => by
    cases e : u 0; simp [of, e, pr_false]; positivity
    simpa [of, e] using rnd_pr (i _ e) x y) n (fun _ => some f, A) c (by rintro _ ⟨⟩; exact h)).mono fun o x => by simpa [of_eq, ip, eq_comm] using x.2
theorem ten_app : ∀ (a b : List (K × K)) i j, i < 2 ^ a.length → ten (a ++ b) (i + 2 ^ a.length * j) = ten a i * ten b j
  | [], _, i, j, h => by simp_all [ten]
  | p :: a, b, i, j, h => by
    rw [List.length_cons, pow_succ'] at *
    rw [List.cons_append, ten, ten, mul_assoc 2, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ two_pos, ten_app a b _ _ (by omega), mul_assoc]
theorem fF_eq : ∀ (l : List K) f i, fF l f i = ∑ j ∈ range (2 ^ l.length), ten (mon l.reverse) j * f (i + j)
  | [], _, _ => by simp [fF, steps, mon, ten]
  | r :: l, f, i => by
    have t := fun j b (m : j ∈ range (2 ^ l.length)) => ten_app (mon l.reverse) [(1, r)] j b (by simpa [mon] using m)
    simp only [mon, List.length_map, List.length_reverse] at t
    rw [show fF (r :: l) f = fF l (tf l.length r f) from rfl, fF_eq l, List.length_cons, pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
    refine sum_congr rfl fun j m => ?_
    have a := t j 0 m; have b := t j 1 m; simp only [ten, mul_zero, add_zero, mul_one, if_true, Nat.reduceMod, one_ne_zero, if_false] at a b
    simp only [mon, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, a, add_comm (2 ^ _), b, tf, add_assoc]; ring
theorem cmb_eq {n} {s t : ℕ → K} (e : cmb XP n s = cmb XP n t) : ∀ i < n, s i = t i := fun i l =>
  sub_eq_zero.1 (cmb_inj XP_mon n (fun i => s i - t i) (by rw [← sub_eq_zero.2 e]; simp only [cmb, C_sub, sub_mul, sum_sub_distrib]) i l)
theorem cmb_ev (n) (t : ℕ → K) (x) : (cmb XP n t).eval x = ∑ i ∈ range n, xw x i * t i := by simp only [cmb, eval_finset_sum, eval_C_mul, xw, mul_comm (t _)]
theorem rts {n} (i : Function.Injective fun x : Fin n => pt x) {p q : K[X]} {k : ℕ} (a : p.degree < k) (b : q.degree < k) {I : Finset (Fin n)} (l : k ≤ #I) (e : ∀ x ∈ I, p.eval (pt x) = q.eval (pt x)) : p = q :=
  eq_of_degrees_lt_of_eval_index_eq I i.injOn (a.trans_le (by exact_mod_cast l)) (b.trans_le (by exact_mod_cast l)) e
namespace Lv
variable {L : Lv K Cell S Q} {d : ℕ}
theorem row_deg (f ρ) : (L.row f ρ).degree < L.k := cmb_deg XP_mon _ _
theorem row_tf (h r f ρ) : L.row (tf (L.m + h) r f) ρ = L.row f ρ + C r * L.row f (ρ + 2 ^ h) := by
  simp only [row, cmb, tf, mul_sum, ← sum_add_distrib, C_add, C_mul, pow_add, mul_add, add_assoc, add_mul, mul_assoc]
theorem row_ext {h f g} (e : ∀ ρ < 2 ^ h, L.row f ρ = L.row g ρ) (i) (a : i % 2 ^ L.m < L.k) (b : i / 2 ^ L.m < 2 ^ h) : f i = g i := by simpa only [Nat.mod_add_div] using cmb_eq (e _ b) _ a
theorem row_ex (k : L.k ≤ 2 ^ L.m) (h) (p : ℕ → K[X]) (a : ∀ ρ < 2 ^ h, (p ρ).degree < L.k) : ∃ f, L.Sp h f ∧ ∀ ρ < 2 ^ h, L.row f ρ = p ρ := by
  choose! t ht using fun ρ b => cmb_ex XP_mon _ _ (a ρ b)
  refine ⟨fun i => if i % 2 ^ L.m < L.k ∧ i / 2 ^ L.m < 2 ^ h then t (i / 2 ^ L.m) (i % 2 ^ L.m) else 0, fun i x => if_neg (by omega), fun ρ b => ?_⟩
  rw [ht ρ b, row, cmb, cmb]; refine sum_congr rfl fun I m => ?_
  have m := mem_range.1 m
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (m.trans_le k), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (m.trans_le k), zero_add, m, b, and_self, if_true]
theorem ip_ext {h} {A f g : ℕ → K} (e : ∀ i, i / 2 ^ L.m < 2 ^ h → f i = g i) : ip (L.m + h) A f = ip (L.m + h) A g := sum_congr rfl fun i m => by rw [e i (Nat.div_lt_of_lt_mul (pow_add 2 _ _ ▸ mem_range.1 m))]
variable (q : L.Q0 pt ε d) (o : L.OK pt ch ε)
include q o
theorem list (h u) : ∃ P : Finset (ℕ → K), #P ≤ L.L ∧ ∀ f, f ∈ P ↔ L.Cand pt h u f := by
  have key : ∀ P : Finset (ℕ → K), (∀ f ∈ P, L.Cand pt h u f) → #P ≠ L.L + 1 := by
    intro P hP e
    have : Nonempty P := by rw [nonempty_coe_sort, ← card_pos]; omega
    have := LeafProofGame.johnson (Λ := P) (fun f => L.ag pt h u f) L.a (L.k - 1) (fun f => (hP _ f.2).2) fun f g n => Nat.le_sub_one_of_lt (not_le.1 fun l => n (Subtype.ext (funext fun i => by
      by_cases c : L.k ≤ i % 2 ^ L.m ∨ 2 ^ h ≤ i / 2 ^ L.m; rw [(hP _ f.2).1 i c, (hP _ g.2).1 i c]
      refine row_ext (h := h) (fun ρ b => rts q.1 (row_deg _ _) (row_deg _ _) l fun x m => ?_) i (by omega) (by omega)
      simp only [ag, mem_inter, mem_filter, mem_univ, true_and] at m
      obtain ⟨⟨s, e, a⟩, s', e', a'⟩ := m; cases e.symm.trans e'; rw [a ρ b, a' ρ b])))
    have j := o.1
    rw [Fintype.card_coe, e, Fintype.card_fin] at this; push_cast at this j; linarith
  have fin : {f | L.Cand pt h u f}.Finite := by
    by_contra x; obtain ⟨P, s, e⟩ := Set.Infinite.exists_subset_card_eq x (L.L + 1); exact key P (fun f m => s m) e
  refine ⟨fin.toFinset, ?_, by simp⟩
  by_contra x; obtain ⟨P, s, e⟩ := exists_subset_card_eq (not_le.mp x); exact key P (fun f m => by simpa using s m) e
theorem folds_safe {u A c} (x : L.Dead pt L.R u A c) : Safe ε (fun a => L.Dead pt 0 (fun x => (u x).map (fF a.1)) (fA L.m a.1 A) a.2) (sr dE ch L.R c) := by
  refine (sr_safe dE o.2.2 (of L.m) (fun h s c => h ≤ L.R ∧ L.Dead pt h s.1 s.2 c) (fun h ⟨u, A⟩ c x y ⟨hr, i⟩ => ?_) _ (u, A) c ⟨le_rfl, x⟩).mono fun a z => by simpa only [of_eq] using z.2.2
  obtain ⟨P, a, b⟩ := list q o (h + 1) u
  rw [add_div, mul_div_assoc, mul_div_assoc]
  refine le_trans (pr_or fun r n => or_iff_not_imp_left.2 fun g => ?_) (add_le_add (pr_fin (range (2 ^ h)) (by positivity) ((card_range _).trans_le (Nat.pow_le_pow_right two_pos (by omega))) fun ρ _ =>
    pr_card (Nat.cast_le.2 (o.2.1 (fun x => (u x).getD 0 ρ) fun x => (u x).getD 0 (ρ + 2 ^ h))))
    (pr_fin P (by positivity) a fun f m => rnd_pr (b := L.m + h) (i f ((b f).1 m)) x y))
  simp only [Dead, show h ≤ L.R by omega, true_and, not_forall, not_not] at n; obtain ⟨f, ⟨s, l⟩, e⟩ := n
  have on : ∀ x ∈ L.ag pt h (of L.m h r (u, A)).1 f, ∃ s, u x = some s ∧ ∀ ρ < 2 ^ h, (L.row f ρ).eval (pt x) = tf h r s ρ := fun x m => by
    obtain ⟨_, a, b⟩ := (mem_filter.1 m).2; obtain ⟨s, a', rfl⟩ := Option.map_eq_some_iff.1 a; exact ⟨s, a', b⟩
  generalize L.ag .. = I at l on
  choose! p p' hp using fun ρ t => not_not.1 fun z => g ⟨ρ, mem_range.2 t, I, l, ⟨_, row_deg f ρ, fun x m => by obtain ⟨s, a, b⟩ := on x m; rw [a, b ρ t]; rfl⟩, z⟩
  have w := pow_succ 2 h
  obtain ⟨F, s', t⟩ := row_ex q.2.1 (h + 1) (fun ρ => if ρ < 2 ^ h then p ρ else p' (ρ - 2 ^ h)) fun ρ t => by split; exacts [(hp ρ ‹_›).1, (hp _ (by omega)).2.1]
  refine ⟨F, (b F).2 ⟨s', l.trans (card_le_card fun x m => mem_filter.2 ⟨mem_univ _, (on x m).imp fun s a => ⟨a.1, fun ρ v => ?_⟩⟩)⟩, (ip_ext fun i v => ?_).trans e⟩
  · rw [t ρ v]; split
    · rw [((hp ρ ‹_›).2.2 x m).1, a.1]; rfl
    · rw [((hp _ (by omega)).2.2 x m).2, a.1, Nat.sub_add_cancel (by omega)]; rfl
  by_cases z : L.k ≤ i % 2 ^ L.m
  · rw [tf, s i (.inl z), s' i (.inl z), s' _ (.inl (by rwa [pow_add, Nat.add_mul_mod_self_left])), mul_zero, add_zero]
  refine row_ext (fun ρ v => rts q.1 (row_deg _ _) (row_deg _ _) (q.2.2.1.trans l) fun x m => ?_) i (by omega) v
  obtain ⟨s, a, b⟩ := on x m
  rw [row_tf, t _ (by omega), t _ (by omega), if_pos v, if_neg (by omega), Nat.add_sub_cancel, eval_add, eval_C_mul, ((hp ρ v).2.2 x m).1, ((hp ρ v).2.2 x m).2, b ρ v, a]; rfl
omit o
/-- the query round; E w = a polynomial in gam for each of n arrays, all nonzero unless the positions lie in I -/
theorem qry_safe {T l Φ} {k : _ → _ → IOP Msg Cell S α} {κ : Type} (P : Finset κ) {n e} (a : #P ≤ n) (de : d = n * e) (I : Finset (Fin L.n)) (hI : #I < L.a) (E : κ → Q → (Fin L.t → S) → ℕ → K)
    (nz : ∀ g ∈ P, ∀ w cs, (∀ j, L.orc T l (L.ps w j) = some (L.dec (cs j)) ∧ (T[l]?.bind fun u => u (L.rp (L.ps w j))) = some (cs j)) → (∀ i ≤ e, E g w cs i = 0) → ∀ j, L.ps w j ∈ I)
    (h : ∀ w cs, (∀ g ∈ P, ∑ i ∈ range (e + 1), w.2 ^ i * E g w.1 cs i ≠ 0) → (k w cs).Safe ε Φ T) : (L.ask l k).Safe ε Φ T := by
  obtain ⟨μ, μ0, hq, hd⟩ := q.2.2.2
  refine (safe_andThen _ _).2 (safe_chal hd (fun w => ∃ cs, (∀ j, (T[l]?.bind fun u => u (L.rp (L.ps w.1 j))) = some (cs j)) ∧ ∃ g ∈ P, ∑ i ∈ range (e + 1), w.2 ^ i * E g w.1 cs i = 0)
    ((pr_prod2 (by positivity) fun w x => ?_).trans (add_le_add (hq I hI) le_rfl)) fun w x => readF_safe _ _ _ fun cs z => h w cs fun g m s => x ⟨cs, z, g, m, s⟩)
  by_cases z : ∃ cs : Fin L.t → S, ∀ j, (T[l]?.bind fun u => u (L.rp (L.ps w j))) = some (cs j); swap
  · rw [pr_false fun _ s => z (s.imp fun _ a => a.1)]; positivity
  obtain ⟨cs, z⟩ := z
  rw [de, Nat.cast_mul, mul_div_assoc]
  refine le_trans (pr_mono fun _ ⟨cs', s, t⟩ => ?_) (pr_fin P (by positivity) a fun g m => pow_pr e (E g w cs) (by by_contra s; push Not at s; exact x (nz g m w cs (fun j => ⟨by rw [orc, z j]; rfl, z j⟩) s)))
  obtain rfl : cs' = cs := funext fun j => Option.some.inj ((s j).symm.trans (z j)); exact t
omit q in
theorem fin_sum (t) (x : K) (f : Fin t → K) (b) : ∑ i ∈ range t, x ^ (b + i) * (if h : i < t then f ⟨i, h⟩ else 0) = ∑ j : Fin t, x ^ (j.1 + b) * f j := by simp [sum_range, add_comm]
theorem sw_safe {T l rs A c W y Φ} {k : _ → _ → IOP Msg Cell S α} (P : Finset (ℕ → K)) {n} (a : #P ≤ n) (de : d = n * (L.t + 1)) (a0 : 0 < L.a) (x : L.Dead pt 0 (fun x => (L.orc T l x).map (fF rs)) A c)
    (s : ∀ g ∈ P, Sup L.k g) (un : ∀ g ∈ P, ∀ g' ∈ P, ip L.m W g = y → ip L.m W g' = y → g = g') (h : ∀ A c, (∀ g ∈ P, ip L.m A g ≠ c) → (k A c).Safe ε Φ T) : (L.qry pt l rs A c W y k).Safe ε Φ T := by
  have ev : ∀ g ∈ P, ∀ z, ip L.m (xw z) g = (L.row g 0).eval z := fun g m z => by
    rw [row, cmb_ev]; exact (sum_subset (range_mono q.2.1) fun i _ n => by rw [s g m i (by simpa using n), mul_zero]).symm
  obtain ⟨I, hI, i⟩ : ∃ I, #I < L.a ∧ ∀ g ∈ P, ip L.m A g = c → ip L.m W g = y → L.ag pt 0 (fun x => (L.orc T l x).map (fF rs)) g = I := by
    by_cases z : ∃ g ∈ P, ip L.m A g = c ∧ ip L.m W g = y; swap; exact ⟨∅, a0, fun g m u v => (z ⟨g, m, u, v⟩).elim⟩
    obtain ⟨g, m, u, v⟩ := z
    refine ⟨_, not_le.1 fun z => x g ⟨fun i t => s g m i (t.elim (·.trans (Nat.mod_le _ _)) fun t => q.2.1.trans ?_), z⟩ u, fun g' m' _ v' => by rw [un g' m' g m v' v]⟩
    simpa using (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).1 t
  refine qry_safe q P a de I hI (fun g w cs i => if i = 0 then ip L.m A g - c else if i = 1 then ip L.m W g - y else if h : i - 2 < L.t then ip L.m (xw (pt (L.ps w ⟨_, h⟩))) g - fF rs (L.dec (cs ⟨_, h⟩)) 0 else 0)
    (fun g m w cs z e j => ?_) fun w cs z => h _ _ fun g m e => z g m ?_
  · rw [← i g m (sub_eq_zero.1 (e 0 (by omega))) (sub_eq_zero.1 (e 1 (by omega)))]
    have := e (j + 2) (by omega); simp only [Nat.add_sub_cancel, j.2, dif_pos, ev g m] at this
    exact mem_filter.2 ⟨mem_univ _, _, congrArg _ (z j).1, fun ρ t => Nat.lt_one_iff.1 t ▸ sub_eq_zero.1 this⟩
  · rw [show L.t + 1 + 1 = 2 + L.t by omega, sum_range_add, sum_congr (s₁ := range L.t) rfl fun i _ => by rw [if_neg (by omega), if_neg (by omega)]]
    simp only [Nat.add_sub_cancel_left, fin_sum L.t w.2 fun j => ip L.m (xw (pt (L.ps w.1 j))) g - fF rs (L.dec (cs j)) 0]
    simp only [ip, add_mul, sum_add_distrib, sum_mul, mul_assoc] at e; rw [sum_comm] at e
    simp only [sum_range_succ, sum_range_zero, ip, mul_sub, sum_sub_distrib, mul_sum, if_true, one_ne_zero, if_false, pow_zero, pow_one, one_mul, zero_add]; linear_combination e
omit q
theorem sup_of {L' : Lv K Cell S Q} (n : L.Nx L') {g} (s : L'.Sp L'.R g) (z : ∀ ρ < 2 ^ L'.R, L'.nr ≤ ρ → L'.row g ρ = 0) : Sup L.k g := fun i l => by
  by_cases c : 2 ^ L'.R ≤ i / 2 ^ L'.m; exact s i (.inr c)
  rw [n.2.2.1, n.2.1, mul_comm, ← Nat.le_div_iff_mul_le (Nat.two_pow_pos _)] at l
  simpa only [Nat.mod_add_div] using cmb_inj XP_mon _ _ (z _ (not_le.1 c) l) (i % 2 ^ L'.m) ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_eq n.2.1.symm)
theorem orc_pre {T : List (Tab S)} {l u} (h : T.length = l + 1) : L.orc (T ++ [u]) l = L.orc T l := by funext x; simp [orc, List.getElem?_append_left, h]
end Lv
open Lv
theorem Chain.hd {r} {L : Lv K Cell S Q} (h : Chain pt ch ε r L) : L.OK pt ch ε ∧ ∃ d, L.Q0 pt ε d := by cases r <;> exact ⟨h.1, _, h.2.1⟩
variable (e0 : 0 ≤ ε) (o : Draw ε (2 / Fintype.card K) ch)
include o
theorem opn_safe : ∀ r (L : Lv K Cell S Q) {T l A c}, Chain pt ch ε r L → T.length = l + 1 → L.Dead pt L.R (L.orc T l) A c → (opn pt dE ch r L l A c).Safe ε (fun _ _ => False) T
  | [], L, T, l, A, c, ⟨a, q, nx⟩, hT, x => (folds_safe dE q a x).andThen fun b x f => sw_safe q {trunc L.k (dE f)} le_rfl rfl nx x (fun _ m i t => mem_singleton.1 m ▸ if_neg (by omega)) (by simp)
      fun A c z => (tail_safe dE o _ _ _ (z _ (mem_singleton_self _))).andThen fun b y => by rw [if_neg y]; trivial
  | L' :: r, L, T, l, A, c, ⟨a, q, nx, dz, dr, ch'⟩, hT, x => (folds_safe dE q a x).andThen fun b x u => by
    obtain ⟨a', _, q'⟩ := ch'.hd
    obtain ⟨P, p1, p2⟩ := list q' a' L'.R (L'.orc (T ++ [u]) (l + 1))
    have s : ∀ g ∈ P, Sup L.k g := fun g m => sup_of nx ((p2 g).1 m).1 fun ρ v w => rts q'.1 (row_deg _ _) (WithBot.bot_lt_coe _) (q'.2.2.1.trans ((p2 g).1 m).2) fun x m => by
      obtain ⟨_, e, t⟩ := (mem_filter.1 m).2; obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 e; rw [t ρ v, dz c ρ w, eval_zero]
    rw [← orc_pre (u := u) hT] at x; rw [mul_div_assoc, mul_div_assoc] at dr
    refine (safe_andThen _ _).mpr (safe_chal dr (fun z => ∃ g ∈ P, ∃ g' ∈ P, g ≠ g' ∧ ip L.m (xw z) g = ip L.m (xw z) g') (pr_fin P (by positivity) p1 fun g m => pr_fin P (by positivity) p1 fun g' m' => ?_) fun z n y =>
      sw_safe q P p1 rfl nx.2.2.2 x s (fun g m g' m' e e' => by_contra fun j => n ⟨g, m, g', m', j, e.trans e'.symm⟩) fun A c z => opn_safe r L' ch' (by simp [hT]) fun g m => nx.1 ▸ z g ((p2 g).2 m))
    by_cases j : g = g'; rw [pr_false fun _ z => z.1 j]; positivity
    refine le_trans (pr_mono fun z e => ?_) ((poly_pr (P := cmb XP (2 ^ L.m) g - cmb XP (2 ^ L.m) g') (natDegree_le_of_degree_le (deg_sub_lt (cmb_deg XP_mon _ _) (cmb_deg XP_mon _ _)).le) (sub_ne_zero.2 fun e => j (funext fun i => ?_))).trans (by simp))
    · rw [eval_sub, cmb_ev, cmb_ev]; exact sub_eq_zero.2 e.2
    · have := q.2.1; by_cases t : i < 2 ^ L.m; exacts [cmb_eq e i t, by rw [s g m i (by omega), s g' m' i (by omega)]]
omit o in
/-- points and symbols fixed by phi, so are the coefficients of a candidate -/
theorem Lv.ds {L : Lv K Cell S Q} {d} (q : L.Q0 pt ε d) (φ : K →+* K) (a : ∀ x : Fin L.n, φ (pt x) = pt x) (b : ∀ s ρ, φ (L.dec s ρ) = L.dec s ρ) {T l h f} (c : L.Cand pt h (L.orc T l) f) (i) : φ (f i) = f i := by
  by_cases z : L.k ≤ i % 2 ^ L.m ∨ 2 ^ h ≤ i / 2 ^ L.m; rw [c.1 i z, map_zero]
  refine row_ext (h := h) (f := fun i => φ (f i)) (fun ρ v => rts q.1 (row_deg _ _) (row_deg _ _) (q.2.2.1.trans c.2) fun x m => ?_) i (by omega) (by omega)
  obtain ⟨_, e, t⟩ := (mem_filter.1 m).2; obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [t ρ v, ← b, ← t ρ v, ← eval_map_apply, a]; simp only [row, cmb, Polynomial.map_sum, Polynomial.map_mul, map_C, XP_map]
include e0 in
/-- The commitment. If the claim is false for the bits of every member of the list near table l, open accepts only after a bad coin. -/
theorem top_safe {r} {L : Lv K Cell S Q} {T l} {TF ez wt : ℕ → K} {v} (h : Chain pt ch ε r L) (hT : T.length = l + 1) (dr : Draw ε (L.L * 2 ^ 31 / Fintype.card K) ch) (φ : K →+* K) (a : ∀ x : Fin L.n, φ (pt x) = pt x)
    (b : ∀ s ρ, φ (L.dec s ρ) = L.dec s ρ) (i : Indep TF) {cd : K → ℕ → K} (c1 : ∀ a z, Bit (cd a z)) (c2 : ∀ a, φ a = a → a = ∑ z ∈ range 32, TF z * cd a z)
    (n : ∀ f, L.Cand pt L.R (L.orc T l) f → v ≠ ∑ z ∈ range 32, ez z * ip (L.m + L.R) wt fun i => cd (f i) z) : (top pt dE ch r L l TF ez wt v).Safe ε (fun _ _ => False) T := fun s => by
  by_cases e : v = ∑ z ∈ range 32, ez z * dE s z; swap; exact (safe_andThen _ _).2 (safe_chal0 e0 fun _ => by simp only [Safe, if_neg e]; trivial)
  obtain ⟨a', _, q⟩ := h.hd; obtain ⟨P, p1, p2⟩ := list q a' L.R (L.orc T l)
  rw [mul_div_assoc] at dr
  refine (safe_andThen _ _).2 (safe_chal dr _ (pr_fin P (by positivity) p1 fun f m => ?_) fun x z => by simp only [Safe, if_pos e]; exact opn_safe dE o r L h hT fun f m j => z ⟨f, (p2 f).2 m, j⟩)
  have m := (p2 f).1 m
  obtain ⟨z, z1, z2⟩ := ex_ne (F := fun z x => ez z * x) (e ▸ n f m)
  obtain ⟨j, j1, j2⟩ := moore i (e := fun z => dE s z - ip (L.m + L.R) wt fun i => cd (f i) z) ⟨z, z1, sub_ne_zero.2 z2⟩
  refine le_trans (pr_mono fun x e => ?_) ((poly_pr (d := 2 ^ 31) (P := ∑ j ∈ range 32, monomial (2 ^ j) (∑ z ∈ range 32, TF z * (dE s z - ip (L.m + L.R) wt fun i => cd (f i) z) ^ 2 ^ j))
    (natDegree_sum_le_of_forall_le _ _ fun j u => (natDegree_monomial_le _).trans (Nat.pow_le_pow_right two_pos (by have := mem_range.1 u; omega))) fun e => j2 ?_).trans (by norm_num))
  · simp only [eval_finset_sum, eval_monomial, sub_pow_char_pow, mul_sub, sum_sub_distrib, mul_comm _ (x ^ _), ← e, sub_eq_zero, ip, sum_mul]
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    simp only [fr_sum, mul_pow, (c1 _ _).pow, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    nth_rw 1 [c2 _ (ds q φ a b m i)]; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  · simpa [coeff_monomial, j1] using congrArg (coeff · (2 ^ j)) e
#print axioms top_safe
end TowerProofs.AgreeCount
