import HiddenChildCommitment.BuiltCommitment
import ServiceChild.ChildOracleValues
/-! KNOWLEDGE: the same oracle proof, returning its fold coins and last message; the table is their backward erasure decode, at the same errors. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
namespace TowerProofs.AgreeCount
open IP SeededPinCounts
variable {K Msg Cell S Q σ α β : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Q] (pt : ℕ → K) (dE : Msg → ℕ → K) (ch : Cell → Option K)
/-- opn, returning X, the fold coins by level (after e) and the last message -/
noncomputable def opnK (X : β) : List (Lv K Cell S Q) → Lv K Cell S Q → ℕ → List (List K) → (ℕ → K) → K → IOP Msg Cell S (β × List (List K) × Msg)
  | [], L, l, e, A, c => (sr dE ch L.R c).andThen fun a => .send 0 fun f => L.qry pt l a.1 (fA L.m a.1 A) a.2 0 0 fun A c => (sr dE ch L.m c).andThen fun b =>
      if b.2 = fA 0 b.1 A 0 * fF b.1 (trunc L.k (dE f)) 0 then .ret (X, e ++ [a.1], f) else .rej
  | L' :: r, L, l, e, A, c => (sr dE ch L.R c).andThen fun a => .commit 0 <| (chal ch .ret).andThen fun z => .send 0 fun y => L.qry pt l a.1 (fA L.m a.1 A) a.2 (xw z) (dE y 0) (opnK X r L' (l + 1) (e ++ [a.1]))
noncomputable def topK (X : β) (r : List (Lv K Cell S Q)) (L : Lv K Cell S Q) (l : ℕ) (TF ez wt : ℕ → K) (v : K) : IOP Msg Cell S (β × List (List K) × Msg) := .send 96 fun s => (chal ch .ret).andThen fun x =>
  if v = ∑ z ∈ range 32, ez z * dE s z then opnK pt dE ch X r L l [] (fun i => ∑ j ∈ range 32, (x * wt i) ^ 2 ^ j) (∑ j ∈ range 32, x ^ 2 ^ j * ∑ z ∈ range 32, TF z * dE s z ^ 2 ^ j) else .rej
/-- one step back: I = the points where the table u, folded by the coins rs, meets g; there are a or more, and the rows of F pass through u on I -/
def Lv.Back (L : Lv K Cell S Q) (u : Orc K) (rs : List K) (g F : ℕ → K) : Prop := let I := L.ag pt 0 (fun x => (u x).map (fF rs)) g; L.a ≤ #I ∧ L.Sp L.R F ∧ I ⊆ L.ag pt L.R u F
/-- The decoder, from the last message f up to table l -/
def Dec : List (Lv K Cell S Q) → Lv K Cell S Q → List (Tab S) → ℕ → List (List K) → Msg → (ℕ → K) → Prop
  | [], L, T, l, e, f, F => L.Back pt (L.orc T l) (e.headD []) (trunc L.k (dE f)) F
  | L' :: r, L, T, l, e, f, F => ∃ g, Dec r L' T (l + 1) e.tail f g ∧ L.Back pt (L.orc T l) (e.headD []) g F
variable [Fintype Cell] {ε : ℝ} {pt ch dE}
theorem Dec.cand {r} {L : Lv K Cell S Q} {T l e f F} (h : Dec pt dE r L T l e f F) : L.Cand pt L.R (L.orc T l) F := by
  obtain ⟨g, h⟩ : ∃ g, L.Back pt (L.orc T l) (e.headD []) g F := by cases r; exacts [⟨_, h⟩, h.imp fun _ => And.right]
  exact ⟨h.2.1, h.1.trans (card_le_card h.2.2)⟩
theorem orc_ext {L : Lv K Cell S Q} {T U : List (Tab S)} (p : T <+: U) {l} (h : l < T.length) : L.orc U l = L.orc T l := by obtain ⟨_, rfl⟩ := p; funext x; simp [Lv.orc, List.getElem?_append_left, h]
variable (dE)
namespace Lv
variable {L : Lv K Cell S Q} {d : ℕ} (q : L.Q0 pt ε d) (o : L.OK pt ch ε)
include q
/-- interpolation on I: one F at most -/
theorem Back.one {u rs g F F'} (a : L.Back pt u rs g F) (b : L.Back pt u rs g F') : F = F' := funext fun i => by
  by_cases c : L.k ≤ i % 2 ^ L.m ∨ 2 ^ L.R ≤ i / 2 ^ L.m; rw [a.2.1 i c, b.2.1 i c]
  refine row_ext (h := L.R) (fun ρ v => rts q.1 (row_deg _ _) (row_deg _ _) (q.2.2.1.trans a.1) fun x m => ?_) i (by omega) (by omega)
  obtain ⟨s, e, y⟩ := (mem_filter.1 (a.2.2 m)).2; obtain ⟨s', e', y'⟩ := (mem_filter.1 (b.2.2 m)).2; cases e.symm.trans e'; rw [y ρ v, y' ρ v]
include o in
theorem folds_know (u0 A0 c0) : Safe ε (fun a => ∀ g, L.Cand pt 0 (fun x => (u0 x).map (fF a.1)) g → ip L.m (fA L.m a.1 A0) g = a.2 → ∃ F, L.Back pt u0 a.1 g F ∧ ip (L.m + L.R) A0 F = c0) (sr dE ch L.R c0) := by
  refine (sr_safe dE o.2.2 (of L.m) (fun h s c => h ≤ L.R ∧ ∀ f, L.Cand pt h s.1 f → ip (L.m + h) s.2 f = c → ∃ F, (L.Sp L.R F ∧ L.ag pt h s.1 f ⊆ L.ag pt L.R u0 F) ∧ ip (L.m + L.R) A0 F = c0) (fun h ⟨u, A⟩ c x y ⟨hr, i⟩ => ?_) _ (u0, A0) c0 ⟨le_rfl, fun f m e => ⟨f, ⟨m.1, subset_rfl⟩, e⟩⟩).mono fun a z g m e => by
    have := z.2.2; simp only [of_eq] at this; exact (this g m e).imp fun F w => ⟨⟨m.2, w.1⟩, w.2⟩
  obtain ⟨P, a, b⟩ := list q o (h + 1) u
  rw [add_div, mul_div_assoc, mul_div_assoc]
  refine le_trans (pr_or fun r n => or_iff_not_imp_left.2 fun g => ?_) (add_le_add (pr_fin (range (2 ^ h)) (by positivity) ((card_range _).trans_le (Nat.pow_le_pow_right two_pos (by omega))) fun ρ _ =>
    pr_card (Nat.cast_le.2 (o.2.1 (fun x => (u x).getD 0 ρ) fun x => (u x).getD 0 (ρ + 2 ^ h))))
    (pr_fin (P.filter fun f => ip (L.m + h + 1) A f ≠ c) (by positivity) ((card_filter_le _ _).trans a) fun f m => rnd_pr (b := L.m + h) (mem_filter.1 m).2 x y))
  simp only [show h ≤ L.R by omega, true_and, not_forall] at n; obtain ⟨f, ⟨s, l⟩, e, n⟩ := n
  have on : ∀ x ∈ L.ag pt h (of L.m h r (u, A)).1 f, ∃ s, u x = some s ∧ ∀ ρ < 2 ^ h, (L.row f ρ).eval (pt x) = tf h r s ρ := fun x m => by
    obtain ⟨_, a, b⟩ := (mem_filter.1 m).2; obtain ⟨s, a', rfl⟩ := Option.map_eq_some_iff.1 a; exact ⟨s, a', b⟩
  generalize L.ag pt h _ f = I at l on n
  choose! p p' hp using fun ρ t => not_not.1 fun z => g ⟨ρ, mem_range.2 t, I, l, ⟨_, row_deg f ρ, fun x m => by obtain ⟨s, a, b⟩ := on x m; rw [a, b ρ t]; rfl⟩, z⟩
  have w := pow_succ 2 h
  obtain ⟨F, s', t⟩ := row_ex q.2.1 (h + 1) (fun ρ => if ρ < 2 ^ h then p ρ else p' (ρ - 2 ^ h)) fun ρ t => by split; exacts [(hp ρ ‹_›).1, (hp _ (by omega)).2.1]
  have sb : I ⊆ L.ag pt (h + 1) u F := fun x m => mem_filter.2 ⟨mem_univ _, (on x m).imp fun s a => ⟨a.1, fun ρ v => by
    rw [t ρ v]; split
    · rw [((hp ρ ‹_›).2.2 x m).1, a.1]; rfl
    · rw [((hp _ (by omega)).2.2 x m).2, a.1, Nat.sub_add_cancel (by omega)]; rfl⟩⟩
  have cF : L.Cand pt (h + 1) u F := ⟨s', l.trans (card_le_card sb)⟩
  refine ⟨F, mem_filter.2 ⟨(b F).2 cF, fun j => n ((i F cF j).imp fun _ w => ⟨⟨w.1.1, sb.trans w.1.2⟩, w.2⟩)⟩, (ip_ext fun i v => ?_).trans e⟩
  by_cases z : L.k ≤ i % 2 ^ L.m
  · rw [tf, s i (.inl z), s' i (.inl z), s' _ (.inl (by rwa [pow_add, Nat.add_mul_mod_self_left])), mul_zero, add_zero]
  refine row_ext (fun ρ v => rts q.1 (row_deg _ _) (row_deg _ _) (q.2.2.1.trans l) fun x m => ?_) i (by omega) v
  obtain ⟨s, a, b⟩ := on x m
  rw [row_tf, t _ (by omega), t _ (by omega), if_pos v, if_neg (by omega), Nat.add_sub_cancel, eval_add, eval_C_mul, ((hp ρ v).2.2 x m).1, ((hp ρ v).2.2 x m).2, b ρ v, a]; rfl
theorem sw_know {T l rs A c W y Φ} {k : _ → _ → IOP Msg Cell S α} (P : Finset (ℕ → K)) {n} (a : #P ≤ n) (de : d = n * (L.t + 1)) (a0 : 0 < L.a) (x : ∀ g ∈ P, L.Cand pt 0 (fun x => (L.orc T l x).map (fF rs)) g → ip L.m A g ≠ c)
    (s : ∀ g ∈ P, Sup L.k g) (un : ∀ g ∈ P, ∀ g' ∈ P, ip L.m W g = y → ip L.m W g' = y → g = g') (h : ∀ A c, (∀ g ∈ P, ip L.m A g ≠ c) → (k A c).Safe ε Φ T) : (L.qry pt l rs A c W y k).Safe ε Φ T := by
  have ev : ∀ g ∈ P, ∀ z, ip L.m (xw z) g = (L.row g 0).eval z := fun g m z => by
    rw [row, cmb_ev]; exact (sum_subset (range_mono q.2.1) fun i _ n => by rw [s g m i (by simpa using n), mul_zero]).symm
  obtain ⟨I, hI, i⟩ : ∃ I, #I < L.a ∧ ∀ g ∈ P, ip L.m A g = c → ip L.m W g = y → L.ag pt 0 (fun x => (L.orc T l x).map (fF rs)) g = I := by
    by_cases z : ∃ g ∈ P, ip L.m A g = c ∧ ip L.m W g = y; swap; exact ⟨∅, a0, fun g m u v => (z ⟨g, m, u, v⟩).elim⟩
    obtain ⟨g, m, u, v⟩ := z
    refine ⟨_, not_le.1 fun z => x g m ⟨fun i t => s g m i (t.elim (·.trans (Nat.mod_le _ _)) fun t => q.2.1.trans ?_), z⟩ u, fun g' m' _ v' => by rw [un g' m' g m v' v]⟩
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
theorem sw2 {T l rs A c W y Φ} {k : _ → _ → IOP Msg Cell S α} (P : Finset (ℕ → K)) {n} (a : #P ≤ n) (de : d = n * (L.t + 1)) (a0 : 0 < L.a) (s : ∀ g ∈ P, Sup L.k g) (un : ∀ g ∈ P, ∀ g' ∈ P, ip L.m W g = y → ip L.m W g' = y → g = g')
    (h : ∀ A' c', (∀ g ∈ P, ip L.m A' g = c' → L.Cand pt 0 (fun x => (L.orc T l x).map (fF rs)) g ∧ ip L.m A g = c) → (k A' c').Safe ε Φ T) : (L.qry pt l rs A c W y k).Safe ε Φ T :=
  sw_know q (P.filter fun g => ¬ (L.Cand pt 0 (fun x => (L.orc T l x).map (fF rs)) g ∧ ip L.m A g = c)) ((card_filter_le _ _).trans a) de a0 (fun _ m u v => (mem_filter.1 m).2 ⟨u, v⟩) (fun g m => s g (mem_filter.1 m).1)
    (fun g m g' m' => un g (mem_filter.1 m).1 g' (mem_filter.1 m').1) fun A' c' z => h A' c' fun g m e => by_contra fun n => z g (mem_filter.2 ⟨m, n⟩) e
end Lv
open Lv
/-- the decoder has one output -/
theorem Dec.one : ∀ {r} {L : Lv K Cell S Q} {T l e f F F'}, Chain pt ch ε r L → Dec pt dE r L T l e f F → Dec pt dE r L T l e f F' → F = F'
  | [], _, _, _, _, _, _, _, c, a, b => Back.one c.2.1 a b
  | _ :: _, _, _, _, _, _, _, _, c, ⟨_, a, u⟩, ⟨_, b, v⟩ => Back.one c.2.1 u (Dec.one c.2.2.2.2.2 b a ▸ v)
variable (e0 : 0 ≤ ε) (o : Draw ε (2 / Fintype.card K) ch)
include e0 o
theorem opn_know {X : β} : ∀ r (L : Lv K Cell S Q) {T l e A c}, Chain pt ch ε r L → T.length = l + 1 →
    (opnK pt dE ch X r L l e A c).Safe ε (fun U w => w.1 = X ∧ ∃ e', w.2.1 = e ++ e' ∧ ∃ F, Dec pt dE r L U l e' w.2.2 F ∧ ip (L.m + L.R) A F = c) T
  | [], L, T, l, e, A, c, ⟨a, q, nx⟩, hT => (folds_know dE q a (L.orc T l) A c).andThen fun b x f => sw2 q {trunc L.k (dE f)} le_rfl rfl nx (fun _ m i t => mem_singleton.1 m ▸ if_neg (by omega)) (by simp) fun A c z => by
      by_cases j : ip L.m A (trunc L.k (dE f)) = c
      · have v := z _ (mem_singleton_self _) j
        exact (safe_true e0 _ fun _ => trivial).andThen fun _ _ => by split; exacts [⟨rfl, _, rfl, x _ v.1 v.2⟩, trivial]
      · exact (tail_safe dE o _ _ _ j).andThen fun b y => by rw [if_neg y]; trivial
  | L' :: r, L, T, l, e, A, c, ⟨a, q, nx, dz, dr, ch'⟩, hT => (folds_know dE q a (L.orc T l) A c).andThen fun b x u => by
    obtain ⟨a', _, q'⟩ := ch'.hd
    obtain ⟨P, p1, p2⟩ := list q' a' L'.R (L'.orc (T ++ [u]) (l + 1))
    have s : ∀ g ∈ P, Sup L.k g := fun g m => sup_of nx ((p2 g).1 m).1 fun ρ v w => rts q'.1 (row_deg _ _) (WithBot.bot_lt_coe _) (q'.2.2.1.trans ((p2 g).1 m).2) fun x m => by
      obtain ⟨_, e, t⟩ := (mem_filter.1 m).2; obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 e; rw [t ρ v, dz c ρ w, eval_zero]
    rw [← orc_pre (u := u) hT] at x; rw [mul_div_assoc, mul_div_assoc] at dr
    refine (safe_andThen _ _).mpr (safe_chal dr (fun z => ∃ g ∈ P, ∃ g' ∈ P, g ≠ g' ∧ ip L.m (xw z) g = ip L.m (xw z) g') (pr_fin P (by positivity) p1 fun g m => pr_fin P (by positivity) p1 fun g' m' => ?_) fun z n y =>
      sw2 q P p1 rfl nx.2.2.2 s (fun g m g' m' e e' => by_contra fun j => n ⟨g, m, g', m', j, e.trans e'.symm⟩) fun A c z => IOP.Safe.mono le_rfl (fun U w p ⟨e1, e, e2, g, d, j⟩ => by
        have t := orc_ext (L := L') p (l := l + 1) (by simp [hT]); have v := z g ((p2 g).2 (t ▸ d.cand)) (nx.1 ▸ j); obtain ⟨F, f1, f2⟩ := x g v.1 v.2
        exact ⟨e1, b.1 :: e, by simp [e2], F, ⟨g, d, by rw [orc_ext (L := L) p (l := l) (by simp [hT])]; exact f1⟩, f2⟩) (opn_know r L' ch' (by simp [hT])))
    by_cases j : g = g'; rw [pr_false fun _ z => z.1 j]; positivity
    refine le_trans (pr_mono fun z e => ?_) ((poly_pr (P := cmb XP (2 ^ L.m) g - cmb XP (2 ^ L.m) g') (natDegree_le_of_degree_le (deg_sub_lt (cmb_deg XP_mon _ _) (cmb_deg XP_mon _ _)).le) (sub_ne_zero.2 fun e => j (funext fun i => ?_))).trans (by simp))
    · rw [eval_sub, cmb_ev, cmb_ev]; exact sub_eq_zero.2 e.2
    · have := q.2.1; by_cases t : i < 2 ^ L.m; exacts [cmb_eq e i t, by rw [s g m i (by omega), s g' m' i (by omega)]]
theorem top_know {X : β} {r} {L : Lv K Cell S Q} {T l} {TF ez wt : ℕ → K} {v} (h : Chain pt ch ε r L) (hT : T.length = l + 1) (dr : Draw ε (L.L * 2 ^ 31 / Fintype.card K) ch) (φ : K →+* K) (a : ∀ x : Fin L.n, φ (pt x) = pt x)
    (b : ∀ s ρ, φ (L.dec s ρ) = L.dec s ρ) (i : Indep TF) {cd : K → ℕ → K} (c1 : ∀ a z, Bit (cd a z)) (c2 : ∀ a, φ a = a → a = ∑ z ∈ range 32, TF z * cd a z) :
    (topK pt dE ch X r L l TF ez wt v).Safe ε (fun U w => w.1 = X ∧ ∃ f, Dec pt dE r L U l w.2.1 w.2.2 f ∧ v = ∑ z ∈ range 32, ez z * ip (L.m + L.R) wt fun i => cd (f i) z) T := fun s => by
  by_cases e : v = ∑ z ∈ range 32, ez z * dE s z; swap; exact (safe_andThen _ _).2 (safe_chal0 e0 fun _ => by simp only [Safe, if_neg e]; trivial)
  obtain ⟨a', _, q⟩ := h.hd; obtain ⟨P, p1, p2⟩ := list q a' L.R (L.orc T l)
  rw [mul_div_assoc] at dr
  refine (safe_andThen _ _).2 (safe_chal dr _ (pr_fin (P.filter fun f => v ≠ ∑ z ∈ range 32, ez z * ip (L.m + L.R) wt fun i => cd (f i) z) (by positivity) ((card_filter_le _ _).trans p1) fun f m => ?_) fun x z => by
    simp only [Safe, if_pos e]; exact IOP.Safe.mono le_rfl (fun U w p ⟨e1, _, e2, f, d, j⟩ => ⟨e1, f, e2 ▸ d, by_contra fun n => z ⟨f, mem_filter.2 ⟨(p2 f).2 (orc_ext (L := L) p (l := l) (by omega) ▸ d.cand), n⟩, j⟩⟩) (opn_know dE e0 o r L h hT))
  obtain ⟨m, n⟩ := mem_filter.1 m; replace m := (p2 f).1 m
  obtain ⟨z, z1, z2⟩ := ex_ne (F := fun z x => ez z * x) (e ▸ n)
  obtain ⟨j, j1, j2⟩ := moore i (e := fun z => dE s z - ip (L.m + L.R) wt fun i => cd (f i) z) ⟨z, z1, sub_ne_zero.2 z2⟩
  refine le_trans (pr_mono fun x e => ?_) ((poly_pr (d := 2 ^ 31) (P := ∑ j ∈ range 32, monomial (2 ^ j) (∑ z ∈ range 32, TF z * (dE s z - ip (L.m + L.R) wt fun i => cd (f i) z) ^ 2 ^ j))
    (natDegree_sum_le_of_forall_le _ _ fun j u => (natDegree_monomial_le _).trans (Nat.pow_le_pow_right two_pos (by have := mem_range.1 u; omega))) fun e => j2 ?_).trans (by norm_num))
  · simp only [eval_finset_sum, eval_monomial, sub_pow_char_pow, mul_sub, sum_sub_distrib, mul_comm _ (x ^ _), ← e, sub_eq_zero, ip, sum_mul]
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    simp only [fr_sum, mul_pow, (c1 _ _).pow, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    nth_rw 1 [c2 _ (ds q φ a b m i)]; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  · simpa [coeff_monomial, j1] using congrArg (coeff · (2 ^ j)) e
#print axioms top_know
#print axioms Dec.one
end TowerProofs.AgreeCount
namespace TowerProofs.OracleLayers.RlS
open IP
variable {K Msg Cell S γ : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] (R : RlS K Msg) (dE : Msg → ℕ → K) (ch : Cell → Option K)
/-- V, returning what the opening returns -/
noncomputable def VK (tp : Msg → (ℕ → K) → (ℕ → K) → K → IOP Msg Cell S γ) : IOP Msg Cell S γ := .send 0 fun x => .coin 0 fun _ => .commit 0 ((R.fr dE ch x).andThen fun e => tp x e.1 e.2.1 e.2.2)
variable {R ch} {δ ε : ℝ} (h : R.Num) (d : Draw δ ((2 ^ (R.o + 9) * 3 : ℕ) / Fintype.card K) ch)
include h d in
theorem V_know {tp} {L : ℕ} (e : L * δ ≤ ε) (d0 : 0 ≤ δ) (Cd : Msg → Tab S → Finset (ℕ → K)) (l : ∀ x u, #(Cd x u) ≤ L) (D : Msg → List (Tab S) → γ → (ℕ → K) → Prop)
    (t : ∀ x u ez wt v, (tp x ez wt v).Safe ε (fun U w => ∃ f ∈ Cd x u, D x U w f ∧ v = ∑ z ∈ range 32, ez z * ip (10 + R.o) wt fun i => R.cd (f i) z) [u]) :
    (R.VK dE ch tp).Safe ε (fun U w => ∃ x f, D x U w f ∧ R.Rows x (R.W f)) [] := fun x => by
  have e0 : 0 ≤ ε := le_trans (by positivity) e
  have : ∀ u, ((R.fr dE ch x).andThen fun e => tp x e.1 e.2.1 e.2.2).Safe ε (fun U w => ∃ x f, D x U w f ∧ R.Rows x (R.W f)) ([] ++ [u]) := fun u =>
    (safe_le ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_filter_le _ _).trans (l x u))) d0).trans e) (safe_all ((Cd x u).filter fun f => ¬ R.Rows x (R.W f)) fun f m => fr_safe dE h d (mem_filter.1 m).2)).andThen fun _ y =>
      IOP.Safe.mono le_rfl (fun _ _ _ ⟨f, m, a, b⟩ => ⟨x, f, a, by_contra fun n => y f (mem_filter.2 ⟨m, n⟩) b⟩) (t x u _ _ _)
  simp only [IOP.Safe, this, implies_true, not_true, filter_false, card_empty, Nat.cast_zero]; positivity
#print axioms V_know
end TowerProofs.OracleLayers.RlS
