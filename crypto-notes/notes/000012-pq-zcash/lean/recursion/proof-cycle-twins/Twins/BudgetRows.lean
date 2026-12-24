import Twins.BarredValues
/-! Budget: each row by itself, at all Q; then the union bound. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D D0 : L T} [Fintype T.V] {J α : Type} {fam : T.PD → J} {p εf : ℝ} {ε : J → ℝ}
  {t : J → ℕ} {a Q : ℕ} {X ev : L T → T.C → T.V → Prop} {P : P T α}
/-- p for each record whose first uncalled pair has been called since -/
noncomputable def fired (S : Sys T) (p : ℝ) (D : L T) : ℝ :=
  (D.map fun q => if ∃ c x, S.late D q.1 = some (c, x) ∧ get D c ≠ none then p else 0).sum
omit [Fintype T.V] in
theorem fired_le (p0 : 0 ≤ p) : 0 ≤ S.fired p D ∧ S.fired p D ≤ p * S.nk 5 D := by
  refine ⟨List.sum_nonneg fun x m => ?_, ?_⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; split_ifs <;> linarith
  · rw [nk, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun q _ => ?_
    by_cases h : ∃ c x, S.late D q.1 = some (c, x) ∧ get D c ≠ none
    · have : S.kd (S.cls q.1) = 5 := by
        obtain ⟨c, x, h, -⟩ := h
        unfold late at h; split at h
        · rename_i e; rw [cls_some e]; rfl
        · cases h
      rw [if_pos h, if_pos this, mul_one]
    · simp only [h, ite_false]; split_ifs <;> linarith
theorem fired_up (p0 : 0 ≤ p) (R : ∀ x, dens (S.ok x) ≤ p) {c} (g : get D c = none) (v) :
    S.fired p D + dens (S.LatePair D c) ≤ S.fired p ((c, v) :: D) := by
  have h := dens_list D (fun q v => ∃ x, S.late D q.1 = some (c, x) ∧ S.ok x v)
    (fun q => if ∃ x, S.late D q.1 = some (c, x) then p else 0) fun q _ => by
      split_ifs with h
      · obtain ⟨x, h⟩ := h
        refine (dens_mono ?_).trans (R x)
        rintro v ⟨y, a, b⟩; cases h.symm.trans a; exact b
      · exact (dens_false fun v ⟨x, a, _⟩ => h ⟨x, a⟩).le
  refine (add_le_add le_rfl h).trans ?_
  rw [fired, ← List.sum_map_add, fired, List.map_cons, List.sum_cons]
  refine le_add_of_nonneg_of_le (by split_ifs <;> linarith) (List.sum_le_sum fun q m => ?_)
  have ne : c ≠ q.1 := fun e => get_none g q.2 (e ▸ m)
  have e : S.late ((c, v) :: D) q.1 = S.late D q.1 := by simp only [late, older, ne, ite_false]
  rw [e]
  cases S.late D q.1 with
  | none => simp
  | some y =>
    obtain ⟨c', x⟩ := y
    by_cases b : c = c'
    · subst b; simp [g, get]
    · simp [get, b, Ne.symm b]
theorem _root_.LazyTwins.first_event {C V} {ev} {E : Log C V} (h : ¬ Free ev E) :
    ∃ D, D <:+ E ∧ Free ev D.tail ∧ ¬ Free ev D := by
  induction E with
  | nil => exact (h trivial).elim
  | cons q E ih =>
    by_cases x : Free ev E
    · exact ⟨_, List.suffix_rfl, x, h⟩
    · exact (ih x).imp fun D a => ⟨a.1.trans (List.suffix_cons _ _), a.2⟩
omit [Fintype T.V] in
theorem size_mono {D' : L T} (s : D <:+ D') : S.size D ≤ S.size D' := s.sublist.countP_le
omit [Fintype T.V] in
theorem size_cons (c v) : (S.size ((c, v) :: D) : ℝ) = S.size D + if S.cls c = .free then 0 else 1 := by
  by_cases x : S.cls c = .free <;> simp [size, List.countP_cons, x]
theorem stepEv_badCoin (R : S.RareRows fam p ε t εf a) (g : L T → T.C → L T) :
    S.StepEv fam ε εf fun D c => S.BadCoin (g D c) c := by
  have k : ∀ {c d n}, S.cls c = .step d n → ∃ r m, S.parse c = some (.step d n r m) := fun {c d n} h => by
    cases x : S.parse c with
    | none => simp only [cls, x, Option.map_none, Option.getD_none] at h; split_ifs at h
    | some e => rw [cls_some x] at h; cases e <;> cases h; exact ⟨_, _, rfl⟩
  refine ⟨fun D c v ⟨e, x, y⟩ => ?_, fun D c d n h => ?_, fun D c ⟨d, n, h⟩ => ?_⟩
  · rw [cls_some x]
    cases e <;> first | exact ⟨_, _, rfl⟩ | simp [Bad] at y
  all_goals obtain ⟨r, m, x⟩ := k h
  · cases y : chn (S.find (g D c)) (.inl d) (S.sideP (S.find (g D c)) d) n r with
    | none => exact (dens_false fun v => by simp [BadCoin, x, Bad, y]).trans_le (R.pos.1 _).1
    | some u => exact (dens_mono fun v => by simp [BadCoin, x, Bad, y]).trans (R.bad d u m (S.sideP (S.find (g D c)) d n r m))
  · cases y : chn (S.find (g D c)) (.inr d) (S.sideF (S.find (g D c)) d) n r with
    | none => exact (dens_false fun v => by simp [BadCoin, x, Bad, y]).trans_le R.pos.2.1
    | some u => exact (dens_mono fun v => by simp [BadCoin, x, Bad, y]).trans (R.fbad d u m (S.sideF (S.find (g D c)) d n r m))
theorem StepEv.mono {Y} (h : S.StepEv fam ε εf X) (i : ∀ D c v, Y D c v → X D c v) : S.StepEv fam ε εf Y :=
  ⟨fun D c v y => h.step D c v (i _ _ _ y), fun D c d n x => (dens_mono (i D c)).trans (h.prf D c d n x),
    fun D c x => (dens_mono (i D c)).trans (h.fld D c x)⟩
variable [Nonempty T.V]
/-- one row: a potential that grows by the density of the event -/
theorem row (Φ : L T → ℝ) {κ : ℝ} (up : ∀ D c v, get D c = none → Φ D + dens (ev D c) ≤ Φ ((c, v) :: D))
    (top : ∀ D, S.size D ≤ Q → 0 ≤ Φ D ∧ Φ D ≤ κ) (f : Free ev D0) : pr P D0 (S.Hits ev Q) ≤ κ := by
  by_cases h : S.size D0 ≤ Q
  · exact (budget (P := P) (fun c => S.cls c ≠ .free) Φ Q κ (fun D c v _ g => up D c v g)
      (fun D h => (top D h).2) f (top _ h).2).trans (by linarith [(top _ h).1])
  · rw [pr_zero]
    · exact (top [] (Nat.zero_le Q)).elim le_trans
    · rintro r E e ⟨D, a, b, c⟩
      rcases List.suffix_or_suffix_of_suffix a e.suffix with x | x
      exacts [c (f.suffix x), h ((size_mono x).trans b)]
theorem rowN (R : S.RareRows fam p ε t εf a) (hX : S.StepEv fam ε εf X) (j) (f : Free (S.RowN X fam j) D0) :
    pr P D0 (S.Hits (S.RowN X fam j) Q) ≤ Q * ε j + (t j + 1) / 4 * Q ^ 2 * p := by
  have p0 := (dens_nonneg _).trans (R.dg S.zero)
  obtain ⟨e0, t2⟩ := R.pos.1 j
  refine row (fun D => S.size D * ε j + S.BD (t j) D * p) (fun D c v _ => ?_) (fun D h => ?_) f
  · have h2 : dens (fun w => InFam fam j (S.cls c) ∧ X D c w) ≤ (if S.cls c = .free then 0 else 1) * ε j := by
      by_cases x : ∃ w, InFam fam j (S.cls c) ∧ X D c w
      · obtain ⟨w, x, y⟩ := x
        obtain ⟨d | d, n, z⟩ := hX.step _ _ _ y <;> rw [z] at x
        · cases x; simpa [z] using (dens_mono fun _ x => x.2).trans (hX.prf D c d n z)
        · exact x.elim
      · rw [dens_false (not_exists.1 x)]; split_ifs <;> linarith
    have := dens_or_le (G := S.RowN X fam j D c) (fun w x => and_or_left.1 x) le_rfl h2
    rw [size_cons]; linarith [bars (D := D) R j c v]
  · have n0 := fun j => S.nk_nonneg j D
    have b1 : S.BD (t j) D ≤ (t j + 1) / 4 * Q ^ 2 := (Bn_le (by exact_mod_cast t2) (n0 0) (n0 1) (n0 2)
      (by linarith [n0 3, n0 4, n0 5]) (n0 6) (n0 7)).trans (by rw [← size_eq]; gcongr)
    have b0 : 0 ≤ S.BD (t j) D := by
      have := n0 0; have := n0 1; have := n0 2; have := n0 6; have := n0 7
      unfold BD Bn; positivity
    exact ⟨by positivity, by gcongr⟩
omit [Nonempty T.V] in
theorem flat (R : S.RareRows fam p ε t εf a) {k} (h : 3 ≤ S.kd k ∧ S.kd k < 6) :
    dens (fun w => ∃ q ∈ D, S.Bar D k q (S.dg w)) ≤ S.size D * p := by
  have p0 := (dens_nonneg _).trans (R.dg S.zero)
  refine (dens_mono fun w ⟨q, x, y⟩ => ⟨q, x, fun _ => by omega, y⟩).trans ((bars_one R h.2).trans ?_)
  exact mul_le_mul_of_nonneg_right (by rw [size_eq]; linarith [S.nk_nonneg 6 D, S.nk_nonneg 7 D]) p0
theorem rowF (R : S.RareRows fam p ε t εf a) (hX : S.StepEv fam ε εf X) (f : Free (S.RowF X) D0) :
    pr P D0 (S.Hits (S.RowF X) Q) ≤ Q * εf + (a + 1) / 4 * Q ^ 2 * p := by
  have p0 := (dens_nonneg _).trans (R.dg S.zero)
  have e0 := R.pos.2.1
  have a1 : (0 : ℝ) ≤ a - 1 := sub_nonneg.2 (by exact_mod_cast R.pos.2.2)
  refine row (fun D => S.size D * εf + (S.size D ^ 2 / 2 + (a - 1) * (S.nk 3 D * (S.nk 1 D + S.nk 2 D))) * p)
    (fun D c v _ => ?_) (fun D h => ?_) f
  all_goals
    have n0 := fun j => S.nk_nonneg j D
    have s : S.nk 1 D + S.nk 2 D + S.nk 3 D ≤ S.size D := by rw [size_eq]; linarith [n0 0, n0 4, n0 5, n0 6, n0 7]
    have n1 := n0 1; have n2 := n0 2; have n3 := n0 3
  · rw [size_cons, nk_cons, nk_cons, nk_cons]
    by_cases kf : S.cls c = .free
    · rw [dens_false]; · simp [kf, kd]
      rintro w (⟨q, -, -, x⟩ | ⟨⟨_, _, x⟩, -⟩)
      exacts [bar_free (kf ▸ x), (by cases kf.symm.trans x)]
    have b := mul_nonneg (mul_nonneg a1 (add_nonneg n1 n2)) p0
    have s3 := mul_le_mul_of_nonneg_right (show S.nk 3 D ≤ S.size D by linarith) p0
    by_cases k3 : 3 ≤ S.kd (S.cls c) ∧ S.kd (S.cls c) < 6
    · have := dens_or_le (G := S.RowF X D c) (F := fun w => S.Fold c ∧ X D c w) (y := εf)
        (fun w x => x.imp_left fun ⟨q, x, _, y⟩ => ⟨q, x, y⟩) (flat R k3) (by
          by_cases x : S.Fold c
          exacts [(dens_mono fun _ y => y.2).trans (hX.fld D c x), (dens_false fun _ y => x y.1).trans_le e0])
      rw [if_neg kf, if_neg (c := _ = 1) (by omega), if_neg (c := _ = 2) (by omega)]
      split_ifs <;> linarith
    · have nf : ¬ S.Fold c := by rw [fold_iff]; omega
      have := (dens_mono (E := S.RowF X D c) fun w x => by
        obtain ⟨q, x, y, z⟩ := x.resolve_right fun y => nf y.1
        refine ⟨q, x, y.resolve_right ?_, z⟩
        rintro (y | y | y)
        exacts [nf y, k3 (by simp [y, kd]), k3 (by simp [y, kd])]).trans (bars_fold R (S.cls c))
      rw [if_neg kf, if_neg (c := _ = 3) (by omega)]
      by_cases x : S.kd (S.cls c) = 1
      · simp [x] at this ⊢; linarith
      by_cases y : S.kd (S.cls c) = 2
      · simp [y] at this ⊢; linarith
      · simp [x, y] at this ⊢; linarith
  · have hq : (S.size D : ℝ) ≤ Q := by exact_mod_cast h
    have b : S.nk 3 D * (S.nk 1 D + S.nk 2 D) ≤ Q ^ 2 / 4 := by
      have : (S.nk 1 D + S.nk 2 D + S.nk 3 D) ^ 2 ≤ Q ^ 2 := by gcongr; linarith
      linarith [sq_nonneg (S.nk 1 D + S.nk 2 D - S.nk 3 D)]
    refine ⟨by positivity, le_trans (by gcongr : _ ≤ Q * εf + (Q ^ 2 / 2 + (a - 1) * (Q ^ 2 / 4)) * p) (le_of_eq ?_)⟩
    ring
/-- Clash at one class k without heavy names, and an event Y that a potential Ψ pays -/
theorem rowK (R : S.RareRows fam p ε t εf a) {k} (h : 3 ≤ S.kd k ∧ S.kd k < 6) {Y : L T → T.C → T.V → Prop} (Ψ : L T → ℝ)
    {η : ℝ} (η0 : 0 ≤ η) (up : ∀ D c v, get D c = none → Ψ D + dens (Y D c) ≤ Ψ ((c, v) :: D))
    (top : ∀ D, 0 ≤ Ψ D ∧ Ψ D ≤ S.size D * η)
    (sub : ∀ D c v, ev D c v → (S.cls c = k ∧ ∃ q ∈ D, S.Bar D (S.cls c) q (S.dg v)) ∨ Y D c v) (f : Free ev D0) :
    pr P D0 (S.Hits ev Q) ≤ Q ^ 2 / 2 * p + Q * η := by
  have p0 := (dens_nonneg _).trans (R.dg S.zero)
  refine row (fun D => S.size D ^ 2 / 2 * p + Ψ D) (fun D c v g => ?_) (fun D h => ?_) f
  · have h1 : dens (fun w => S.cls c = k ∧ ∃ q ∈ D, S.Bar D (S.cls c) q (S.dg w)) ≤
        S.size D * p * if S.cls c = .free then 0 else 1 := by
      by_cases x : S.cls c = k
      · subst x
        rw [if_neg fun e => by simp [e, kd] at h, mul_one]
        exact (dens_mono fun _ y => y.2).trans (flat R h)
      · rw [dens_false fun _ y => x y.1]; split_ifs <;> positivity
    have := dens_or_le (sub D c) h1 le_rfl
    have := up D c v g
    rw [size_cons]; split_ifs at * <;> linarith
  · have := top D
    exact ⟨add_nonneg (by positivity) this.1, add_le_add (by gcongr) (this.2.trans (by gcongr))⟩
theorem rowH (R : S.RareRows fam p ε t εf a) (f : Free S.RowH D0) : pr P D0 (S.Hits S.RowH Q) ≤ Q ^ 2 / 2 * p := by
  simpa using rowK (ev := S.RowH) (P := P) (Q := Q) (k := .hdr) (Y := fun _ _ _ => False) R (by simp [kd]) (fun _ => 0) le_rfl
    (fun D c v _ => by rw [dens_false fun _ => not_false]; simp) (by simp) (fun _ _ _ x => .inl x) f
theorem rowR (R : S.RareRows fam p ε t εf a) (f : Free S.RowR D0) :
    pr P D0 (S.Hits S.RowR Q) ≤ Q ^ 2 / 2 * p + Q * p := by
  have p0 := (dens_nonneg _).trans (R.dg S.zero)
  refine rowK (k := .rcd) R (by simp [kd]) (S.fired p) p0 (fun D c v g => fired_up p0 R.ok g v)
    (fun D => ⟨(fired_le p0).1, (fired_le p0).2.trans ?_⟩) (fun _ _ _ x => x) f
  have n0 := fun j => S.nk_nonneg j D
  rw [mul_comm, size_eq]; gcongr; linarith [n0 0, n0 1, n0 2, n0 3, n0 4, n0 6, n0 7]
theorem rowL (R : S.RareRows fam p ε t εf a) (f : Free S.RowL D0) :
    pr P D0 (S.Hits S.RowL Q) ≤ Q ^ 2 / 2 * p + Q * (p + p ^ 2) := by
  have p0 := (dens_nonneg _).trans (R.dg S.zero)
  refine rowK (k := .app) (Y := fun _ c v => S.cls c = .app ∧ (S.dg v = S.zero ∨ S.trap c v)) R (by simp [kd])
    (fun D => S.size D * (p + p ^ 2)) (by positivity) (fun D c v _ => ?_) (fun D => ⟨by positivity, le_rfl⟩)
    (fun _ _ _ x => and_or_left.1 x) f
  rw [size_cons]
  by_cases x : S.cls c = .app
  · have := dens_or_le (G := fun v => S.cls c = .app ∧ (S.dg v = S.zero ∨ S.trap c v)) (fun _ y => y.2)
      (R.dg S.zero) (R.trap c)
    rw [if_neg (by simp [x])]; linarith
  · rw [dens_false fun _ y => x y.1]; split_ifs <;> nlinarith
omit [Nonempty T.V] in
/-- the rows are the events -/
theorem rows_iff (R : S.RareRows fam p ε t εf a) (hX : S.StepEv fam ε εf X) (D c v) :
    (S.Clash D c v ∨ X D c v ∨ S.LatePair D c v ∨ S.trap c v) ↔
    ((((∃ j, S.RowN X fam j D c v) ∨ S.RowF X D c v) ∨ S.RowH D c v) ∨ S.RowR D c v) ∨ S.RowL D c v := by
  have b : S.Clash D c v ↔ (∃ q ∈ D, S.Bar D (S.cls c) q (S.dg v)) ∨ S.cls c = .app ∧ S.dg v = S.zero := by
    simp only [Clash, Bar, Armed, and_or_left, exists_or, or_assoc]
  rw [b]
  constructor
  · rintro ((⟨q, x, y⟩ | x) | x | x | x)
    · by_cases f : S.Fold q.1
      · exact .inl (.inl (.inl (.inr (.inl ⟨q, x, .inl f, y⟩))))
      rcases z : S.cls c with ⟨d | d, n⟩ | d | ⟨d, i⟩ | _ | _ | _ | _ | _ | _
      · exact .inl (.inl (.inl (.inl ⟨fam d, by rw [z]; rfl, .inl ⟨q, x, f, y⟩⟩)))
      · exact .inl (.inl (.inl (.inr (.inl ⟨q, x, .inr (.inl ⟨_, _, z⟩), y⟩))))
      · exact .inl (.inl (.inl (.inl ⟨fam d, by rw [z]; rfl, .inl ⟨q, x, f, y⟩⟩)))
      · exact .inl (.inl (.inl (.inl ⟨fam d, by rw [z]; rfl, .inl ⟨q, x, f, y⟩⟩)))
      · exact .inl (.inl (.inr ⟨z, q, x, y⟩))
      · exact .inl (.inr (.inl ⟨z, q, x, y⟩))
      · exact .inl (.inl (.inl (.inr (.inl ⟨q, x, .inr (.inr (.inl z)), y⟩))))
      · exact .inl (.inl (.inl (.inr (.inl ⟨q, x, .inr (.inr (.inr z)), y⟩))))
      · exact .inr ⟨z, .inl ⟨q, x, y⟩⟩
      · exact (bar_free (z ▸ y)).elim
    · exact .inr ⟨x.1, .inr (.inl x.2)⟩
    · obtain ⟨d | d, n, z⟩ := hX.step _ _ _ x
      · exact .inl (.inl (.inl (.inl ⟨fam d, by rw [z]; rfl, .inr x⟩)))
      · exact .inl (.inl (.inl (.inr (.inr ⟨⟨_, _, z⟩, x⟩))))
    · exact .inl (.inr (.inr x))
    · exact .inr ⟨R.trapc _ _ x, .inr (.inr x)⟩
  · rintro ((((⟨j, -, ⟨q, x, -, y⟩ | x⟩ | ⟨q, x, -, y⟩ | x) | x) | x | x) | ⟨z, x | x | x⟩)
    exacts [.inl (.inl ⟨q, x, y⟩), .inr (.inl x), .inl (.inl ⟨q, x, y⟩), .inr (.inl x.2), .inl (.inl x.2),
      .inl (.inl x.2), .inr (.inr (.inl x)), .inl (.inl x), .inl (.inr ⟨z, x⟩), .inr (.inr (.inr x))]
omit [Fintype T.V] [Nonempty T.V] in
theorem Hits.or {e1 e2 : L T → T.C → T.V → Prop} {E} (i : ∀ D c v, ev D c v → e1 D c v ∨ e2 D c v)
    (h : S.Hits ev Q E) : S.Hits e1 Q E ∨ S.Hits e2 Q E := by
  obtain ⟨D, x, y, z⟩ := h
  by_contra n
  have f : Free e1 D ∧ Free e2 D := ⟨by_contra fun h => n (.inl ⟨D, x, y, h⟩), by_contra fun h => n (.inr ⟨D, x, y, h⟩)⟩
  clear x y
  refine z ?_
  clear z
  induction D with
  | nil => trivial
  | cons q D ih => exact ⟨f.1.1, fun e => (i _ _ _ e).elim f.1.2.1 f.2.2.1, ih ⟨f.1.tail, f.2.tail⟩⟩
omit [Nonempty T.V] in
/-- the union bound for two rows -/
theorem shows_or {e1 e2 : L T → T.C → T.V → Prop} {x y : ℝ} (i : ∀ D c v, ev D c v ↔ e1 D c v ∨ e2 D c v)
    (f : Free ev D0) (a : Free e1 D0 → pr P D0 (S.Hits e1 Q) ≤ x) (b : Free e2 D0 → pr P D0 (S.Hits e2 Q) ≤ y) :
    pr P D0 (S.Hits ev Q) ≤ x + y :=
  (pr_mono fun _ _ _ h => h.or fun D c v => (i D c v).1).trans (pr_or.trans (add_le_add
    (a (f.mono fun _ _ _ e => (i _ _ _).2 (.inl e))) (b (f.mono fun _ _ _ e => (i _ _ _).2 (.inr e)))))
theorem rowsN (R : S.RareRows fam p ε t εf a) (hX : S.StepEv fam ε εf X) (A : Finset J)
    (f : Free (fun D c v => ∃ j ∈ A, S.RowN X fam j D c v) D0) :
    pr P D0 (S.Hits (fun D c v => ∃ j ∈ A, S.RowN X fam j D c v) Q) ≤
      ∑ j ∈ A, (Q * ε j + (t j + 1) / 4 * Q ^ 2 * p) := by
  induction A using Finset.induction_on with
  | empty => exact row (fun _ => 0) (fun D c v _ => by rw [dens_false (by simp)]; simp) (by simp) f
  | insert j A n ih => rw [Finset.sum_insert n]; exact shows_or (by simp) f (rowN R hX j) ih
variable [Fintype J]
/-- The budget with any step event X in place of BadCoin. -/
theorem budget_any_event (R : S.RareRows fam p ε t εf a) (hX : S.StepEv fam ε εf X) (P : Sys.P T α)
    (f : Free (fun D c v => S.Clash D c v ∨ X D c v ∨ S.LatePair D c v ∨ S.trap c v) D0) (Q : ℕ) :
    pr P D0 (S.Hits (fun D c v => S.Clash D c v ∨ X D c v ∨ S.LatePair D c v ∨ S.trap c v) Q) ≤ kapRows p ε t εf a Q :=
  shows_or (rows_iff R hX) f (fun f => shows_or (fun _ _ _ => .rfl) f (fun f => shows_or (fun _ _ _ => .rfl) f
    (fun f => shows_or (by simp) f (rowsN R hX Finset.univ) (rowF R hX)) (rowH R)) (rowR R)) (rowL R)
/-- **Budget.** Any caller, no bound on its calls: an event shows while the log has at
most Q entries in classes with chance at most the sum of the rows. -/
theorem budget_bound (R : S.RareRows fam p ε t εf a) (P : Sys.P T α) (f : Free S.Ev D0) (Q : ℕ) :
    pr P D0 (S.Hits S.Ev Q) ≤ kapRows p ε t εf a Q := budget_any_event R (stepEv_badCoin R fun D _ => D) P f Q
/-- **Budget**, with Q a bound on the entries in classes up to the first event that shows. -/
theorem budget_bound_spent (R : S.RareRows fam p ε t εf a) (f : Free S.Ev D0) (h : S.Spent P D0 Q) :
    pr P D0 (fun E => ¬ Free S.Ev E) ≤ kapRows p ε t εf a Q :=
  (pr_mono fun r E e n => (first_event n).imp fun D a => ⟨a.1, h r E e D a.1 a.2.1, a.2.2⟩).trans (budget_bound R P f Q)
theorem RareRows.kap_nonneg (R : S.RareRows fam p ε t εf a) : 0 ≤ kapRows p ε t εf a Q :=
  pr_nonneg.trans (budget_bound (D0 := []) R (.ret ()) trivial Q)
end LazyTwins.Sys
