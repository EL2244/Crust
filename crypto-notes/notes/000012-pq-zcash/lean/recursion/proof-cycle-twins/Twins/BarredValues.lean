import Twins.QuadraticFormat
/-! Counting barred values. -/
open Classical
namespace LazyTwins
namespace Sys
variable {T : Ty} (S : Sys T)
/-- kinds of classes for counting -/
def kd : Cls T → ℕ
  | .root _ => 0
  | .step (.inl d) n => 1 + S.ht d n % 2
  | .step (.inr _) _ => 3
  | .rcd => 5
  | .node _ i => 6 + i % 2
  | .free => 8
  | _ => 4
noncomputable def nk (j : ℕ) (D : L T) : ℝ := (D.map fun p => if S.kd (S.cls p.1) = j then (1 : ℝ) else 0).sum
theorem kd_le (k : Cls T) : S.kd k ≤ 8 ∧ (S.kd k = 8 ↔ k = .free) := by
  rcases k with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [kd] <;> omega
theorem nk_nonneg (j D) : 0 ≤ S.nk j D :=
  List.sum_nonneg fun x m => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; split_ifs <;> norm_num
theorem nk_cons (j c v D) : S.nk j ((c, v) :: D) = (if S.kd (S.cls c) = j then 1 else 0) + S.nk j D := by
  simp [nk]
theorem sm (f : ℕ → ℝ) (D : L T) : (D.map fun p => f (S.kd (S.cls p.1))).sum =
    f 0 * S.nk 0 D + f 1 * S.nk 1 D + f 2 * S.nk 2 D + f 3 * S.nk 3 D + f 4 * S.nk 4 D + f 5 * S.nk 5 D +
      f 6 * S.nk 6 D + f 7 * S.nk 7 D + f 8 * S.nk 8 D := by
  induction D with
  | nil => simp [nk]
  | cons q D ih =>
    obtain ⟨c, v⟩ := q
    simp only [List.map_cons, List.sum_cons, ih, nk_cons]
    have := (S.kd_le (S.cls c)).1
    generalize S.kd (S.cls c) = j at *
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases this with h | h | h | h | h | h | h | h | h <;> subst h <;> simp <;> ring
theorem size_eq (D : L T) : (S.size D : ℝ) =
    S.nk 0 D + S.nk 1 D + S.nk 2 D + (S.nk 3 D + S.nk 4 D + S.nk 5 D) + S.nk 6 D + S.nk 7 D := by
  have : (S.size D : ℝ) = (D.map fun p => if S.kd (S.cls p.1) = 8 then (0 : ℝ) else 1).sum := by
    induction D with
    | nil => simp [size]
    | cons q D ih =>
      simp only [size, List.countP_cons, List.map_cons, List.sum_cons, (S.kd_le _).2] at ih ⊢
      rw [← ih]; by_cases h : S.cls q.1 = .free <;> simp [h, add_comm]
  rw [this, S.sm fun j => if j = 8 then 0 else 1]; simp; ring
variable {S} {D : L T}
theorem cls_some {c e} (h : S.parse c = some e) : S.cls c = e.cls := by simp [cls, h]
theorem find_ent {x e v} (h : S.find D x = some (e, v)) : ∃ c, (c, v) ∈ D ∧ S.parse c = some e ∧ x.1 = e.cls := by
  induction D with
  | nil => cases h
  | cons q D ih =>
    unfold find at h; split_ifs at h with i
    · obtain ⟨e', a, b⟩ := Option.map_eq_some_iff.1 h
      cases b; exact ⟨q.1, List.mem_cons_self, a, by rw [← i, cls_some a]⟩
    · exact (ih h).imp fun c a => ⟨List.mem_cons_of_mem _ a.1, a.2⟩
theorem cap_ent {d r g} (h : g ∈ cap (S.find D) d r) :
    ∃ q ∈ D, S.parse q.1 = some (.root d (cap (S.find D) d r)) := by
  unfold cap at h ⊢; split at h
  · rename_i e; obtain ⟨c, a, b, x⟩ := find_ent e; cases x; exact ⟨_, a, b⟩
  · cases h
theorem fold_iff {c} : S.Fold c ↔ S.kd (S.cls c) = 3 := by
  unfold Fold; generalize S.cls c = k
  rcases k with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [kd] <;> omega
theorem arm_one {f e k g g'} (k6 : S.kd k < 6) (h : S.kd e.cls = 3 → S.kd k ≠ 1 ∧ S.kd k ≠ 2)
    (a : S.Arm f e (k, g)) : e.cls ≠ k ∧ S.kd e.cls < 6 ∧ (S.Arm f e (k, g') → g = g') := by
  rcases e with ⟨d | d, n, p, m⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp only [Arm, Ent.cls, Option.mem_def] at a h ⊢ <;>
    grind [kd]
variable [Fintype T.V] {J : Type} {fam : T.PD → J} {p εf : ℝ} {ε : J → ℝ} {t : J → ℕ} {a : ℕ}
theorem dens_mem (R : S.RareRows fam p ε t εf a) {E : T.V → Prop} (l : List T.G) {n : ℕ} (h : l.length ≤ n)
    (s : ∀ v, E v → S.dg v ∈ l) : dens E ≤ n * p := by
  have p0 := (dens_nonneg _).trans (R.dg S.zero)
  refine (dens_mono fun v e => ⟨_, s v e, rfl⟩).trans ((dens_list l (fun g v => S.dg v = g) _
    fun g _ => R.dg g).trans ?_)
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  gcongr
theorem dens_one (R : S.RareRows fam p ε t εf a) {E : T.G → Prop} (h : ∀ g g', E g → E g' → g = g') :
    dens (fun v => E (S.dg v)) ≤ p := by
  by_cases x : ∃ g, E g
  · obtain ⟨g, x⟩ := x
    exact (dens_mono fun v e => h _ _ e x).trans (R.dg g)
  · exact (dens_mono fun v e => (x ⟨_, e⟩).elim).trans (R.dg S.zero)
theorem root_len (R : S.RareRows fam p ε t εf a) {c d ps} (h : S.parse c = some (.root d ps)) : ps.length ≤ 2 * t (fam d) := by
  unfold parse at h; split_ifs at h with x
  have := x.choose_spec
  rw [Option.some.inj h] at this
  exact R.root _ _ _ _ this
/-- classes other than heights -/
theorem bar_flat (R : S.RareRows fam p ε t εf a) {k} (k6 : S.kd k < 6) (q) :
    dens (fun v => S.Bar D k q (S.dg v)) ≤ (fun j => if 6 ≤ j then 0 else
      if j = 3 ∧ (S.kd k = 1 ∨ S.kd k = 2) then a * p else p) (S.kd (S.cls q.1)) := by
  simp only
  split_ifs with h1 h2
  · refine (dens_false ?_).le
    rintro v (⟨-, b, -⟩ | ⟨e, b, c⟩)
    · rw [b] at h1; omega
    · rw [cls_some b] at h1
      have := (arm_one (g' := S.zero) k6 (fun h => by omega) c).2.1; omega
  · cases x : S.parse q.1 with
    | none => simp only [cls, x, Option.map_none, Option.getD_none] at h2; split_ifs at h2 <;> simp [kd] at h2
    | some e =>
      rw [cls_some x] at h2
      obtain ⟨d, n, r, m, rfl⟩ : ∃ d n r m, e = .step (.inr d) n r m := by
        rcases e with ⟨d | d, n, p, m⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [Ent.cls, kd] at h2 ⊢ <;> omega
      refine dens_mem R ((S.kn d n (pm (S.find D) (.inr d) n r) m).map (·.2.2))
        (by simpa using R.kn _ _ _ _) ?_
      rintro v (⟨-, b, -⟩ | ⟨e, b, c⟩)
      · rw [cls_some x] at b; rw [← b] at h2; omega
      · cases x.symm.trans b
        simp only [Arm] at c
        grind [kd]
  · refine dens_one R (E := S.Bar D k q) ?_
    rintro g g' (⟨-, b, c⟩ | ⟨e, b, c⟩) (⟨-, b', c'⟩ | ⟨e', b', c'⟩)
    · exact c.symm.trans c'
    · rw [cls_some b'] at b h2; exact ((arm_one (g' := g) k6 (by tauto) c').1 b).elim
    · rw [cls_some b] at b' h2; exact ((arm_one (g' := g) k6 (by tauto) c).1 b').elim
    · cases b.symm.trans b'
      rw [cls_some b] at h2; exact (arm_one k6 (by tauto) c).2.2 c'
/-- a piece of a root that a step has armed at height i -/
def Piece (S : Sys T) (D : L T) (d : T.PD) (i : ℕ) (q : T.C × T.V) (g : T.G) : Prop := ∃ n r m,
  S.parse q.1 = some (.step (.inl d) n r m) ∧ S.ht d n = i ∧ ∃ r ∈ S.rt d n m, g ∈ cap (S.find D) d r
theorem piece (R : S.RareRows fam p ε t εf a) (d i) : dens (fun v => ∃ q ∈ D, S.Piece D d i q (S.dg v)) ≤
    2 * t (fam d) * min (S.nk 0 D) (S.nk (1 + i % 2) D) * p := by
  have p0 := (dens_nonneg _).trans (R.dg S.zero)
  have u : ∀ j (E : T.C × T.V → T.V → Prop), (∀ q v, E q v → S.kd (S.cls q.1) = j ∧ ∃ l : List T.G,
      l.length ≤ 2 * t (fam d) ∧ ∀ v, E q v → S.dg v ∈ l) → dens (fun v => ∃ q ∈ D, E q v) ≤
      2 * t (fam d) * S.nk j D * p := by
    intro j E h
    refine (dens_list D E (fun q => (2 * t (fam d) * p) * if S.kd (S.cls q.1) = j then 1 else 0) fun q _ => ?_).trans_eq ?_
    · by_cases x : ∃ v, E q v
      · obtain ⟨v, x⟩ := x
        obtain ⟨h1, l, h2, h3⟩ := h q v x
        simpa [h1] using dens_mem R l h2 h3
      · rw [dens_false (not_exists.1 x)]; split_ifs <;> positivity
    · rw [List.sum_map_mul_left, nk]; ring
  rcases min_choice (S.nk 0 D) (S.nk (1 + i % 2) D) with e | e <;> rw [e]
  · refine (dens_mono ?_).trans (u 0 (fun q v => ∃ ps, S.parse q.1 = some (.root d ps) ∧ S.dg v ∈ ps) ?_)
    · rintro v ⟨q, -, n, r, m, -, -, r, -, x⟩
      obtain ⟨q, a, b⟩ := cap_ent x
      exact ⟨q, a, _, b, x⟩
    · rintro q v ⟨ps, x, -⟩
      refine ⟨by rw [cls_some x]; rfl, ps, root_len R x, ?_⟩
      rintro v ⟨_, y, z⟩; cases x.symm.trans y; exact z
  · refine u _ _ ?_
    rintro q v ⟨n, r, m, x, rfl, r', y, z⟩
    obtain ⟨q', -, b⟩ := cap_ent z
    refine ⟨by rw [cls_some x]; rfl, _, root_len R b, ?_⟩
    rintro v ⟨_, _, _, x', -, _, y', z⟩
    cases x.symm.trans x'; cases y.symm.trans y'; exact z
/-- heights -/
theorem bar_node (R : S.RareRows fam p ε t εf a) (d i q) :
    dens (fun v => S.Bar D (.node d i) q (S.dg v) ∧ ¬ S.Piece D d i q (S.dg v)) ≤ (fun j =>
      if j = 6 + i % 2 then p else if j = 6 + (i + 1) % 2 then 2 * p else 0) (S.kd (S.cls q.1)) := by
  have k : ∀ g, S.Bar D (.node d i) q g ∧ ¬ S.Piece D d i q g → S.kd (S.cls q.1) = 6 + i % 2 ∧ g = S.dg q.2 ∨
      ∃ l r, S.parse q.1 = some (.node d i l r) ∧ g ∈ [l, r] := by
    rintro g ⟨⟨-, b, c⟩ | ⟨e, b, c⟩, n⟩
    · exact .inl ⟨by rw [b]; rfl, c.symm⟩
    · have b : S.parse q.1 = some e := b
      rcases e with ⟨d | d, n, p, m⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp only [Arm] at c <;> grind [Piece]
  have k2 : ∀ l r, S.parse q.1 = some (.node d i l r) → S.kd (S.cls q.1) = 6 + (i + 1) % 2 :=
    fun l r x => by rw [cls_some x]; rfl
  simp only
  split_ifs with h1 h2
  · refine (dens_mono fun v x => ?_).trans (R.dg (S.dg q.2))
    rcases k _ x with y | ⟨l, r, y, -⟩
    · exact y.2
    · have := k2 _ _ y; omega
  · by_cases x : ∃ l r, S.parse q.1 = some (.node d i l r)
    · obtain ⟨l, r, x⟩ := x
      refine (dens_mem R [l, r] (n := 2) le_rfl fun v y => ?_).trans_eq (by simp)
      rcases k _ y with y | ⟨l, r, y, z⟩
      · exact (h1 y.1).elim
      · cases x.symm.trans y; exact z
    · refine (dens_mem R [] (n := 2) (by simp) fun v y => ?_).trans_eq (by simp)
      rcases k _ y with y | ⟨l, r, y, z⟩
      exacts [(h1 y.1).elim, (x ⟨_, _, y⟩).elim]
  · refine (dens_false fun v y => ?_).le
    rcases k _ y with y | ⟨l, r, y, z⟩
    exacts [h1 y.1, h2 (k2 _ _ y)]
theorem bar_free {q g} : ¬ S.Bar D .free q g := by
  rintro (x | ⟨e, -, x⟩)
  · exact x.1 rfl
  · rcases e with ⟨d | d, n, p, m⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [Arm] at x
theorem kd_node {k} (k6 : ¬ S.kd k < 6) (kf : k ≠ .free) : ∃ d i, k = .node d i := by
  rcases k with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [kd] at k6 kf ⊢; omega
/-- off heights and off the fold's names of last steps, an older entry bars one value at most -/
theorem bars_one (R : S.RareRows fam p ε t εf a) {k} (k6 : S.kd k < 6) :
    dens (fun w => ∃ q ∈ D, (S.Fold q.1 → S.kd k ≠ 1 ∧ S.kd k ≠ 2) ∧ S.Bar D k q (S.dg w)) ≤
      (S.nk 0 D + S.nk 1 D + S.nk 2 D + (S.nk 3 D + S.nk 4 D + S.nk 5 D)) * p := by
  have p0 := (dens_nonneg _).trans (R.dg S.zero)
  refine (dens_list D _ _ fun q _ => ?_).trans_eq ((S.sm (fun j => if 6 ≤ j then 0 else p) D).trans (by simp; ring))
  by_cases h : S.Fold q.1 → S.kd k ≠ 1 ∧ S.kd k ≠ 2
  · refine (dens_mono fun _ x => x.2).trans ((bar_flat R k6 q).trans_eq ?_)
    rw [fold_iff] at h
    simp only; rw [if_neg (c := _ ∧ _) (by tauto)]
  · rw [dens_false fun _ x => h x.1]; split_ifs <;> linarith
/-- the fold's names of last steps -/
theorem bars_fold (R : S.RareRows fam p ε t εf a) (k) :
    dens (fun w => ∃ q ∈ D, S.Fold q.1 ∧ S.Bar D k q (S.dg w)) ≤
      (if S.kd k = 1 ∨ S.kd k = 2 then (a : ℝ) else 1) * S.nk 3 D * p := by
  have p0 := (dens_nonneg _).trans (R.dg S.zero)
  refine (dens_list D _ _ fun q _ => ?_).trans_eq ((S.sm (fun j => if j = 3 then
    (if S.kd k = 1 ∨ S.kd k = 2 then (a : ℝ) else 1) * p else 0) D).trans (by simp only [reduceIte, Nat.reduceEqDiff]; ring))
  by_cases h : S.kd (S.cls q.1) = 3
  swap
  · rw [if_neg h, dens_false fun _ x => h (fold_iff.1 x.1)]
  rw [if_pos h]
  by_cases k6 : S.kd k < 6
  · refine (dens_mono fun _ x => x.2).trans ((bar_flat R k6 q).trans_eq ?_)
    simp [h]
  rw [if_neg (by omega), one_mul]
  by_cases kf : k = .free
  · subst kf; exact (dens_false fun _ x => bar_free x.2).trans_le p0
  obtain ⟨d, i, rfl⟩ := kd_node k6 kf
  refine (dens_mono fun v x => ⟨x.2, fun ⟨n, r, m, y, _⟩ => by
    rw [cls_some y] at h; simp only [Ent.cls, kd] at h; omega⟩).trans ((bar_node R d i q).trans ?_)
  simp only [h]; rw [if_neg (by omega), if_neg (by omega)]; exact p0
noncomputable def BD (S : Sys T) (t : ℕ) (D : L T) : ℝ :=
  Bn t (S.nk 0 D) (S.nk 1 D) (S.nk 2 D) (S.nk 3 D + S.nk 4 D + S.nk 5 D) (S.nk 6 D) (S.nk 7 D)
/-- steps and trees of one format -/
theorem bars (R : S.RareRows fam p ε t εf a) (j c v) : S.BD (t j) D * p + dens (fun w => InFam fam j (S.cls c) ∧
    ∃ q ∈ D, ¬ S.Fold q.1 ∧ S.Bar D (S.cls c) q (S.dg w)) ≤ S.BD (t j) ((c, v) :: D) * p := by
  have p0 := (dens_nonneg _).trans (R.dg S.zero)
  have t0 : (0 : ℝ) ≤ t j := by positivity
  have n0 := fun j => S.nk_nonneg j D
  simp only [BD, nk_cons]
  generalize S.cls c = k
  by_cases k6 : S.kd k < 6
  · have h := (dens_mono (E := fun w => InFam fam j k ∧ ∃ q ∈ D, ¬ S.Fold q.1 ∧ S.Bar D k q (S.dg w))
      fun w ⟨_, q, x, y, z⟩ => ⟨q, x, fun f => (y f).elim, z⟩).trans (bars_one R k6)
    have u := fun r e o z h1 h2 h3 s => mul_le_mul_of_nonneg_right (Bn_up (R := S.nk 0 D) (e := S.nk 1 D)
      (o := S.nk 2 D) (Z := S.nk 3 D + S.nk 4 D + S.nk 5 D) (r := r) (e' := e) (o' := o) (z := z) t0 (n0 6) (n0 7)
      h1 h2 h3 s) p0
    have u0 := u 1 0 0 0; have u1 := u 0 1 0 0; have u2 := u 0 0 1 0; have u3 := u 0 0 0 1
    generalize dens (V := T.V) _ = y at h ⊢
    generalize S.kd k = j at *
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with x | x | x | x | x | x <;> subst x <;>
      simp [add_assoc, add_left_comm _ (1 : ℝ)] at h u0 u1 u2 u3 ⊢ <;> linarith
  by_cases kf : k = .free
  · subst kf
    rw [dens_false fun _ x => x.1]; simp [kd]
  obtain ⟨d, i, rfl⟩ := kd_node k6 kf
  have h : dens (fun w => InFam fam j (.node d i) ∧ ∃ q ∈ D, ¬ S.Fold q.1 ∧ S.Bar D (.node d i) q (S.dg w)) ≤
      _ + 2 * t j * min (S.nk 0 D) (S.nk (1 + i % 2) D) * p := dens_or_le
    (F := fun w => fam d = j ∧ ∃ q ∈ D, S.Piece D d i q (S.dg w)) (fun w ⟨f, q, x, _, y⟩ => by
      by_cases z : S.Piece D d i q (S.dg w); exacts [.inr ⟨f, q, x, z⟩, .inl ⟨q, x, y, z⟩])
    ((dens_list D _ _ fun q _ => bar_node (D := D) R d i q).trans_eq (S.sm (fun j =>
      if j = 6 + i % 2 then p else if j = 6 + (i + 1) % 2 then 2 * p else 0) D)) (by
      by_cases f : fam d = j
      · subst f; exact (dens_mono fun _ x => x.2).trans (piece R d i)
      · have := le_min (n0 0) (n0 (1 + i % 2))
        rw [dens_false fun _ x => f x.1]; positivity)
  generalize dens (V := T.V) _ = y at h ⊢
  rcases Nat.mod_two_eq_zero_or_one i with x | x
  · simp [kd, x, show (i + 1) % 2 = 1 by omega, Bn] at h ⊢; linarith
  · simp [kd, x, show (i + 1) % 2 = 0 by omega, Bn] at h ⊢; linarith
end Sys
end LazyTwins
