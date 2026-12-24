import Cost.Proof.Circuit.Lay
/-! # Units grow with what is read, and the pass forward pays for each piece of code that it visits -/
noncomputable section
namespace Cost.Circuit
open Common Val Cost.Circuit.Shape
variable {L : Lent} {a g m n k : ℕ} {d d' e e' : Need} {u : Shape} {z : Laid}

namespace Need
/-- The second need reads all that the first reads. -/
def Sub : Need → Need → Prop
  | none, _ | _, all => True | part n x y, part m x' y' => n ≤ m ∧ x.Sub x' ∧ y.Sub y' | _, _ => False
theorem none_sub (d : Need) : none.Sub d := by cases d <;> trivial
theorem sub_all (d : Need) : d.Sub all := by cases d <;> trivial
theorem Sub.refl : ∀ d : Need, d.Sub d | none | all => trivial | part _ x y => ⟨le_rfl, Sub.refl x, Sub.refl y⟩
theorem Sub.trans : ∀ {d e f : Need}, d.Sub e → e.Sub f → d.Sub f
  | none, _, f, _, _ => none_sub f | d, _, all, _, _ => sub_all d
  | part .., part .., part .., h, h' => ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩
  | all, none, _, h, _ | all, part .., _, h, _ | part .., none, _, h, _ | part .., part .., none, _, h
  | all, all, none, _, h | all, all, part .., _, h | part .., all, none, _, h | part .., all, part .., _, h => h.elim
theorem Sub.parts : ∀ {d e : Need}, d.Sub e → d.fst.Sub e.fst ∧ d.snd.Sub e.snd
  | none, _, _ => ⟨none_sub _, none_sub _⟩ | all, all, _ => ⟨trivial, trivial⟩ | part .., all, _ => ⟨sub_all _, sub_all _⟩
  | part .., part .., h => h.2
theorem Sub.cut : ∀ {d e : Need}, d.Sub e → d.cut k ≤ e.cut k
  | none, _, _ => Nat.zero_le _ | all, all, _ => le_rfl | part .., all, _ => min_le_right ..
  | part .., part .., h => min_le_min_right _ h.1
theorem sub_union : ∀ d e : Need, d.Sub (d.union e) ∧ e.Sub (d.union e)
  | none, e => ⟨none_sub _, by cases e <;> exact .refl _⟩
  | all, none | part .., none => ⟨.refl _, none_sub _⟩
  | all, all | all, part .. | part .., all => ⟨sub_all _, sub_all _⟩
  | part _ x y, part _ x' y' => ⟨⟨le_max_left .., (sub_union x x').1, (sub_union y y').1⟩, le_max_right .., (sub_union x x').2, (sub_union y y').2⟩
theorem union_sub : ∀ {d e f : Need}, d.Sub f → e.Sub f → (d.union e).Sub f
  | none, e, _, _, h => by cases e <;> exact h
  | all, none, _, h, _ | part .., none, _, h, _ => h
  | _, _, all, _, _ => sub_all _
  | part .., part .., part .., h, h' => ⟨max_le h.1 h'.1, union_sub h.2.1 h'.2.1, union_sub h.2.2 h'.2.2⟩
theorem Sub.union (h : d.Sub d') (h' : e.Sub e') : (d.union e).Sub (d'.union e') :=
  union_sub (h.trans (sub_union ..).1) (h'.trans (sub_union ..).2)
theorem low_le (h : m ≤ n) : (low m).Sub (low n) := by
  unfold low; split_ifs
  exacts [trivial, none_sub _, by omega, ⟨h, trivial, trivial⟩]
end Need
theorem reads_le : ∀ (u : Shape) {d e : Need}, d.Sub e → u.reads d ≤ u.reads e
  | known _, d, _, _ | Shape.table .., d, _, _ => by cases d <;> exact Nat.zero_le _
  | node x y, d, e, h => by
    have := reads_le x h.parts.1; have := reads_le y h.parts.2
    cases d <;> cases e <;> first | exact Nat.zero_le _ | exact h.elim | (simp only [reads]; omega)
  | cell w x y, d, e, h => by
    have := reads_le x h.parts.1; have := reads_le y h.parts.2; have := h.cut (k := w + 1)
    cases d <;> cases e <;> first | exact Nat.zero_le _ | exact h.elim | (simp only [reads]; omega)
theorem trim_le : ∀ (u : Shape) {d e : Need}, d.Sub e → (u.trim d).Sub (u.trim e)
  | known _, d, _, _ | Shape.table .., d, _, _ => by cases d <;> exact Need.none_sub _
  | node x y, d, e, h => by
    have := trim_le x h.parts.1; have := trim_le y h.parts.2
    cases d <;> cases e <;> first | exact Need.none_sub _ | exact h.elim | exact ⟨le_rfl, ‹_›, ‹_›⟩
  | cell w x y, d, e, h => by
    have a := trim_le x h.parts.1; have b := trim_le y h.parts.2; have c := max_le_max (le_refl 1) (h.cut (k := w + 1))
    cases d <;> cases e <;> first | exact Need.none_sub _ | exact h.elim | exact ⟨c, a, b⟩
/-- More is read, so more is built. -/
def Grows (f : Need → ℕ × Need) : Prop := ∀ d e, d.Sub e → (f d).1 ≤ (f e).1 ∧ (f d).2.Sub (f e).2
def Lent.Grows (L : Lent) : Prop := ∀ j t u d e, d.Sub e → L.squeeze j t u d ≤ L.squeeze j t u e ∧ L.fee j t u d ≤ L.fee j t u e
theorem laid_grows {f : Need → ℕ × Need} (h : laid u m f = some z) (G : Grows f) : Grows z.back := by
  cases h
  intro d e l
  dsimp only
  cases u.value with
  | some => exact ⟨le_rfl, trivial⟩
  | none => cases d <;> cases e <;> first | exact ⟨Nat.zero_le _, Need.none_sub _⟩ | exact l.elim | exact G _ _ l
theorem rule_grows {j : ℕ} (c : ℕ → ℕ) (f f' : ℕ → Need) (h : laid (bits j) m (fun d => if d.cut (j + 1) ≤ 1 then (0, .none)
      else (c (d.cut (j + 1)), .part 0 (f (d.cut (j + 1))) (f' (d.cut (j + 1))))) = some z)
    (G : ∀ i i', i ≤ i' → c i ≤ c i' ∧ (f i).Sub (f i') ∧ (f' i).Sub (f' i')) : Grows z.back := laid_grows h fun d e l => by
  have := l.cut (k := j + 1)
  split_ifs
  exacts [⟨le_rfl, trivial⟩, ⟨Nat.zero_le _, Need.none_sub _⟩, by omega, ⟨(G _ _ this).1, le_rfl, (G _ _ this).2⟩]
theorem wired_grows {o : Op} {x y : Shape} (h : wired a o x y = some z) : Grows z.back := by
  have fixed {j c m : ℕ} {p q : Need} (h : laid (bits j) m (fun d => if d.cut (j + 1) ≤ 1 then (0, .none)
      else (c, .part 0 p q)) = some z) : Grows z.back := rule_grows (fun _ => c) (fun _ => p) (fun _ => q) h fun _ _ _ => ⟨le_rfl, .refl _, .refl _⟩
  unfold wired at h
  dsimp only at h
  split at h
  · exact rule_grows (fun n => min n x.width + min n y.width) .low .low h fun _ _ l => ⟨by omega, Need.low_le l, Need.low_le l⟩
  iterate 6 exact fixed h
  · rename_i v _; exact rule_grows (fun _ => 0) (fun n => .low (n - v.nat)) (fun _ => .none) h fun _ _ l => ⟨le_rfl, Need.low_le (by omega), trivial⟩
  · rename_i v _; exact rule_grows (fun _ => 0) (fun n => .low (n + v.nat)) (fun _ => .none) h fun _ _ l => ⟨le_rfl, Need.low_le (by omega), trivial⟩
  · exact rule_grows (fun _ => 0) .low (fun _ => .none) h fun _ _ l => ⟨le_rfl, Need.low_le l, trivial⟩
  · exact rule_grows (· * (y.width + 1)) .low (fun _ => .low (y.width + 1)) h fun _ _ l => ⟨Nat.mul_le_mul_right _ l, Need.low_le l, .refl _⟩
  iterate 2 exact fixed h
  · split at h
    · split_ifs at h
      exact laid_grows h fun d e l => ⟨Nat.mul_le_mul_right _ (by have := reads_le ‹Shape› l; omega), .refl _⟩
    · cases h
  · cases h
theorem lay_grows (G : L.Grows) : ∀ {c : Code} {t : Shape} {z : Laid}, lay L a g c t = some z → Grows z.back := by
  intro c
  induction c with intro t z h
  | id | num => exact laid_grows h fun _ _ l => ⟨le_rfl, l⟩
  | fst => exact laid_grows h fun _ _ l => ⟨le_rfl, le_rfl, l, trivial⟩
  | snd => exact laid_grows h fun _ _ l => ⟨le_rfl, le_rfl, trivial, l⟩
  | pair c c' ih ih' =>
    obtain ⟨x, y, hx, hy, h⟩ := lay_pair h
    exact laid_grows h fun _ _ l => let p := ih hx _ _ l.parts.1; let q := ih' hy _ _ l.parts.2; ⟨add_le_add p.1 q.1, p.2.union q.2⟩
  | comp c c' ih ih' =>
    obtain ⟨x, y, hx, hy, h⟩ := lay_comp h
    exact laid_grows h fun _ _ l => let p := ih hy _ _ l; let q := ih' hx _ _ p.2; ⟨add_le_add p.1 q.1, q.2⟩
  | ite b c c' ib ih ih' =>
    obtain ⟨k, hk, ⟨_, _, _, x, y, -, hx, hy, h⟩ | ⟨y, -, hy, h⟩ | ⟨x, -, hx, h⟩⟩ := lay_ite h
    · refine laid_grows h fun d e l => ?_
      have l' := trim_le (x.out.join y.out) l
      have p := ih hx _ _ l'; have q := ih' hy _ _ l'; have r := reads_le (x.out.join y.out) l
      exact ⟨by have := p.1; have := q.1; dsimp only; omega, (Need.Sub.refl _).union (p.2.union q.2)⟩
    exacts [laid_grows h (ih' hy), laid_grows h (ih hx)]
  | op o =>
    obtain ⟨-, ⟨_, _, -, -, h⟩ | h⟩ := lay_op h
    exacts [laid_grows h fun _ _ l => ⟨le_rfl, l⟩, wired_grows h]
  | ask | keep =>
    obtain ⟨u, -, h⟩ := lay_call h
    exact laid_grows h fun d e l => ⟨add_le_add (Nat.add_le_add_left (G _ _ _ _ _ l).2 _)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (max_le_max le_rfl (G _ _ _ _ _ l).1) _)), trivial⟩
  | _ => cases h

variable (L a g) in
/-- The pieces of code that the layout visits. -/
def visits : Code → Shape → ℕ
  | .pair c c', t => visits c t + visits c' t + 1
  | .comp c c', t => visits c' t + visits c (((lay L a g c' t).map (·.out)).getD t) + 1
  | .ite b c c', t => visits b t + 1 + match (lay L a g b t).map (·.out) with
    | some (cell ..) => visits c t + visits c' t | some (known (.num 0)) | some (Shape.table (.num 0) _) => visits c' t | _ => visits c t
  | _, _ => 1
theorem wired_pre {o : Op} {x y : Shape} (h : wired a o x y = some z) : 1 ≤ z.pre := by
  unfold wired at h
  dsimp only at h
  repeat' split at h
  all_goals first | cases h; exact Nat.le_add_left .. | cases h
theorem visits_le : ∀ {c : Code} {t : Shape} {z : Laid}, lay L a g c t = some z → visits L a g c t ≤ z.pre := by
  intro c
  induction c with intro t z h
  | id | fst | snd | num => exact (laid_eq h).2.1 ▸ Nat.le_add_left ..
  | pair c c' ih ih' =>
    obtain ⟨x, y, hx, hy, h⟩ := lay_pair h
    have := ih hx; have := ih' hy; rw [(laid_eq h).2.1, visits]; omega
  | comp c c' ih ih' =>
    obtain ⟨x, y, hx, hy, h⟩ := lay_comp h
    have := ih' hx; have := ih hy; rw [(laid_eq h).2.1, visits, hx]; simp only [Option.map_some, Option.getD_some]; omega
  | ite b c c' ib ih ih' =>
    simp only [lay, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, h⟩ := h
    have := ib hk
    rw [visits, hk, Option.map_some]
    split at h <;> simp only [Option.bind_eq_some_iff] at h
    · obtain ⟨x, hx, y, hy, h⟩ := h
      have := ih hx; have := ih' hy; rw [(laid_eq h).2.1, ‹k.out = _›]
      change visits L a g b t + 1 + (visits L a g c t + visits L a g c' t) ≤ _; omega
    iterate 2
      obtain ⟨y, hy, h⟩ := h
      have := ih' hy; rw [(laid_eq h).2.1, ‹k.out = _›]
      change visits L a g b t + 1 + visits L a g c' t ≤ _; omega
    · obtain ⟨x, hx, h⟩ := h
      rename_i e₁ e₂ e₃
      have := ih hx; rw [(laid_eq h).2.1]
      split
      · rename_i q; exact (e₁ _ _ _ (Option.some.inj q)).elim
      · rename_i q; exact (e₂ (Option.some.inj q)).elim
      · rename_i q; exact (e₃ _ (Option.some.inj q)).elim
      · omega
  | op o =>
    obtain ⟨-, ⟨_, _, -, -, h⟩ | h⟩ := lay_op h
    exacts [(laid_eq h).2.1 ▸ Nat.le_add_left .., wired_pre h]
  | ask | keep => obtain ⟨u, -, h⟩ := lay_call h; exact (laid_eq h).2.1 ▸ Nat.le_add_left ..
  | _ => cases h
end Cost.Circuit
