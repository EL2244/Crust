import Glaze.Game.Proof.Line.BitsDie
/-! # Each draw below a bound is replaced by code on bits -/
noncomputable section
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open Classical Cost Cost.Val
open Data (code)
open scoped ENNReal
variable {α β γ γ' X Y Q : Type} {R : Q → Type} {δ : ℝ≥0∞} {v : Val} {c : Cost.Code} {a n : ℕ}

/-! ## Laws -/
/-- The second law has no value of its own, and tests lose at most `δ` for each charge. -/
structure Follows (δ : ℝ≥0∞) (T : X → Y → ℕ → Prop) (p : PMF X) (q : PMF Y) : Prop where
  paths : ∀ y ∈ q.support, ∃ x ∈ p.support, ∃ g, T x y g
  law : ∀ (F : X → ℝ≥0∞) (G : Y → ℝ≥0∞) c, (∀ x, F x ≤ 1) → (∀ x ∈ p.support, ∀ y g, T x y g → F x + c + δ * g ≤ G y) → Common.avg p F + c ≤ Common.avg q G
theorem Follows.bind {T : X → Y → ℕ → Prop} {P : α → β → ℕ → Prop} {p : PMF X} {q : PMF Y} {f : X → PMF α} {f' : Y → PMF β} (h : Follows δ T p q)
    (H : ∀ x ∈ p.support, ∀ y g, T x y g → Follows δ (fun a b j => P a b (j + g)) (f x) (f' y)) : Follows δ P (p.bind f) (q.bind f') where
  paths b hb := by
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb
    obtain ⟨x, hx, g, t⟩ := h.paths y hy
    obtain ⟨a, ha, j, t'⟩ := (H x hx y g t).paths b hb
    exact ⟨a, (PMF.mem_support_bind_iff ..).2 ⟨x, hx, ha⟩, _, t'⟩
  law F G c one H' := by
    rw [avg_bind', avg_bind']
    refine h.law _ _ c (fun _ => avg_le_one _ one) fun x hx y g t => ?_
    rw [add_assoc]
    refine (H x hx y g t).law F G _ one fun a ha b j t' => (le_of_eq ?_).trans (H' a ((PMF.mem_support_bind_iff ..).2 ⟨x, hx, ha⟩) b _ t')
    push_cast; ring
theorem Follows.same (l : PMF X) : Follows δ (fun x y g => y = x ∧ g = 0) l l :=
  ⟨fun y hy => ⟨y, hy, 0, rfl, rfl⟩, fun F G c _ H => avg_add l F c ▸ avg_mono _ fun x hx => by simpa using H x hx x 0 ⟨rfl, rfl⟩⟩

/-! ## Runs with no call -/
/-- No path that can occur makes a call. -/
def Calm : Prog Q R α → Prop
  | .ret _ => True | .draw l k => ∀ y ∈ l.support, Calm (k y) | .ask .. => False
theorem calm_alike {p p' : Prog Q R α} (h : Alike p p') : Calm p ↔ Calm p' := by
  induction h with
  | ret a => rfl
  | ask x _ ih => rfl
  | map q f _ ih =>
    refine ⟨fun h y hy => ?_, fun h y hy => (ih y hy).2 (h _ ((PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩))⟩
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact (ih x hx).1 (h x hx)
  | sure b k => exact ⟨fun h => h b (by simp), fun h y hy => (show y = b by simpa using hy) ▸ h⟩
  | split q f k =>
    refine ⟨fun h x hx y hy => h y ((PMF.mem_support_bind_iff _ _ _).2 ⟨x, hx, hy⟩), fun h y hy => ?_⟩
    obtain ⟨x, hx, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    exact h x hx y hy
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
theorem Calm.alike (g : (x : Q) → R x) : ∀ {p : Prog Q R α}, Calm p → Alike p (sample (fixed g p))
  | .ret a, _ => (Alike.sure a .ret).symm
  | .draw l k, h => (Alike.draw l fun y hy => Calm.alike g (h y hy)).trans (Alike.split l _ .ret).symm
theorem sim_calm {T : α → γ → ℕ → Prop} {p} {z : Cost.Run γ} (h : Cost.Sim δ shut T p z) : Calm z := by
  induction h with
  | ret h => trivial
  | ask hc => exact hc.elim
  | draw C j _ _ ih =>
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact ih x hx
  | alike _ h' _ ih => exact (calm_alike h').2 ih
theorem fixed_alike (g : (x : Q) → R x) {p p' : Prog Q R α} (h : Alike p p') : fixed g p = fixed g p' := by rw [fixed_eq, h.lawWith_eq, ← fixed_eq]
theorem sim_law {T : α → γ → ℕ → Prop} {q : PMF α} {z : Cost.Run γ} (h : Cost.Sim 0 shut T (sample q) z) {F : α → ℝ≥0∞} {G : γ → ℝ≥0∞} {c : ℝ≥0∞}
    (one : ∀ x, F x ≤ 1) (H : ∀ x y j, T x y j → F x + c ≤ G y) : Common.avg q F + c ≤ Common.avg (fixed (fun _ => num 0) z) G := by
  have := h.law (g := fun x (_ : Unit) => x.elim) (g' := fun _ (_ : Unit) => PMF.pure (num 0, ())) (Rel := fun _ _ => True) (fun x => x.elim)
    (F := fun y => F y.1) (G := fun y => G y.1) (fun _ => one _) c () () trivial fun y z j _ _ e _ => by simpa using H _ _ _ e
  rw [fixed_eq, avg_map]
  refine le_trans (le_of_eq ?_) this
  rw [← avg_map (e := Prod.fst) (f := F)]
  simp [sample, lawWith, PMF.map_bind, PMF.pure_map]

/-! ## Runs -/
/-- The second run follows the first, draw by draw. -/
inductive Swap (δ : ℝ≥0∞) : (α → β → ℕ → Prop) → Cost.Run α → Cost.Run β → Prop
  | ret {P a b} : P a b 0 → Swap δ P (.ret a) (.ret b)
  | ask {P k k'} (x) : (∀ r, Swap δ P (k r) (k' r)) → Swap δ P (.ask (.inl x) k) (.ask (.inl x) k')
  | keep {P k k'} (z z') : (∀ r, Swap δ P (k r) (k' r)) → Swap δ P (.ask (.inr z) k) (.ask (.inr z') k')
  | draw {P} {X Y : Type} {l : PMF X} {l' : PMF Y} {T k k'} : Follows δ T l l' →
      (∀ x ∈ l.support, ∀ y g, T x y g → Swap δ (fun a b j => P a b (j + g)) (k x) (k' y)) → Swap δ P (.draw l k) (.draw l' k')
  | alike {P p m m'} : Alike m m' → Swap δ P p m' → Swap δ P p m
/-- The same value, at `2¹⁰` times the steps and at most one charge for each step. -/
def Paid (a b : Val × ℕ) (g : ℕ) : Prop := b.1 = a.1 ∧ b.2 ≤ 1024 * a.2 ∧ g ≤ a.2
namespace Swap
variable {P : α → β → ℕ → Prop} {p : Cost.Run α} {m : Cost.Run β}
theorem mono (h : Swap δ P p m) : ∀ {P' : α → β → ℕ → Prop}, (∀ a b g, P a b g → P' a b g) → Swap δ P' p m := by
  induction h with
  | ret h => exact fun H => .ret (H _ _ _ h)
  | ask x _ ih => exact fun H => .ask x fun r => ih r H
  | keep z z' _ ih => exact fun H => .keep z z' fun r => ih r H
  | draw h _ ih => exact fun H => .draw h fun x hx y g t => ih x hx y g t fun a b j => H a b _
  | alike h _ ih => exact fun H => .alike h (ih H)
theorem bind (h : Swap δ P p m) {k : α → Cost.Run γ} {k' : β → Cost.Run γ'} : ∀ {P' : γ → γ' → ℕ → Prop},
    (∀ a b g, P a b g → Swap δ (fun x y j => P' x y (g + j)) (k a) (k' b)) → Swap δ P' (p.bind k) (m.bind k') := by
  induction h with
  | ret h => exact fun H => (H _ _ _ h).mono fun a y g => by simp
  | ask x _ ih => exact fun H => .ask x fun r => ih r H
  | keep z z' _ ih => exact fun H => .keep z z' fun r => ih r H
  | draw h _ ih =>
    refine fun H => .draw h fun x hx y g t => ih x hx y g t fun a b j hP => (H a b _ hP).mono fun _ _ _ h => ?_
    rwa [Nat.add_right_comm] at h
  | alike h _ ih => exact fun H => .alike (h.bind_left _) (ih H)
theorem follows (h : Swap δ P p m) : Follows δ P (fixed (fun _ => num 0) p) (fixed (fun _ => num 0) m) := by
  induction h with
  | @ret P a b h =>
    refine ⟨fun y hy => ⟨a, by simp [fixed], 0, (show y = b by simpa [fixed] using hy) ▸ h⟩, fun F G c _ H => ?_⟩
    simpa [fixed, avg_pure] using H a (by simp [fixed]) b 0 h
  | ask x _ ih => exact ih _
  | keep z z' _ ih => exact ih _
  | draw h _ ih => exact h.bind ih
  | alike h _ ih => rwa [fixed_alike _ h]
theorem calm (h : Swap δ P p m) : Calm p → Calm m := by
  induction h with
  | ret h => exact id
  | ask x _ ih => exact id
  | keep z z' _ ih => exact id
  | draw h _ ih => exact fun s y hy => let ⟨x, hx, g, t⟩ := h.paths y hy; ih x hx y g t (s x hx)
  | alike h _ ih => exact fun s => (calm_alike h).2 (ih s)
theorem next {p m : Cost.Run (Val × ℕ)} (h : Swap δ Paid p m) {k : Val × ℕ → Cost.Run α} {k' : Val × ℕ → Cost.Run β}
    (H : ∀ w a b g, b ≤ 1024 * a → g ≤ a → Swap δ (fun x y j => P x y (g + j)) (k (w, a)) (k' (w, b))) : Swap δ P (p.bind k) (m.bind k') :=
  h.bind fun ⟨w, a⟩ ⟨_, b⟩ g ⟨e, h1, h2⟩ => by cases e; exact H w a b g h1 h2
theorem again {f f' : Val → Cost.Run (Val × ℕ)} (H : ∀ v, Swap δ Paid (f v) (f' v)) : ∀ n s, Swap δ Paid (Cost.again f n s) (Cost.again f' n s)
  | 0, s => .ret ⟨rfl, by simp, by simp⟩
  | n + 1, s => (H s).next fun w a b g h1 h2 => by
    change Swap _ _ (Prog.bind (if w.fst = num 0 then _ else _) _) (Prog.bind (if w.fst = num 0 then _ else _) _)
    split_ifs
    · exact .ret ⟨rfl, by simp only; omega, by simp only; omega⟩
    · exact (again H n _).next fun w' a' b' g' h3 h4 => .ret ⟨rfl, by simp only; omega, by simp only; omega⟩
theorem serve {E E' : Library} {c c' : Cost.Code} (H : ∀ v, Swap δ Paid (run E c v) (run E' c' v)) (h : Swap δ P p m) : ∀ s n n',
    Swap δ (fun (a : α × Val × ℕ) (b : β × Val × ℕ) g => ∃ j, P a.1 b.1 j ∧ b.2.1 = a.2.1 ∧ b.2.2 + 1024 * n ≤ n' + 1024 * a.2.2 ∧ g + n ≤ j + a.2.2)
      (p.serve (hand E c) (s, n)) (m.serve (hand E' c') (s, n')) := by
  induction h with
  | ret h => exact fun s n n' => .ret ⟨0, h, rfl, le_rfl, le_rfl⟩
  | ask x _ ih =>
    intro s n n'
    rw [Prog.serve, Prog.serve, hand, hand, Law.map_bind, Law.map_bind]
    exact (H _).next fun w a b g h1 h2 => (ih _ _ _ _).mono fun _ _ _ ⟨j, h3, h4, h5, h6⟩ => ⟨j, h3, h4, by simp only at *; omega, by simp only at *; omega⟩
  | keep z z' _ ih => exact fun s n n' => .keep z z' fun r => ih r s n n'
  | draw h _ ih => exact fun s n n' => .draw h fun x hx y g t => (ih x hx y g t s n n').mono fun _ _ _ ⟨j, h3, h4, h5, h6⟩ => ⟨_, h3, h4, h5, by omega⟩
  | alike h _ ih => exact fun s n n' => .alike (h.serve_left _ _) (ih s n n')
end Swap

/-! ## The replacement -/
def onBits : Cost.Code → Cost.Code
  | .pair f g => .pair (onBits f) (onBits g) | .comp f g => .comp (onBits f) (onBits g) | .serve f g => .serve (onBits f) (onBits g)
  | .ite c t e => .ite (onBits c) (onBits t) (onBits e) | .loop b => .loop (onBits b)
  | .draw 0 => die_made.code | .keep _ => .comp (.keep 0) (.num 0) | .box _ => .num 0 | c => c
theorem size_onBits (c : Cost.Code) : (onBits c).size ≤ 180 * c.size := by
  induction c with
  | draw j => cases j; exacts [(Sized.out (c := die_made.code)).trans (by simp [Code.size]), Nat.le_mul_of_pos_left _ (by norm_num)]
  | _ => simp only [onBits, Code.size, Nat.size_zero]; omega
instance [h : Sized c a] : Sized (onBits c) (180 * a) := ⟨(size_onBits c).trans (Nat.mul_le_mul_left _ h.out)⟩
theorem swap_die (v : Val) : Swap (2⁻¹ ^ 285) Paid (run coins (.draw 0) v) (run bits die_made.code v) := by
  obtain ⟨q, h, near⟩ := die_made.spec v
  have mem {x : ℕ} (l : x ≤ v.snd.nat) : num x ∈ (coins.law 0 v).support :=
    (PMF.mem_support_map_iff ..).2 ⟨⟨x, Nat.lt_succ_of_le l⟩, by simp [Common.unif], rfl⟩
  refine .alike ((sim_calm h.out).alike fun _ => num 0) (.draw (l := coins.law 0 v)
    (T := fun w (y : Val × ℕ) g => y.1 = w ∧ y.2 ≤ 1024 * (v.snd.size + 1) ∧ g = 1) ⟨fun y hy => ?_, fun F G c one H => ?_⟩
    fun w _ y g ⟨e, l, e'⟩ => .ret ⟨e, l, by simp [e']⟩)
  · obtain ⟨x, j, e, l⟩ := sim_paths h.out _ y hy
    exact ⟨_, mem e.2, 1, e.1, by omega, rfl⟩
  · refine le_trans ?_ (sim_law h.out (F := fun x => F (num x)) (c := 2⁻¹ ^ 285 + c) (fun _ => one _) fun x y j ⟨e, l⟩ =>
      (le_of_eq ?_).trans (H _ (mem e.2) y 1 ⟨e.1, by omega, rfl⟩))
    · rw [← add_assoc]
      refine add_le_add_left (le_trans (le_of_eq ?_) ((mean_le_add_excess _ q fun x => one (num x)).trans (add_le_add_right near _))) _
      exact (avg_map ..).trans (avg_map _ Fin.val fun x => F (num x)).symm
    · push_cast; ring
theorem swap (c : Cost.Code) : ∀ v, Swap (2⁻¹ ^ 285) Paid (run coins c v) (run bits (onBits c) v) := by
  have up (n : ℕ) : n ≤ 1024 * n := by omega
  induction c with
  | id | fst | snd | num | op => exact fun v => .ret ⟨rfl, up _, Nat.zero_le _⟩
  | pair f g ih ih' => exact fun v => (ih v).next fun _ _ _ _ _ _ => (ih' v).next fun _ _ _ _ _ _ => .ret ⟨rfl, by simp only; omega, by simp only; omega⟩
  | comp f g ih ih' => exact fun v => (ih' v).next fun w _ _ _ _ _ => (ih w).next fun _ _ _ _ _ _ => .ret ⟨rfl, by simp only; omega, by simp only; omega⟩
  | ite c t e ih ih' ih'' =>
    refine fun v => (ih v).next fun w _ _ _ _ _ => ?_
    change Swap _ _ (Prog.bind (if w = num 0 then _ else _) _) (Prog.bind (if w = num 0 then _ else _) _)
    split_ifs
    exacts [(ih'' v).next fun _ _ _ _ _ _ => .ret ⟨rfl, by simp only; omega, by simp only; omega⟩,
      (ih' v).next fun _ _ _ _ _ _ => .ret ⟨rfl, by simp only; omega, by simp only; omega⟩]
  | loop b ih => exact fun v => .again ih _ _
  | ask => exact fun v => .ask v fun r => .ret ⟨rfl, up _, Nat.zero_le _⟩
  | draw j =>
    cases j with
    | zero => exact swap_die
    | succ j => exact fun v => .draw (.same _) fun x _ y g ⟨e, e'⟩ => .ret ⟨e, up _, by simp [e']⟩
  | keep j =>
    refine fun v => .keep _ _ fun r => .ret ⟨rfl, ?_, Nat.zero_le _⟩
    have : 1 ≤ v.size := by cases v <;> simp [Val.size]
    change 4 ≤ 1024 * (_ + 2 * v.size); omega
  | box j => exact fun v => .ret ⟨rfl, (show 1 ≤ 1024 * (_ + 1) by omega), Nat.zero_le _⟩
  | serve e h ih ih' =>
    intro v
    rw [onBits, run_serve, run_serve]
    exact ((ih v.fst).serve ih' v.snd 0 0).bind fun a b g ⟨j, ⟨h1, h2, h3⟩, h4, h5, h6⟩ =>
      .ret ⟨congrArg₂ Val.pair h1 h4, by simp only; omega, by simp only; omega⟩
/-- Code that plays a law has a form on bits that plays a law near it. -/
theorem onBits_plays [Data α] [Nonempty α] [Inj α] {p : PMF α} (h : Plays v p (fun x w => w = code x) c n) :
    ∃ q : PMF α, Ex bits 0 shut v (sample q) (fun x w => w = code x) (onBits c) (1024 * n) ∧ Common.excess p q ≤ n * 2⁻¹ ^ 285 := by
  obtain ⟨law, paths⟩ := ran_of h
  have s := swap c v
  have calm := s.calm (run_coins c ▸ sim_calm (h _ _ shut).out)
  refine ⟨(fixed (fun _ => num 0) (run bits (onBits c) v)).map fun r => decode r.1, ⟨.alike (.refl _) (calm.alike fun _ => num 0) ?_⟩,
    excess_le_of_means fun φ one => ?_⟩
  · have := Cost.Sim.drawn (δ := 0) (J := shut) (P := fun (x : α) (y : Val × ℕ) g => y.1 = code x ∧ y.2 + g ≤ 1024 * n)
      (fixed (fun _ => num 0) (run bits (onBits c) v)) (fun r => decode r.1) id (k := .ret) (k' := .ret) fun y hy => by
        obtain ⟨x, hx, g, e, l, -⟩ := s.follows.paths y hy
        obtain ⟨⟨z, e'⟩, l'⟩ := paths x hx
        exact .ret ⟨by rw [id, e, ← e', decode_code], by simp only [id]; omega⟩
    rwa [PMF.map_id] at this
  · rw [← law, mean_map, mean_map, ← mean_add_const]
    refine le_self_add.trans (s.follows.law _ _ 0 (fun _ => one _) fun x hx y g ⟨e, _, l⟩ => ?_)
    rw [add_zero, e, mul_comm]
    exact add_le_add_right (mul_le_mul_left (Nat.cast_le.2 (l.trans (paths x hx).2)) _) _

end Glaze.Game.Line
